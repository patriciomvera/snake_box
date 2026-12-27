import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2721055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126455917625396) (lf 57349) (lf 57349)) (lf 11611185293) (lf 16175079633) (lf 17114800375)) (node (node (lf 9731907717) (lf 15772418144) (lf 9731907717) (lf 9731907717)) (lf 99517749035156) (lf 8255168603) (lf 3178761)) (node (lf 98966046916740) (lf 35738289143840) (lf 436900847076114464) (lf 3244369)) (node (lf 1859747) (lf 876635) (lf 139104396091621) (lf 14227767324))) (node (node (node (lf 873787397950718084) (lf 131954281152576) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702695) (lf 14698569875) (lf 17114816699)) (node (node (lf 11745222791) (lf 16913317990) (lf 11745222791) (lf 11745222791)) (lf 8254906427) (lf 51132995575837) (lf 3293473)) (node (lf 2147663880) (lf 1613893) (lf 59930162274341) (lf 3293535)) (node (lf 8412526040113556504708) (lf 7315497029) (lf 69826438094895) (lf 12886237248))) (node (node (node (lf 11074117765) (lf 1597547) (lf 11074117765) (lf 11074117765)) (lf 97318524493969) (lf 1761367) (lf 17114833145)) (node (lf 1543675923) (lf 11658630518499585720364) (lf 69825498701915) (lf 3309867)) (node (lf 2213753419977885646860) (lf 56630687948871) (lf 495453140528414790) (lf 3252619)) (node (lf 792726454291169416) (lf 7449747535) (lf 62129856946257) (lf 1335403))) (node (node (node (lf 9597689991) (lf 131955623329876) (lf 9597689991) (lf 9597689991)) (lf 417811) (lf 9076798001593970114710) (lf 16712081633)) (node (lf 3556941843) (lf 8523358271) (lf 17114603743) (lf 3227973)) (node (lf 4362346513) (lf 14564253893) (lf 1925227) (lf 117657408552976)) (node (lf 1433763) (lf 62128917192783) (lf 1007667) (lf 15033761888)))) (node (node (node (node (lf 548871) (lf 136351522422836) (lf 548871) (lf 548871)) (lf 15906218125) (lf 1728595) (lf 17114783959)) (node (node (lf 42333143965709) (lf 139653010145376) (lf 42333143965709) (lf 42333143965709)) (lf 3422871575) (lf 14832853147) (lf 3326217)) (node (lf 5838659603) (lf 12953559217) (lf 15101305041) (lf 3227987)) (node (lf 55528894275589) (lf 1925325) (lf 139104127590573) (lf 15435874332))) (node (node (node (lf 2483101701) (lf 14227767363) (lf 2483101701) (lf 2483101701)) (lf 8781505959783715618958) (lf 50583239802900) (lf 1139548160517701820)) (node (node (lf 26940249612301) (lf 16643981419) (lf 26940249612301) (lf 26940249612301)) (lf 12819325083) (lf 12839366271999003951132) (lf 3309861)) (node (lf 1270064574820999186) (lf 11953868503918561476612) (lf 486445941139210276) (lf 3195235)) (node (lf 6912532487) (lf 14027432133) (lf 140203907735783) (lf 1597603))) (node (node (node (lf 7231862348606289805445) (lf 16643981379) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132503030833321) (lf 51682885648406) (lf 17114800369)) (node (lf 10134659219) (lf 139101174472891) (lf 69825364451415) (lf 3244337)) (node (lf 999887088542466190) (lf 12027736546106338197510) (lf 131407143297191) (lf 3277179)) (node (lf 96768366002312) (lf 4058707078566841466894) (lf 508967238281003088) (lf 16643981347))) (node (node (node (lf 13355835527) (lf 123159664394326) (lf 13355835527) (lf 13355835527)) (lf 837768498751226002) (lf 15101272279) (lf 1144052860462170336)) (node (lf 1946329093) (lf 11732696719620923932718) (lf 140202699579599) (lf 3211591)) (node (lf 10625756967207516209168) (lf 14564237449) (lf 1007723) (lf 15771762704)) (node (lf 1053944579064430754) (lf 53331750395921) (lf 67076786634802) (lf 1925288)))) (node (node (node (node (lf 1204357) (lf 13087801408) (lf 1204357) (lf 1204357)) (lf 3288719375) (lf 6107619411) (lf 2056315)) (node (node (lf 94567664820356) (lf 131956697071716) (lf 94567664820356) (lf 94567664820356)) (lf 3355754518) (lf 16846119067) (lf 3293455)) (node (lf 5838659603) (lf 565315) (lf 6913040483) (lf 3178845)) (node (lf 95119098552453) (lf 1794243) (lf 1957999) (lf 16643981340))) (node (node (node (lf 2483200005) (lf 15033172035) (lf 2483200005) (lf 2483200005)) (lf 62125695688721) (lf 119311307530389) (lf 69826438225983)) (node (node (lf 2951623176328392572936) (lf 17046683755) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 1548349) (lf 123709890928845) (lf 3227943)) (node (lf 14698111123) (lf 13758931077) (lf 1062975421309026468) (lf 3260781)) (node (lf 127004935774343) (lf 15906480325) (lf 140203773452495) (lf 15033172003))) (node (node (node (lf 2617319431) (lf 17046683715) (lf 2617319431) (lf 2617319431)) (lf 132503030800529) (lf 119311441748119) (lf 17114734785)) (node (lf 10403111059) (lf 139101174472877) (lf 12913288357932669026382) (lf 3195197)) (node (lf 999903581216882830) (lf 15503909063) (lf 1071983720075411622) (lf 9663963152)) (node (lf 876589) (lf 14027448463) (lf 16175194349) (lf 17046683683))) (node (node (node (lf 7305658333200028598407) (lf 15772336214) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 32988906012708) (lf 136904298930389) (lf 3187075)) (node (lf 5704425477) (lf 17114341567) (lf 1843297) (lf 3162443)) (node (lf 1335331) (lf 118760544960648) (lf 2056427) (lf 139647641436176)) (node (lf 7315267629) (lf 12396716465226540220432) (lf 2023603) (lf 17047027838)))) (node (node (node (node (lf 1335431) (lf 125357211287616) (lf 1335431) (lf 1335431)) (lf 7449468967) (lf 14698586323) (lf 17114833147)) (node (node (lf 9731956871) (lf 15435915366) (lf 9731956871) (lf 9731956871)) (lf 4094124083) (lf 53332555816989) (lf 3162395)) (node (lf 2214780949) (lf 1614019) (lf 1876069) (lf 3342685)) (node (lf 125905424130181) (lf 5436448837) (lf 69826572574799) (lf 1376419))) (node (node (node (lf 10000343173) (lf 15435874371) (lf 10000343173) (lf 10000343173)) (lf 62126769446929) (lf 990910679573217428) (lf 69826371108926)) (node (node (lf 7674638256168252850316) (lf 139654083887216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35738221977645) (lf 1008927827197329612) (lf 3162411)) (node (lf 33537319477269) (lf 125908377247941) (lf 57731273252903) (lf 3211631)) (node (lf 1035923583015338118) (lf 8707854109071898083468) (lf 9372026984762366017710) (lf 15435874339))) (node (node (node (lf 2617434119) (lf 125358553464916) (lf 2617434119) (lf 2617434119)) (lf 434227) (lf 8191327264458147414166) (lf 16980582593)) (node (lf 14161240211) (lf 1564735) (lf 123710025162959) (lf 3211583)) (node (lf 6509830173) (lf 118211393151111) (lf 62129454243941) (lf 105562780467216)) (node (lf 10994736881380318609442) (lf 16040845519) (lf 16174948529) (lf 1376323))) (node (node (node (lf 1188959098322862084) (lf 139652339056726) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 99517816152213) (lf 6376104027) (lf 3260675)) (node (lf 46732801122309) (lf 1581121) (lf 53332555735073) (lf 3293515)) (node (lf 811043) (lf 745549) (lf 62129722466349) (lf 12080021532)) (node (lf 11879686309) (lf 14027448465) (lf 1859795) (lf 116560312827956))))) (node (node (node (node (node (lf 155653) (lf 12080472116) (lf 155653) (lf 155653)) (lf 15906218149) (lf 15101206673) (lf 16712130791)) (node (node (lf 11342520453) (lf 131956428636256) (lf 11342520453) (lf 11342520453)) (lf 846776247694688404) (lf 6376087579) (lf 3211529)) (node (lf 116558232961156) (lf 292768064666468384) (lf 53332622835744) (lf 3293521)) (node (lf 1351717) (lf 12175328519692063703106) (lf 132507057823949) (lf 14362001436))) (node (node (node (lf 1089541) (lf 136352327729216) (lf 1089541) (lf 1089541)) (lf 16040468655) (lf 1744981) (lf 16980484317)) (node (node (lf 13892706439) (lf 139653412798566) (lf 13892706439) (lf 13892706439)) (lf 4501284810151336230938) (lf 12839366271999406669852) (lf 3178789)) (node (lf 2147647496) (lf 55531042086981) (lf 486445941139456068) (lf 3318163)) (node (lf 1368103) (lf 5167947789) (lf 110620845065368920025317422) (lf 548899))) (node (node (node (lf 11074183301) (lf 1925315) (lf 11074183301) (lf 11074183301)) (lf 132503030849705) (lf 52232641470535) (lf 17114833137)) (node (lf 3422724115) (lf 11658630518499585654812) (lf 53332690001999) (lf 3326251)) (node (lf 3394345040695296950284) (lf 56630687883271) (lf 495453140528414758) (lf 3187075)) (node (lf 96768366002340) (lf 6375989319) (lf 62129856946225) (lf 1925283))) (node (node (node (lf 10134560903) (lf 136353669906516) (lf 10134560903) (lf 10134560903)) (lf 12550840499) (lf 123709622509781) (lf 16712081601)) (node (lf 5704425491) (lf 69823350956079) (lf 140202699612375) (lf 3293509)) (node (lf 6509830161) (lf 13356277897) (lf 893035) (lf 123154966773776)) (node (lf 1532079) (lf 53331750412305) (lf 811091) (lf 15302197348)))) (node (node (node (node (lf 286739) (lf 16912908340) (lf 286739) (lf 286739)) (lf 1433647) (lf 5839167571) (lf 16577781975)) (node (node (lf 9887797121270329483268) (lf 126459138850916) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228177943) (lf 16846151899) (lf 3178765)) (node (lf 188423) (lf 12953559201) (lf 15101304993) (lf 3277139)) (node (lf 10773132750418740527108) (lf 1695939) (lf 139104127393965) (lf 876572))) (node (node (node (lf 4630585349) (lf 14228676692) (lf 4630585349) (lf 4630585349)) (lf 1450033) (lf 46734747664404) (lf 2089087)) (node (node (lf 26940249612297) (lf 16644923512) (lf 26940249612297) (lf 26940249612297)) (lf 12550824091) (lf 123709890978005) (lf 3326245)) (node (lf 1270064576834273307) (lf 11953940561512599404548) (lf 129757741859012) (lf 3342691)) (node (lf 10847144907794593103878) (lf 14832771277) (lf 132507192058063) (lf 14228414548))) (node (node (node (lf 1105927) (lf 16644595832) (lf 1105927) (lf 1105927)) (lf 106114751766673) (lf 47834259308566) (lf 17114800353)) (node (lf 10403094675) (lf 139100906021045) (lf 69825364418639) (lf 3309873)) (node (lf 999903581619568790) (lf 14430101703) (lf 135805189808295) (lf 3309947)) (node (lf 96768365985928) (lf 14027448519) (lf 508967238281003056) (lf 16644333688))) (node (node (node (lf 11208417415) (lf 125358687682646) (lf 11208417415) (lf 11208417415)) (lf 1482805) (lf 136904298930391) (lf 1144050660901912768)) (node (lf 3557007381) (lf 12953575611) (lf 14967038159) (lf 3227975)) (node (lf 12953329809) (lf 118761216065732) (lf 1941739) (lf 131951059927056)) (node (lf 1417261) (lf 62127843418129) (lf 2056439) (lf 16107503728)))) (node (node (node (node (lf 1335429) (lf 116561118134336) (lf 1335429) (lf 1335429)) (lf 7449485359) (lf 5839151123) (lf 8523833435)) (node (node (lf 112161729912964) (lf 136354743648356) (lf 112161729912964) (lf 112161729912964)) (lf 4161060886) (lf 9224371956933029675162) (lf 3326223)) (node (lf 5838659591) (lf 581699) (lf 106993846205060452603936802) (lf 3244381)) (node (lf 125905692598437) (lf 1925339) (lf 69826572574823) (lf 2064412))) (node (node (node (lf 4630683653) (lf 15033983072) (lf 4630683653) (lf 4630683653)) (lf 35737416605713) (lf 117112149942421) (lf 69827176546398)) (node (node (lf 2951695233922430500872) (lf 17047576702) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 35738222026805) (lf 139103322218709) (lf 3260711)) (node (lf 14698373275) (lf 15369674949) (lf 129757741613220) (lf 3309933)) (node (lf 127005338427527) (lf 15906611405) (lf 140203773452463) (lf 15033720928))) (node (node (node (lf 4764803079) (lf 17047249022) (lf 4764803079) (lf 4764803079)) (lf 8855301943827497320616) (lf 119311441649815) (lf 17114603713)) (node (lf 12013723795) (lf 139100905971885) (lf 12913288357382577635406) (lf 3244349)) (node (lf 1318945) (lf 14430036103) (lf 1108012517094375590) (lf 10939924496)) (node (lf 483375) (lf 14966972615) (lf 16175194321) (lf 17046986878))) (node (node (node (lf 1122313) (lf 131955757547606) (lf 1122313) (lf 1122313)) (lf 32988906012692) (lf 16711885013) (lf 3195139)) (node (lf 5704687637) (lf 17114325179) (lf 53332690051153) (lf 3195211)) (node (lf 303139) (lf 118761216065672) (lf 1941613) (lf 286748)) (node (lf 4094009381) (lf 12396716473473078771728) (lf 2056419) (lf 105565196386356)))) (node (node (node (node (lf 1597575) (lf 126456722931776) (lf 1597575) (lf 1597575)) (lf 4228243471) (lf 14295916691) (lf 16980599003)) (node (node (lf 11745239183) (lf 15772467302) (lf 11745239183) (lf 11745239183)) (lf 8254890043) (lf 53332555767885) (lf 3244315)) (node (lf 2214764553) (lf 1630403) (lf 59930162520101) (lf 3162463)) (node (lf 125906229436549) (lf 6241787981) (lf 69826572574767) (lf 12080021539))) (node (node (node (lf 11074084997) (lf 15436636262) (lf 11074084997) (lf 11074084997)) (lf 11215908654132681342992) (lf 972894631594852500) (lf 572024230268092478)) (node (node (lf 7674638256168252850312) (lf 16913465464) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35738221977629) (lf 1135030266232520908) (lf 3195179)) (node (lf 51129505521685) (lf 125908377182341) (lf 61029808365607) (lf 3244399)) (node (lf 97318121824421) (lf 1695823) (lf 8855513644349823500462) (lf 15436374118))) (node (node (node (lf 4764917767) (lf 126458065109076) (lf 4764917767) (lf 4764917767)) (lf 3959857203) (lf 9076798002144061571222) (lf 16980517089)) (node (lf 7748434236364146507923) (lf 4362592315) (lf 140202833862871) (lf 3277119)) (node (lf 35736342732817) (lf 127007486173319) (lf 66527500755045) (lf 9664225296)) (node (lf 1433773) (lf 16040714383) (lf 1085498367919390896) (lf 1597608))) (node (node (node (lf 92918464454791) (lf 125359358771296) (lf 92918464454791) (lf 92918464454791)) (lf 103915996881045) (lf 6241869907) (lf 3293443)) (node (lf 83418980840616371454885892) (lf 35738356260913) (lf 53332622934096) (lf 3342667)) (node (lf 1351843) (lf 876621) (lf 13429734148749317144620) (lf 12885426204)) (node (lf 11879686285) (lf 15101206733) (lf 1859763) (lf 117659824472116))))) (node (node (node (node (node (lf 548869) (lf 15772057652) (lf 548869) (lf 548869)) (lf 12684992653) (lf 16174948497) (lf 16712130775)) (node (node (lf 11342585993) (lf 136354475212896) (lf 11342585993) (lf 11342585993)) (lf 103366241058964) (lf 4501428942933745877018) (lf 3227913)) (node (lf 1237015) (lf 35738289045536) (lf 53332488618016) (lf 3342673)) (node (lf 55528894341157) (lf 1695949) (lf 132507057823917) (lf 15033171996))) (node (node (node (lf 872488965) (lf 16913006656) (lf 872488965) (lf 872488965)) (lf 16040452263) (lf 51132995510293) (lf 16980484285)) (node (node (lf 927837190414786694) (lf 16107044971) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819341499) (lf 12839366271999406604316) (lf 3195173)) (node (lf 1269787) (lf 46734412128261) (lf 486445941139456036) (lf 3342687)) (node (lf 3154436103) (lf 7315628109) (lf 110621361578709332567638062) (lf 1597475))) (node (node (node (lf 13221666949) (lf 16107044931) (lf 13221666949) (lf 13221666949)) (lf 106114751783057) (lf 52232641372183) (lf 17114833121)) (node (lf 5570207763) (lf 11658617006051033448476) (lf 69825498701911) (lf 3178801)) (node (lf 3394471143134332141580) (lf 12027736550504854511682) (lf 468430992672604198) (lf 3195259)) (node (lf 792726454291169416) (lf 7449731143) (lf 62129856716849) (lf 16107044899))) (node (node (node (lf 11208302727) (lf 16913170516) (lf 11208302727) (lf 11208302727)) (lf 12148170899) (lf 14564384981) (lf 16711950529)) (node (lf 29139004465171) (lf 8523341883) (lf 14967070935) (lf 3342661)) (node (lf 6510092321) (lf 14564253833) (lf 909419) (lf 126453501706256)) (node (lf 1925295) (lf 62127843434513) (lf 811059) (lf 15436415078)))) (node (node (node (node (lf 9518817198302440767492) (lf 139650057355316) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719399) (lf 6107603027) (lf 2039929)) (node (node (lf 9887797121271134789636) (lf 15301697636) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4161159206) (lf 14967070875) (lf 3293453)) (node (lf 5838659591) (lf 869299194305052832) (lf 8302034753247350751392) (lf 3293523)) (node (lf 10773348923200854310916) (lf 1794255) (lf 8855504637150434525356) (lf 1925148))) (node (node (node (lf 1409392645) (lf 14362001475) (lf 1409392645) (lf 1409392645)) (lf 35737416622097) (lf 414377900465750036) (lf 69827243663423)) (node (node (lf 44533509398537) (lf 2064491) (lf 44533509398537) (lf 44533509398537)) (lf 16845856923) (lf 139103322218715) (lf 3162407)) (node (lf 1270064576834265106) (lf 14295867589) (lf 129757741858980) (lf 3178861)) (node (lf 96218610196615) (lf 15906513101) (lf 132507192058031) (lf 14362001443))) (node (node (node (lf 1006706695) (lf 2064451) (lf 1006706695) (lf 1006706695)) (lf 106114751733905) (lf 51682885550102) (lf 17114800321)) (node (lf 12013707411) (lf 106115557138605) (lf 12913153249393756520526) (lf 3326257)) (node (lf 999903581619568782) (lf 15503843527) (lf 1108016365720846534) (lf 3342715)) (node (lf 385069) (lf 14966989007) (lf 508967238012370992) (lf 2064419))) (node (node (node (lf 13355901063) (lf 126458199326806) (lf 13355901063) (lf 13355901063)) (lf 29140480991253) (lf 16711885015) (lf 1135043461647171776)) (node (lf 5704491029) (lf 12953575599) (lf 17114587351) (lf 3293511)) (node (lf 15100813457) (lf 972891882010476680) (lf 1958123) (lf 136349106503696)) (node (lf 3288703013) (lf 62128917192721) (lf 2023651) (lf 16644374648)))) (node (node (node (node (lf 1597573) (lf 117660629778496) (lf 1597573) (lf 1597573)) (lf 4228243495) (lf 102157552558725185994768402) (lf 8523833403)) (node (node (lf 1215997189231337478) (lf 16913301604) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 1531963) (lf 1810525) (lf 3277077)) (node (lf 14429642899) (lf 680003) (lf 15504023779) (lf 3277149)) (node (lf 99517145063557) (lf 1053962173398220994) (lf 62129856897103) (lf 17046683676))) (node (node (node (lf 4630814725) (lf 15301640259) (lf 4630814725) (lf 4630814725)) (lf 62126769446957) (lf 121510330671253) (lf 69827176546366)) (node (node (lf 7674566190327676371080) (lf 136355548954736) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35738222026781) (lf 139103322218701) (lf 3309863)) (node (lf 119859250946194) (lf 14295801989) (lf 1892455) (lf 3342701)) (node (lf 783718705347707014) (lf 14832738445) (lf 131407143362735) (lf 15301640227))) (node (node (node (lf 1543626759) (lf 117661971955796) (lf 1543626759) (lf 1543626759)) (lf 8855301943827497320592) (lf 135804653068487) (lf 16980582641)) (node (lf 14161207443) (lf 864795044787683500) (lf 123710025195735) (lf 3277117)) (node (lf 2214830097) (lf 15503777927) (lf 1108016365720617126) (lf 11275468816)) (node (lf 876591) (lf 16040714439) (lf 16175177937) (lf 12080971828))) (node (node (node (lf 1140924423) (lf 136353804124246) (lf 1140924423) (lf 1140924423)) (lf 29140413874196) (lf 16711950553) (lf 3227907)) (node (lf 29139004465157) (lf 17114325167) (lf 53332690051105) (lf 3244363)) (node (lf 319523) (lf 118761216049288) (lf 62129722662989) (lf 1335324)) (node (lf 7315234853) (lf 15101206735) (lf 2056403) (lf 12080144436)))) (node (node (node (node (lf 1335443) (lf 12885778496) (lf 1335443) (lf 1335443)) (lf 7449600047) (lf 14698602707) (lf 16980598971)) (node (node (lf 13892722831) (lf 131956831289446) (lf 13892722831) (lf 13892722831)) (lf 4228341811) (lf 53332555767837) (lf 3293467)) (node (lf 2147663892) (lf 1728707) (lf 55531981545509) (lf 3211615)) (node (lf 6641602578041397330052) (lf 7315529805) (lf 69826438291535) (lf 12080930868))) (node (node (node (lf 13221568645) (lf 876611) (lf 13221568645) (lf 13221568645)) (lf 11216124826914795126800) (lf 990909030104334484) (lf 17114718431)) (node (node (lf 7674638256168252833928) (lf 139654620758136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35738221912093) (lf 1826911) (lf 3244331)) (node (lf 51131384602653) (lf 8412670172895966150788) (lf 56631493189671) (lf 3285391)) (node (lf 97318121824393) (lf 5436465223) (lf 9372026984762365821102) (lf 876579))) (node (node (node (lf 4765048839) (lf 14227955796) (lf 4765048839) (lf 4765048839)) (lf 3557187603) (lf 9076770979996205891734) (lf 16980517057)) (node (lf 1220629) (lf 69823350956091) (lf 15101321431) (lf 3350935)) (node (lf 53328528777233) (lf 127008023044231) (lf 66528037642343) (lf 13087408144)) (node (lf 1417379) (lf 8781650092566125265038) (lf 1007715) (lf 14228455508))) (node (node (node (lf 9731907719) (lf 126458870415456) (lf 9731907719) (lf 9731907719)) (lf 103366241173668) (lf 8255152219) (lf 3326211)) (node (lf 117110136283283) (lf 35738356260897) (lf 436900847076114464) (lf 3178833)) (node (lf 1368227) (lf 745551) (lf 13429734148749316948012) (lf 548892)) (node (lf 15906250925) (lf 16174948557) (lf 1728691) (lf 123157382692916))))) (node (node (node (node (node (lf 155655) (lf 131953475846196) (lf 155655) (lf 155655)) (lf 15906349229) (lf 8855446076609906966672) (lf 17114783975)) (node (node (lf 1155085) (lf 16913268832) (lf 1155085) (lf 1155085)) (lf 4228276263) (lf 14967087323) (lf 3293449)) (node (lf 188435) (lf 35738154827808) (lf 123709890961569) (lf 3162451)) (node (lf 55528357404677) (lf 1679555) (lf 139104127590605) (lf 15301640220))) (node (node (node (lf 1409359877) (lf 139650862661696) (lf 1409359877) (lf 1409359877)) (lf 12819226767) (lf 50583239802948) (lf 16980353213)) (node (node (lf 1187857) (lf 16108052592) (lf 1187857) (lf 1187857)) (lf 12685107355) (lf 12839352759550854397980) (lf 3227941)) (node (lf 1270046982634954770) (lf 55531042021381) (lf 468429893160960036) (lf 3162467)) (node (lf 6912598055) (lf 3984911095072614285324) (lf 110621361574202983892762670) (lf 1335363))) (node (node (node (lf 13221798021) (lf 16107724912) (lf 13221798021) (lf 13221798021)) (lf 106114751766697) (lf 51682885648454) (lf 17114833089)) (node (lf 3025491222364862709779) (lf 106115557187765) (lf 69825498701903) (lf 3211569)) (node (lf 10805797007) (lf 12027664488512300269574) (lf 495453140528185382) (lf 3219847)) (node (lf 92919873962120) (lf 7449862223) (lf 62129722499121) (lf 16107462768))) (node (node (node (lf 13355786375) (lf 139652204838996) (lf 13355786375) (lf 13355786375)) (lf 12550824083) (lf 136903762043093) (lf 16175079617)) (node (lf 46732801122323) (lf 8523341871) (lf 17114587355) (lf 3162439)) (node (lf 53330676293649) (lf 14027366537) (lf 876643) (lf 9664552976)) (node (lf 1925307) (lf 62128917192781) (lf 679987) (lf 1376363)))) (node (node (node (node (lf 1106053) (lf 12885450816) (lf 1106053) (lf 1106053)) (lf 4228259887) (lf 5704933395) (lf 16712122584)) (node (node (lf 112711552868493) (lf 15772450916) (lf 112711552868493) (lf 112711552868493)) (lf 4161159190) (lf 14698569883) (lf 3326221)) (node (lf 712727) (lf 1597507) (lf 1859683) (lf 3342675)) (node (lf 99517413531813) (lf 1925327) (lf 9298240007368015970476) (lf 16107044892))) (node (node (node (lf 2483134469) (lf 14362894422) (lf 2483134469) (lf 2483134469)) (lf 62126769446959) (lf 50583239688212) (lf 69827243532351)) (node (node (lf 44533509529617) (lf 2064619) (lf 44533509529617) (lf 44533509529617)) (lf 9224227824150620029082) (lf 139103053766869) (lf 3211559)) (node (lf 12550627475) (lf 15369609413) (lf 125909249589412) (lf 3195245)) (node (lf 127005338443943) (lf 14832738501) (lf 140203907735759) (lf 14362632278))) (node (node (node (lf 1543577607) (lf 2064579) (lf 1543577607) (lf 1543577607)) (lf 132504104607913) (lf 119311441748167) (lf 17114734817)) (node (lf 14161191059) (lf 139101174472885) (lf 12913288357932669026390) (lf 3178813)) (node (lf 999903581619536014) (lf 13893165191) (lf 1108016365720846502) (lf 9663905808)) (node (lf 483373) (lf 16040730831) (lf 508966138500743216) (lf 2064547))) (node (node (node (lf 13356032135) (lf 14362173526) (lf 13356032135) (lf 13356032135)) (lf 33538661720085) (lf 15101272277) (lf 3162371)) (node (lf 3556941829) (lf 140200686117039) (lf 17114587343) (lf 3342663)) (node (lf 15101075617) (lf 114362498449544) (lf 1925347) (lf 16912613392)) (node (lf 4094042157) (lf 12396644407632502292496) (lf 2023635) (lf 2064552)))) (node (node (node (node (lf 1204359) (lf 123158187999296) (lf 1204359) (lf 1204359)) (lf 3154436111) (lf 14430150867) (lf 13946306040904549089338)) (node (node (lf 1216014783430647814) (lf 139653278580836) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 4228358203) (lf 53332555817045) (lf 3293461)) (node (lf 14429642887) (lf 811075) (lf 8634112179769926238370) (lf 3293533)) (node (lf 125906229469349) (lf 1679437) (lf 62129856897071) (lf 1376291))) (node (node (node (lf 9463472261) (lf 15302418532) (lf 9463472261) (lf 9463472261)) (lf 62125695672337) (lf 990910679573217476) (lf 69827176415294)) (node (node (lf 7674638247921714299016) (lf 16913399920) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 33539064504349) (lf 139103053717709) (lf 3326247)) (node (lf 33537319477275) (lf 15369543813) (lf 61029942616103) (lf 3162479)) (node (lf 8486285992611741450374) (lf 15906480269) (lf 9372026984762366017742) (lf 15302156388))) (node (node (node (lf 2617368583) (lf 123159530176596) (lf 2617368583) (lf 2617368583)) (lf 1466419) (lf 9076798002144061571270) (lf 16980582625)) (node (lf 12013756563) (lf 1135012671898730668) (lf 15101321435) (lf 3309885)) (node (lf 4362346525) (lf 127008023109831) (lf 9076870067985174806694) (lf 98965710602256)) (node (lf 876603) (lf 13893165199) (lf 132507057660081) (lf 12886278208))) (node (node (node (lf 1140924421) (lf 16913186902) (lf 1140924421) (lf 1140924421)) (lf 32988905898004) (lf 1794139) (lf 3252619)) (node (lf 46732801187861) (lf 1144019871287689390) (lf 53332689952801) (lf 3260747)) (node (lf 417827) (lf 647245) (lf 62129722662957) (lf 1376284)) (node (lf 7315365933) (lf 16174948559) (lf 2056371) (lf 13087703092)))) (node (node (node (node (lf 1597587) (lf 15772155968) (lf 1597587) (lf 1597587)) (lf 4058562945784431820814) (lf 14430134419) (lf 17114816731)) (node (node (lf 113811198713999) (lf 136354877866086) (lf 113811198713999) (lf 113811198713999)) (lf 4228341787) (lf 53332555702301) (lf 3326235)) (node (lf 1476558856) (lf 1859779) (lf 57731139018789) (lf 3244383)) (node (lf 8412490009117514285188) (lf 6241755205) (lf 69826438291503) (lf 12885426211))) (node (node (node (lf 10000375941) (lf 1925187) (lf 10000375941) (lf 10000375941)) (lf 106114751783081) (lf 990910679573102740) (lf 9408965512754617893054)) (node (node (lf 1204243) (lf 17047715966) (lf 1204243) (lf 1204243)) (lf 33538661785629) (lf 53332690034775) (lf 3260715)) (node (lf 51131384569877) (lf 1630279) (lf 61029808136231) (lf 3342703)) (node (lf 97318121808009) (lf 6376005711) (lf 1974385) (lf 1925155))) (node (node (node (lf 2582715319200744800263) (lf 15772319828) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 483379) (lf 9076798002144061472918) (lf 16980385985)) (node (lf 1946329107) (lf 4362592303) (lf 15101321423) (lf 3178821)) (node (lf 53330676293661) (lf 8486466157489704943750) (lf 66528037642341) (lf 116557896908816)) (node (lf 1925293) (lf 1712209) (lf 1007699) (lf 14362673238))) (node (node (node (lf 11342520455) (lf 15033262176) (lf 11342520455) (lf 11342520455)) (lf 103366241173652) (lf 6376087635) (lf 3350935)) (node (lf 117110136283269) (lf 35738289143856) (lf 53332622934048) (lf 3211601)) (node (lf 1466531) (lf 876623) (lf 13429720636300764741676) (lf 1597468)) (node (lf 12684992677) (lf 14027432081) (lf 1126035161941164210) (lf 125356405981236))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x111a30bc5690c2d 0x1122460c3410986 0x177c31b48c38816 0x231e0798272918b) (w 0x13a422b48c984b2 0x3cc08e48cb8c12 0x19c4351818c919b 0x153a467c00d0cde)) (q (w 0x472468c5f10bf6 0x164c31a48d3821e 0x235e2f0828e91ab 0xa3a46cc5e70891) (w 0x102c21448db84b2 0x237e304845a91bb 0x116622c85ef08bd 0x10ea22fc4d90696))) (q (q (w 0x238e07f88e1866a 0xaec472c0eb04e5 0x1ace39e86b291cf 0x23a632c8657102d) (w 0x23a444386651049 0x221c0b7882491d7 0xbac17681e891db 0x23c6288854091df)) (q (w 0x23ce40484730ff1 0x23d641184731025 0x23de32686411049 0x23dc45f8659104d) (w 0x23e63a386f291ef 0x111a398c73d0e61 0x15742e648fb8816 0x22f4323882291fb)))) (q (q (q (w 0x154a47fc8f71176 0xd4422e490186a2 0x24162ef86329207 0x10aa483c32d086d) (w 0x63c0e549098816 0x223c0f4490b848e 0x24360bd818f032e 0x18da487c35308b1)) (q (w 0x6c4038491185c2 0x24562ad887a9227 0x7a248bc5f104fd 0x96413a4919848e) (w 0x86c10b828c9237 0x12542b98628842f 0x18043028878923b 0x140625e8500923f))) (q (q (w 0xe0c36087230df1 0x99413f492183b2 0xd4c010492381fa 0x76433f86c2924b) (w 0x249e46284468d87 0xdca494c5930c71 0x82495c3710752 0x1172425c7cb1096)) (q (w 0xc6c492492d86a6 0x5ec0be81c6924b 0x24c63098636925f 0x10aa499c61b0925) (w 0x1b040ec49358bce 0x24de0d881c88d83 0x112249cc5910c71 0x1cc1ba493b918a))))) (q (q (q (q (w 0xb84146493d87be 0x2506199852e927f 0x9ca4a1c4730c1d 0x180c4a149458bce) (w 0x25262f08910928f 0x2536262894b927e 0x1af44a7c7410ce9 0x80c2c74951801a)) (q (w 0x72a4a9c52b0a5e 0x25562c781fd0406 0x255e16582d303d1 0xe0c006894f0de9) (w 0x256612c8270929f 0x111a4adc7410de9 0x98c0f4495d898a 0x25862c3852a92bf))) (q (q (w 0x17fa4b1c2e10609 0xa324b2c2670c3a 0x96414649678bca 0x19f633f867c92d3) (w 0x14aa33fc26501b5 0x25a24b5c4270642 0x178c215496d85c2 0x25c630d85fe92df)) (q (w 0x25ce24e80f70851 0x11324bac16509fd 0x140a4bbc4c5021e 0x3b43bc497987da) (w 0x25f61ef850492f7 0x19d633b86750019 0x141233bc5df0851 0xc124bfc16307da)))) (q (q (q (w 0x37421749818456 0x26160d781e89307 0x7624c3c0f31235 0x1af40ec495192a2) (w 0x1bd637a83828d7b 0x25924c4c2c703d1 0x3b43c7498b883e 0x263e0798274931b)) (q (w 0x9a24bdc0f312f5 0x1624296426981ae 0x5940ac877a9323 0x26562f086369327) (w 0x19be338866f0019 0x1e4a338c49d0851 0x3b43c9499782b2 0x266e087844a9333))) (q (q (w 0x21dc4cec40b067e 0x127427f499f86a2 0x268e0ac84fe9343 0x131447d49a5893a) (w 0x269e205899a91f7 0x9fa4d4c4bd09fd 0x139c31f49ab8562 0x17fa4d7c61f135b)) (q (w 0x42c09044218842 0x26ce0b5830c9363 0x1dea4dac0ed0ef5 0x267440a49b7893a) (w 0x26764cf865906a2 0x26740d1894d0f29 0x234a4a6c99f0c82 0x26740b2894d01da)))))) (q (q (q (q (q (w 0x26e60768670929b 0x26e44ddc5e7127d 0x190443c899d0346 0x1e0c4cf8351129a) (w 0xa4a4a6c351129a 0x19c43bc499d85b2 0x26e612c8290933f 0x4824dec35110a9)) (q (w 0x171428149bf80e6 0x270e301860e9383 0x271622585e70521 0x27124e3c33b0a5d) (w 0x3bc09149c9821e 0x68c19f89c89397 0x25364a689bd139b 0x1a624dec4bd08b5))) (q (q (w 0x13143f846998e86 0x251c4a649cf8fbe 0x274607b8272929b 0x17fa4e9c0cb0291) (w 0x1c72156c2ad0556 0x134c47cc38311f2 0x275e0af877893ab 0x1432166c2cd1311)) (q (w 0x3ac3ca498989ba 0x276e087829093b3 0x172a4eec0f70f29 0x55c46949df8ae6) (w 0x15cc29649e181da 0x279620b843a93c7 0x183a4f3c9e10f09 0x178c2a049e988ce)))) (q (q (q (w 0x26c05d49eb8896 0x27be2c9863293db 0x27c630185150aa5 0x115a4f9c5b303d1) (w 0x135422b49f589b2 0x22bc16649f7883a 0x37413f42cd859e 0x27ee288854293f3)) (q (w 0x15124fec4750c1d 0x164c4fd49ff8bc6 0x280e2ee85409403 0x112a502c27b0a61) (w 0xc8429349ff93fe 0xe401d8284940f 0x282e03385529413 0x9f24f6c30913d9))) (q (q (w 0x181c2a94a0d8bf6 0x2846506852c941f 0x155a509c5fb0501 0x19f40064a158c16) (w 0x285e303854e8cfb 0x116250cc4d508b1 0xd541b94a1b89b6 0x287e26d88de943b)) (q (w 0x1512510c5930b95 0x18443144a238a22 0x289e04e83dc944b 0x40a514c40106e5) (w 0x10e2515c017001e 0xcbc2954a2d8966 0xb240f44a2f8b06 0x14542a64a3185a2))))) (q (q (q (q (w 0x28d62c885569467 0xcac1c1895b0dc1 0x16de2b685b692b7 0x16ea1afc31b06bd) (w 0x15b42dc45bb8ada 0x145e18f85168b73 0x117a19ec3190679 0x5f40da445f88d2)) (q (w 0x6e60be81b8836b 0x16f20dbc17d036d 0x15ac2c645bd8ada 0x163e2b5858e8b1b) (w 0x6720cfc17b033d 0x5ec0d0419d82f6 0x9a615582688343 0x15fa4f4c60513d1))) (q (q (w 0x158c2be457f8ac6 0x15ee2b1857a8afb 0x10520d5c1750355 0xc441954415862a) (w 0xd1e18983468657 0xd221a2c3130689 0x5cc0c543498626 0x16962b285a48317)) (q (w 0x169a194c3110651 0x15942d145a78aca 0x144e2b385128b47 0x24da0c6c1730319) (w 0x180c4fe493780fe 0x25562b58954946f 0x233a500c5591401 0x19ec00648cf82e6)))) (q (q (q (w 0x19ce339800c8cf7 0x762006c6790019 0x1aec0ec46798d72 0x76635f81d88d73) (w 0xe0a35dc6f10705 0x1bdc1c146bf8de6 0x1bce37c83828de3 0x10521c1c6fb0705)) (q (w 0x1c2420a46f78e1a 0x1bee38584148df3 0x1052384c70f0829 0x1cac28944158e0e) (w 0x1c2e39485128e0f 0x185a289c7270a25 0x1d3430b470d8e92 0x1c9e3a286168e1f))) (q (q (w 0x1ab230bc74b0c2d 0x1d0c37346ad8e86 0x1c6e3a1871a8dcf 0x19e2394c7430e6d) (w 0x1d0c35d46798e86 0x10563a184148d77 0x1a92289c7430a25 0x1d1c36846a58e8e)) (q (w 0x1cae3a3872e8da3 0x1ae2339c7470ce5 0x1d1c35f46b98e8e 0x1c2e3a3870a8d7f) (w 0x1a12393c7470e4d 0x1d0435346858e82 0x1ac63a086b08d4f 0x1baa370c7410dc1))))))) (q (q (q (q (q (q (w 0x1d0437c46eb8e82 0x3639e800c8df3 0x1bc20ecc73d03b1 0x1c8c34346f18e7a) (w 0x1a36391868c8d0f 0x1a5a348c7230d21 0x1c8c34e46978e46 0x1a8639186a08d3b)) (q (w 0x1bb2371c7230dc5 0x1c8c38146ed8e46 0x1c5e39187168e07 0x19ea390c7230e41) (w 0x1c8c379467b8e46 0x1bde39186f68de7 0x1aaa349c6dd0d25 0x1b7434f46ab8dba))) (q (q (w 0x1ade36e86b68d3f 0x1a3a344c6dd0d11 0x1b74366468f8dba 0x1b7642180208d9b) (w 0x821c5c38b0041 0xc64010431d863a 0x1c8e3d280208633 0x82397c8410041)) (q (w 0xc6c010430f861e 0xc7e18f80208637 0x821c3c3870041 0x1f6c01043918722) (w 0x1cf641b80208e6f 0x823a0c82b0041 0x213c01047439022 0x1d1e42980208e8b)))) (q (q (q (w 0x823a4c8470041 0x20ec010474b905e 0x1e9641980208e9b 0x823edc7f70041) (w 0x1dfc010475d8eba 0x7e00f83948043 0xe523bfc7a90729 0x6c1ca4015802a)) (q (w 0xe563e1877e8037 0x145a36ec7c30db9 0x5fc13445178302 0x1c8e0b8872284d3) (w 0xc3a397c7c10e5d 0x60418f430f8f4e 0x1c1e0bc8706863f 0x1c2a289c1790a25))) (q (q (w 0x1e6439b470b82f2 0x1cf63db873c8e6f 0x1d0a3a0c7ab0e81 0x1f3c3a247438f42) (w 0x1d1e3e987468e8b 0x1d2a3a4c7c70e91 0x1eec3a6474b8f5e 0x1dfe3d987a48e9b)) (q (w 0x1d723d2c79d0fb5 0x1dd401047538ea6 0x106c19a831c8043 0x1d762598439087e) (w 0x25423d4c2bb0f25 0xdd23e1c25d04b6 0x212a3edc4010666 0x22ac00a801b003e))))) (q (q (q (q (w 0x204615d83068fef 0x24dc0e381f90341 0x96413941a18362 0x65c13282809057) (w 0x201c2c98800905f 0x20de11c83049067 0x1ffa41dc1950501 0x22e2420c8070abe)) (q (w 0x22da421c8970abe 0x2182423c8950abe 0x2272427c8590abe 0x10ea429c55b0abe) (w 0xf7c05e4a3988ca 0x28f6021827c9477 0x253a51fc6df0651 0x10ba4a7c40f081a))) (q (q (w 0x1632520c49d01da 0x24d41394a438406 0x92c12281e8948b 0x291e08386748497) (w 0xe0a498c4c11261 0x18ca524c3e107ce 0x29365248a4b8c26 0x292a527c5750b91)) (q (w 0x24742e74a4b8982 0x15942e5491d8a0a 0x45406d4a518ac6 0x15fa529c41f01b7) (w 0xa3a52ac6f30e66 0x29660838a5784c2 0x109a52dc0dd0855 0x130427f4a5d892e)))) (q (q (q (w 0xa3a530c49714bf 0x76436a4a638bce 0x3434a4a65858a 0x297e24c8a5e8d2b) (w 0xc3a533c4650871 0x232a534c0fd01fe 0x12dc48348cb8696 0x32c07f892494d7)) (q (w 0x138c249843908ae 0x232c53587f7095e 0x186420b87cb08ca 0x13943fb4a6d8c12) (w 0x37c33d4a6f89d6 0x14442c9854094e3 0x6c00f874294e7 0x17841464a75802a))) (q (q (w 0x5400d874694ef 0x15cc2e44a799166 0x29f61f3850494f7 0x29fe2b185650b91) (w 0x291a540c3c70b91 0x45c4874a478216 0xba40ec86da921f 0x45c49646db852e)) (q (w 0x2a0e12f85e8925b 0x212a542c6090c7d 0x18d2543c115022e 0x109a544c20f0426) (w 0x18e2545c3150622 0x15f2546c20f0426 0x2a3e2b186bb0e5a 0x83c1068a771511)))))) (q (q (q (q (q (w 0x2a4635d86fc94ef 0xd4422b43f187e2 0x7c42be4a938c16 0xca433e86e4952b) (w 0x116a54bc3110066 0x149254cc41708ca 0x8944ab4a9b8ace 0xa4a54ec17d0ada)) (q (w 0x3ea54fc20f041a 0x13b441346958d2a 0x2a8e02d85449543 0x2a96109820d13f5) (w 0x253a553c5110a49 0x2a2c214842f0646 0xf0c1e385409553 0x2ab616787929557))) (q (q (w 0xca2551c0591545 0xe7454a4aaf8732 0x2ac627688be952b 0x129a559c5110a45) (w 0x19d438a80e301be 0x203a55ac6f50de2 0x2ade42688450cba 0x18ca533c41714cd)) (q (w 0x18da55cc5690aca 0x22c255dc2dd0c2a 0x2af6456881d0c8e 0x190c55fc6471041) (w 0x209c32e88b89583 0x194445f4ac19582 0x2b0656088b7104a 0x16a4561c3510a99)))) (q (q (q (w 0x2b1e2888aa2958b 0x18ca564c40506dd 0x2b2e26385030782 0x17a254dc5631535) (w 0x11c18c4acd8a36 0x7c00d873c959f 0x11944814ad1802a 0x3fc3a24ad3882e)) (q (w 0xb3c3e782cc95ab 0x2b3e0bd8ace95af 0x41456cc4bd08b1 0x29d640f8a7495b7) (w 0x18da56cc33f15b1 0x159c2914add898e 0x185431a4adf8ac6 0x10ec1d784ba95c3))) (q (q (w 0x2b9600f831a95c7 0x153a573c6eb0de9 0x6c3a54ae98b52 0x2bae438801f002a) (w 0x16a423085f90a99 0x17cc31f4aed86a2 0x2bc6196836c95df 0x18a2579c40d084d)) (q (w 0x29bc22c4af58c3a 0x25241474af7950e 0x119420b8a929293 0x2be62c886329527) (w 0x1fda57dc35106e5 0x12ea57ec3f707fa 0xefc27f4aff871a 0x131c26086f29603))))) (q (q (q (q (w 0x131c26086f49607 0x2c1e23c84d2960b 0x29e252ec40d14b9 0x219a53cc8b3003e) (w 0x119c21c4b0989da 0x13b44284b0b882e 0x2c3e2d385ca961b 0x2c4624d83e90a09)) (q (w 0x2c4e0bf817b04f9 0x2c5623085f90aa5 0x2b961a5835315c9 0x229c00f801b0e91) (w 0x2c6607e831a962f 0x115a58dc41711c5 0xdc258ec34b09d6 0xe5258fc92b067a))) (q (q (w 0xc7c18d817f12e2 0x2526170894892e3 0x154c2a682250369 0x2c862b78516836b) (w 0x2c8e1b9803d06d5 0x10ea592c33d06d5 0x28f413f4b2781fa 0x2ca6031836c947b)) (q (w 0x20419883ff06d9 0x2cb620f831c9657 0xc12597c3cf0b79 0x2a2c4144aa5954a) (w 0x2cce23f85e89663 0x140a59ac4ed0c7d 0x1741a34aab9556 0x2c065808504966f)))) (q (q (q (w 0x2ce616f81a70519 0x291c59dc1a90521 0x2cf636086bd0cf6 0x2cfe1e083bd0a81) (w 0xdc05c4aab9556 0x8cc1834b418176 0x2d160d181c89687 0x2b125a3c1f50315)) (q (w 0x3c42174ac58c12 0xccc0cf4b49864e 0x2ec01b8092833f 0x57c4d040378172) (w 0x2d3604980bc9697 0x52c0a482270149 0xfc1da8092814b 0xfe05a80bb03f6))) (q (q (w 0x10fa113c3d306bd 0x19450543b58966 0x1f8c2af87ea9417 0x2d461f685ce969f) (w 0x14ba0cfc335033d 0xf7c1b74b539426 0x19bc36f832a96ab 0x2d662ae87ea96af)) (q (w 0x16243144b5b8fca 0x15344a6854e96bb 0x2d7e28a852c929b 0x1cda0cfc19f087d) (w 0x25325b0c0ff01fa 0x10a25b1c6030a2a 0x16643194b6581e6 0x2da620b843696cf)))))))) (q (q (q (q (q (q (q (w 0xdba5b5c46d0c1d 0x92c1864b6d92fa 0xccc21b4b6f82d6 0x11bc0cf4b7188de) (w 0x14442ac8524833f 0xfd4594845e96e7 0x12ac21a84b10036 0x11fc2144b2986a6)) (q (w 0x5dc1464b7588f2 0xc4c4cd4b7782ea 0x3cc2154b79862a 0x1df25bdc311062a) (w 0xc4418a842b01da 0x2dfe32f884c96fb 0x2e0621b80450871 0x14125c1c6571099))) (q (q (w 0x9945674b8582b2 0x4725c3c28504fe 0x2e2e0ac8b8981d6 0x10f25c6c1650239) (w 0xb8441b4b87970e 0x2e46520877c971f 0x2de44164b939052 0x2e5e12c85e8972b)) (q (w 0x2d2a5ccc49d0ef9 0x1140804b9b898a 0x123c21c84370196 0x266c4164b9d8912) (w 0x20b42328b9c973f 0x9ac5bd8b791052 0x2e4c5348b869743 0x2e843fa884d059e)))) (q (q (q (w 0x20c4244848f0622 0x2e645984b8796fe 0x11945cf4b999052 0x10e45d0c3150626) (w 0x29a45d08b9c9747 0x12242478b991746 0xc442af85229733 0x5b42864b9d862e)) (q (w 0x2de4416840308d2 0xb8418282390eb6 0x1224246864510a2 0x2e64418865b108a) (w 0x55c3be475b909a 0x1d6e5c3880f0eb6 0x16c45c3c34d0a99 0xc4c4ae4b998c0e))) (q (q (w 0xa6c5414ba5862a 0x2e9e3058ac29507 0x2ea600f8015061d 0x9ca5d5c4b31099) (w 0x1f625d6c0f70576 0x12545454baf832a 0x2ece199843a9763 0x2eae5d88bab1051)) (q (w 0x240a5d8c2030339 0xb3c14249038c16 0x2ebe5d7830e976b 0xb3c5d780d704fd) (w 0x20a25d7c84d176a 0x2ebc06e8a690856 0xdc25d7c311062a 0x2c8c5924bb586a2))))) (q (q (q (q (w 0xc5430885e8964b 0x15742a04bb7862e 0x240c5dcc8390b26 0x5645d0811d020a) (w 0x3ac32f8ab71062 0xbe418b83130efa 0x20a43238851082e 0x21345bc882d16f6)) (q (w 0x23925d7cbaf0fea 0x11a441648e584b2 0x11a450f4bbb96f2 0x10aa5decb79105a) (w 0xc54231882901da 0x182c5dc4bbf8622 0x20b426e8bbf08b6 0x2ee618b831316f2))) (q (q (w 0x21445dc865b1089 0x34406c8bbd1773 0xc025dec84d0efa 0x237a4d5c80f1356) (w 0xb844288b0d1742 0x20b452088291356 0x203c0ab831116f2 0x2f0628a89409357)) (q (w 0x20c25e1c3330a65 0x2ebc3be8bbd1356 0x35c06880d90196 0x964473877c9357) (w 0x203c4d587f5177b 0x11bc5c049ab975e 0x2f1e20b8b94978b 0x2f1618784b3178a)))) (q (q (q (w 0x2f145e4cb7d1051 0x2e425e2c9ab109a 0x29a413f4b918622 0x2f3612c88e69797) (w 0xaac1538bcb0fea 0x20a4407875b026a 0x26ac5e288311722 0x2e324d5c77d175e)) (q (w 0x145c19d843b01ba 0x116c22b810506ae 0x4d400a82ad09d6 0x119c20b8b81096e) (w 0x20fc5d2882d0c0a 0x20c43208851061e 0x3dc21645178cae 0x1fd2216c311062a))) (q (q (w 0x1274153842d147a 0x20a4187877d026a 0x26ac424880f0a2e 0x195c418442d8eb6) (w 0x10b64d58849085a 0x1d6c21682ab0269 0xaae4d588490cb2 0x10b622d83d308b9)) (q (w 0x116a28bc27f0fe9 0x20a25d2c60508ce 0x2f165858baf96f6 0x116c5d2846b0971) (w 0x181406880d909d6 0x1fd45e2883f003e 0x2f1606b80cb04fe 0x2c2c4148b7b0a2d)))))) (q (q (q (q (q (w 0x2cc228bc0d70196 0x2f1428b8495096e 0x12dc5854517972a 0x2f2e1708300978b) (w 0x116c3be8157161a 0x181415880d101b2 0x119c5c98830961b 0x2e541888b0d08d6)) (q (w 0x2f3e0ac88d2961b 0x2e945e284eb003d 0x2de441689d11052 0xb3c3be87f504b2) (w 0x145c1588b0d101e 0xaac06580d901a2 0x26ac424875b107e 0xaae571843881a3))) (q (q (w 0x213228bc6c70479 0x12c421f40d181a2 0x115c036845a8eb7 0x45c1ac84589357) (w 0x26aa4e8c4b50036 0x2b8e302841708ce 0x16f2586c60516d5 0x154c2a681b307b2)) (q (w 0x2f4608b8460978b 0xdca5e9c5810a59 0xccc2954bd5965e 0x2f665868b9497af) (w 0x29aa51cc4171471 0x25e25edc41708ca 0x2f6c4264bdd82c6 0x243c24684eb0036)))) (q (q (q (w 0x4d2246c83f08ca 0x20a2248c61d0922 0x2de44168b91091a 0x40421d448d81a2) (w 0x2f7e275890e9723 0x283a5f0c46508b1 0x283e1aa85150362 0x45c15480a3029d)) (q (w 0x141c25a81350036 0x5c26e848913a2 0x161c5ce88348147 0x196c2b9801b108a) (w 0x2efc22c862906b2 0x1df409a8117054e 0x28c00b84dd0922 0x287c5dc40a3907e))) (q (q (w 0x45c051848f0efa 0x26aa051c77d177e 0x20b2153c5eb0bea 0x12344188b790146) (w 0x28e0688bd91092 0xc02068c2bb1055 0x11a448742a982ae 0x28c426435989ba)) (q (w 0x12360cb82808147 0x65c29685811099 0xccc21f44918fb2 0x2df45b888288a0f) (w 0x7a2248c4910bf2 0x9241218679052a 0x8640c585db0d46 0x15142b981f50b22))))) (q (q (q (q (w 0x1f6429385230a82 0x20b457d88390ab6 0x20fc3d3831316f2 0xc44002883d0f46) (w 0x2746200826b062e 0x2f24534841b0871 0xf403f8bb9861e 0x2eec248883513a2)) (q (w 0x20c5dc44918fb2 0x12443ec837500fe 0x20e2248cbbb0802 0x6c5d449d19526) (w 0x12465d584909753 0x163a5d4c83f1751 0x106c5d94bab8412 0x2efe28a852e9773))) (q (q (w 0x2e7c20b8b29086d 0xc5441f831314d2 0x12c42fc89529653 0x2ca421f8bb3076a) (w 0x20fc5be88290666 0x14325cfc4911776 0x28b44264be389be 0x13544994bc7978e)) (q (w 0x2144539883897cb 0x6c26c88cb1526 0x2de4416884d17ca 0x2ca419684350866) (w 0x20fc1898bc714d2 0x20d42af8bbb0146 0x2f242488845173e 0x124617082fe8867)))) (q (q (q (w 0x9645bf88e7101d 0x10ce21987f50efa 0x20ac1588bb70c51 0xd442aa48e784b2) (w 0xb841474b298c16 0x163a5cfc25916ff 0x2e0c4244207840e 0xc4c22344338866)) (q (w 0x4141474b83862a 0x2ade2df8ab6976f 0x10cc41881590ef9 0x20a45d08b1a9777) (w 0xac41804bc796fa 0xc3c13280da97cb 0x105c0518a69178e 0x124a06dcb7d1052))) (q (q (w 0x2ea424a84bd054e 0xf7c1fb85050a06 0xd4c03f892b06e6 0x10cc41880a31742) (w 0x5945be8829082e 0x36c2198831156e 0x2ada051cb950fb2 0x28e05187f5177a)) (q (w 0x36e091893d0a09 0x10ec21b80dd092a 0x2f245d08333082e 0x20c45bc882d1776) (w 0x12f428142a78866 0x41403c845907da 0x1aa408e81230d0e 0x1df40c5835302b2))))))) (q (q (q (q (q (q (w 0x20a43fa8ba114d2 0xc5406e842b11ce 0x15dc2b98009000a 0x21345bc882d173a) (w 0xc5c21988310a4e 0x28c422855f0622 0x2f6442482a7106a 0x20b420b8ba2800b)) (q (w 0x20c45c9800516f2 0x2742002c3110866 0x214427f8a73097a 0x2ea43be88cb02b2) (w 0x2e845ed8417095e 0x20b400284951662 0x20d42af8b79109a 0xc4c0518845054e))) (q (q (w 0x2f6442484331062 0xfdc199836a800b 0x57c18040098696 0xa9e1a98b1e8147) (w 0x116a219c33316d1 0x17e42954687883a 0x14bc5d8852a906b 0xb6417f48e78bf2)) (q (w 0x24f625984369257 0x18a24e8c4bd0a19 0x8040ce4a69892a 0x4be09782ae956f) (w 0xa42598c08106d9 0x7c3a04b6991b2 0x2de642f801b002a 0x116422d835d1659)))) (q (q (q (w 0x2644894b2d8c16 0x3044a8491386ba 0xa3459c829105b6 0x2df611185bc92a3) (w 0x65c5c9c26304f9 0x246611f8918972b 0x2e760d782430391 0xe0a5d0c6070a99)) (q (w 0x2b4a5d1c3a508f2 0xb9c4904ad38c16 0xfe45134ba985ca 0x39c07c867c944f) (w 0x274e06489d29763 0x2eee1fa83fb0035 0x17e42fa8a050c51 0x236646c828e940b))) (q (q (w 0x3ac3c74bbd821e 0x229c00a8b16978f 0x1f0e3e18272962f 0x1c3a483c4b1120d) (w 0x1742254bc98902 0x24ea5ecc1130522 0x230a49dc2e1098a 0x5d41484be7898a)) (q (w 0x3fc41d4be982ee 0x2c6e2328b1a9077 0x71a5f5c0730245 0x4725f6c1950072) (w 0x1bac39d4bef82ae 0x2416482844897e3 0x2fce0bb8175127d 0x1f425fac5fd0501))))) (q (q (q (q (w 0x197c322879f127e 0x70a5fbc17702ea 0x2e540f48919035e 0x15743cb87b9032e) (w 0x5c42c085890f8a 0x2eca5fcc2cf0f7e 0x25025fdc41708ca 0xb645bb4bfd8bf2)) (q (w 0x3006158862897ff 0x173c18384950ae6 0x8e41f681670a0a 0x28460cb8a109807) (w 0xa1413f818f12bd 0xaba4afc7bf02e2 0x9e439181e90196 0x1efc0b88195031e))) (q (q (w 0x1c8c2a48bec980b 0x9f42fe826508c2 0x244a2a4c95f180a 0x255c2a4407b80f6) (w 0x150c3dc85b300f6 0x1824276863f0b22 0x5c40ba810f0f5a 0x2fa408281790f7e)) (q (w 0x1d445bb879705b2 0x1e7c32187c51806 0x2fdc3d886190c8e 0x5d628a8ac280f7) (w 0xe6c2a4c6f10df5 0x13fc28189a114be 0x1ef43d1800b02b2 0x2fdc3d8810f0ee6)))) (q (q (q (w 0x2fa4318862d0bd2 0x5e40bb859916ee 0x2fcc3cf865d0f8a 0x1d42391c07b0fa2) (w 0x8ac12685cd07da 0x5ac4bc87508f5b 0x1eb43cb491382a6 0xe942a485e88f5b)) (q (w 0x1724282862f093a 0x131426383ed16ee 0x244c3b987510982 0x2ffc186815302d6) (w 0x19743e287230f5a 0x1f445f9879f059e 0x5e4005817700f6 0x2fdc3d887bd0f46))) (q (q (w 0x1ee5f987d08017 0x1e5c3da8bf91421 0x19643e287c90abe 0x23420bcc2cf0cba) (w 0x9f40f485b3035e 0x65c3df8171172a 0x65c29689910c4a 0x1e5c3dc87b50a2a)) (q (w 0x1f143e4855d0abe 0x1e7c03d86430c82 0x27ba005c00b02f2 0x2c3e6407b897a) (w 0x5c630089428017 0x2e520bcc10f17cd 0x5540914723858e 0x1e5e199843c8ea3)))))) (q (q (q (q (q (w 0x154a3b9c0eb0ee5 0x16323cfc1b106aa 0x29f2104c3b70412 0x5dc13a47a38936) (w 0x5ce005879b02e6 0x5de03c86891491 0x1eb615880dd04ed 0x129a3d8c4c509fd)) (q (w 0x13144ba47b58736 0x1e6c3b981728f73 0x177c4ae400b8016 0x140a0b9cacb077a) (w 0x28b23b9c4bd07be 0x1b7a3cdc41708c6 0xc5c38346df8dce 0x144e18b85128dcf))) (q (q (w 0x2eaa18bc3170e15 0x171c54a43b7876e 0x1c2e20b8ba48e0f 0x1f6a219c4650865) (w 0x156c51147bd88de 0x1f162ad89fa8f7f 0x25323e4c55b158d 0x180c5b547cd8c06)) (q (w 0x2623280088fa3 0x1d723edc5631745 0x1564539475d88de 0x244e3048aec91a3) (w 0x6824a6c55b154d 0x158c52a41a1801e 0x25d61c28afe92bf 0x15462a885ed0aa9)))) (q (q (q (w 0x2c7a0d0c07f0341 0x1db22aac371008a 0x212a508c7ed010a 0xe0a511c7ed00fe) (w 0x29c252ac4970936 0x9d2538c00b01d2 0x2c5ab4a738312 0x2a5608788c294fb)) (q (w 0x2a9e14b82990519 0x84c10789670a85 0x2b0e087811e92cf 0x2b42563c223165d) (w 0x4242244ad1911e 0x1afc38e84d095db 0x2c6607f8b1895ff 0x2c7e304841d08c1))) (q (q (w 0x2cbe08882610521 0x27ca5abc5b30c7d 0x27ce30385570ada 0x6c00a801f0ea5) (w 0x11fc27d4b778ed2 0x8642e64ba388f6 0x177c5b34ba5841a 0x2eae231893c96cf)) (q (w 0x17242e681f112bd 0x2fa623f86fa97cf 0x11625a1c1611685 0x2cb25f6c06300ce) (w 0x7400884dd022a 0xe842bb89208023 0x2cb600585270a4a 0x27de305835113ed))))) (q (q (q (q (w 0x18ca598c3351661 0x18d25f9c6130992 0x1bbc1a44bf791ae 0xc96192842a97f3) (w 0x10f25ffc25b118d 0xe6c27f4c058bf2 0x2c337439b8a06 0x36005800c8cdf)) (q (w 0x253a339c00b0ce5 0x2c33e494f8016 0x19d600586748cfb 0x1b0233dc00b0cf5) (w 0x2c36146c18016 0x1af600586bc8d87 0x1ae233cc00b0cf1 0x2c0ec46b98016))) (q (q (w 0x2aa60058aa883b3 0x2992490c00b1241 0x2c55a4a658016 0x1a560058694956b) (w 0x1b6a54bc00b152d 0x2c52346db8016 0x2cf60058b3c948f 0x2ea24a8c00b12a1)) (q (w 0x2c3e14ba98016 0x2e0058bb08f87 0x2ec633d86b50355 0x21b238ac6f10e29) (w 0x1b02603c86b1782 0x1a8c0c64c098cf6 0xfc411989209817 0x80c0fc85da8467)))) (q (q (q (w 0x1e4337868083f3 0x303626586388d03 0x7c00a801b0efd 0x19f41c14c0f9102) (w 0xa442f285429823 0x3cc07587809827 0x26160be8984982b 0x36606c848f0269)) (q (w 0x9c41398031119d 0x76c0f182d4891f 0x6c41ae8552982f 0x12fc37a4c198c16) (w 0x84c2d14c1b8986 0x10fc01c836c8427 0x43c1474c1d866a 0x2f5a610c259183f))) (q (q (w 0x223c5ebc56f0ad6 0x309619f85509847 0x6aa1aec35d17a1 0x15b45d34c278432) (w 0x17c451e4c298ade 0x30b6079811e9857 0x132c1ce8a9107dd 0x24142e68bf3098a)) (q (w 0x20fc2b085931442 0x30be19f8b549523 0xa4a500ca01114d 0x3ac3c64c318c62) (w 0x191c4574c3384e6 0x47406e8796986b 0x30e60b18504986f 0x18a4607849512fd))))))))) (q (q (q (q (q (q (q (q (w 0x15ac2b883090cbe 0xe4c1c7824d16ee 0x93c45388af0712 0x43c5b4438f8fd2) (w 0x2fe633e8bf896ef 0x21c42a789cd0a99 0x27362b6856f174e 0x17a209ac0cb0269)) (q (w 0x12542824c3b8c5e 0x30fe25c8628987b 0xe242b888af0cbe 0x952620c56b0726) (w 0xc6a621c3730806 0x2522022c0450196 0x3042622c4c5021e 0x57c3c64c47877e))) (q (q (w 0x223c486852c9893 0x15bc2b581e703ca 0x312e6248304921b 0x220411588b305c2) (w 0xa32626c38f103e 0xb646254c4f932a 0x220462686070c7e 0x207c115856d0ae2)) (q (w 0x19144574c4b871e 0x52a625cc4b189b 0x54c0828285026a 0x124418282930562) (w 0x312c45982f705c2 0x79c0f281a30376 0x207c3f4822b0726 0x298c4cd4135871e)))) (q (q (q (w 0x21c41708a63821e 0x181c305833f1166 0x15b409a854f0aa2 0x4d61c7881f0ade) (w 0xbfc625c2bb0f19 0xe3c40f822b18a3 0x22cc303863e98a7 0x15b42b882d905c2)) (q (w 0x4d4629880498ab 0x4d61c7881f18aa 0x249a5d5c4171755 0x249e30388b305c2) (w 0x315635781f30d71 0x22ca62bc56d0aa1 0x315c0d18ba11296 0xe3c40f856f0ada))) (q (q (w 0x27324a5c135097a 0x153a2a5c94b0a96 0xd44438854b124e 0x4d425e894b067e) (w 0xe3c40f856f0ada 0x152e5148c42826b 0x7dc59f8b391241 0x17842ee8613073a)) (q (w 0x235451085cd15c2 0x20fc2b0855d0b26 0xb8409a889b0456 0x1e32493c38f103e) (w 0x229c128876902b6 0xb842488305124e 0x249e1c7881f0456 0x17742a084451521))))) (q (q (q (q (w 0x15742c988d50c72 0x8ac3b48251114e 0x1e324a5c1351136 0x27e408e49cd82ae) (w 0x207c15882fd021e 0x31344404a91871e 0x310e1c7881f02ca 0xc1a503ca070879)) (q (w 0x17c41158a911886 0x249c459860910e2 0xc12621c38f103e 0x8ac6218c57939a) (w 0x1c32621c38f103e 0x104c22485e90902 0x20fc14881a90cea 0x15840ec86bd0a22))) (q (q (w 0x44c14589508e1b 0xb6c0c281890e1a 0x158417f827104e6 0x96459c822b107e) (w 0xe3c40f81351136 0x1c361c7881f1896 0x14b40c18c4b04e1 0x201412c870d111e)) (q (w 0x22cc30488711886 0x207c2b7856b124e 0x60c4ac4951871e 0x15bc2b58c4b0a5a) (w 0x229a621c38f103e 0x8ac1ef85d90b9e 0xe3c625881e8bb3 0xb8459a88b298b3)))) (q (q (q (w 0x2cd616c856d0ae2 0xbfa62dc4911165 0x25441158c59166a 0x207a62ec38f103e) (w 0x314c386838f05c2 0x310c4478c5d10e2 0x310e62483068e1b 0x22041c7881f0456)) (q (w 0x15c431f84e118a7 0x8ac49589510ada 0x8ac62d838f103e 0x22ca495c38f103e) (w 0x5944a58881189a 0x8ac548830502c2 0x62a4a5c38f103e 0x60c0e34a918062))) (q (q (w 0x13842818880989b 0xbf4459863f097a 0x15b42b882d905c2 0x252c12b8c1e89c3) (w 0x1c3440288711256 0xcfc2088446983f 0x18fc1b786f3097a 0x1b0445983df167e)) (q (w 0xb6416d82e109c2 0xc841d081f7183e 0x15c462685270a4a 0x144441f85610ada) (w 0x24ac4a582571672 0x4d444d890d0ab6 0x207c4a8870d100a 0x1b72270c871071e)))))) (q (q (q (q (q (w 0x9942708a0900fe 0x21c449582b11296 0x1492270c70d100a 0x207a36ec1f303ee) (w 0x2cd4182838f139a 0x25441c7881f0456 0x182445944e189c2 0xc14386cb3505c2)) (q (w 0x24ae1c7881f0456 0x14924a5c55b1845 0x190445749518306 0x22aa504c4e11156) (w 0x21c259ac4e108ea 0x207c4408c4508da 0xae43614c1f871e 0x2cd460f4c238566))) (q (q (w 0x13844558a091166 0x307e32b88ae966b 0x18144388c451102 0x31361c7881f0c1e) (w 0xb841158c511009 0x3132628c38f103e 0x22ac50488b3166a 0x14b419e44e189c2)) (q (w 0x28262b7856b0712 0x27fe1a1811313fd 0xc12270c4e10fd1 0x17c413e4b3582ca) (w 0x11a46248880989b 0x1940de81b698b7 0x15ac0dd852c836f 0x152a0dec4e10ade)))) (q (q (q (w 0x77c23787bf067e 0x7940db81a3071e 0x223c09a889b09c2 0x1cfa2a5c7e9037a) (w 0x8742d28c5d8d86 0xc1c18282970dba 0x1da412a81670b7e 0x8ac2b081e503be)) (q (w 0x1efc4fd83c50a22 0xe3c40f854b1102 0x1fa40de888f1296 0x13840d181351136) (w 0x9f412b89da98bf 0xc1c1588c4b100a 0x8ac232887102ca 0xe3c40f81bb0346))) (q (q (w 0x17a24edc4e10fd2 0xa8414e84d30886 0x1afc49083030e3a 0x140c48e84790562) (w 0x20fc2b085710a0a 0x27ec2cb83c50456 0x15d42bb837307be 0xdc419088af0a46)) (q (w 0xcfc0f281b713b6 0x207c2a588810f7e 0x13840d1894b071e 0x144462f8251114e) (w 0x226c3f481bd111e 0x152c4408c49026a 0x2a3a181c38f103e 0x140c0fa8479074a))))) (q (q (q (q (w 0xf7c29385230a0a 0x59c1b883730642 0x7940db883f13b6 0x1efc19f859d0a22) (w 0x164c45382510ed2 0x252c1c7881f13f6 0x6f444784e10346 0x1fa409a889b0606)) (q (w 0x22042378a288a97 0x164c19f88a70a96 0x223c18189fb0f7e 0x68c3f481bd1296) (w 0x226c0f284e1036e 0x6ec2994303826a 0x152c19b8a088a97 0x249c3f4454b8376))) (q (q (w 0x276e0de87e8924f 0xc0c270856b0a95 0x152c32782528a97 0x22cc1c781e503be) (w 0x3c0dc4253924e 0x954201836f067a 0x223c3df833f0c9e 0x68c1c481df04a6)) (q (w 0x226c0f284e1036e 0x249c4598303026a 0x1762129c38f1102 0x226c4ed888f0ab6) (w 0x165c490433d826a 0x20fc2b08a8f0a97 0x8ac62c8c428bb3 0x249e1c7881f04a6)))) (q (q (q (w 0xe3c40f8c4904a5 0xa5c24b85d89413 0xc1c18285050dba 0xc841b783df1412) (w 0x8ac4a685270742 0xc0c42f81e5036e 0xcfc4fd83c50a22 0x207c129855b0f7e)) (q (w 0x226c4ed888f071e 0x176627081a3026a 0xc84290833d06dd 0x1efc19f81e5036e) (w 0x4d444d89db111e 0x24aa19ec4e10346 0xcf4484887118b6 0x217c0f281b70aaa))) (q (q (w 0x207c3df833f0606 0x226c4ed888f071e 0x3742ec81a3026a 0x6ec4938805050a) (w 0xac462141b789c2 0x207c129822b036e 0x22aa0dbc7e9071e 0x2602129c1b7183e)) (q (w 0x22041c7881f1892 0x234c438430384a6 0x37462483030e1a 0x94c440838f103e) (w 0xcf60b283068607 0xa14158825318a5 0x6ee27081bb0606 0x94e0db846d1155))))))) (q (q (q (q (q (q (w 0x102c0dd8b651009 0xc1a129c25310e2 0x22bc31483038562 0x15ac2b88253092a) (w 0xe3c40f81650456 0x94c239885e84a7 0x22ca129c1b71156 0x220432586611402)) (q (w 0x226c0de888f04a6 0x6dc45581a3026a 0x3144459413589c2 0x6dc455860f0c02) (w 0x4d63f481350376 0x18e20dbc659115d 0x6f626281bb85c2 0x15b43e6889b0b26))) (q (q (w 0x22cc32a88a70ade 0x22040db881f0c82 0x2c3443841b78cae 0x9da0dbc8af036e) (w 0x15d449042538306 0xac4619438f8aee 0x3bc0708b3c89c3 0x176652386bc8aab)) (q (w 0x229c40f865d115d 0x1f3633e87088f7f 0x249e2938b470a45 0x24ae0858107119d) (w 0x2606263859d0c65 0x24324edc7c90cf5 0x3c44028ab50f92 0x22ac41f856101e6)))) (q (q (q (w 0x299c42f849b036e 0x1254090812301ba 0x15b42b78ba71136 0x19d4083811c9403) (w 0x20fc2b08b05156a 0x223a504c4c708f2 0xe9442f8bd71566 0x1d4504849b073e)) (q (w 0x2e9c44d8a0100ee 0x11e426384c510e2 0x101428285030ed2 0x15ac2b685db07be) (w 0x190c45981350ade 0x22bc32d888102ca 0x256c2154a09914e 0x126c52a894f0016))) (q (q (w 0x252c486885f100a 0x1dc03a889b0ab6 0x10145008ba70ed2 0x22ac41f856f0ac2) (w 0x15b409a85db036e 0x131c26288710ad6 0xf7c282850308f2 0x22040b28a090bb6)) (q (w 0x15b4321865b1166 0x22bc45381350ad6 0x29122b6c7bf0fd2 0xb7457047bf81e6) (w 0x252e2348988914f 0x19f24c4c1590f19 0x22ca084c109021a 0x2204500c2e10c8a))))) (q (q (q (q (w 0x197c40f4a09977a 0x22bc4408a091453 0x22bc3868a289413 0x291462b8a28948b) (w 0x22bc4408a0910e2 0x28a45008bbc9413 0x1640d54a01915e 0x1ae43578c4f11ae)) (q (w 0x18dc31c8abb0b26 0x15b411782350ac2 0x28a432288b30e1a 0x22045048a0110e2) (w 0x30a444d4a01915e 0x291652485029413 0x24225a3c1f10b91 0x9c55a4b658642))) (q (q (w 0x474090841107c2 0x17427f85030736 0x2da44c4844d0892 0x28042b6883f0ac2) (w 0x60c4c34c1f821e 0x2f5c296880510be 0x223e2af888f121a 0x15b43f4856f0ad6)) (q (w 0x2ad2486c1b71156 0xe6c08e8aab01e2 0x262441f856109fe 0x150c2a0828b00ba) (w 0x164c4f785dd0c26 0x21c4614889b0ada 0x226e500890d183e 0x119405e8b810125)))) (q (q (q (w 0xf7c3b4808502d6 0x13fc2818979092a 0x226c42f8989082e 0x1c3440f86471166) (w 0xe240ef8c1f10e2 0x28042b687e9026a 0x307c438489b915e 0xc0424a8c00921b)) (q (w 0x15ac2b8816509fe 0x280644d88af1402 0x28262b689291411 0x28245ebc6471165) (w 0x22bc4868a01103e 0x3b43c6489b9136 0xb844e68300921b 0x27345144a01903e))) (q (q (w 0x2f24e6c881115e 0x12542848143010e 0x15ac2b886290f1a 0x5b40a58125026a) (w 0xc0441b82b10ed2 0x79417c82e105ee 0x226c25e856d03ce 0x4740918073020a)) (q (w 0x273451488b3121a 0x21e44088af0c8a 0x18a432f82b11401 0x22cc043885f0966) (w 0x22bc2b585710c8a 0x14c33a40879102 0x266c09080e301e2 0x102c60d810f11a6)))))) (q (q (q (q (q (w 0x49644d883f0ac2 0xe4c1c48571187d 0xc0415884f10ad6 0x49443881650e1a) (w 0x108c2b681650f46 0x2ea4523828e824b 0x131c41f8561160a 0x2624043414b9136)) (q (w 0x79456b8c4083cf 0xa40a58bd685ef 0x9645ba812303e6 0x201407988c91236) (w 0x207c0f387a305ee 0x22bc44d8423024a 0x2712092c56d010e 0x79e087805300a2))) (q (q (w 0x158460d868500f1 0xbde013889b107e 0xf9c282849f0f19 0x300c0f382f68727) (w 0x43c40f811d0242 0x15c426288b3186a 0x21c4c483931136 0x2a6217bc56d115e)) (q (w 0x18242ff8257176e 0x15c417c870d0cd6 0x226c25e85bf0ade 0x6dc20b856d09e2) (w 0x238c0b58b4c8727 0xfb43b48465010a 0x18a424a850507be 0x105c1c9881f15ae)))) (q (q (q (w 0x15c40ef82f710e2 0x4d42b5838903ca 0x217c4c4856d0fd2 0x77e04388af024a) (w 0x48414880731689 0x4d4438810f04b2 0x4d640289890fd2 0xf9c15f80290295)) (q (w 0x141441581231236 0x22cc24a80eb0982 0x138432386290f1a 0x4d41c98259103e) (w 0x217c4c481df100a 0x15ac2b88087024a 0x223c457889b0ada 0x6dc455856f0ad6))) (q (q (w 0x4aa043c7e90ada 0x1aba092c0c7053e 0x1b0209ac1ab0d72 0x23520a5c2e305ba) (w 0x185446a41b79406 0x7960d1829283bf 0x27bc16ec5dd0a85 0x6a44ff42f78b26)) (q (w 0x85410e85428713 0x13861ef836c8727 0x15865d685e712e5 0x25a2034c0690291) (w 0xefc2e6456b8346 0x58441b456d878e 0x15c623e85e88adf 0x2ec1eb809906bd))))) (q (q (q (q (w 0x3b43bb468586de 0x1da6167877a8e1b 0x130c08e810914a9 0x1e36205842909ea) (w 0x4923f4c6d905d1 0x1e452c826102aa 0xe0c34f86890cfa 0x2dd41cf832703ce)) (q (w 0x10a421588d31586 0x230c205899b0786 0x1f9c3868125821e 0x172445246898fb2) (w 0x201629e85e88d3f 0x29f240fc2e10c69 0xac53e483f873e 0xf0c015895a90bf))) (q (q (w 0x48a438c44b023e 0x1e3427a88818056 0x1e36205842b0852 0xe7c4618b7510e1) (w 0x21c620584290856 0x1f9c3ec888f821e 0x14fc14946898d12 0x22ae170889b97ee)) (q (w 0x1a22457c3990a09 0x76436a46898e1a 0x1412486c2c31167 0x25cc3bb498982ca) (w 0x2736200836a938b 0x17a249cc9390aa1 0x17224ffc5690ace 0x18e2500c3bd078a)))) (q (q (q (w 0x16042994a098b36 0x10a441f842a9453 0x11f414d870e907f 0x2d1615085e888fb) (w 0x20344058643100d 0x19143218882969b 0x2f5e1588252976f 0x196c600c65d102d)) (q (w 0x2ade0208ab6983f 0x205a614c65f1111 0x209a619c6470c8a 0x31a61acc331852) (w 0x14545744c3f8222 0x196c4034ae98c0e 0x17cc2954c418ffa 0x295e0888a569887))) (q (q (w 0x7a2624c5150a55 0x21c47741e9810e 0x254e043895291df 0x255a518c0871461) (w 0x21c00a4957810e 0x92e043824a802b 0x7a00dc0870035 0x21c572401f810e)) (q (w 0x2dbe0438b6e95cb 0x2eea48cc0871231 0x21c4c24bbb810e 0x2616323880c810f) (w 0xa1c2f44c4b8fe6 0x314e00a87a498a3 0x1b0262bc3c315fd 0x7c3a24c5985be)))))))) (q (q (q (q (q (q (q (w 0xfd45dd801518b7 0x2141b64c5f87f6 0x1dec0b5874e98c3 0x3196076879498c7) (w 0x26642144c6791ba 0x3cc40549998816 0x9645ec4c698852 0x2d4a005c00b17b3)) (q (w 0x3b43c24b53832e 0x7c00d8c5298d7 0x64c2c2853298a7 0x27764ee880c8b0b) (w 0x266663386471331 0x319e00a801f0e6d 0x2372636c08506e1 0x7a24ccc999136a))) (q (q (w 0x102c0054c6f85ea 0x19f4029844a8017 0x59407181090242 0x12fc26183830816) (w 0x102c21380331516 0x2a2c1cc89889517 0x262646e840b084e 0x2d4c44a4a8b9332)) (q (w 0x2bfe0028afe96a7 0x2a2c57f83c31335 0x317c1b74aff8816 0x43c190812100e6) (w 0xdba638c99b067e 0xcfc1908c5f010a 0x31c40b0876f1336 0x11dc2058427110e)))) (q (q (q (w 0x2a2c4cc868915fe 0xc8406e8b528d13 0x1fbc20584270646 0x316a344c8dd0d12) (w 0xbfa545c0150036 0xbfe138848f03da 0x2bfe15982b90d81 0x1a26205868918d1)) (q (w 0x1a245a9c6450f09 0x2624205842901da 0x10a407687951332 0x144429346898816) (w 0x181c17a8b569313 0x4840f38ab49333 0x11e4002810f01e2 0x1a24261849b09ea))) (q (q (w 0x2d5c002878c96af 0x128462b89a68f1b 0x1a2423c8793134f 0x269c5a94b57800a) (w 0x2d5c002868908f2 0x65c5df46898f1a 0x269e24e87788f1b 0x7a25abc0750241)) (q (w 0x223a121c2430492 0x12743ca4125824a 0x214463281248493 0x1cc27046898d12) (w 0x2a52270c1230a06 0x12743bb46898d12 0x6b40508070911f 0x7c00d802098af))))) (q (q (q (q (w 0x193c45b4c5b802a 0x9c2638c64518d3 0x319a639c2b9030a 0x8bc1824c678036) (w 0x8540d54c7585be 0x31e65978a5718ef 0x31ee0c185730a49 0x1e4a63ec1790d11)) (q (w 0x26d407687850cbe 0x31fe0028124936b 0x72a4dacc7d136a 0x31f60cb87231232) (w 0x320635a86ed0691 0x86402e8c838356 0x112c5fb82930a7e 0x1a2417084cb0816))) (q (q (w 0x321e5cd8776990b 0xf1429f82191905 0x16c1708639189e 0x1a24461840b088e) (w 0x38c078867c8d13 0x26d40878c849913 0x322e2cd8634990b 0x1a264da8c850d11)) (q (w 0x26d6333865b1049 0x632642c59b0b95 0x309c31c4c8d83e6 0x197c4564c2792d2) (w 0x1314170887f103a 0x15942b486330c6a 0x55c3c54c8f8d12 0x3742464c91823a)))) (q (q (q (w 0x123656f842b111a 0xcc140895114f9 0x1c6c37e4c9381ba 0x8e427983ef09a2) (w 0x190c4528a510b92 0xe041bd837f0ac6 0x2374268c8b10aca 0x158c456848d1926)) (q (w 0x200c3f3883d06f6 0x17a41308257191e 0x102c34485670ad2 0x10a44ab89f88dfb) (w 0x22b430c84d11332 0x44c22583431132 0x323c45887c10dfa 0x15a42f48257097a))) (q (q (w 0x1a24401840b0ace 0x13463448c8f157a 0x2fe4193878d1119 0x12342a183211132) (w 0x17a412b8289088e 0x102c46181110226 0x159c2b2837f0ad2 0x1f9c40184d1107a)) (q (w 0x15a45cb42898d12 0x1a2414485670816 0x111e07687908513 0x1e42246c1931321) (w 0x137c3fb44d182ae 0x1a2624e879089bf 0x1bf6411865f1109 0x1bf446184c511fd)))))) (q (q (q (q (q (w 0x280a38dc10f1176 0x27843c848dd8b26 0x28344c881e89333 0x72c1108957172a) (w 0x9040e44991838e 0x65c497899093c3 0x27e633887949323 0x280e03981a3038d)) (q (w 0x7a255ec05d17f1 0x9fc1428263031e 0x323e0bc8c6a972b 0x234a649c1570f09) (w 0x279e64789e702ca 0x22244fc864118c9 0x279e320840b13ce 0x325624e86590ef5))) (q (q (w 0x279c474817911fd 0x14b4197820693cf 0x17b4626852f192f 0x32660cb89fd0cc2) (w 0x165c64dc1a70a85 0x327e5cd8778993b 0x18d2034c06d00d1 0x1443404ca18432)) (q (w 0x173c1e085ca9947 0x329e015842a994b 0x2fe2654c0511761 0x266c31a805d0a7e) (w 0x160c19785329957 0x32be0cb8c4c995b 0x32c625684b518a5 0x3212136c26d0a4d)))) (q (q (q (w 0xf2c1af4cb3845e 0x15421e5c37106ea 0x17b42974cb58b22 0xa441e18abc996f) (w 0x230e205844b1186 0x71c110c2210371 0x68c1484abd8396 0x32ee11585cc9973)) (q (w 0x10aa65ec5991241 0x85436d4cbf8a3a 0x5f40e14cc18522 0xd046084cc382f6) (w 0x6a46044c118686 0x32d619f8cb4998b 0x9d441f80350855 0x20de0b38836907f))) (q (q (w 0x125c09586990d45 0x31c15c82b3031a 0x9d421480030222 0x25cc12c883f04e6) (w 0x27405d41118816 0x9d415c818c8d33 0x26c0f44cc784e6 0x18e429f8c269993)) (q (w 0x22ca47dc96d11f6 0x22ce0f982c305ce 0x31625a8c23916a1 0xa413b4c2785b6) (w 0x332e0f9890c98b3 0x2143424ccd852e 0x60c1908bbe8d0b 0x5ec5e987c6999f))))) (q (q (q (q (w 0x315662a81aa99a3 0x2952669c34d0aa5 0x16ac2a84cd59912 0x32544c984fe99af) (w 0x23a447b8659098a 0x267e4bd899e91d3 0x14ba0ffc1ff0339 0x154a64ac3370336)) (q (w 0x94c2974cd980d6 0x722129c9090642 0x21ea497c92f1232 0x153a66dc8830abe) (w 0x21c0e1454f8b66 0x1c8c0cb848d1232 0x6645df4cdd8a2a 0x23a438d4bbf866e))) (q (q (w 0x337e1278cc28e37 0x2322670c55b0fc9 0x228a646c987191a 0x242266ec84319ba) (w 0x147e144891b0a3e 0x15a42b38b971005 0x338e2058005024a 0x157466e4ce581e6)) (q (w 0x31ac0924cdd9172 0x2a5400284c510fe 0x22442ae888a99cf 0x339e32f8ce699d3) (w 0x1f4c66e8ce51019 0x197438d82890fe2 0x246a38dcce70c8e 0x335a667c909199e)))) (q (q (q (w 0x33943f94cd7869a 0x21c2a74cdd8e36 0x25822a7c60703d2 0x5e460f4961865e) (w 0x230a672c5bf1582 0x38c078828304ae 0x1894087890901ba 0x14543c6852d0642)) (q (w 0x157440c881b032e 0x1f5c67288210abe 0x208c407828919ba 0x2e1a38dc8e90e36) (w 0x68c65a48e98b56 0xbce1798c6e970f 0x319a637c1a30aa1 0xf8c2814cb589ae))) (q (q (w 0x339633d8afe99bb 0x1c6a65ec59b1979 0xe744af4c87990e 0x321e64387e099cf) (w 0x2bfa152c2a505a9 0x16542a542d5845e 0x27de23489f68a97 0x5d258fc4e3163d)) (q (w 0x60466841758c16 0x253e18a894e99a3 0x29f2510c55d1441 0x182c58a4a7d8622) (w 0x2fe61898bf8962b 0x30fa42fc31310bd 0x195c64c4c3f84c2 0x2c4e5898b949933))))))) (q (q (q (q (q (q (w 0xe3a4adc31112b5 0xc4c608438f8ac6 0x152e2b2854a8627 0x31e24b3c1a712cd) (w 0xb945704007800e 0x2cb654d8b2c972b 0x217a461c0051185 0x104c61f485f80a6)) (q (w 0x21f45cd87889823 0x31e609e842e987f 0x13fa673cce70b99 0x135c26f4ceb934e) (w 0x15441e885bc89bf 0x6c40388c5706e6 0x310c314407186aa 0x172a1e8c4950642))) (q (q (w 0x266438d4c4383ee 0x2fc65f885a29333 0x315e1fd83f50029 0x33b627785b1144d) (w 0x1dd262ecc5d0b4d 0x3dc3c44cef81da 0xd346764cf19002 0xa4c02e8bf899db)) (q (w 0x102c078810f1336 0x3b43c44cf394ae 0x279e32b89e699eb 0x266267bc9571625) (w 0x33843f1499993ce 0x24241e8842893cf 0x2e1c31c43d18816 0x3386262895d189e)))) (q (q (q (w 0x94e07b82bb04a5 0xefc1cc84bf12b5 0x10a428289a10066 0x1ddc24e815f084e) (w 0x2d3c28c871b0816 0x19143f04cf98fce 0x1254311896a99f7 0x2f8e1fa8be292d7)) (q (w 0x321a670c2e119c1 0x321e32187f10cb6 0x33e267ec40b19c1 0x33ec4cc8289190e) (w 0x132c6794cf98fe2 0x2a54087887119e7 0x146467c800505c2 0x321c5a78b590fce))) (q (q (w 0x21c64cc82890e36 0x225c40689dd0a3d 0x156c45149dd8c86 0x156c4004c87912e) (w 0x33c428f4cf98ffe 0x26641448cf90ab6 0x245648a887c99e3 0x338a67dcce10ff9)) (q (w 0x27741708bbd19e6 0x33c4671c5350e36 0x257429c896c99e3 0xa24205888b10f6) (w 0xa246718cf919e2 0x196c4cc871b13ba 0x1b9c23e8b9693bb 0x964005842704e2))))) (q (q (q (q (w 0x14d420588511212 0x94c670878488fb 0x146438d840b08fa 0x14ac1908b5f0306) (w 0x11f628a86430b02 0x190c23e8cfb1019 0x196c4ee871b0816 0x23040058a5488fb)) (q (w 0x109c32188b11146 0x1423e840b1212 0x39c07c8ce499c7 0x246c5ec8b3904e2) (w 0x102c45888a304b2 0x28a40c18643000a 0x11f44ee8ce30642 0x2eb43c24ce38e36))) (q (q (w 0x1c6c6718bad84b2 0x28a25a6c5bf169a 0xac419082770306 0x160420583d10856) (w 0x14e410c8bb087a3 0x16c170896d0c72 0x102c262895d1292 0x338e38d8b7b0512)) (q (w 0x2f640d38ce505fd 0x21fc170896d04b2 0x39c07c8ce310fa 0x14642058b7b07a2) (w 0x1c6c5a6847d13ba 0x2d3464f87fc87a3 0xbfa1e8c3d10e36 0xbfe170825917b2)))) (q (q (q (w 0x22221e8c65b07a1 0x11f6321840b13f2 0x277626181e717f1 0x2a54087899b0242) (w 0x102c07180f102ca 0x11f429a871b1112 0x190c643447d8c86 0x11f64cc828908fa)) (q (w 0x11f467e887f0249 0x2a524fcc0050e36 0x27e454ac2e119e6 0x27e638d847d0a6a) (w 0x2e6c61f855b0f0d 0x266414489150e36 0x319223ec9f908fa 0x28a419089090c86))) (q (q (w 0x21c423e83d1032e 0x24546478908922b 0x11f40cb8a290642 0x1eea1e8c3d110e2) (w 0x285a23ec7b70ab6 0x5f40c087d30b52 0x7c00a831e8f6f 0x196c1e849158036)) (q (w 0x26342af878687a3 0x214c67449f981da 0x2d362658bf8942f 0x1c6c0878c910249) (w 0xf444fc8b9b800a 0x4424fcc9990512 0x446205851f17b2 0x147e403855d1001)))))) (q (q (q (q (q (w 0x30fe43e855d1105 0x1de4647cccf13f1 0x32462058429093a 0x123e0e782b3091d) (w 0xde424b832b15e5 0x2e5c2478af38e1e 0x2f6400586e50dce 0x39c07c8ce104b2)) (q (w 0x144fc85190816 0x324664885350e36 0x1e941338421003d 0x2efc4b08b99141e) (w 0x203430c86070a9e 0x1c6c205879d19f6 0x27e44388515091a 0x94c64887848843))) (q (q (w 0x1c6c4fc85150842 0x1c3c2878b9684a7 0x29f40c183790a5e 0x109c17f82710642) (w 0x230459c8a5515fe 0x146412c848f0816 0x44407380f90cf6 0xb8426288fa85ff)) (q (w 0xbfc3738b9715e6 0x123c33986e50d5e 0x44407380f90016 0x9644ff8bd90a32) (w 0x94c28f8c3f0816 0x266438d8289000a 0x323a005c9f907a2 0x200c092411192f6)))) (q (q (q (w 0x94e322880c824b 0x14d40888125152a 0x2e38d80050016 0x295c19586e3184d) (w 0x20fc01a82b9073e 0x242448d882b0852 0x102c12c89ff17b2 0x4962ae878e8223)) (q (w 0x2c28f80f30221 0x27e428c83d10512 0x2e4cc871b000a 0x27e40058b650f19) (w 0x1894141411190e2 0x3c4461825705ff 0x14b429a80e3021e 0x2c06e81970a2a))) (q (q (w 0x2e088887113f2 0x4461e8898d1735 0x2e6c088855d19e9 0x2e4cc800b0512) (w 0x44625784b718cd 0x10fa1e8c4c51895 0x102e19d89c70086 0x140a210c1590eed)) (q (w 0x190c444448f82e6 0xb5418246258cb6 0xf0c5fc42d58602 0x7d40f685ce8e37) (w 0x12bc25b87f68f1b 0x12bc25b8c5a90e3 0x1e143dc87949183 0x139c62948c3892a))))) (q (q (q (q (w 0x8d40a544e789de 0x242615d879491f7 0x266615a82bd0d81 0x23ee18088fb060d) (w 0x27e615b82bf0d81 0x1c2116c22d1669 0x96c139407180fe 0x20740f38c54941f)) (q (w 0x2b0c41582e705ca 0x246c1478291173e 0x298a54ac10f04b2 0x43c5fb8591184a) (w 0x1ff20f2c10f03ca 0x43c5c68af38c8a 0x7925b2c7f3101a 0x2e6e3f98b9785c2))) (q (q (w 0x2b0a54ac535152a 0x246c0c182911406 0x2a545b2810f04b2 0x2a562098bb09407) (w 0x1abc20989ff0d71 0x7cc14b81ab1762 0x20ac10a802903ce 0x246c61082911586)) (q (w 0x2d96087800504b2 0x25dc5b48b871209 0x197c3fe83d1170f 0x4021e8c2f9021e) (w 0x12cc5b8843f0836 0x280a5ecc33308de 0x261429a8b6507a2 0x280e29a8a0316ca)))) (q (q (q (w 0x274620189d11291 0x14d45018b650fa9 0x11241738a949407 0x43c0028bbd16d2) (w 0x9dc0f68306952b 0x43c5c34c258572 0x5643c84b87898a 0x315602e844c987f)) (q (w 0x1dda283c46f0a0d 0x7c18c4c8f81d6 0xcec19c83950036 0x32460b283008677) (w 0x1dea64fc39d0b95 0x2e6c075810f173e 0x197c3c24b9b9406 0x145d8805d12ee))) (q (q (w 0xb9c12c810f0522 0x38407780eb1842 0x280c5cd8535199f 0xa4c2658caa99c3) (w 0x43c5318bbd0886 0x315454a44cb800a 0xf4254ac10f16d2 0x2f921e8cb9b19c2)) (q (w 0x2d4c3ca4b9b85b2 0x277e10e89de96a7 0x2d4a5f2c1e71761 0x2d4e50180eb07a2) (w 0x48414882df17c9 0x43c12c8c2117cb 0x3ac1e8879498ab 0x264c62a4cab9406)))))))))) (q (q (q (q (q (w 0x3bc29a86470ef6 0x3156075877d01c2 0x277622489dd0895 0x338600281e70d01) (w 0x2d4c5018c551955 0xd341fc83dc96a7 0xef455a43dd813a 0xb642b7875698ab)) (q (w 0x16c41a6863f144e 0x482655c8070c0e 0xcb421e840913ba 0x1e924eec00b0ff2) (w 0x124c0d083350262 0x314c20c8797087a 0x14d44ee84e71956 0x1fe432287fd0c32))) (q (q (w 0x2c32387f3021e 0x3a406f80dd0faa 0x19143fe81591406 0x6865a983d1101a) (w 0xb6441b83dd0ead 0x16c4277863f1896 0x68425784b718a6 0x1ff43038619100e)) (q (w 0x1fe41e8880d0c8a 0x314a0d0cb530016 0x6843bc43dd896e 0x2d4c1e8880d0c86) (w 0xf4625783dc8343 0x13241eec4110891 0x13262098aec887b 0x1d52273c0230639)))) (q (q (q (w 0xf3c00d49dd8472 0xaec3c04a038752 0xccc41a8bb295db 0x3d453948358b02) (w 0x12bc20c843681eb 0x32ae15f86da9897 0x564671c0eb11a5 0x3346668847c99d3)) (q (w 0x1e52678c3211565 0x178c5034cf399d2 0xb6446c4a078812 0x33ee0c7827c99eb) (w 0x6041ca84190bfd 0x3ac0914cfd82fe 0x34060758b8c99ff 0x5ec0bf82cf04f9))) (q (q (w 0x3bc0f3867a9a07 0x1ac439d4d0581c2 0xb6c68286c08e77 0x31cc08e812105be) (w 0x31ce12c810f1842 0x155a657c2cf195d 0x6ce2da81b306b6 0x4021adc6e50651)) (q (w 0x5643c445b58192 0x341e24f85049a0b 0xe0c1f880770cf9 0x342e0ac87749a13) (w 0x8641e28bf10691 0x2654146895d0a7e 0xb8408988c50c72 0x1dda089c4c51276))))) (q (q (w 0xaf45a1434982be 0x297c0b983f11242 0x131455d85030736 0x2e4102803682e7) (w 0x92c04f80368173 0x27e16882c91462 0x1e22125c21d0b95 0x1da43bc42d18c0e)) (w 0x1da60ac879487e3 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,161635055099923),(4,1085493418707820751),(5,16979255381),(6,1805979735667294212),(8,1040455223477985427),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,80273342496796),(27,62871669684270893737582734),(31,66800826099900788803485832),(34,7342691439533838475398),(52,999908529421893767),(56,76775645023134605699629191),(61,1004372544080191591),(67,1040433780048076967),(79,5131964675349653641390788703420561),(81,436884902144081949),(82,67102983767830900373586054),(92,62871669742819887916654734),(104,35737684910100),(108,14161494171),(109,7969876198701979140116),(122,454892702778236933),(132,1842020080779714564),(136,1139532216055480488),(137,572018731837481025),(146,1080930438069674012),(151,9224227824150620029075),(154,32040297616812779986280454),(165,14905541226988472623148),(184,17114800341),(185,21103766325433756459092434348279070749),(186,130857387729111),(187,18777495616067495222806101935008038916),(188,69825498636373),(197,1315079681447600132),(198,1315106069726666756),(206,810742502202318980),(207,68010194880076613185478804),(208,139103724535895),(213,1324114368627269638),(217,9076838540037728886919),(218,9076838540037124849798),(219,38387564232378275183771710),(220,126455515504774),(221,69826371108929),(222,572017632325853249),(236,1806001728584532012),(239,572019281995743291),(242,127002116546622),(243,5838544903),(244,102266259734690),(252,1085498366040055973),(255,851279296895164548),(259,1135039063399170237),(260,131957302001805),(265,13503521126143398363185),(267,3355828239),(272,126455716831366),(275,1035950524204638342),(278,436884902143975441),(281,152464114477142015958780054190553332850734),(289,1085469776657326242),(292,1143983581094977621),(293,4169450606596947574831),(297,1139534412863488052),(308,12081062043),(310,31435797993673398306627605),(324,6980034645),(338,864796144500637868),(339,68916741679864182729662596),(340,35738289143837),(341,76170591758970140204089492),(342,1108009767241474203),(358,869298644079460514),(360,140204309266460),(362,122105677222655503794348064),(366,554003234286264358),(377,140200551743650),(379,4685981958661636603942),(383,9335119953926468960404),(385,103908211294240),(391,80273342496835),(393,262474421489161483201370275844),(395,216060880781411),(396,887298196832829572),(397,896305396087570564),(398,950348591616016516),(399,124804368744580),(402,382851053470777349),(404,1459212463857246212),(405,1459221259950268420),(413,1031444175731146949),(414,53330676514864),(418,1468229559387799623),(419,1468220762757849094),(420,92365486825505),(428,15101255815),(429,1837514832556367876),(430,9076838537839242788999),(431,1035945575865442438),(449,15053020595190753755202),(451,923326993851793540),(452,57181517570055),(453,932334193106534532),(455,279807395833728110513388732462),(456,986377388634980484),(457,468430992672546863),(458,119860593524899),(461,53332622811168),(474,9335065929974743072916),(475,138554573168781),(485,8486475169086804394118),(488,9335047913926496256052),(494,51683154124822),(504,1139514613868953628),(517,8449626720235536687237),(522,14351972260597132320786),(528,11275083809),(534,9076770979996205965462),(537,125908847091925),(542,69825095983126),(547,136347495604245),(556,999917878962077846),(559,123709488226454),(574,1035953269560516713),(582,1139536614974136489),(583,4685909895568966672416),(584,69823350931504),(612,6308945939),(613,4686022481709682016260),(616,136347495440417),(623,1117016417612955768),(624,65289300052602024003633172),(627,950348591616016389),(640,1004356049392238624),(643,1031448024491663508),(649,213861857525859),(651,14462751783887676211216),(655,8855473082259047522356),(676,2150158273189152981948456065581074),(677,279808000370424893023302664236),(679,77077544414110445611589794),(680,130857387475110),(682,2150190453584585937947240675246101),(688,436895897461628957),(693,11207688245),(694,508963938873499696),(695,62126769553425),(696,441403896880578610),(701,1639371844329701420),(702,1639371844329504812),(703,1639370194458083372),(706,1085493417432424617),(710,1080994217999302828),(711,1135039063399170220),(721,13503521126143398363182),(722,13503584177088541343790),(723,13503584176538181550126),(730,98966181159044),(731,1144046262788341966),(732,1144046262788341934),(733,1080995317645164718),(734,1144046262788145326),(748,32038969451239472898433028),(779,1819523526945357882),(786,139104395182176),(823,1751936540138848260),(824,436895898602283028),(825,1769950938648330244),(826,1787965337157812228),(827,67626139820052),(828,1751958533056086060),(829,1823994134176776196),(830,1842008532686258180),(831,7748447747163028619411),(832,2435051291319650533380),(834,569517103277352646072947966097),(835,9076798003793396162710),(836,1116958684795871317),(838,3318029),(839,3350797),(840,3318031),(841,3350799),(842,207993875794555023565875363844),(843,3318037),(844,7674777876553801015432),(846,3318043),(847,8854932610720404930640),(848,3318049),(850,3219749),(851,3252517),(853,3350821),(854,3186983),(856,3252519),(857,3285287),(859,3350823),(860,1769972931565568044),(861,14352044320389790793794),(862,1783483730447679532),(863,14499618272979467206722),(864,1819512527466643500),(865,1842030525603495980),(870,3350833),(872,3219773),(877,38085074315869460290191404),(878,468429893160902701),(879,2679109),(880,3252549),(881,3318085),(883,224307217989731),(885,3252551),(886,3318087),(888,14794766178158820032578),(889,14942340130748496445506),(890,14610298737421724516418),(891,14942268070955837972498),(892,14647120165776485146642),(893,14757800630218742456338),(894,1139547053220429888),(897,3318097),(899,200118431785009),(900,15052948535398095282194),(901,1121518367436087446),(902,11274985493),(903,1837537925454839866),(906,12876304794493026664514),(907,3318109),(909,3763563672035219521540),(912,3318111),(913,1031430430090764457),(915,1769983931044282426),(916,3187055),(917,3219821),(919,80273342496875),(920,3285357),(923,92368775725188),(925,3006759),(926,1026900988382969956),(928,954843394345042004),(929,864771401797632064),(930,138548264091780),(931,1143994578694602878),(932,1080944183911415920),(933,963850593599782998),(934,1035908187637710950),(936,15944260919304),(937,657604719426961424),(941,8302007727800557535380),(942,9335065928322052685958),(948,139646433239073),(953,122609573044256),(959,1008886589873487968),(966,508963937866588197),(971,1031445275242807444),(973,1139534415213011092),(975,1108012517094137991),(977,508960089911697440),(978,810728206269186100),(980,138542827675701),(982,103913848479780),(984,572010485164728352),(986,12839352759550854438940),(987,132506654630014),(988,572010485164728385),(990,1085493419378909320),(991,46733808074805),(993,2150098844208105591415719610859524),(994,544996034964398118),(996,544992186538844167),(998,222855202075917003446466691076),(1000,16711999703),(1005,15053034108739421585474),(1012,14462814842529937571886),(1019,1117012568181407864),(1026,4501469469831491633191),(1032,292763116058705949),(1039,69827176546369),(1045,4026966036),(1047,1031423831812767891),(1049,8855473082259450224692),(1050,9335137994715808047252),(1051,508960088569397265),(1053,959366238378991749),(1055,2028451434957260068077355105665030),(1056,8855464075059792781364),(1057,9372026978707803414633),(1059,1135039062794510441),(1061,1116972980930379896),(1063,8855464092651978825812),(1065,1080990362527146085),(1071,3689691127350883926025),(1080,9335169515514951745656),(1088,37935298805765),(1095,92365487054933),(1101,572013782290120726),(1107,69826370871355),(1109,572013782290145302),(1111,436899746557763616),(1113,314468808874173379247851479068),(1120,1139532216055480348),(1121,9371954917262857084956),(1122,69825297276990),(1123,46733271146546),(1124,5704745013),(1125,1148536666665402575),(1126,46732801212438),(1127,30225580658762184805892100),(1128,572019281996062790),(1129,5838733332),(1130,572024230469492798),(1131,8254898198),(1132,51682885484566),(1133,4161183766),(1134,4686026999605779816518),(1135,9408839395470833500310),(1136,972894631594459269),(1137,972894631594729605),(1138,4026966045),(1139,8449559153044570308740),(1140,1108018014988288207),(1141,16710893632),(1142,138549270413376),(1143,106115691282594),(1144,495453140528439366),(1145,977380083239649332),(1146,977386680309416000),(1147,16711139392),(1148,12950091770787864870978),(1149,122106193763037305243140128),(1150,4464621033075656753200),(1151,8456699968),(1152,1108012517094514854),(1153,1040450275608510614),(1154,572017632124526614),(1155,1013428677710069965),(1156,1143983578947231797),(1157,869294245496037512),(1158,32038895677780574146494492),(1159,122060287959175),(1160,69827176415297),(1161,9408924972110560551062),(1162,124809201172684),(1163,135802303979668),(1164,869296994543542434),(1165,3557064724),(1166,5132068656567198261872026636910624),(1167,136905774579798),(1168,262470492037476332793191841836),(1169,117110606307475),(1170,968383332164452484),(1171,88255422209552704338296836),(1172,572019281996005438),(1173,3689646076509055803396),(1174,1108004270019068039),(1175,869296994006646920),(1176,69825498669118),(1177,9335052421375286984858),(1178,46733808001044),(1179,127005405552775),(1180,8523287566048020906046),(1181,572010484829003798),(1182,9335065929974743187652),(1183,69823350849574),(1184,125909249728676),(1185,16712122581),(1186,45633759518740),(1187,16711999701),(1188,69825297129494),(1189,1013430876867526816),(1190,544994935452770340),(1191,32039670540121858879045636),(1192,743153319124181090),(1193,9298240002969432588484),(1194,9298240007366002417800),(1195,1139514621721690274),(1196,4026966052),(1197,32040223973969267557703684),(1199,32946918338680239438708780),(1200,139103590695117),(1201,69823350833184),(1202,9335160511064274591891),(1203,57181517258799),(1204,4161183782),(1205,9335083949871346655314),(1206,69823350874150),(1207,54431530385428),(1208,5132058759699407531524040141357188),(1209,436895898602479645),(1210,138553499295951),(1211,69825498636358),(1212,508960090515308561),(1213,12080291861),(1214,114905475416096),(1215,62128917282833),(1216,572024229798355023),(1217,81919790981188),(1218,1139516820677443636),(1219,5704687652),(1220,468430992873914404),(1221,9335160511064610136211),(1222,131948912222229),(1223,46732801359908),(1224,1139536611954204808),(1225,12885696545),(1227,16912228385),(1228,14905446628856040898589),(1229,5839142982),(1230,12818104342),(1231,810701264945561652),(1232,436900846605959197),(1233,53332622934045),(1234,53332622876701),(1235,810701265482457140),(1236,122602056810528),(1237,9076798002144061571207),(1238,9408965512754617868478),(1239,1148553160883396798),(1240,2147549191),(1241,869299194305052817),(1242,16175079488),(1243,864744461010903104),(1244,3557081110),(1245,69824558932006),(1246,9076770979996205498463),(1247,9194176534),(1248,4169464113549619372064),(1249,16711999704),(1250,756658069417115701),(1251,1031448573777313925),(1252,5839044646),(1253,29139205685253),(1254,1085491219751551172),(1255,1144031964371361887),(1256,557139516568214023815236689942),(1257,999887088206897294),(1258,311992929939422362203222278210),(1259,810701263603138593),(1260,139646432878613),(1261,1002768005627685544232784904196),(1262,756683909819277361),(1263,8744265654875053228079),(1264,788222854663643272),(1265,125909249327213),(1266,972895731307806868),(1267,1035953269896061033),(1268,16711868629),(1269,4058752127208035762198),(1270,62871263914449716550705288),(1271,572024230469492830),(1272,1121523316177813670),(1273,631419243840446821342454792354),(1274,74357239914028594649227462),(1275,127008694296791),(1276,14905446626656480772125),(1277,495453140528439334),(1278,16712122593),(1279,7181320242),(1280,508966138500735047),(1281,1076480171736342663),(1282,626468994951359375908892221589),(1283,66498779058369931111981092),(1284,572019281391763503),(1285,1108012517093875847),(1286,124807187701924),(1287,32989308690452),(1288,136348636741648),(1289,124806717800596),(1290,8781690634858913120422),(1291,1080990369707925609),(1292,8302021240249378193558),(1293,9408852906269715513494),(1294,1040450275138142343),(1295,9408852906269715611798),(1296,4686017992406793510960),(1297,1116972981131706488),(1298,1139540462862303355),(1299,1071978770998018193),(1300,1139543212245418148),(1301,14228299911),(1302,9335065929974743187604),(1303,132506520928461),(1304,1139516821281816738),(1305,1108016365720871110),(1306,9076838540037124833391),(1307,16711999713),(1308,118211795779732),(1309,6493974569610130817105),(1310,103366241173637),(1311,1747442840008957956),(1312,53332018757661),(1313,1080994217999302821),(1314,1010193228122421062065237540896),(1315,218257487486980),(1316,123314603042287727034376258),(1317,69826371133531),(1318,8275537589216073184804686313168962),(1319,4169459613798752714829),(1320,62129588469808),(1321,968371786755506323),(1322,123314344747336099095494722),(1323,5838979091),(1324,507923),(1325,81919321194564),(1326,53332421550148),(1327,572010485097168925),(1328,572010485097603104),(1329,5839044670),(1330,32038784983802034472189980),(1331,120960709206164),(1332,1139548160517439581),(1333,1139529467276443853),(1334,77078356169944826304176248),(1335,1117015317564457080),(1336,1823994134915096582),(1337,454892702778163205),(1338,981897982156210240),(1339,8523227183),(1340,1144034165945630846),(1341,1067415241476603984),(1342,3689691126247949647876),(1343,62129588469840),(1344,4169450606599095320655),(1345,53881573187643),(1346,9408965508355497582782),(1347,1117010915222388856),(1348,69827176046639),(1349,138553096519884),(1350,69825296998447),(1351,33853944744784538091667500),(1352,1315079681447600149),(1353,127008492937429),(1354,572013234078015492),(1355,3099395315889445421062),(1356,1108007568553975958),(1357,58830852235300),(1358,1139542110049312935),(1359,3288719382),(1360,1004420927289540672),(1361,468430992672219143),(1362,31435871794158843363450912),(1363,4094124070),(1364,262473817100029646078455365636),(1365,3837386691975785865248),(1366,106115557138460),(1367,1459212464192790532),(1368,138553432137854),(1369,486445941273698372),(1370,2150165702038093121384051967574020),(1371,98967322140813),(1372,8523702366),(1373,69825297129531),(1374,1035920834034729094),(1375,1148557009307435072),(1376,8456634432),(1377,5838635016),(1378,1148550411634622679),(1379,1144046262788169905),(1380,1085476375001964680),(1381,572024229395554336),(1382,4501496501875354517541),(1383,108312969494662),(1384,1026940575633997924),(1385,127008023158934),(1386,9298118379386046660742),(1387,106115557138606),(1388,972895727079120967),(1389,972895730300346391),(1390,572024229395554366),(1391,58830852235332),(1392,69826370846779),(1393,1121518367436087431),(1394,8043748802220791185540),(1395,12064648055249806393410),(1396,1148550411634647206),(1397,981902380337037398),(1398,954809304853487669),(1399,9408947493957323702462),(1400,7969952820926124441736),(1401,1148557005280772148),(1402,1139540462862303419),(1403,74961370777932934717407352),(1404,131400163344478),(1405,1040450275608494216),(1406,1117025213370474616),(1407,14905446628856040955950),(1408,53332488609824),(1409,122408425186410819356295234),(1410,119688342092277903713206338),(1411,12913288357382778961998),(1412,1004420928631717972),(1413,1121517267924459668),(1414,2040023),(1415,7423673909982550660257605573017646),(1416,436895898266763281),(1417,846776247426293908),(1418,8523395679381877997718),(1419,1080983771162443888),(1420,7859209291242790887558),(1421,118211795656837),(1422,1108004270019068111),(1423,1148538315932745878),(1424,15436906723),(1425,118761216065669),(1426,8412688191693260423366),(1427,7969952822025031950483),(1428,130857387614374),(1429,972890232742617221),(1430,18777455061154226417482989511427604516),(1431,5838782483),(1432,7969952820925654245509),(1433,549493036985049138),(1434,53330676531248),(1435,1468220762757849127),(1436,56629211316271),(1437,56628204453895),(1438,2150190453584585924434242635448324),(1439,468430992672694351),(1440,7674638256168252850309),(1441,35738154803217),(1442,441397847687389234),(1443,4169459613797343174701),(1444,55531511914501),(1445,436900846606229533),(1446,314467601092159989074599395332),(1447,1080989266169765993),(1448,4169450606599229415441),(1449,1139537711398051893),(1450,108864805601361),(1451,17593662578695),(1452,1080956277666685031),(1453,1080990365681393769),(1454,9335178527112722612397),(1455,129757876101284),(1456,959366237707739270),(1457,1121527164602982497),(1458,56080931921940),(1459,572019281391935567),(1460,51682885287958),(1461,16712122583),(1462,7305793433489248059424),(1463,7121298999747663904913),(1464,1031448024491663570),(1465,508966138433806372),(1466,52232909922324),(1467,6308945958),(1468,981901280825409620),(1469,5704802357),(1470,1144046262788145329),(1471,69823350849558),(1472,990910679573217413),(1473,6308945987),(1474,53332488618013),(1475,127002116628567),(1476,29139205857302),(1477,53329870954518),(1478,53330676203540),(1479,572019279445360657),(1480,65289853518029061671239812),(1481,103366643851428),(1482,8523726907),(1483,127002116546625),(1484,140203236540623),(1485,105016044560416),(1486,1085494515534733448),(1487,69823350874134),(1488,1148548762367180998),(1489,53332421533776),(1490,508963937866604583),(1491,130857387704535),(1492,314468809833471633322033012780),(1493,1139534415213011140),(1494,1008859098793910325),(1495,14227628085),(1496,30830043577577798159613956),(1497,1031443076219551892),(1498,1040450275608395912),(1499,140204712001632),(1500,1031443076219043987),(1501,123709689569415),(1502,6308945982),(1503,127008962322565),(1504,127008962683044),(1505,129757741752484),(1506,628947897750357090497287733383),(1507,131948911960085),(1508,1837537925454880826),(1509,69823350931488),(1510,4362510365),(1511,53332152655892),(1512,9076798001593970114695),(1513,1139543212245663908),(1514,76775645059163404664946824),(1515,103914922221588),(1516,9335083949321054748804),(1517,139102651064525),(1518,62128917299217),(1519,118761685901447),(1520,999917329072046230),(1521,1013430876934627488),(1522,16949421679320927629604308302644264964),(1523,2292184663457042605729569818902594),(1524,14757823148216879308818),(1525,9194176532),(1526,999917878961578119),(1527,35736074240020),(1529,69826371084375),(1530,116010624778388),(1531,69826370846742),(1532,3763487110841554223108),(1533,125908511531156),(1534,125908377297060),(1535,46733271195701),(1536,1139543211909054528),(1537,76473781971626089083576337),(1538,1022438075987951764),(1539,7896165820435117408342),(1540,262463237744553761983627837444),(1541,1747451633954234372),(1542,572017631654699070),(1543,1008926177124515936),(1544,47830500802579),(1545,495453140527923222),(1546,14227513365),(1547,105565801316527),(1548,1040455773166313607),(1549,119687567288493311217205314),(1550,8117540287063663362181),(1551,139104394936384),(1552,5838979125),(1553,15089914069593136472110),(1554,292763115857379348),(1555,1819512527936544812),(1556,1144053406526062688),(1557,135802303979653),(1558,46732801130504),(1559,107761266991175),(1560,572018181947047958),(1561,140204711870528),(1562,139096677417024),(1563,8449599694789077630998),(1564,53332488618001),(1565,4685914399718014181426),(1566,121502545084448),(1567,136347495702561),(1568,1139509669288214580),(1569,4169459613796068098093),(1570,69825498636353),(1571,2150170653798360943369593620054020),(1572,129757876101316),(1573,1139531116745236676),(1574,135802303979684),(1575,69825297104934),(1576,549493036112404519),(1577,981897982156111924),(1578,17614157431096965544765407428402528260),(1579,123709689569413),(1580,270245116042616837),(1581,119860593524764),(1582,311994441502579288907440308268),(1583,138553566380241),(1584,7969930297429825233041),(1585,88514981232656),(1586,139646433140757),(1587,119860593524904),(1588,140204645818480),(1589,123151745458197),(1590,972886384317898897),(1591,130857387474983),(1592,17114603632),(1593,32040260853940018286600224),(1594,62126769430560),(1595,1324114369768120326),(1596,3136252770842604445716),(1597,1067443828376248418),(1598,8449478080004202184840),(1599,58279955439636),(1600,1328617970402385926),(1601,3763487110843433541638),(1602,4685981960860726591535),(1603,9371981942711529709673),(1604,1842018981268070406),(1605,572024230469156911),(1606,1315106072478261252),(1607,11274723349),(1608,53330676531260),(1609,123151745294369),(1610,125909249466501),(1611,76171182104325591295041700),(1612,1121522216397611177),(1613,495453140528414767),(1614,508963939410526255),(1615,4169459613797410512944),(1616,572024227046481959),(1617,2435145868011806728196),(1618,508966138500735024),(1619,382851049645481989),(1620,30830043577577798159638532),(1621,311992928795602618697717760029),(1622,132506520756388),(1623,9335165016312028504233),(1624,9335065932723052249140),(1625,4685981960860726730799),(1626,1013432525530955944),(1627,135805055565988),(1628,11207589910),(1629,797199263834374224),(1630,2576145827664243249198766473297964),(1631,3726688205987186515988),(1632,311992928795602618697516417046),(1633,11812544675),(1634,2150190453584585906418744278794244),(1635,88255274473445787856699396),(1636,837764099563724943),(1637,32038895677780574146437148),(1638,32038895686789422668619804),(1639,76471679105850980795064341),(1640,9335088418829647085673),(1641,1108012517094449318),(1642,262472608211103519599786893318),(1643,132506654990502),(1644,9076838540037124710535),(1645,8855464099249048592480),(1646,436900846203306001),(1647,132504104542371),(1648,391823064259698692),(1649,47832312840221),(1650,2150098845719558045365482201071620),(1651,18777576775420702713789970804409499692),(1652,53332152852509),(1653,6641264767382044704800),(1654,140203236384913),(1655,10939441173),(1656,887268507200053349),(1657,1143983581094928437),(1658,105009669398550),(1659,9334867748498441519252),(1660,8486529193585601749044),(1661,846776247694762153),(1662,9224480039474923405475),(1663,29139205857288),(1664,436884901539848214),(1665,139101174407331),(1666,126450683093025),(1667,436893149487693853),(1668,18611342099260499994968268330653261830),(1669,10939539489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721055,get4 s2721055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13244bc802719c1 0x43c2628121179e 0x6cc00d495d8fd6 0x1fc40ac895c8367) (w 0x25763eb865d0c8e 0x26562c9810f1209 0x309a4aec95d0eed 0x2fc61838301046a)) (q (w 0x2cd2670c2df1331 0x273c0b982e3151a 0x11042df86430fe2 0x5ce0af87e70fb2) (w 0xac44cc89df0c51 0x273e0af8307166a 0x5024efcc8f04e5 0x5060748123004a))) (q (q (w 0x5040c58aaf0a51 0xc0414e829f13be 0x8d42e389990d82 0x1aac37089cf045e) (w 0xf8452486f30dea 0xe6c27f85030932 0x57c3f387d90016 0xf9c48e429d8fd6)) (q (w 0xc1c4e782b10de6 0x1f6463945c782be 0x112a48ec15f0fce 0x37455a8053140e) (w 0x4240c58bef0242 0x2484353829f0282 0x57c24f8c1b0706 0x22a4efc4bf0986)))) (q (q (q (w 0xa7c503c1450282 0x2924490868f151b 0x24744ef850507ce 0x57c3f387d90602) (w 0x247625f84c30fd6 0xa724efc3e71a0d 0xa760af84ff092a 0x8bc11a89991239)) (q (w 0x130c3798c030b8e 0x57c3f589df0fb2 0x19ac30c829d097e 0x13c40b9860d05f2) (w 0x338459a491d8fce 0x2abe0af87e7060e 0x24844cc8a8d0601 0x1254557822f046a))) (q (q (w 0x1bcc1c1868f123a 0x277c14e84c3097e 0x2d3c3f586191806 0x18340af81730cd6) (w 0x1f8c3f387d909e2 0xa763bb895d05f2 0x23c2253c715094d 0x22c2347c5950682)) (q (w 0x131424747159572 0x125424c85c6891f 0x18cc10e85a28b8f 0x14c22d1c5df118a) (w 0x13143ca491d8bf2 0x12fc24c84fe955f 0x26644af824a98e7 0x5cc3f5424b857a))))) (q (q (q (q (w 0x14c55a4c8f92ba 0x4245f78121089a 0x2484648829f0282 0x273c11782351332) (w 0x31cc3f38a490de6 0x13fc24a8b8313be 0x2fc2084c50307c2 0x171c117829f9332)) (q (w 0x1f9c37986190a0a 0x32422e3c9df0fb2 0x8d44cc8921151a 0x1aec34586f3045e) (w 0x92c59a468b93be 0x171c279868b060e 0x277c3ec87e70de6 0x42426186191806))) (q (q (w 0x323c2df866b0c32 0x1464278860d18e6 0x1ddc4ae82f9053a 0x1dda084c95d0692) (w 0x1e5a0b9c95d02e6 0xc72125c5ff04f2 0x92c20d84190036 0x14ac5cc8c950c46)) (q (w 0x181c5e081a112c2 0x1f9419986190a2a 0x18340b98b590cd6 0x257417c829d09e2) (w 0x20aa084c1090f32 0x292209dc13d0276 0x5ce28184ff0932 0x92e5f88c751331)))) (q (q (q (w 0x159434f42798de6 0x1314560429d8ac6 0xfa428b45c78b7e 0x173a119c2330d72) (w 0x277c13c4517871e 0x1a7e3158ac08d17 0x1e5e2e483a5094d 0x257607780e10cf9)) (q (w 0x5644e7c6470ef5 0x323e323881c951b 0x11341de84991569 0x338628184ff0736) (w 0x306c683c3e91a0d 0x19cc341807919c2 0x306e01380df0cea 0x4840f38c8f139e))) (q (q (w 0x2a340878005023a 0x2a360af8ce2939f 0x1ed234cc3f90d31 0x140c27f84490822) (w 0x27ac22188048f6b 0x185c3408c030b4a 0x1c443da84c3097e 0x19cc337867b0e72)) (q (w 0xb7c16d81e71762 0x48414880ef01c2 0x2c0878b8d1842 0x96430c862b000a) (w 0x273c0b289cf151a 0x4fc05683068b4b 0x140c27f86950d02 0x4fe01380050992)))))) (q (q (q (q (q (w 0x48460d86431149 0x185c321878e8c2f 0x2e3409081e7000a 0x1a0230bc9cf021e) (w 0x18fa388c02701be 0xb462c8853f05a2 0xb440bb87970a09 0x296422582d90f16)) (q (w 0x1c4434a8413165e 0x130c25f86171806 0x79c013813f097a 0x2c0878b8d0242) (w 0x16944e78619000a 0x315209fc9cf02ca 0x140c27f839b0822 0x5de38a844d0892))) (q (q (w 0x13144588c1b0f29 0x4840f3802702ee 0x4fc002810f023a 0x2fe40778b6482ef) (w 0xb4602e83c50a7e 0x1324168890519e5 0x6aa168c10f089a 0xf1429f85a30e76)) (q (w 0x1742248769120a 0x320a1e2c10f089a 0xf143ca8b6713de 0x112410a805d0bbe) (w 0x4fc5de8b69089a 0x2abc0bb8159021e 0x4fe09f817702b2 0x5de2f184430a81)))) (q (q (q (w 0xf1603f80830e91 0x14c60d84130d29 0x474224844d004e 0x14a22d1cb830242) (w 0x2f022d2c0290056 0xb445b44617832e 0x147c26282d1821e 0x4fc2ae865d1172)) (q (w 0x228a388c6470342 0x1c444008b65199e 0xb42388c1a10c8e 0x157441085c70d3e) (w 0x68438887f31036 0xea429542d1827e 0x44c64343a9875a 0x14aa089c55d0a6a))) (q (q (w 0x230c19980dd180a 0x13c40878ce3171a 0x4fc16881130b02 0x311440643ad8c86) (w 0xeb61688643075a 0x236c07780e117c9 0x2004087825916ca 0x34043c745c7800a)) (q (w 0x15741d68807021e 0x4fc16881a10b8e 0x65c1998a2885a3 0xeb432e8818875b) (w 0x171e09f855b0212 0x4fc08483ad0225 0x44e16886430b8e 0x209a1d6c65d1035))))) (q (q (q (q (w 0x190c1d68b870cba 0x24ec45143ad8226 0x266a2e3c10f0c86 0x1a5420980071902) (w 0x9c0f384c31836 0x43c08e81210b46 0x190c5c388b10b47 0xeb4135800b0b8e)) (q (w 0x44e16880050226 0x65c1678a0d1281 0x157450b8821075b 0xeb450b45c78a6a) (w 0x2afa2e3c5c71036 0x191c40c46958abe 0x2e1c42146958d2a 0x4fc2e386950d3f))) (q (q (w 0x185c2e346958212 0x4fc08486950b8f 0x168a30bc11305a2 0x168e50b8535114a) (w 0x6ac20886b71489 0x113422482df00ba 0x14d40878bbd16d2 0x1a5609f855f111a)) (q (w 0x157c446868b0f0d 0x1a5426184bf027e 0x4fc0058a170b46 0x14e422645a384d6) (w 0x37417f453996d2 0x17ec1998533171a 0x168c0cb8941021e 0xb4408986170212)))) (q (q (q (w 0x156c40c4113800a 0xb4609f865d1036 0x1d6412884050d09 0xb440b183330cba) (w 0x44c0a981090882 0x190c5c3879485a3 0xb4608982d102b2 0xb4616881650225)) (q (w 0x564092c1250f11 0xbfe1688113027e 0x4fc34f86471325 0x168e17f82d10226) (w 0xbfc2d185c70341 0x594168813f0212 0x1eb431441098226 0x206a089c5f3180a))) (q (q (w 0x250209fc8210aba 0x19e2168c17b0302 0x634351866f107a 0x83c12d825d021a) (w 0x9cc08e8c2504ee 0xaec07583070602 0xbfe62c812284bb 0x97615d80eb04ba)) (q (w 0x168e5e081970341 0x1f5a2e3c1090fc1 0x196c2e3416f82de 0x1f8c46887f08c2f) (w 0x29c44cc46858fd6 0x1f8432f87d68d2b 0x15bc1f7469f8212 0x1bcc35f814b0dfe))))))) (q (q (q (q (q (q (w 0x172c2e685770aea 0x2f8c1968cb48297 0x100c0b6836b0a1a 0xcfc5f9814b13ba) (w 0x19143f886850b26 0x1f9c3ec87e30d1e 0x1f8423784b30fd6 0x185c34f8b590212)) (q (w 0x18a45eb87d48297 0x17e42fa8a050a62 0x5b45f1468581ba 0x161c5108c6713ba) (w 0x19143f886850ae6 0xccc5b885071896 0x12cc237869f0296 0x185c08487e10fd6))) (q (q (w 0xdd4033836a8297 0x52e0a587e48d0b 0x307a347c3eb0b91 0x32ac41546ff8212) (w 0x21fc315878501d6 0x30ea388cc210212 0x18bc62847158886 0x5543b1476997ee)) (q (w 0x111422187688f2f 0x164c4ca88d113f6 0x220c221c511186a 0x1bfc50b810910f6) (w 0x110c40c47ad8cbe 0x1bfc50b87ad1042 0x7b451044438212 0x1eb611a8a208dff)))) (q (q (q (w 0x298a3dac1090c49 0x20f608782e11136 0x52421c1610245 0x1ed244dc3f707fa) (w 0x1132461c443107a 0xa7a49dc10d0686 0x26560ab8bef14e2 0x1e144e7c10f0712)) (q (w 0x21fc4188511193a 0x277608488830212 0x28160848bb71171 0x191445889cf0f29) (w 0xe4c4ee8005140a 0x230c50b84430a22 0x28163228850939f 0x1e52522c6450f29))) (q (q (w 0x191445c88b1132a 0x43c1c48293034e 0x110c4ee89cf140a 0x225a461c8c3142e) (w 0x424461887b0c8a 0x9760ab825c9187 0x110e221883d1185 0x151a461c0dd0a0d)) (q (w 0x2dc24e7c9eb0516 0x28160cb89dd97fa 0x273c482853d0e29 0x69c38888890b26) (w 0x43c61082590522 0x42460f88830212 0x1c441d687fc8e23 0x234a1d6c109102e))))) (q (q (q (q (w 0x1c46610882b05fa 0x146412ec25d0f09 0x1e1238ac3ad0212 0x25042878c9d132a) (w 0x190c441810f0712 0x65c1d6887f1062 0x1c5608487150ffa 0xeb438a883d1111)) (q (w 0x9743fe43ad8212 0x307c1998a29032e 0x4241d6855d1106 0x6644ee425d8a32) (w 0xeb613584b317b2 0x9720bbc1770ed1 0x28143f943ad875a 0x27ac318844c8e2b))) (q (q (w 0x1c523b4c10f14c6 0x97425983ad0cbe 0x1c421d6c14b0886 0x110c12e84b31186) (w 0x32ca388c14b075a 0x1c560e6822f19ce 0x12cc4ee819704a5 0x110c388883d04ba)) (q (w 0x234a0a5c3ad0296 0x197c43e425381ba 0x1e2212ec14b0212 0x191445143ad81d6) (w 0x110e0a5810910fa 0x10242258b4d0891 0x37c3ae8a2d0096 0x2fbc09080dd004e)))) (q (q (q (w 0x43c3c4846f02ae 0x1eec12e881b0886 0x976084814b10fa 0x110e2f885fb0369) (w 0x23bc147825719f5 0x9344d9471185b2 0x78c0d7892e8f77 0x48406e807319ee)) (q (w 0x1eec3b1815511a6 0xb3c08787850e22 0x97440b85c70342 0x29922e3c1090f66) (w 0x68412e47118dba 0x31d40f38994907b 0x1ed408788830242 0x171c43f883102ae))) (q (q (w 0x3a426547b58212 0x55c08788d311ae 0x171c3da82e114ae 0x1e7a084c1090f0a) (w 0xa0a265c5f90bde 0x255a2e3c6291486 0x18a20d9c75d0366 0x6cc2e3479f8762)) (q (w 0x106419687a10367 0x17bc2fa85fd0bf2 0x12cc51683b50cbe 0xcb40d945c788de) (w 0x17d42fe85f90832 0x12cc51683b50bde 0x29120d9c79908de 0x54c0b0874f13a2)))))) (q (q (q (q (q (w 0x37408788d317de 0x97430b81b30f6b 0x424237883d0966 0x2df449b41b38d3e) (w 0x15441b9864507ea 0x1d0c1aa81b100fe 0x197c2e380fd01fe 0x42412e846f0cb6)) (q (w 0x33f22e3c1b3107a 0xcb43ae817d19a6 0x17bc2fa85f90996 0x1ed42378a2d076a) (w 0x9740d985c708de 0xdaa0d9c1090966 0x3f418e8bbb06aa 0x11bc0cf8b711896))) (q (q (w 0x20f40cd81090966 0x5ec29585a30b12 0x6cc28a8bc10666 0x1974411410984ba) (w 0xac4512419f8caa 0x97617087f08367 0xed630a82e50c6d 0x136e26d846908ad)) (q (w 0x115a2d1c6fb0bd1 0x28ca2e3c41708c6 0x251421446178b56 0x221c33088b68c6f) (w 0x204c08488148d3f 0x5fc0c085fe8df7 0x1fe400587fa82ff 0x20f608487dc8f6b)))) (q (q (q (w 0x230e084800b0e81 0x7400980190f5e 0x25161a5845691af 0x25124d9c00b0fbd) (w 0xc724a2c4d908d2 0x2b944e649cf9646 0x7c00a8b170632 0x1f724e8c4690036)) (q (w 0x2c5bc49b39366 0x17e422b49dd95d6 0x136a502c52f196e 0x166431c44db8c12) (w 0xd5c5d04a25898e 0x9c08e4a2d8b62 0xd0c4e440278242 0x61c29243438352))) (q (q (w 0x28ce52888a4830f 0x474091804f1551 0x18643354a439692 0xf40e24a458c52) (w 0x4ba01ec1990a5e 0x10da097c61d0592 0x271a528c33b0962 0x253a546c19b1426)) (q (w 0x10bc214804f0056 0x1512557c11d0246 0x1f24090805100a6 0x1f2654f830480a7) (w 0x48412f80511811 0x1f241478293004e 0xc7422b4a9f94b2 0x1cd42bf4abf8636))))) (q (q (q (q (w 0xf9c5274b4d8d86 0x2c0848856949f 0x2da61668b1296b3 0xd440be81810aa5) (w 0x314a5bcc7af0c16 0x1ed25c1c4e909c6 0x1af25d0c7fb0212 0x28040f683470dd6)) (q (w 0x28525dbcb731442 0x2d7a50ac18102fa 0x105c0bf4bbd8b02 0x23e4266417f8c32) (w 0x2f5e1708bf691f3 0xd4450a4bd9820a 0x2f8e2758394942b 0x14c20bfc60902fd))) (q (q (w 0x6060c0817b0b02 0x10a2298c2bb0ee9 0x2f8a073c0e7081e 0x1b1c11d4be389ca) (w 0x6aa5f9c6b917cb 0xf645494bf980a2 0x15d455a4a15942a 0x14142e4873d0982)) (q (w 0xb4408e80270a06 0x1d4c0d483ed02c6 0x11640828a271826 0x16e42ae859317c6) (w 0xeec1a58a150e9a 0x1f043d381e10b7e 0x5fc3e9846517b6 0x7400988c30e96)))) (q (q (q (w 0x20ac3d245b98032 0x19ac31482b115ae 0x299c21980dd0b1a 0x16e41ca84af0c36) (w 0x7742df8bdb02fe 0x230c3a584f103c2 0x6400e80131096 0x14141df8aae8b73)) (q (w 0x33bc24e89df1342 0x4c3e080211a16 0xd1a3d3c019003a 0x2cdc2a047c195ce) (w 0x1e9c3d54a158a86 0x9522dcc7cf0b72 0x1e640e38cc3010a 0x5ec0ee85bf04ab))) (q (q (w 0x9523d3c1e102fa 0x5ec0ee85bf1a06 0x1f3a0eec1e102fa 0x7863d385b90cb2) (w 0x7843d986570f9d 0x7760ee87ce84ab 0x16e611c8161060d 0x95442588c30f9d)) (q (w 0x95600c801d0026 0x1e9e25884ab0729 0x2ad60f086530f65 0x1d0c07985311055) (w 0x7743d287ab156a 0x2ad600c801d0026 0x1d2c55a817f0f9d 0x74009801904aa)))))))) (q (q (q (q (q (q (q (w 0x2ad6028811e84ab 0x7843d9865f0f9d 0x1d0c298830083c3 0x4c0f081dd0f4a) (w 0x1dd20eec019003a 0x1d0c17081dd02ae 0x6412a87d303c2 0x252a0eec01d0026)) (q (w 0x155c3a641e18806 0xa4c2c885930346 0xc7c230810517ee 0x9560ee831d0636) (w 0xe2c1c8815718b5 0x1d32298c1dd070e 0x13b423047758c16 0xc7418d84da8f67))) (q (q (w 0x1dcc1b64ad783ba 0x1cbc54f477388ae 0x4143d94ae7861e 0x182418e831b15ce) (w 0x7742988305046a 0x172c2ae874c95cf 0x7ac11a81f713e6 0x38c33d86c117e2)) (q (w 0x2e3409081a300a2 0x1cbc18f8291004e 0x7ae0ee831b061e 0x16440f584650e81) (w 0x18fc425825704c6 0x1d1430c86410bfe 0x13b42308abf020a 0xc6c18f82df05b6)))) (q (q (q (w 0x303c3048531063a 0xe441c3838b15ae 0x7ae57382d903ba 0x7743048465157d) (w 0x27cc466874093e7 0x13b40f587a50a62 0xc7418d87b3020a 0x31b20f5c1dd0c12)) (q (w 0x258c11c875308da 0x77418d83190e6e 0x1ece0f587470a62 0x2fda4f9c40318c1) (w 0x2b5e2c9892915b6 0x137431c89c1181d 0xf0c1a349c1897a 0x177436085410dda))) (q (q (w 0x164c49488d515c2 0x1184305874d0aba 0x2a7c082810b1382 0xb841828235045e) (w 0xc6c1c8830f0e5e 0x77418e83870716 0x7ac3a385310882 0x109a0f5c7b31096)) (q (w 0x14c61d08a150bc6 0x7c43608ba90dda 0xb9c17285c911fa 0x316a3d9c5930aba) (w 0xf9c27b8aaf01da 0x1104187872f0f66 0x7741c383910716 0x1d0426384c10e9a))))) (q (q (q (q (w 0x1814425860b08ca 0x23f40f889209383 0x2704279849b0b92 0x130426384650e82) (w 0xb9c172830f0e5e 0x182c3a6855d0b26 0x19ea4e0c6051096 0x303a573c0e301e2)) (q (w 0xe441c589c108d2 0xdc24e0c1dd070e 0x2f8e0ee831b0632 0x4843a9815518b5) (w 0x1cdc5f18073010a 0x7741c3838b0722 0x77418d8459020a 0x2f924e0c9c1097a))) (q (q (w 0x2aac35c88fd02c6 0x1cf41c7857707c2 0x1cbc18f85730a56 0x15740ee8319061e) (w 0x28041f387c097c7 0x15046078be30b92 0x1d142ee86130cbe 0x1cbc17b89ef0352)) (q (w 0x7ac53a8441061e 0x212c2ae82e705ca 0x182c3a685930c0a 0xe1c1c583911382) (w 0x8942de47c183ba 0x1f044e0c5530a9a 0x77418d838b0c56 0x1d125f2c5bf063e)))) (q (q (q (w 0xe2c0f58a750cbe 0x2ff60ee83870722 0xe9426381f11751 0x25e42e488fd08f2) (w 0x58c2c9855d12fe 0x18745b7497987da 0x25e43348753059e 0xc3c39785bf0c1a)) (q (w 0xb6431581eb14ea 0x2ff46078be50e9a 0x7741c883870716 0x30145b587f6980b) (w 0x1f0418e831f0bfe 0x7741c883870716 0x11b43e0860e96d7 0xb3c5b78752980b))) (q (q (w 0x3014425866912f2 0x1cbc2df8b6b04c6 0x18ac0f58a75061e 0x303c5f2874d05b2) (w 0xe441c3838b17fa 0x1bac50a466983ba 0x1eca60dc6f516d7 0x1d0446684f709ea)) (q (w 0x1cbc26084c708ca 0x19a43d28441061e 0x2ff46078be50e9a 0x4141c883870716) (w 0x2afc18e831b08c2 0x10a23d9c1dd0f82 0x30542e488cd09f2 0x7ac2328be30e82)))))) (q (q (q (q (q (w 0xe2c5fe8c0f0b26 0x11840828391070e 0x1f0455f831d0636 0x177417b821503ba) (w 0x27bc30982a10bbe 0x157433487a50f66 0x1722334cbe50e9a 0x1cdc0428be316aa)) (q (w 0xa8430989790ea6 0xbdc4f782150bba 0x2ff46078669097a 0xe44187872f0aba) (w 0xe1c1c5831b0632 0x1d342c981eb03ba 0x30143fb466997ca 0xe1c1c8838b0cd2))) (q (q (w 0x19643a2466983ba 0xe1c1c581eb14ea 0x1d123d9c1dd0722 0xe2c0f58a75059e) (w 0x1f060ee83870722 0x164c3a6860b0a99 0xc6c18f86350b22 0x2dca4bcc1dd0cd2)) (q (w 0x313439e8183071e 0x1d340d38737195e 0x12f412a860b051a 0x1f040f58a75061e) (w 0x19a44988a250e8a 0x303c4bc86150bc2 0xe441c5838717fa 0x68c627425583ba)))) (q (q (q (w 0x1d342c8860b0aae 0xc7c12a89290c72 0x9560ee86690636 0x16fc2ae89c10e99) (w 0x7741c5831b063e 0x212c315855d0eea 0x4145f0428d8f66 0x18d42f0828f0eeb)) (q (w 0x164c49484bd0636 0x19a4305874d03ba 0x20fc5f18bb68f83 0xc3c3978a5901e6) (w 0x177c57081eb0882 0x17742a08c9d0c26 0x9543d289690352 0xa342c986350bc2))) (q (q (w 0x212c334860b0e9a 0xa363e087410f66 0x1d14146865f181d 0xe441c581eb14ea) (w 0x1d32146c1dd070e 0x12f44948639146a 0xa3c0d1810508c2 0x9543d2825912d2)) (q (w 0x77418e831b063e 0x1dca12ac28d0cd2 0x1174082812100e6 0x29d43238744851b) (w 0xe1c1c8838b03d6 0x95612a874703ba 0x1dce42588c30e89 0xe4412a8aeb08e6))))) (q (q (q (q (w 0x1f060ee83870716 0xdac1b88085080d 0xc7418c8b90880f 0x1f063e081dd04d6) (w 0x1d1241fc2f10f75 0x9543e088c393ba 0x7741c3838b0722 0x1d042ac82888f83)) (q (w 0x1d3464c84370e7a 0x270c1b584070a12 0xc7418d83190b7e 0xe2c1c8825515d6) (w 0x1f043d281dd070e 0x101c23988c2880f 0xe1c1c5839104aa 0x954575877303ba))) (q (q (w 0x7741c3838b0722 0xebc3cf42558e6e 0x38433944078be6 0xb6c060828e8a13) (w 0x30600286b90ce6 0xe4e28883931549 0x1dce58b801504a9 0xfee1fd8bbb003e)) (q (w 0x22fa1a6c34d1649 0x17bc48b84390c4e 0x2fbc47b46278c1e 0x1e54307891f021e) (w 0x219c239862701ba 0x185a313c8bd101a 0x1cc1b9461786ae 0x2ecc19988e68f3f)))) (q (q (q (w 0x230e09884928f83 0x23de08a81170e8d 0x60c4ec890904ed 0x117a13bc62711fe) (w 0x241c2558a7911ee 0x472313c465082e 0x13860ac84e115b6 0x1382484c0dd1235)) (q (w 0x3f43ca874706a6 0x189c4448909101a 0x10cc19984650306 0x219c5fd804301ba) (w 0x15341ec84568c4f 0xf6422c491f8c16 0x33640da497987aa 0x182c1ab89f493b3))) (q (q (w 0x228c643898893eb 0x225c20b81831206 0x119402388f70642 0x11e13b88670c4e) (w 0x189e20b80430875 0x222457284e10f29 0x22fc5d58c4b14d6 0x1f4c313843b01ba)) (q (w 0x11944338047082e 0xe8454b404790ce 0x189e20d8b2689c3 0x2b0c0ab800701f5) (w 0x31dc00081e70242 0x309c35c86970d5e 0xa3c16f82db0522 0x106c21d4007821e))))))) (q (q (q (q (q (q (w 0x4345ab823c81f7 0x1b0435c867b0d8e 0x4361838301041e 0x21e434bc109117d) (w 0x11e13b8867008e 0x273213bccc1051d 0x3f421c49cd86a2 0xd2c00a4a358836)) (q (w 0x262c0434a7595ca 0x182c24689010f4a 0x147c28a8bbf1832 0x273a246c8410faa) (w 0x247c1e7806b01aa 0x14544f889c112f2 0xd44236860516c6 0xe141e7834c81ab))) (q (q (w 0x20221a6c54d1382 0x16fc3da848d161a 0x16fc549851e923f 0xf341d58c5292f3) (w 0xce43ad498b890e 0x1d6e2558c528673 0x17b4483833312a5 0x190440549538bde)) (q (w 0x2c1430989ee939f 0x27c637486eb0d7e 0x29e617085dd0c69 0x2a5e3d18aab1835) (w 0x2a5a552cb6b0d79 0x20cc53c82e11262 0x2c40187f51002 0x203432a8807123e)))) (q (q (q (w 0x29e64058423139e 0x314c3d98b2b0ead 0x2c742728115106e 0x17e422b845d125a) (w 0x29e41a880d5069a 0x273c406879d05c2 0x1954403846d0c0a 0x275c40584230f6a)) (q (w 0x35432c87f281ab 0x195c3fe40d59016 0x117206ac80b01aa 0x2f6c54c84e514ea) (w 0x2e043d2434d882e 0x24b458e811507a2 0x105c302879d069a 0x35447987f91016))) (q (q (w 0x195c40540d58c1a 0x117632a880a869b 0x20cc32c81bd0fe5 0x6841a687fd08ba) (w 0x203440580d50ff6 0x8bc53240d5939e 0x2cd41808aa7046a 0x6f600781008343)) (q (w 0x2dca1a6c4091379 0x11762bb8a2103da 0xcfc1a888d11001 0x1ed64f88a148f67) (w 0x1de23fdc1630ead 0xcb462948f382b2 0x105c4fa89cd13ee 0x24483875a937b))))) (q (q (q (q (w 0x105c4de8cf90866 0x2944629475b88c6 0x116c24585fe937b 0x185a066c0c9019a) (w 0x160c624448b8c16 0xd444c5836a8b07 0x30f421946179526 0x10143ab877902ba)) (q (w 0x58c091498b87be 0xdd403980850eae 0xccc5fd80dd1316 0x10cc30b851f0faa) (w 0x58c09046178666 0x2bec03980850eae 0x262e20b8903020a 0xff41e684e518a5))) (q (q (w 0x33e43ea8a931316 0xf3623286171082 0x25e44fa84d51379 0x1d6c403851f1082) (w 0x105c1e687fd08c6 0x118e5c188de879b 0x10fa28fc22b0bb5 0x58c61e436786ce)) (q (w 0xfd41fc87fd0eae 0x2e143bc461787be 0xf7c30b8cb10ffa 0x275c2824617892a) (w 0x185c405475b87be 0x2c401681228c2f 0x105c22b402d80ee 0x6da058c60508ce)))) (q (q (q (w 0x55c55741b78b26 0x21063bc880312f6 0x14124bccaa31675 0x131c521498b934e) (w 0x196c3fe849d1342 0x1fe44bd87ff1006 0x12343bc8157079a 0x26f606a88091742)) (q (w 0x20245d086430919 0x26f440649cf81aa 0x19743f949bd939e 0x2e8424689bd139f) (w 0x12324dec0d51012 0x3544048ba10cba 0x1d5c0b3898a93eb 0x27d43f983df080a))) (q (q (w 0x1fe4246865b0ffa 0x3544048ba1079a 0x29e62ef881e94a3 0x1fe43bc897b0ce2) (w 0x1fcc32d87fd079a 0x1644321880d13ea 0x26f42c08a510bb6 0x3544048ba1091a)) (q (w 0x13942758c52937b 0x59e0b3830494a3 0xb84551c6431019 0x4543d2416782ce) (w 0xf3448f8c408f4b 0x59c06a88091742 0x8ac3ea82510eae 0x12344fa87f3137a)))))) (q (q (q (q (q (w 0xf3606a88091742 0x2e84219800907a1 0x59a246c0d51012 0x1d5c32e87f30456) (w 0x16fc620416784a2 0x25aa0b3c7d502ce 0x1ff248fc5e30a1e 0x33ac4b5c65b13ae)) (q (w 0x12343fc865b0ffa 0x27d6019895a937b 0x29e421384290732 0xf7c27985db0b22) (w 0x256a53cc4c71006 0x262a440c4251102 0x20344de8a6114f2 0x160428c896b0c86))) (q (q (w 0x1fe40b3865b0ffa 0x2e120b3c9cf091a 0x58c4c5448d893a 0x16440ba883292b7) (w 0x1fe4246877892d7 0x3544048ba10866 0x262e32f87fc891b 0x1fcc1ef8617091a)) (q (w 0x298411b895e891b 0x58c2e685c90f46 0x14641e687f507da 0x2e840b3896b100e) (w 0x2b3a11bc0d51012 0x14ac2968115022e 0x17ac2f985f508c2 0x4144df46178c52)))) (q (q (q (w 0x23bc115814f0176 0x185c2b985890b96 0x29440b5809d013e 0x3544048ba10f3a) (w 0x203411b875712d6 0x59c40383bb0c8e 0x1fcc32f87fd079a 0x20245d084330ff2)) (q (w 0x19a24dec48d01aa 0x18e45a08115022e 0x23bc27b822b029e 0x15cc2c485c90b96) (w 0x27c528809d0c2e 0x8dc3ab89bd02a6 0xeec323880d12d6 0x12343ce8c5314ea))) (q (q (w 0x197c3fe8167100e 0x2e8421983cd0ff2 0x27e3f980d51012 0x2440d18085125d) (w 0x203416485930a86 0x18a440081ff0326 0x145429986470082 0xcbc1dc85f30a1e)) (q (w 0x59c403858712c2 0x26c05c4041879a 0x1e74518824502d6 0x4cc66440918fe6) (w 0x29440b58933006e 0x16244b585cb0456 0x191c314880d0ae6 0x59c403879d0122))))) (q (q (q (q (w 0x2e8420e87f3079a 0xde30d80d51012 0xdc3ab83ed12b5 0x197c3fe8041013e) (w 0x20245d084330ff2 0x1fcc0b3880701aa 0x12545c24037891a 0x109a020c0370ef2)) (q (w 0x2702048c67113ea 0x27e30583510a2a 0x27544b58a151002 0x20245d084410c8e) (w 0xe340b383cd01aa 0x200c23b86bf0dd2 0x23cc2f189a10fea 0x1041f383e10122))) (q (q (w 0x11dc25787790ff2 0x12543f985191006 0x1060b38807006e 0x143c28a87b51001) (w 0x1fd421184b912c2 0x13c41e684411006 0x3544048ba112d6 0x59c40383e107ce)) (q (w 0xccc53a836a8123 0x2e1205cc46517b6 0x2e43fc84950122 0x354404879d1742) (w 0x1f408a82548123 0x2e841b98b2308b2 0x1de2099c0d51012 0x27d421440918122)))) (q (q (q (w 0x2444c241ff884e 0xdc24687f30082 0x7fa01bc7f31316 0x2a5c5f385e309e6) (w 0x2b2c31980418f46 0x2465308a970bba 0x1bcc47d89990ef1 0x14544e083bb0e2a)) (q (w 0x244400860b06a2 0x200c3fa862b14c2 0xf343d185190882 0x59c403803702ca) (w 0x11a43fe84650ff2 0x24606a88091742 0x34c2218bbf04a9 0x107458f85ff00d6))) (q (q (w 0x154c2d8896118a6 0x201c1a881750a2a 0x20245d0860902ce 0x17fa069c61901aa) (w 0x247c20e849304d2 0x2e0c30c860918a6 0x7fe06a88091742 0x8de3bc849d1081)) (q (w 0x150c0ff82458776 0x1fe40b287a30346 0xf3423487fd08ca 0x20040b38807006e) (w 0x20245d0896101a6 0x7fe048880d01aa 0x14f4644810b0521 0x220454b842b0bca))))))))) (q (q (q (q (q (q (q (q (w 0x9a63d1849714aa 0x38c42f89b114f9 0x9a455784270066 0x91462942698f46) (w 0x1fe40b287a3163e 0x201c23487fd08ca 0x244406896102ce 0x3544048ba1006e)) (q (w 0x6a40718680848b 0x304c013811d0242 0x1fe43fa8245020a 0x1864601816508ca) (w 0xf345d084690ffa 0x20040b38807006e 0x2024048880d01a6 0xf43ea40e381aa))) (q (q (w 0x172c06b822b12e2 0x17fc48f85730926 0x113c53a85410a56 0xcfc1a5835306c2) (w 0x25845c181ff01c6 0xf3423287f90f3a 0x2e843048167100e 0x203406988010c32)) (q (w 0xf606a88090122 0x2a5c555840d04d1 0x200c3fa850f0a82 0x11943fc85190882) (w 0x2e8423487fd02ca 0x59c4038037079a 0x24440680d31002 0xf601e80d51012)))) (q (q (q (w 0x8da048c49713a9 0x16440ba88010b2a 0x1fe40b287a3007a 0x2e8423484650ffa) (w 0x20240b38807006e 0x1e8c048403d81aa 0x17143fc85030a0a 0xb6431183050866)) (q (w 0x1fd42c38b830c7e 0x165430484411006 0x203430c86450ffa 0x16440ba880112d6) (w 0x59c40380371742 0x18a2048c0d51012 0x12f424a863f1736 0x35e30c85030a0a))) (q (q (w 0x291431f84951351 0xc1c18282b105b2 0xbe404880d70b8a 0x19143fe86190c12) (w 0x2e842c8896b101a 0x20240b38807006e 0x19143fe89d701aa 0xdc5d0896b101a)) (q (w 0x24606a880902ce 0x105c21988cb07a1 0xf406a88091742 0x14141f0804081af) (w 0x11dc3bc815f1342 0x2e8422088030fea 0x35c3fc80910a32 0x20040b38807006e))))) (q (q (q (q (w 0xf3406a880901a6 0xf844204041892a 0xe5c3bc815f0a0a 0x1fe424a804118a6) (w 0x59c403803701ae 0x3544048ba11196 0xa9431f4041807a 0x57c4d08205097a)) (q (w 0xffc31487790772 0x182417c8587065e 0x35c3fc86191742 0x38e06a8809006e) (w 0xcfc2a085e5051d 0x18fc22b810505b2 0x1040718b8308c6 0x2e843048091007a))) (q (q (w 0xdc30c8c030eae 0x34c4008167100e 0x38e1e680d51012 0x314c53a83f90265) (w 0x1d5c01e879d1706 0x201c01b86191806 0x38c20e83cd02ce 0x258406a88091742)) (q (w 0x1fe2071c0e30bf2 0x102421480d712f6 0x35c3fc84950082 0x1d5c04287d48083) (w 0x201c01b86191806 0xdd2099c3cd02ce 0xc843ad8133007a 0xdc06b87f9084e)))) (q (q (q (w 0x7fe19f85408267 0x81620485e308ae 0x2e0c10289a70265 0x24430480d31002) (w 0x20245d083cd007a 0x35e06b87f901aa 0x161c2dd8c170c51 0x38c02080d7070a)) (q (w 0x59c01b861905f2 0x154a020caf301a6 0x182c1a88515044a 0x1162069c5b70b7a) (w 0xb840db40d797b2 0x35c19f83511002 0x10440681bb097a 0x201c01b803d0122))) (q (q (w 0x3544048ba102ce 0x35c5d04037879a 0x8da01ec0d51012 0x1fe426381650f46) (w 0xf423484650ffa 0x12f406a88091742 0xdc3ff8ba10f66 0x2e8201ec0d51012)) (q (w 0x10601b87ff0f66 0x313a01ec03d0375 0x20cc1a8859118de 0x16fc1708ba1007a) (w 0x682048c0d51012 0x13040b2868b0346 0x11a42fc87fd0aae 0x200c3fa845908c2)))))) (q (q (q (q (q (w 0xd4430585990b22 0xb845d0803d1066 0x12f406a88090b7e 0x31bc14940918122) (w 0x16441708091020a 0x16fc01e883306a2 0xf606a88091742 0x19143fe897b1719)) (q (w 0x20342768a930ff2 0x20245d08105007a 0x304341409181aa 0x14c34080790186) (w 0x1fd408e8121004e 0x1ffc28881051006 0x35440480911002 0x8bc11a8037079a))) (q (q (w 0x59457940798472 0xf440680790183 0x1b045388a6480f3 0x47402982970dba) (w 0x30418283070726 0x244400851100f2 0xf3440187f5020a 0x35440480370ffe)) (q (w 0x200203cc03d101a 0x143c2888591174e 0x2462bb86dd0b96 0x29940b9856d046d) (w 0x1e8c40187f50d86 0x17341f082368187 0x1fe43d180c3043a 0x1ff4048829715a6)))) (q (q (q (w 0x1e418383050c8a 0xdc3ff803d101a 0x3544048ba1079a 0x1fe425e8a9881af) (w 0x1b0c53280c302e6 0x24406b88010726 0xc1c14b86450ffa 0x1ffc40187f5060a)) (q (w 0x203403c8ba10c12 0x20241e68037007a 0x2f6c231409181aa 0x20245d0841708ca) (w 0x25440e240c381aa 0x151447881a30b86 0xcfc1a888010a22 0x1ffc1e68b8308c2))) (q (q (w 0xf44068609006e 0x1e406a88091742 0x1d5c3ea80850456 0x2aac11b40d78472) (w 0x30c3fc87ff0a22 0xdc01e880d00f2 0x18f45d340e3879a 0xd441b78461080e)) (q (w 0x38c57941338c12 0xffc099880102cf 0x1e45d080d7072e 0x354404803d101a) (w 0x8e43ab87d5010a 0x203206bc2b10122 0x4ce1cb803d02ce 0x132c1b783310639))))) (q (q (q (q (w 0xffc099880106a2 0x1d5c3ea80850f3a 0x35c20f80910472 0x24606a88091742) (w 0x1e8c0718a2d1001 0x244629845f0ffa 0x2e8406b85f9083a 0x203403c80c30ff2)) (q (w 0x24606a8809007a 0x1ff406bc409133d 0x1644478880081c7 0x118431f833f06a2) (w 0xb6432280e309da 0x1ffc1e680910602 0x20245d08609006e 0x30c3fc861901aa))) (q (q (w 0x30401e880d00f2 0x1fe201ec03d101a 0x20245d0841701ae 0xf43f9898b01aa) (w 0xf432f87f280f3 0x3065308a968123 0x1ff2061cceb0ff1 0xa3206bc09111e6)) (q (w 0x38e1988b2b0ff6 0x1fcc32380411019 0x10606a8809007a 0x20044f785df133d) (w 0x2e8422c8903097a 0x2443fe804100f2 0xf43f98647101a 0x31a099c0d51012)))) (q (q (q (w 0x2d9c34e8ae70256 0x56459e837d098e 0x17414387b50d82 0x293c5ca80c1193a) (w 0x234422e8c1315ae 0x1fd440088330a22 0x1042df84411006 0x1ffc1e680910ffa)) (q (w 0x1fcc323880d006e 0x9540118105007a 0x2e840998117022a 0x2942063c0d51012) (w 0x31c305845701c6 0x4cc08b811504aa 0x1ff402080791742 0x31e06a88090122))) (q (q (w 0xeec071c3d11701 0x144452787b504aa 0x243c4008833022a 0x2f6c5288a9308b2) (w 0x203402080c70ff2 0x110440187f50c8e 0xdc3ff83cd1742 0x1e401e87f30b7e)) (q (w 0x35440480910ffa 0x2e9430a8bf28083 0xf844c081630b9a 0x150c52787b50182) (w 0x191c406883308ba 0x16fc22088030fea 0x11943fc803d0fe6 0x1ff440085111742))))))) (q (q (q (q (q (q (w 0xdc3ff83cd0122 0xf602080d51012 0x10425e84650185 0x20245d080910ffa) (w 0x2443fe88f301aa 0x35c4bd811c8123 0x1e40488461020a 0x182c02084650ff2)) (q (w 0x3544048ba1007a 0x20245d0803d06a2 0x106620803d81aa 0x341a03cc0451265) (w 0x29d2048c04102ba 0x105c5ed843700f2 0x2e841a9879d0ff2 0x2aba03cc0d51012))) (q (q (w 0x200c06e8079093a 0x2aba060c0410ef2 0x1fe424e80c392f6 0x200c0608a67018f) (w 0x20245d080410ef2 0x30c3fc40c181aa 0x30e401849507a2 0x30c0608465018d)) (q (w 0x1040ae88030122 0x20042ce834b097a 0x3544048ba106a2 0xf44038aa30ef2) (w 0xdc3ff83cd11e2 0x2e841a88801067e 0x299a048c0d51012 0x1fe424a846500f2)))) (q (q (q (w 0x1040ae89a109fe 0x1e606a88091742 0x1ff43fc815d1341 0x1e452884dd17b6) (w 0x20245d087790122 0x71203cc75701aa 0x94404285db18f6 0x15142c881a30faa)) (q (w 0x144419f83cd11e2 0x20245d083511002 0x101401b87ff01aa 0x1e601e880700f2) (w 0x24601e8aa3100d 0x30622c890f0f49 0x139406040c3897a 0x35e4d28778818f))) (q (q (w 0x105c071412b8082 0x20245d0812b0ff2 0x35c3fc40e381aa 0x38c0638c5317b6) (w 0x202402080791742 0x23cc02040c781aa 0x11943fc8ceb01af 0x20240208ba1018e)) (q (w 0x2e0408040c781aa 0x1fe4098846514ce 0x12f424a849d1266 0x20245d08779083a) (w 0x38e02080c701aa 0x290a061cb230185 0x30c23287f912f6 0x200c071850507be))))) (q (q (q (q (w 0x35c26380370ffe 0x1e40208091018e 0x38e06a88091742 0x25ec095c49d1485) (w 0x314c5ed87f90ef2 0x31c26380d701c6 0x1ffc5d088030122 0x10406a8809006e)) (q (w 0x25ec0ac812a8123 0x1fe4063c8030ef2 0x1ffc5d080c308ca 0x2441fb83bb00f2) (w 0xdc020803d100e 0x302061c0d51012 0x31c3fc8465183a 0x1d5c0b184ff092a))) (q (q (w 0xeec03c87ff144e 0x201c048803707ee 0x3544048ba1007a 0x23cc1cd40378082) (w 0x184c50a86e90d7e 0x16ac31988010bba 0x200c3fa80370b22 0x20341dd83cd0882)) (q (w 0xf440380910c86 0x10406a88091742 0x20245d084eb0186 0x152201bc09101aa) (w 0x2f2a01ec47f018a 0xdc405404182ca 0x1c2c064831a806f 0x14a203cc0b115c6)))) (q (q (q (w 0x5c0de409183e6 0x10dc02284928163 0x3060f78304808b 0x5941708a9f0082) (w 0x31e0f78a9e8187 0x246a06ac0ef0a11 0x35e4e580ef0052 0xca2071c0eb0f05)) (q (w 0x1cb42bd412b8056 0xde425141338cf2 0x424414415d8952 0x271c18c4167909a) (w 0x9543a441a18a5e 0x6860d0819b0377 0x1f7a0dec1dd0f8d 0xcec29542378212))) (q (q (w 0x218c0058874848b 0x1064058843a84d3 0xa960758750851b 0xb262f986210a9d) (w 0xcc60ee87b70f8d 0xc020eec1dd19a1 0x31dc148433b8232 0x12c43fb4397851e)) (q (w 0x6040de43b98956 0x52e29a814a8303 0x2a321e6ccdf0379 0x11bc48343d181fe) (w 0x4be175812e880f 0x27320f0c16d03c1 0x158c5a642eb88d2 0x4ce2b181328887)))))) (q (q (q (q (q (w 0x254a1cac39513a1 0xb7c3e4444f88e6 0x14e2ad805288c7 0x225223fc15f0d15) (w 0x2282246c8a10ab6 0x160a251c8b70aba 0x3b463f44a9865e 0x1e4a265c00b115a)) (q (w 0xe52265c4cb0016 0xbac24589f7065e 0x2c42c448b8b7e 0x4840858c888a13) (w 0x8d454f45298246 0x20522a2c2e112c6 0x14ba2a4c8130996 0xa5c147454f866e))) (q (q (w 0x145448042998532 0x42442d45538c16 0x110c2e445578016 0x160e5ba88f88af7) (w 0x52e3c0814b0f25 0x1e4a2d8c83d0fdd 0x1a7a2dbc7a911ca 0x21da2dec4f10ab2)) (q (w 0x2e7c40545c5821e 0xa242ac88951932 0x209445088bf0d3e 0x13c43328a370c96) (w 0x171443b88650fde 0x18864ca87928c2f 0xd0c64e884d115a 0x113c44a85110b7a)))) (q (q (q (w 0x228433289fd104a 0x11c433089c3116e 0x113e2e288770c2e 0x113c238c60513f9) (w 0x16f60b08b8e889f 0x97c0628b4514b1 0x249c35186790cde 0x2624559803103ea)) (q (w 0x325440540c58a22 0x1e4c1a780eb0e8a 0x2ecc25585f91516 0x37428383391772) (w 0x21dc265886508de 0x10642558b708673 0xccc23783748a0f 0x132c432850718be))) (q (q (w 0x17140398ac28b8b 0x209219cc8770672 0x22fc3298c710c42 0x298c4f5844d0c62) (w 0x27241a185c5834e 0x22b419f8339091a 0x22ec0878535109a 0x272219cc877089e)) (q (w 0x43c42688ad0b8a 0x22ec29a848d0686 0x8e428b45c5889e 0xe3c2e4451785b6) (w 0x22fc2c982e50c2f 0x213428b88250ca6 0x97c29f86168a2f 0x213428b828f0526))))) (q (q (q (q (w 0x144445b8c9d08ee 0x317c20184010ede 0x123444a810f07be 0xd0422788bb0a6a) (w 0x1e7c09043418b8a 0x12ac26b850d02a6 0x132c432846f021e 0x22ac45f44d78682)) (q (w 0x43c28bc64f136a 0xc8406246178b8a 0x4845c4807306da 0x5dc48240c5823a) (w 0x289c45f85911826 0x554412876f0ca6 0x2a2c3c980c502ae 0x43c42688ad0962))) (q (q (w 0xd0c265886508de 0x22dc64e84d70682 0x123444a85110c2e 0x5de29a844f1176) (w 0x14340a980c50f25 0x185c45b8c9d02ee 0x11bc087884d115a 0x225428884cb10ca)) (q (w 0x22ec29a848d0686 0x33c2062c341089e 0x1cc189836d0aea 0x2b0a0bbc121004e) (w 0x15d418980290062 0xc4e28885270a46 0x27cc3b781550f25 0x22b40bb83130642)))) (q (q (q (w 0x1714265886508de 0x112420884c90682 0x1fbc29a848d021e 0x113c45d80c5097a) (w 0x145c45b40c5912a 0x31608785c5018a 0xccc2838c5f06d5 0x21942378339018a)) (q (w 0x70a062c8770996 0x5de0cb87231232 0x21409081630edd 0x14fc482431380e6) (w 0x43c3b484c50673 0x19cc4cb80268683 0xbe417486d9109a 0x112c39388048823))) (q (q (w 0x104417484130db2 0xbe40d3810f050e 0x225459688b6850f 0x202c1898c7d0ca2) (w 0x12fc261853d11b6 0x1f3c42688d914c6 0x97c45f81a7021e 0x23641478293098a)) (q (w 0x12fc14342e9821e 0xa1c2648410850f 0xd040d38343021e 0x14942708988850f) (w 0x7040cb88950a22 0x2f3c06f812100e6 0x2564405879302b2 0xa1c14a82971232)))))))) (q (q (q (q (q (w 0x43c14487cf0346 0x1042143c7ef0686 0xa4459784c504be 0xa1c609821d16ee) (w 0x1fbc1748343021e 0xba61508bc8850f 0xb6c4128313125d 0xa54148828f0346)) (q (w 0x22fa209c7ef04be 0xa3c41282e50ca6 0x104c44380c5000e 0x97c0eb81cf0512) (w 0xb940f240078882 0x21a0f2c64f117e 0x90c18981c91216 0x2a7a043c7cf052a))) (q (q (w 0x21c412816505b6 0x211c24681e5110e 0x75c0e78005000e 0x238a003c80b0fde) (w 0xaaa043c83b0bfa 0x106c33f81318262 0x7960a98306839f 0x1dc11e8a2508fd)) (q (w 0x19ec53886c50246 0x24c453b89990cf2 0xaf4085810712c6 0x59402080c3056a) (w 0x35c672424385c2 0x90c3c94295800a 0x90a155c005115a 0x16fc3354243800a)))) (q (q (q (w 0x6ac35b873f0426 0xa6c55388a715ba 0xbe430684f114ca 0x42c14a81ef0c56) (w 0x258c53b80050186 0x59402082e114b2 0x229c55242958486 0x112e2ad8ab28827)) (q (w 0x1b0226bc6bb147d 0xec4a0451795ce 0x19b22e2c5f911ce 0xb7c33c46178c32) (w 0xcae019832a8c43 0x17242e681f117e5 0x43c6188b768c47 0x47c055811c8c7b))) (q (q (w 0xafc1e08ba88157 0xe6441588c50c66 0x25cc21785df081a 0xf0624e84fb01ee) (w 0x150227dc9ed0599 0x12d457546658786 0xb3c01b4669895a 0x1d1407e882e8cd7)) (q (w 0xf440bb81cb00ca 0x1f3c0cb87231232 0x248c56a41778212 0xf463e782cd16d2) (w 0x2c641b2836301f5 0x16b404185510e8a 0x24dc1e88b9d035e 0x1f3c2468847049e))))) (q (q (q (q (w 0x4840aa876e81f7 0x2ab44978073010a 0x78c087892306c7 0x16b608487cf16d2) (w 0x8fc48c82cd1725 0xa1c18981830382 0x5dc06280fb110e 0x4243e78441021e)) (q (w 0x16b2143c1091142 0xc340e181bb04f6 0x8fc17681af126e 0x1b45ea855084f7) (w 0xf4403f807100d6 0x11bc450808704f6 0x221c4768667018a 0xbe422088bf098a))) (q (q (w 0x554469406d8212 0x2da441f80dd0ede 0x4243e78793059a 0x6c40d783d080e3) (w 0x2ddc038806c810f 0x1eec0368cf484f7 0x4740aa876f00e2 0xb345b480dd0f26)) (q (w 0x1c608487cf021e 0x9c0a983630619 0x132416c805d1762 0x213446c844d16ee) (w 0x18fa166c10f0a6a 0x181c17785b30592 0x8fc16684bd00da 0x1c40ed81e30416)))) (q (q (q (w 0x1b608487cf010e 0x2cbc0628411110d 0x304c31e80070526 0x9ac22080fb0686) (w 0x42408781a31142 0x5dc03682870416 0x1b414381a304f6 0x1b607e8ad4800f)) (q (w 0x135a038c1071679 0x127443240878066 0x18bc36182e8818b 0x42428440fb8542) (w 0x13ac2728ad082ef 0x23145b38ba883b7 0x9ee46e89ee83c7 0x2192143c659116d))) (q (w 0x2182164c8770996 0x11b416442cd8996 0x1e0c005878085d3 0xa1e331828685db) (w 0x2dda177c3590375 0x87a189c4c50682 0x85c2cf81a712ce 0x34185ce)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(3,7859182269645496197207),(4,1085493418707820751),(5,16979255381),(6,1805979735667294212),(8,1040455223477985427),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,80273342496796),(19,2147663877),(22,360305563516649477),(27,1474612),(30,2150170652589545835751205056823317),(31,66800826099900788803485832),(32,69825498456124),(34,340319257460493890709275695937201821098118),(35,139649050722388),(41,4464575992131244785671),(52,999908529421893767),(54,1135024216233648262),(56,2150190453584585924434242635489284),(60,75263823593770421912248452),(61,1004372544080191591),(67,262470492258846274375257702421),(72,3984965149812410785837),(79,9372026980363983839438),(81,436884902144081949),(82,67102983767830900373586054),(85,26939511439377),(88,12080816263),(92,76473007681313984837451938),(96,292768064733552672),(97,4685950429613471047702),(98,1135023660840230941),(99,262463238002880245957528911894),(102,609134811717862121814629720211),(104,35737684910100),(105,9372026984762030350542),(106,1769950940997263366),(107,3557031941),(108,14161494171),(109,7969876198701979140116),(113,117653515968533),(115,50583239565331),(122,454892702778236933),(125,4538376475924081524780),(132,139102516093015),(134,152464114416257645017047235912217445679108),(136,1139532216055480488),(137,626468994877572400713564594212),(146,1080990362527146012),(149,1459212463857246217),(151,1139516821147631763),(152,623989487615682899805222371475),(153,4132561619849797025836),(154,32040297616812779986280454),(157,51130847731741),(159,8855473088856117289024),(160,270233571774644229),(165,544992185599819804),(174,1567305453124878364),(179,66526292639811),(183,123706333732928),(184,17114800341),(185,1010193228122421062063626649629),(186,130857387729111),(187,1139536058171293783),(188,69825498636373),(191,1148557007630540963),(192,139103590449315),(195,3984965149814423920645),(197,1315079681447600132),(198,1315106069726666756),(206,810742502202318980),(207,139104395132992),(208,594280438199043157025853948038),(213,1324114368627269638),(217,1139540462861770813),(218,9076838540037124849798),(219,4685981958661636407358),(220,126455515504774),(221,131951194325124),(222,1966243),(231,623989487615682883861968224403),(236,1806001728584532012),(237,1026943325017047140),(238,1139537160501665897),(239,572019281995743291),(240,123709823836305),(241,2576145826152643252826559937527852),(242,88515048603696),(243,5838544903),(244,102266259734690),(245,7932757550916841644097),(252,1085498366040055973),(255,896276805966422114),(258,609133602681357481412095959123),(259,1135039063399170237),(260,131957302001805),(265,13503521126143398363185),(267,3355828239),(272,126455716831366),(275,1035950524204638342),(278,436884902143975441),(281,1248986026960004440160805156375748569702187052),(283,1139528367764471929),(289,572015433302417437),(290,8707894651365021622478),(292,1143983581094977621),(293,14905478176593689182237),(297,9999933472),(298,80273342496881),(302,139649251549247),(308,1139547059529613432),(310,31435797993673398306627605),(315,38085074315868360040349718),(316,2292174755704676234238833056808989),(317,4685981958661636603974),(323,16711688304),(324,6980034645),(326,8080646798915438805127),(330,4686017988558100111425),(332,4094124054),(334,131948576833616),(335,122105677222655502720434205),(338,29139004432392),(339,68916741679864182729662596),(340,35738289143837),(341,138546988720193),(342,1108009767241474203),(356,16913187028),(358,131955623329879),(360,15369674915),(362,122105677222655503794348064),(366,554003234286264358),(372,138555176984788),(373,1085494518890553540),(374,139102583947292),(375,1080987620056645764),(377,140200551743650),(379,4685981958661636603942),(383,270245116848013317),(385,103908211294240),(391,80273342496835),(393,572014334193705047),(395,216060880781411),(396,887298196832829572),(397,896305396087570564),(398,950348591616016516),(399,124804368744580),(402,382851053470777349),(404,1459212463857246212),(405,1459221259950268437),(408,15503483006),(412,38387195225429858958237718),(413,292768064666263573),(414,53330676514864),(416,572014334193319983),(417,6912925703),(418,1468229559387799623),(419,1468220762757849094),(420,92365486825505),(422,9076770979992178516051),(428,15101255815),(429,1837514832556367876),(430,9076838537839242788999),(431,1035945575865442438),(435,8117540287063730061449),(449,15053020595190753755202),(451,923326993851793540),(452,57181517570055),(453,932334193106534532),(455,279807395833728110513388732462),(456,986377388634980484),(457,3837386693622905561120),(458,8302016736099391078512),(459,1324114368895565830),(461,53332622811168),(468,125909249695949),(470,126450682732565),(474,8523595835),(475,138554573168781),(476,9150598491986426708088),(480,314468810091798112895806906397),(482,1080956829100482672),(485,8486475169086804394118),(486,12953395363),(494,51683154124822),(504,1139514613868953628),(509,1080987620258488526),(515,123709354033357),(517,8449626720235536687237),(521,172881721430971722681350956225606350913580),(522,14351972260597132320786),(528,11275083809),(534,9076770979996205965462),(537,125908847091925),(542,69825095983126),(545,4021840609816753848364),(547,136347495604245),(549,544994935452770372),(551,16913473761),(556,999917878962077846),(558,4686017992406457950253),(559,123709488226454),(561,35737282281494),(568,16711950551),(574,1035953269560516713),(575,279806488991789446951831347229),(581,1085494519159070935),(582,1135033565236371561),(583,572010484829118496),(584,69823350931504),(593,1135039062928728169),(595,262471399174598936929398964252),(596,132506655170765),(612,6308945939),(613,712789),(616,136347495440417),(619,262470492258846274375257702404),(621,1148541614467727558),(623,1117016417612955768),(624,4021768548371941965830),(627,950348591616016389),(637,515041393987199100681660276872),(640,1004356049392238624),(643,125909182669013),(649,213861857525859),(651,262468980437398880948345544710),(655,1085498367919390769),(660,1842018981268160520),(664,54168272163194087940543309825207550029),(668,472934592031678486),(674,38387564214342983402913814),(676,117661972824128),(677,279808000370424893023302664236),(679,125909249327237),(680,130857387475110),(681,127008962699430),(682,2150190453584585937947240675246101),(683,1139537157682937943),(688,436895897461628957),(693,11207688245),(694,508963938873499696),(695,62126769553425),(696,441403896880578610),(701,2292184663457042560691373179519020),(702,1639371844329504812),(703,1639370194458083372),(705,2150173131189781296628164591108116),(706,1085493417432424617),(710,1080994217999302828),(711,1135039063399170220),(721,990388907281769675807300927506),(722,486445941138726917),(723,13503584176538181550126),(728,92367097618516),(730,98966181159044),(731,16911966261),(732,62126769537041),(733,1080995317645164718),(734,69826572197905),(738,69218862436280206116585609),(739,9076811516241478590662),(748,32038969451239472898433028),(779,9408970017453891125440),(784,14352044306644888666156),(785,2292184664061653044444680373518352),(786,139104395182176),(787,972894630655205523),(795,414377898989232148),(798,69826438160422),(818,4058752127208774164559),(820,9335065932723589333078),(821,139101174472756),(823,1751936540138848260),(824,436895898602283028),(825,1769950938648330244),(826,1787965337157812228),(827,67626139820052),(828,1751958533056086060),(829,1823994134176776196),(830,1842008532686258180),(832,2435051291319650533380),(834,118761216049287),(835,9076798003793396162710),(836,1116958684795871317),(838,3318029),(839,4169459615997977272337),(840,3318031),(841,3350799),(842,262463238002875734110222065670),(843,1144031411797172311),(844,932341890627543176),(846,3318043),(848,3318049),(850,3219749),(851,3252517),(853,3350821),(854,3186983),(856,3252519),(857,3285287),(859,3350823),(860,1769972931565568044),(862,1783483730447679532),(864,1819512527466643500),(865,1842030525603495980),(870,3350833),(872,3219773),(877,38085074315869460290191404),(878,468429893160902701),(879,2679109),(880,3252549),(881,3318085),(883,224307217989731),(885,3252551),(886,3318087),(888,14794766178158820032578),(889,14942340130748496445506),(890,14610298737421724516418),(891,14942268070955837972498),(892,14647120165776485146642),(893,9335016377178527531072),(894,1139547053220429888),(895,38387859393796452441759781),(897,3318097),(899,200118431785009),(900,15052948535398095282194),(902,11274985493),(903,1837537925454839866),(904,2150192940044241205894887984447516),(907,3318109),(909,3763563672035219521540),(912,3318111),(916,3187055),(917,3219821),(919,80273342496875),(920,3285357),(923,92368775725188),(925,3006759),(926,1026900988382969956),(928,954843394345042004),(929,864771401797632064),(930,138548264091780),(931,1143994578694602878),(933,963850593599782998),(934,1035908187637710950),(936,15944260919304),(937,657604719426961424),(942,9335065928322052685958),(948,572014334193623110),(953,8855419053362740609158),(954,999917329072046103),(959,1008886589873487968),(966,508963937866588197),(971,1008885487810912285),(973,1139534415213011092),(977,508960089911697440),(979,1013431426489106595),(982,38387859393796452441923629),(984,572010485164728352),(986,1416251146015577968656245512340924377781076034),(988,572010485164728385),(990,1085493419378909320),(991,46733808074805),(992,69218973125743050730143876),(993,2150098844208105591415719610859524),(994,544996034964398118),(998,222855202075917003446466691076),(1000,16711999703),(1005,15053034108739421585474),(1012,14462814842529937571886),(1019,1117012568181407864),(1032,292763116058705949),(1039,69827176546369),(1045,4026966036),(1047,1031423831812767891),(1050,9335137994715808047252),(1051,508960088569397265),(1057,35735470219272),(1059,1135039062794510441),(1061,1116972980930379896),(1063,8855464092651978825812),(1065,1080990362527146085),(1080,9335169515514951745656),(1095,92365487054933),(1101,132505782591621),(1107,69826370871355),(1111,436899746557763616),(1113,314468808874173379247851479068),(1120,1139532216055480348),(1121,9224371956933029675155),(1122,69825297276990),(1123,46733271146546),(1124,5704745013),(1125,1148536666665402575),(1126,46732801212438),(1127,30225580658762184805892100),(1128,572019281996062790),(1129,5838733332),(1130,572024230469492798),(1131,139102583545977),(1133,4161183766),(1135,9408839395470833500310),(1136,972894631594459269),(1137,972894631594729605),(1140,1108018014988288207),(1141,16710893632),(1143,106115691282594),(1146,977386680309416000),(1147,1144032512986611838),(1148,262472306053458114634320543810),(1150,4464621033075656753200),(1151,8456699968),(1153,1040450275608510614),(1154,572017632124526614),(1156,9999654948),(1158,32038895677780574146494492),(1159,122060287959175),(1160,69827176415297),(1161,9408924972110560551062),(1162,124809201172684),(1163,135802303979668),(1165,3557064724),(1166,1062975420302393508),(1168,262470492037476332793191841836),(1169,117110606307475),(1170,968383332164452484),(1172,572019281996005438),(1173,3689646076509055803396),(1174,1108004270019068039),(1176,69825498669118),(1178,46733808001044),(1180,8523287566048020906046),(1181,56631157776391),(1182,9335065929974743187652),(1183,69823350849574),(1184,125909249728676),(1185,16712122581),(1186,1108009217821393103),(1187,16711999701),(1188,69825297129494),(1189,1013430876867526816),(1190,544994935452770340),(1191,32039670540121858879045636),(1194,9298240007366002417800),(1195,1139514621721690274),(1196,4026966052),(1198,1842008535035191302),(1199,32946918338680239438708780),(1200,139103590695117),(1201,69823350833184),(1202,9335160511064274591891),(1203,57181517258799),(1204,4161183782),(1206,69823350874150),(1207,54431530385428),(1208,5132058759699407531524040141357188),(1209,436895898602479645),(1210,138553499295951),(1211,69825498636358),(1212,468430992672440327),(1214,114905475416096),(1215,62128917282833),(1217,81919790981188),(1219,5704687652),(1220,468430992873914404),(1222,131948912222229),(1223,46732801359908),(1224,1139536611954204808),(1225,12885696545),(1226,279806487847978706796485459974),(1229,5839142982),(1230,12818104342),(1232,436900846605959197),(1233,53332622934045),(1234,53332622876701),(1236,122602056810528),(1237,9076798002144061571207),(1238,9408965512754617868478),(1239,1148553160883396798),(1241,139102583947432),(1242,16175079488),(1243,864744461010903104),(1244,3557081110),(1245,69824558932006),(1248,76775866424604137023455430),(1249,16711999704),(1250,756658069417115701),(1257,999887088206897294),(1258,311992929939422362203222278210),(1260,9076838540037124849815),(1261,1002768005627685544232784904196),(1262,9335034403677772824780),(1263,508960089374457885),(1264,788222854663643272),(1265,125909249327213),(1266,972895731307806868),(1267,1035953269896061033),(1268,16711868629),(1271,572024230469492830),(1272,6632662411320140293001569326694466),(1275,127008694296791),(1276,14905446626656480772125),(1277,495453140528439334),(1279,7181320242),(1280,508966138500735047),(1281,1076480171736342663),(1282,69219194500201977594020004),(1283,5435913577717680563731221985837072),(1284,572019281391763503),(1285,1108012517093875847),(1286,124807187701924),(1287,32989308690452),(1288,136348636741648),(1289,124806717800596),(1290,98531513050719486512644174),(1291,1080990369707925609),(1292,8302021240249378193558),(1293,9408852906269715513494),(1294,1040450275138142343),(1295,9408852906269715611798),(1296,4686017992406793510960),(1297,1116972981131706488),(1298,572019281593229374),(1300,1139543212245418148),(1301,14228299911),(1303,132506520928461),(1305,131948576833584),(1306,990910679572979859),(1307,16711999713),(1308,118211795779732),(1309,6493974569610130817105),(1310,103366241173637),(1312,53332018757661),(1313,32040260876468462656159764),(1314,626472622134718654160500687036),(1315,218257487486980),(1316,123314603042287727034376258),(1317,69826371133531),(1318,8275537589216073184804686313168962),(1319,4169459613798752854093),(1321,968371786755506323),(1322,123314344747336099095494722),(1323,5838979091),(1324,507923),(1325,81919321194564),(1326,53332421550148),(1327,572010485097168925),(1328,572010485097603104),(1329,5839044670),(1330,32038784983802034472189980),(1331,120960709206164),(1332,1139548160517439581),(1333,1139529467276443853),(1334,77078356169944826304176248),(1335,1117015317564457080),(1336,1823994134915096582),(1337,454892702778163205),(1338,981902929958592674),(1339,8523227183),(1341,1067415241476603984),(1343,62129588469840),(1344,4169450606599095320655),(1345,53881573187643),(1346,9408965508355497582782),(1347,1117010915222388856),(1348,69827176046639),(1351,33853944744784538091667500),(1352,1315079681447600149),(1353,127008492937429),(1354,572013234078015492),(1356,1108007568553975958),(1357,58830852235300),(1358,1139542110049312935),(1359,32038969482773466383122454),(1360,1004420927289540672),(1362,18279035134983241956655650267629731884),(1363,4094124070),(1364,262473817100029646078455365636),(1365,3837386691975785865248),(1367,32039928803546090067722260),(1368,138553432137854),(1370,21441953300487),(1371,98967322140813),(1372,8523702366),(1373,69825297129531),(1374,1035920834034729094),(1376,8456634432),(1377,5838635016),(1378,1148550411634622679),(1379,1144046262788169905),(1380,1085476375001964680),(1381,572024229395554336),(1382,4501496501875354517541),(1385,127008023158934),(1388,972895727079120967),(1391,58830852235332),(1392,69826370846779),(1395,1824004582758588422),(1396,1148550411634647206),(1397,981902380337037398),(1398,954809304853487669),(1399,9408947493957323702462),(1400,7969952820926124441736),(1402,1139540462862303419),(1403,74961370777932934717407352),(1404,131400163344478),(1405,1040450275608494216),(1406,1117025213370474616),(1407,14905446628856040955950),(1408,53332488609824),(1409,122408425186410819356295234),(1410,119688342092277903713206338),(1411,12913288357382778961998),(1412,1004420928631717972),(1413,1121517267924459668),(1414,2040023),(1415,7423673909982550660257605573017646),(1416,436895898266763281),(1417,846776247426293908),(1418,8523395679381877997718),(1419,1080983771162443888),(1421,118211795656837),(1422,1108004270019068111),(1424,15436906723),(1425,118761216065669),(1428,130857387614374),(1430,18777455061154226417482989511427604516),(1432,7969952820925654245509),(1433,549493036985049138),(1434,53330676531248),(1435,1468220762757849127),(1436,56629211316271),(1438,2150190453584585924434242635448324),(1439,468430992672694351),(1440,7674638256168252850309),(1441,35738154803217),(1443,4169459613797343174701),(1444,55531511914501),(1445,436900846606229533),(1447,1080989266169765993),(1448,4169450606599229415441),(1449,1139537711398051893),(1451,17593662578695),(1452,1139533859148005463),(1453,1080990365681393769),(1454,9335178527112722612397),(1455,129757876101284),(1456,959366237707739270),(1458,56080931921940),(1462,7305793433489248059424),(1463,7121298999747663904913),(1466,52232909922324),(1467,6308945958),(1468,15503482966),(1469,5704802357),(1470,1144046262788145329),(1471,69823350849558),(1472,990910679573217413),(1475,127002116628567),(1476,29139205857302),(1477,53329870954518),(1478,53330676203540),(1482,8523726907),(1483,127002116546625),(1484,140203236540623),(1487,69823350874134),(1489,53332421533776),(1490,508963937866604583),(1491,130857387704535),(1493,1139534415213011140),(1494,1008859098793910325),(1495,14227628085),(1496,30830043577577798159613956),(1497,1031443076219551892),(1498,1040450275608395912),(1500,1031443076219043987),(1502,1139543212379906212),(1504,127008962683044),(1505,129757741752484),(1506,628947897750357090497287733383),(1507,131948911960085),(1509,69823350931488),(1510,4362510365),(1511,53332152655892),(1512,9076798001593970114695),(1513,1139543212245663908),(1515,69826370871318),(1517,139102651064525),(1518,62128917299217),(1519,118761685901447),(1524,14757823148216879308818),(1525,9194176532),(1526,999917878961578119),(1527,35736074240020),(1528,14905478176593689411616),(1530,116010624778388),(1531,69826370846742),(1532,1324114368627269641),(1533,125908511531156),(1535,46733271195701),(1536,1139543211909054528),(1537,76473781971626089083576337),(1539,7896165820435117408342),(1540,262463237744553761983627837444),(1541,1747451633954234372),(1542,572017631654699070),(1543,1008926177124515936),(1544,47830500802579),(1546,14227513365),(1551,139104394936384),(1552,5838979125),(1553,15089914069593136472110),(1554,292763115857379348),(1555,1819512527936544812),(1556,1144053406526062688),(1557,135802303979653),(1558,46732801130504),(1559,107761266991175),(1561,140204711870528),(1563,8449599694789077630998),(1564,53332488618001),(1567,136347495702561),(1569,4169459613796068098093),(1570,69825498636353),(1571,2150170653798360943369593620054020),(1573,1139531116745236676),(1574,135802303979684),(1575,69825297104934),(1579,123709689569413),(1582,311994441502579288907440308268),(1585,88514981232656),(1586,139646433140757),(1587,119860593524904),(1588,140204645818480),(1589,123151745458197),(1592,17114603632),(1593,436899197472735261),(1594,62126769430560),(1596,3136252770842604445716),(1598,8449478080004202184840),(1602,4685981960860726591535),(1603,9371981942711529709673),(1604,1842018981268070406),(1605,572024230469156911),(1606,1315106072478261252),(1608,53330676531260),(1609,123151745294369),(1610,125909249466501),(1611,76171182104325591295041700),(1613,495453140528414767),(1614,508963939410526255),(1615,4169459613797410512944),(1616,572024227046481959),(1617,2435145868011806728196),(1618,508966138500735024),(1619,382851049645481989),(1620,30830043577577798159638532),(1622,132506520756388),(1625,4685981960860726730799),(1627,135805055565988),(1628,11207589910),(1629,797199263834374224),(1630,2576145827664243249198766473297964),(1631,3726688205987186515988),(1634,2150190453584585906418744278794244),(1635,88255274473445787856699396),(1637,32038895677780574146437148),(1638,32038895686789422668619804),(1642,262472608211103519599786893318),(1643,132506654990502),(1645,8855464099249048592480),(1646,436900846203306001),(1649,47832312840221),(1650,2150098845719558045365482201071620),(1652,53332152852509),(1654,140203236384913),(1655,10939441173),(1659,9334867748498441519252),(1663,29139205857288),(1666,126450683093025),(1667,436891497200328721),(1668,18611342099260499994968268330653261830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ca1b1cbc71235 0x291a1e8c259178e 0x5645c5841181ae 0x1e3c15b86bd089b) (w 0xf440f9865f1106 0x2114452834106c6 0x472284c89d04b2 0x7cc0ac80d71256)) (q (w 0x29dc10f45ad84de 0x85c2cf81a70cc7 0x14dc5ca467f85ce 0x16b433f8ccb154e) (w 0x2114452836307a2 0x2c430453784b2 0x197c44145ad8212 0x22dc28488530a6e))) (q (q (w 0x227445a82f91172 0x191c45b4509850e 0x22da284c5090a6f 0x85466546838cbe) (w 0xa3e148828f0532 0x1b4c58283b50585 0xe7c01a828f148e 0x9644b9842b0852)) (q (w 0xa3a14cc1f304de 0x23121cfc11d02b2 0x12f41da83c11166 0x218414c840908c2) (w 0xd441cf810515a6 0xf44439826f0c16 0x21144528b5306c6 0xbe445b825904d6)))) (q (q (q (w 0x14dc45c86831106 0x2ed450b42998a12 0xa4410a8cc486c7 0x22da1cfc25911b6) (w 0xf4643983c18b5a 0x117a1e0c3c11169 0xd3c1b54509822a 0xa1c1e888b4869f)) (q (w 0x2c5c5ed88b687a3 0x6ec48784eb09ca 0x73a29bc0371636 0x3f44918115059e) (w 0x290a0e7c0370a6e 0x227450b85111556 0x20bc08a88911206 0x5644c688a5083e))) (q (q (w 0x6ea29bc78f093a 0x31f41428195054e 0xb3c45b42a7837a 0x14dc1e282a7059f) (w 0xd3427e42a790c2 0x1a0455483e30ce2 0x48c08281070216 0x40c0118c2b023a)) (q (w 0xd3606e8159093a 0xeec59f85010149 0x29c1a68a430196 0xd8c3408891113a) (w 0xc840158c7d1206 0x42c03984090bc6 0x48c3388a41020e 0x211445281bd023a))))) (q (q (q (q (w 0x12740ac8a2b01ba 0xb3c3f582a70f1e 0x73c4308883006e 0x22d414c868307a2) (w 0x56408e8105050e 0x1fac15380dd0f1e 0xa6401b83d1039e 0xa1c45a86831106)) (q (w 0x10341cc8c46814b 0x1414083810b00ee 0x48c3388a411342 0x218424e80ed023a) (w 0x1e3c0b5876b039e 0x211445280a502a6 0x1a0c44183d10532 0xe640858c46814b))) (q (q (w 0x48c207840d0056 0x29044d0811d0a0a 0x56424e80ed0ce2 0x73e1df8504814f) (w 0x1e3a14ccb011485 0x119443082a7814e 0x21143418883014a 0x219a052c3d1114a)) (q (w 0x1e02167c8790996 0xdaa1a6c7830996 0x1c3f743638632 0x1182003c8770592) (w 0xe41c543c594ea 0x13f61cd84a687a3 0x21a2280c55710d9 0x5dc435453796b2)))) (q (q (q (w 0x26241d0812a82ef 0xacc5ff412b929a 0x16b623982e88aaf 0x21a2338c44f110d) (w 0x13ac23046838016 0x26cc3f7468b86ae 0x16ac1ab85508d3f 0x16ae265887886af)) (q (w 0x250c43346bb8fa2 0xa0a301c6030d76 0xf7235dc26501fa 0x11cc43043dd897e) (w 0x270c23982c8897f 0x1afe30184410c82 0xdc42a88a0306e5 0x1c2e15c8cbc8db3))) (q (q (w 0x41438ac1a31629 0x215a391cb9f12da 0x7ac4ee46838d06 0x12cc00a801b003e) (w 0x282c50e41eb896a 0x140c23c84a68e4f 0x129e62b8b2288f3 0x1ae031806b0db1)) (q (w 0x2ec05a81fb0125 0x7c00d87728127 0x1b6630988f883f7 0x1d26409800b1029) (w 0x1f443abc4cb10d1 0x11d442b475b946e 0x270c23989c30eb6 0x1dae52c86748eb7)))))) (q (q (q (q (q (w 0x12fc32a894710c9 0x11b43ef44bf9386 0x11b443947739386 0x12fc4e1800b0caa) (w 0x1de64e1846d10ee 0x1d6c25f81790d7d 0x11b443744bf8ef2 0x11cc23688548ef3)) (q (w 0xba400587728f3b 0x27823b9c9c30846 0x131c557479f835e 0x10bc27f83230f4b) (w 0x1e7c4ab8b1301ba 0x1dcc042899110d6 0x180c17088370ec2 0x1de42df81bd0c82))) (q (q (w 0x196440a8165097e 0x108c174800b006e 0xba63ad87d11386 0x270c17486bf0f39) (w 0x12fe23988648647 0xc8c3dc865911e9 0x1834174879d097e 0x23d2174c75b1386)) (q (w 0x43c00584c51292 0x127423682ec8647 0x11cc174875b0f3a 0x183432c83231386) (w 0x180a174c75b1386 0x270c2d682e90c82 0x231c15d82ec85d3 0x2d4c40a82e904b2)))) (q (q (q (w 0x196423682e904d6 0x9ac5a9879d08e6 0x127414c42e985d2 0xba44e1429982b2) (w 0x12bc25b81fa85d3 0x12fe5e687828647 0x13946074603902a 0x124c06583188d7f)) (q (w 0x1122249c4371702 0x16b44e144498e36 0x38408e42e985d2 0x113e32b844e8e37) (w 0x1d0a3adcbcd0f01 0x18823b9c115022e 0x11421c462185b6 0xd7a3bcc61b095e))) (q (q (w 0x10843f0406980d2 0x1e7626289a28843 0x1a7a3cfc6590fdd 0x1c3408e47a98846) (w 0x1ede32387ee8f67 0x1fc23ddca3d006d 0x6a428b47b78f6e 0x22bc5574517834e)) (q (w 0x1ddc3868a41093a 0x1f741dd87c78fce 0x10823e4c6670fc2 0x2a4c4f344218cce) (w 0x10843e447d18012 0x10863cf87ed0fa2 0x1f263ef84cb0b61 0x13ac3cf87ed0842))))) (q (q (q (q (w 0x10863cf87ed0f92 0x1e7c3f682890b61 0x116408a87368fa3 0x119458d890f0e6f) (w 0x1fce05387768fab 0x1f9c3ec87d50fba 0x1f443ef84eb0696 0x1f5633387e10842)) (q (w 0x29c5c587750fb9 0x1f643ea80370eee 0x1f7c275834b0fce 0x199c3f084210fa2) (w 0x1f9c3ec87f28843 0x1f4633387e10eeb 0x186c272890f0925 0x11945ed8a6718ce))) (q (q (w 0x16c408887df082e 0x124e3ee87990fde 0x1e7c3f684210fa2 0x1f5632f87ee8843) (w 0x1e7c3f684230925 0x1f7c2328bde8927 0x108c3cf87ed0b62 0x297c22686f48fe7)) (q (w 0x1ddc01b815913be 0x124c1dd87f316c2 0x1fac3f387d914ce 0x16c43ef87b70842) (w 0x1f84211879f0fda 0x45422c444d8faa 0x2cc425e87368927 0xf7c1f6875509fe)))) (q (q (q (w 0x10843f581590a0a 0x12543ea87e108ca 0x16c43ef81110696 0x1ddc211879f0fda) (w 0x4443f987ef089a 0x10aa226c7ef089a 0xdbc190842719aa 0x12c50587e10812)) (q (w 0x27640da845f078a 0x1f743cc87e70fb2 0x14543058351089a 0xe341c283cf07b2) (w 0x2d6c0ba80d30776 0x10843cf87ed169e 0x263a2d8c7b70c56 0x3cc2f285e3197e))) (q (q (w 0x1f560798aae8e6f 0x1fce3f282e90fd9 0x2d8401b8bcd0eed 0x1fe62758c668feb) (w 0x1732132c265006d 0x21723fdc59b1512 0x14da3fec8ad0212 0x200622087ff8cbe)) (q (w 0x216c22083130ffd 0x14fc31e43138016 0x1da4189874917ae 0x2c42d810f0882) (w 0x1a0c26285388627 0xc4c2ae88610cb6 0x43c005844110b6 0xc4c5c388008627))))))) (q (q (q (q (q (q (w 0x14e45cb87488a73 0x3092189c3130882 0x47229cc15701d6 0x63c01b463d9326) (w 0x9f613e8036831f 0xda140c281006d 0xb1c01b427f84fe 0xa0e1418036858f)) (q (w 0x402142c285006d 0x3f401b410184d6 0x3fe07f803681fb 0xda0cac195006d) (w 0xb2c01b426384c6 0x65e0cb80368597 0x6720cdc19b006d 0xb4c01b419d84d6))) (q (q (w 0x1a0e4ab803685a7 0xda3a4ca0d006d 0x29b401b47699426 0x200647180368fff) (w 0xda401ca9d006d 0x313401b48059636 0x202663e8036900f 0xda405c917006d)) (q (w 0x325401b480d9322 0x20ce1358b52905f 0x16d241dccf7006d 0x28d401b45b584d6) (w 0x189e3138036907b 0x2ada41fc923006d 0x68401b484184d6 0xa36135828c8343)))) (q (q (q (w 0x1712058c26b0161 0x2fd401b45c584d6 0x1e003803690a7 0xda27dc4fb006d) (w 0x1b401b46bb8d76 0x1b613587c0806f 0x9ae193893514e5 0x1f0621585e7131d)) (q (w 0x216a42fc02b0052 0x153a440c86305d2 0x197c164454f8a2a 0x227632c88769123) (w 0x18fa0d3c1a7127d 0x21b230bc6070c2e 0x22ea455c8810016 0xfea457c44f0c8a))) (q (q (w 0x11a457d43f587ea 0xede1db891c87f7 0x66c07f80490876 0x14ba024c6271096) (w 0x1194465419b8ed2 0x16fc0fd48b3882e 0x105c2034395872a 0x231e5c085b4880f)) (q (w 0x116400e8045003d 0x2e042da810108be 0x101c20b84690bd6 0x6ec32d8036808b) (w 0x23662c98bd69197 0x11a422f8a190035 0x11434348dd86a6 0x32422f801f09aa))))) (q (q (q (q (w 0x101c2348017107a 0x1145c088ca89ab 0x13741ac841708d2 0x25c401b404589aa) (w 0x25141ac8407100a 0xde26e85c7082e 0x11401b8b810201 0x10e420b846909aa)) (q (w 0x7a01bc41708d2 0xdc25884ab0a12 0xdb45f683d0808b 0x29441043d1886a) (w 0x10ec19a82ee880f 0xfd453a84d907a2 0x105c23481bd03f6 0x11401b84b10956))) (q (q (w 0xf44470838a85df 0x1f3a1e8c34b082e 0x13641ac83d10966 0x11a401b80450802) (w 0xc6c1b143d185de 0xf4400d87a7002a 0x12c402282ef0802 0xde23480370956)) (q (w 0xb2022c5f10501 0xb611e809707d2 0x25e40a82bb0f05 0x302a177c1970a65) (w 0x8744b443638c42 0xafc2ec42198432 0x384270421d856e 0x263c292891b1312)))) (q (q (q (w 0xf4612c85110ab6 0x10d643986511029 0x1a2255c3ab0975 0x1a63f0850502a6) (w 0x12ec48a85810489 0x135661c874e848b 0x1d8a26cc2a50edd 0x1362152c785054a)) (q (w 0x12bc15284d500e6 0x100420283f7048a 0xdac03983df0756 0xa9624a833306e2) (w 0x12ec20c89091765 0xd7c5e084a90306 0xa94220810912ea 0x23043c9440589e2))) (q (q (w 0x312c12244a98012 0x26004833317b6 0x12a406dc15901b5 0x12541998bfb01ba) (w 0x38c06d87828953 0x125419984050952 0x221c259853681b7 0x142c0a4440581b6)) (q (w 0x7c1e983d70953 0xec08085b50196 0xccc2f78cb71766 0xf4e3de84b10a0e) (w 0x23a401d801f0635 0x12ce16885151782 0x2ee406580c90951 0xf5c11382d10636)))))) (q (q (q (q (q (w 0x12c41e984b306be 0xa9420287bd0a0e 0xe42e28bb28193 0x1ef406483330106) (w 0x6fc0ce40c9880a 0xdc00488868197 0x14ca064c0db0192 0xe402183750baa)) (q (w 0x22ea06dcbfb0666 0x2fec16880db00f2 0x115430788ba80f3 0xa9401b800900f2) (w 0x32445d40098192 0x7e406585da80f3 0x2bf402183d50796 0x20d42c088711066))) (q (q (w 0xa9419980791896 0x10e00480c910ea 0x10c03cca291175 0x25d2021c0c90666) (w 0xba41af844f0caa 0x2615280090086 0x1fc51787bd0975 0x2ecc41a806d0bf2)) (q (w 0x2400780b1051a 0x102c08040098666 0x10dc21f85f90836 0xd3a004c3330012) (w 0x912021c01b07ee 0xc741b584370802 0xb4418d83870716 0x1b619980090c4e)))) (q (q (q (w 0x10e02183fd0d09 0x2c641785f91001 0x2c4199804300d9 0xf7c03440438012) (w 0x122424a8507071a 0x17b44d585150d0a 0x189c16880b10722 0xccc0048437090e)) (q (w 0x722034c0430832 0x1bc03482ef0bae 0x2c41c8868500ce 0x24021862705a2) (w 0x54c0a440678666 0x1cc03180610246 0x2ecc06e806706e2 0x106421b8489090e))) (q (q (w 0xb4405880430722 0x18619980090c4e 0x1a1403085d50a55 0x189c05880430722) (w 0x2619982d10012 0x2423282370fdd 0x18629b88868087 0x18e004846f08ca)) (q (w 0x17fa033c5d11359 0x119443b406984ca 0x2282036c5810012 0x2ddc4bb89050a7e) (w 0x1b4262810f170e 0x2a52036c0630b02 0x43c5bb89770672 0x197404b406f898a))))) (q (q (q (q (w 0x3bc037409790ee 0x246c13880970163 0x2423282ef04b2 0x1b4299818300c6) (w 0x31143eb406d8666 0x119403687df089a 0x1fba031c0630012 0x17b4577406d8212)) (q (w 0x3262d784ef012f 0x119443c864310ed 0xbca065c0630012 0xccc021858505a2) (w 0x19c48a40c98192 0x17b465685330192 0x10c2c282f30be6 0x2282033c2d10666))) (q (q (w 0x145448d80eb0296 0x108c03381970306 0x22fc06581090086 0x19e065810900c6) (w 0x6a415c80d50fd1 0x2ba445688a1167a 0x9c410a82970346 0x3840778c211372)) (q (w 0x60c08480051236 0x9642118063008e 0x19c0218941032e 0x147a021c0cb021e) (w 0x342428140638b22 0x297c091848f0736 0x19e26284c902b2 0x1fb4064c07f1011)))) (q (q (q (w 0x35607e82808197 0x1fb206dc7b11179 0xbbc3f64149832e 0x10c19988bb0b02) (w 0x36a0a5c00908e6 0x22143c8864302b2 0x11cc021887508de 0x22ec24a800908ca)) (q (w 0x36e00484730086 0x22ec2c081130a55 0x2423980430666 0x36e0c180db0296) (w 0x24239804300f1 0x208a004c33301b6 0x32c425404389a2 0x106c20582d10202))) (q (q (w 0xccc21b843f0bf2 0x1e6021888508de 0x9345d98841076d 0x2d04024803f016a) (w 0x54c199800f0102 0x11bc02182f90dfa 0x274004850707ea 0x1db444280790772)) (q (w 0x2ee201fc79102aa 0x24c03e81bb13a6 0xee426f809d007e 0x5543b680790962) (w 0x11bc28383f50f22 0x30fc0a98009110a 0x1e440398cff007f 0x288c18186ba8087)))))))) (q (q (q (q (q (q (q (w 0x284404181970472 0xfc00488b50fda 0x66a024c0431046 0x20c0cb884b01fa) (w 0x10c024844d0192 0x6ea021c33305a2 0x245fd880501fa 0x1e6129843e8093)) (q (w 0x30dc218814910a5 0x10cc43a803f021e 0x21d401f833300f2 0xecc4aa40798866) (w 0x1e43f682ef101a 0x1e602180090666 0x1e4203ec34b06e1 0xfe01f807919c6))) (q (q (w 0x10cc232807d10e1 0x10e45d80430666 0x1f626285931209 0xfe021803f10e9) (w 0x1f22021c47703f5 0x13943fc4081806e 0x1f843f382428127 0x1ddc22687d70102)) (q (w 0x1fbc08888b30fe2 0x1fd2040c06d0fbe 0x2045338093121e 0x11342328a6b0fae) (w 0x1b43ef84170fde 0x7ec3bc845680db 0x29ac58e892d0126 0x119c20b87990caa)))) (q (q (q (w 0x1fbc03687ed0c0a 0x1b422787ec8103 0x27632087ee8127 0x1f7a05ac06d0fda) (w 0x1e7c3eb8081188a 0x2d43f8806d0fda 0xd1a036c0930fc2 0x28041f3808193e2)) (q (w 0x24e2ae85930b92 0x15cc31489c50cd5 0x17432f87e10126 0x27bc13d86110bbe) (w 0x1e7c3f6855d05ee 0x1b43ee87d90fce 0x18ac12e86388127 0xacc50740b58b26))) (q (q (w 0x32e58687ec8193 0x1fbc04980b50fad 0x24e03687dd0996 0x1f7406dcb4b0eed) (w 0x1b434f411180da 0x44432d87e08227 0x52604987eb0fde 0x5240a5c7d10fad)) (q (w 0x1b43ee80930fd6 0x1edc08887d68127 0x19143f741118126 0x1fc408887e10293) (w 0xb8c50440938126 0x6760f689588223 0x29c5ee8c63029d 0x313c46e82d90fc2))))) (q (q (q (q (w 0x68c0da89d9178a 0x154c1a880d307b6 0x26cc4b0860b02ea 0xbe428a87d90fce) (w 0x1b43ee87d10fd6 0x6fe3f787b70c56 0x1b43ee80db0fc1 0x24c3f281bf0fae)) (q (w 0xfd439381b481b7 0x14544fb84690916 0x36c0dac3510c16 0x24e04987e50226) (w 0x36e03687750fb9 0x1f02089c1b50fc2 0x14ac29683210306 0x9740db41b581e6))) (q (q (w 0x2e9416e41bf8c56 0xc020fcc5930ff6 0x41406140c18182 0x17d430d8a2f078a) (w 0x18a43f085eb0be6 0x10842c0865b0fae 0x12f43ec87990fce 0x6fa061c7ef0126)) (q (w 0x17d42348457067e 0x1fac3148a450bd6 0x2cdc16e41bf85f2 0x1ae431a81b70dd2) (w 0x32cc3d682fb077e 0x6fc2b98a210b92 0x110425e87e7114e 0x1fac2c982b10c1a)))) (q (q (q (w 0x17743748a14837f 0x89e57086350d72 0xb0429e805b1371 0x1ba436a8a15068e) (w 0x89c14b86b903b2 0x2a2410682dc80b7 0x2bc14587b283b3 0x151c35c86c70476)) (q (w 0x764113805b052e 0x28842e481ef077e 0x1b43ee84410fce 0x4e4486405b8b26) (w 0x126c1d0842f05ce 0x1304263895f0f46 0x197c31a87e1052e 0x15cc0fb86290c22))) (q (q (w 0x164c0df87d700b6 0x1f9c15880c30fd6 0x1f7404985190fb2 0x1fbc08987e500da) (w 0x1ba43ed853080b7 0x30e35c86c30886 0x1f8409cc16f1295 0x172411d83df07da)) (q (w 0x1ae406186c71442 0x1f742c987d9172a 0x9743f3844100da 0x18ac22087e7044e) (w 0x2e5422140c38b26 0x30c1bb83bf0b92 0x2d1c2b640c38b26 0xcac214416f877e)))))) (q (q (q (q (q (w 0x1ed437085e3084e 0x6fe2c984f3160a 0x1f844a581e50271 0x7c447e83df037e) (w 0x11043ec87e70af2 0x1b43ee859302de 0x1f841f381be83cb 0x17243d683df0272)) (q (w 0x1f643f3816f03ca 0x164c03687dd0882 0x120417386348273 0xefc510839d12be) (w 0x4e406181f903b2 0xc02061c7d90b26 0x1f5c31584f704ba 0x141209cc7eb0842))) (q (q (w 0x4e41a481bf911e 0x10843eb865b0fc2 0x146402d80c30fd6 0x1f7408987e50126) (w 0x1fba02dc7ef00da 0x18c31a40c38cb6 0xb843eb4063860a 0x18a09cc05b0b62)) (q (w 0xf7c09c83010366 0x1f841a487ef0b02 0x2d6c2d887d70186 0xd240df811300b6) (w 0x16c43eb80c30fc2 0x1b43ee805b16b6 0x29d202dc0cb0226 0xec1b883750752)))) (q (q (q (w 0xcdc20e85f90a5e 0x243c18e403b8f32 0x12f43cc841f0076 0x1c345c6403b8126) (w 0x1f5c3f786450fc2 0x237c03687dd020a 0x24c25e803b0f6e 0x73a01dc05b0fe2)) (q (w 0x1f743bb87c7093a 0x1f5c0b2806380da 0x11a43f0805b0f6e 0x1f743d480930076) (w 0x6944b4403b80da 0x16446d405b85ce 0xb84051409392d2 0x10bc1cc8aae8197))) (q (q (w 0xad453b82328227 0x32c23f8305057a 0x18ac3ec87e704ba 0x1f744d084c714be) (w 0x4e6282815f00da 0x8120d2c9830505 0x1ee2c985df00f6 0x6ce03684cb0fb9)) (q (w 0x36c0dfc65f0fc1 0x117c63341cf8fde 0x1fbc08284b5095a 0x1c340e787d717de) (w 0x1b43ee803b0eee 0x36c3f081b30fbe 0x36e32a87ee8077 0x1f8c5a785590fe5))))) (q (q (q (q (w 0x9aa0e7c7eb0076 0x7dc04840f981f2 0x76632b87ee8123 0x1f5c3f8825d1251) (w 0x79617487e50f3e 0x1f8c3f3870d1485 0x1b43ee849d0076 0x1ddc3cf87d702be)) (q (w 0x1f843f581e5098e 0x36c0ec809d0fe2 0x1f740318b4a813b 0x18e3bb815f00da) (w 0x36e036814b0fb9 0x1f840af849d0271 0x36c03687dd0186 0x190c3f740c38eee))) (q (q (w 0x104a061c0c30fe2 0xe4c46885930786 0x1f9c28880b508ba 0x1fac0d9803b0fc6) (w 0x2743f680c3039e 0x102448187e4813b 0x2fbc214809d020a 0x1b43ee870d02ae)) (q (w 0x18c3f084690eee 0x1fc205ac1b30fbe 0x18c3f080b50292 0x56c04e87e4816b) (w 0x100c1fa875513ee 0x1ddc3f786450fe2 0x1f7c06180630fc2 0x1c345f740c38366)))) (q (q (q (w 0x1f941a88459020a 0x11a42868153013a 0x1f743f786450fe2 0x2d424a877700da) (w 0x6cc3ef80630fc2 0x6cc3ef84dd0186 0x7aa031c0630fc2 0xa640df409d895a)) (q (w 0x18c3eb87ef0e1a 0x1f7401d87e30eee 0x8fc01dc7e700da 0x1b6049813480c7) (w 0xd6a05ac0931761 0x149401585750cfa 0x32844b440c38a4e 0x64c01d40db85ce))) (q (q (w 0x41c085866e8273 0x30b402883968293 0x1a8c35681491372 0x3143c9414b991a) (w 0x219c0058878818b 0x56e1a884da82a7 0x1d820a5c2590295 0x12e20c9c75f0016)) (q (w 0x2cb20d9c385071a 0x164c4988ae1144a 0x183a0dfc5590a22 0x201c3a4852f06d2) (w 0x2af20e7c197101a 0x250c081800f0072 0x60c403827d04ca 0x18d42f081a7037e))))))) (q (q (q (q (q (q (w 0x21b41708593105a 0x6fa01cc87305d2 0x20ec142820b0306 0xb840e7886b0072) (w 0xba443687af105a 0x190443c865510e6 0x21a432c88150076 0xb8415440398cae)) (q (w 0x205401c82b10f06 0xe632088790cb2 0xe601c889d0c05 0x26b431f84ef15d5) (w 0x6fe0ab8782834f 0xea0cac1950075 0x19ac13f41cb8396 0x63e0c7803a839f))) (q (q (w 0xea0d8c1b10075 0x17ec13f4197832e 0x79625e83b483b3 0xea0f5c263055d) (w 0x6bc01d41c18382 0x7c601f8892835f 0x2b820e3c1c70075 0x13ac35f41f9852e)) (q (w 0x2f6c3bc8a74840b 0x1a02105c353082e 0x47409181070216 0x8de1738c8a8467) (w 0x1f0a11fc39d0db1 0x13c1808539041e 0xaec091811d060e 0x2fbc412424581d6)))) (q (q (q (w 0x59464942538f26 0x9ae265878284bb 0x7ea13dc1650ec5 0x1d12146c4e309d2) (w 0x8214cc1bb0cb6 0xa643bf83211482 0x2aec33c42a58e82 0x15f4547872d0982)) (q (w 0xe741d28504855f 0x5941c98aab055e 0x9540dd865d0f42 0x7d4288830f0e5e) (w 0xc843a6844b1312 0x1d1c39e83190f9e 0xa940bf82990efe 0x2de418c87cf0e96))) (q (q (w 0x2de40ee417f8632 0x5fe18c87cf02fe 0xa920eecb7908f9 0x1d2c0bf87cb13d2) (w 0x4243a2417f8632 0x1f4a157c17f054a 0xabc3e581bb0c92 0x31143d042c18632)) (q (w 0xa643bf8255050e 0xc6415787cb02fe 0xb44152417f8582 0x17620bfc31902fe) (w 0x1d4c36e829700ee 0x8ac1288307166a 0x4740918073038a 0x594187872f0376))))) (q (q (q (q (w 0x33bc51c87aa838b 0xe4c0e2425581ba 0x1dfa0e2c51102ca 0x77412a81c50cb6) (w 0x2de432a874d1096 0x1cf40be817b0376 0x1d14220817f0302 0x1dfa0bdc03b0f42)) (q (w 0x19043a38c45089e 0x5ec3a588d70f96 0xec1e687450f42 0x1d1432e81ba82f7) (w 0x42432a87f682fb 0xe1c1c8838b0376 0x11620c0c74502f6 0x125431e81051352))) (q (q (w 0xc6c4f2843701ba 0x1dfc0bd831d02ca 0x5fc0be87431756 0x11940c0874b0e8a) (w 0x820bec1810e96 0x1cbc1ca877f014e 0x5f44ee8741061e 0xe441c3838b0e8a)) (q (w 0x132c0b3402182f6 0x5f626587fc82cf 0x5ea0bfc40107e9 0x99c097401d803a) (w 0x5ee28088aa825f 0x9ea0c0c4dd0409 0x15a407d41c582c2 0x776084831281f7)))) (q (q (q (w 0x332102c56518b9 0x6f40d040cd819e 0x2e616880b8819f 0x135a01ec3150079) (w 0xc4404341a18622 0x9561748616810f 0x217a133c30b09f5 0x144402940f181e2)) (q (w 0x78e18a81e280a7 0xea123c2470075 0x93401d41918322 0x93e127803a849b) (w 0xea128c2510075 0x21401d42418482 0x1fe03f803a810b 0xea0d6c1ad0075))) (q (q (w 0x20c01d41998332 0x70e0e1803a8107 0x1c6a01dc1c90075 0x31c18041c9820e) (w 0x5fc1b540c7860a 0x65c297427b88d2 0xa660428ac8852f 0x1532152c2191935)) (q (w 0x6ec2d483310636 0x1d1c3038747063e 0x47c0148274855f 0x714091411f81de) (w 0xb060768750838b 0x3ac15d82ff0489 0x13445c4424582ae 0x16cc12a42d18f22)))))) (q (q (q (q (q (w 0xd8422d42ef85ea 0x17b453782f788c2 0x2a1c299852d065e 0x18da17dc533066e) (w 0x168431d42ff81e6 0x29041d187d5160a 0x19ec4fc82e70cea 0xdf41bc87d48607)) (q (w 0x3cc1818143025a 0x3cc33b82b70d36 0xc0e083810b148e 0xbfa183c25901e9) (w 0xc1c08e81590606 0x5ea17fc15901da 0x5ee22088330212 0x1162181c0310319))) (q (q (w 0x41425e85dd03fe 0x1c9c591802083ff 0x5d428a80d3079e 0x221a183c3510c16) (w 0x1542185c2bb1866 0x20aa187c3550362 0xc2e3c280eb0616 0xc464948ad9036d)) (q (w 0x71a189c22b0075 0x215a110c1cb0442 0x110403043158996 0xd4019891a8633) (w 0xc6e35c87e88067 0x7218fc4c51275 0x72a009c0130032 0x6b403281e9031e)))) (q (q (q (w 0x76004848c8033 0x19625a84ad0729 0x70a195c65f1025 0x5401040198032) (w 0x14b200ac01f0036 0x72a00dc5890272 0x19d200fc1fd0406 0x11ec2b84203820e)) (q (w 0xd8c4ed839e865f 0xa0a198c2db184e 0x2eb440b43398bfa 0x159450a8898868f) (w 0x1cdc1828c2706fe 0x19ec663822b0dde 0x41c35181cb0cfa 0x5240c18073009e))) (q (q (w 0x261c091811d184a 0x11040b280f301ae 0x309a1a4c00504b2 0x8ac2ad83051132) (w 0x1a8c33d81cb198e 0x60c085810700e6 0x233461281230292 0x59407980d7130e)) (q (w 0xd2600282590692 0x20741a7c0a70ef5 0xd26002834906b7 0xd7e00284110239) (w 0x16da1a3c349068d 0x20921a4c3470c8a 0xd1e1a383490c8a 0xcc21a4caed1025))))) (q (q (q (q (w 0x204405180e503da 0x2564018878102be 0x20a442e83491056 0xd1c42d88571026) (w 0x39632288648147 0x2192051c3470146 0x158413541ed8c86 0xaec1a6426b80c2)) (q (w 0x152405182bb9192 0x2d0c34040a38146 0xd1e3ad88128663 0x2a0c36040a38146) (w 0x8cc4a78ae717e2 0x26244a683270aee 0x14c63a8511000a 0x48c01482328693))) (q (q (w 0x25bc5554361800a 0xc8414b43638056 0xf144618924870f 0x2914204858708c2) (w 0x8c01584950856 0x4741198aaf020a 0x6f4002860d0246 0x8408b82f68717)) (q (w 0x17f41328297105e 0xd8c1c5438d8bf6 0xa0c06e81230466 0xd8e1c68197000a) (w 0x90454288030381 0x2141b1868305ea 0x29c3c3874f032e 0x182412e87a309da)))) (q (q (q (w 0x300c2df81bd000a 0x1b7454843638c32 0xd8457386a917e2 0x1e8c55580530692) (w 0x141b1851104ba 0xd2605186191806 0xa2c5a582c51921 0x322438f811d09a6)) (q (w 0x1ba437786eb0da2 0x150c50a81650352 0x7441c085650ace 0x14144837f03ae) (w 0x15bc16d87108353 0x29c3c941d78b72 0x18ac0d48349058b 0x110a0d4c0050146))) (q (q (w 0x23f42e583eb03ee 0xb6416d8a850b22 0x16e42b7823918ea 0x2cfc1e441f782c2) (w 0x1bcc267833f0b2a 0x178c20684a108c2 0x254215842f0812 0x1c84082810b0056)) (q (w 0x48c08e82330d22 0x1e146358c75053e 0xa2431581f704ba 0x221c30c80050c12) (w 0x80a04ac87f09da 0xb044ca86bd00ee 0x75c02986dd056a 0x327400281610b72))))))))) (q (q (q (q (q (q (q (q (w 0xac4c441d78a22 0x31ac091823306c2 0x2540eb825d000a 0x25605181a910fe) (w 0x22640d4c0a70f11 0x256002809510fa 0x190c0ebc8a5054d 0x22b416241f7800a)) (q (w 0x7de00281f70407 0x7dc4418643110d 0x29ec5224095812a 0x125424b89d5078e) (w 0x20741a7881683ef 0x2560028095054f 0x21bc1a4c0a70f05 0x21a4144834f905a))) (q (q (w 0x69204ac0950512 0x14cc29683210bf6 0x19ec2048ca6834b 0x4140858107143e) (w 0x31d41298123053e 0x143c9815701da 0x2543228469115a 0x31c404a8645104a)) (q (w 0x19141644253812a 0x49204ac09504a6 0x21f444c8839014e 0x94e04a85bf0aba) (w 0x2d2c28283bf0225 0x594092898d093a 0x49609f8883114a 0x4fe0028203110d)))) (q (q (q (w 0x25412981250c86 0x25432784a2824b 0xb2204ac1250c8a 0x143c4f141258c86) (w 0xf842ca8aab0b92 0x51411a808a8407 0x57c4ef833d0282 0x28ac19c84608117)) (q (w 0x50a0a0c353022e 0x960918233004a 0x3a414182571679 0xad401280dd01be) (w 0x1a3404582b1057a 0x120c0af8c75053e 0x80c13c849909fe 0x21740cb89df1806))) (q (q (w 0x57c430855d1052 0x48c1b0812a804b 0x1b8c601805314e2 0x9442c8393053e) (w 0x20a442e80a30c32 0x57c42d88610aba 0x25440988570f02 0x254072809510ca)) (q (w 0x31ca012c09503da 0xb7c54f409582be 0x43c1c48995039a 0x72a051c1570aba) (w 0x4fa072c24d010a 0x194c01280e98c8e 0xcac432412b804a 0x943238864828b))))) (q (q (q (q (w 0x5644ef40258256 0x140c0fb85048257 0x153a0e6c60d0f46 0x10744b282af0332) (w 0x258400d801503d2 0x154c0d781b10a2a 0x594014812283ef 0x14443891b0296)) (q (w 0x14545cc81f701e6 0x181c29a862b0a32 0x1cc04281c48407 0xd7c51986bc838b) (w 0x8ac4b482df05fa 0x7140e381cb0346 0x232448d81f30306 0x309a129c0f30aae))) (q (q (w 0x52c4b4855f114a 0x42c07881a30cf6 0x47409181c7020e 0x5940e281f30306) (w 0x94c66d88c91236 0x14d4002820301e6 0x2e640fb882481e3 0x716303862b0a2a)) (q (w 0x71c58a80830ee5 0x1b4c161420386a2 0x68c4dc8aa7148e 0x71440c8a730406) (w 0x29c0f981831542 0x18ac12c88c91236 0x205c079881d101e 0x3c6012801301e2)))) (q (q (q (w 0xd7c35e41c584d6 0x3c40e285488407 0x107c035831c81e3 0xd440ad8a1b094e) (w 0xaec035c46913ee 0x15240788013004a 0x9400980f100d6 0x2ac4082891281e3)) (q (w 0x68c31586431372 0x9407885a91652 0x56c09280f082b7 0x1d82092c0e901e3) (w 0x29c176415b849a 0xea0e2c82d10de 0x4c0354253848e 0x3c4092889100d7))) (q (q (w 0x2e640fb4125804a 0x7de303862b0a2a 0x1444680a70f0d 0xa265fc8aa684d7) (w 0x1d3c212808516d9 0xc8419380a70466 0xa244904233800a 0x1adc2948bf10122)) (q (w 0x7341f08a490de6 0x297427682ef0d06 0x59463a87a30466 0x1422085350c56) (w 0x1864601826b06a2 0x494009802503ee 0xc84042836e8123 0xa7456f876707be)))))) (q (q (q (q (q (w 0xd44601826b0122 0x4c01281f70c32 0x2442af826a8123 0x246009802503ee) (w 0x14a461380ad0609 0x141f183830de6 0x75a056c3e902ca 0x141ad80050122)) (q (w 0x6c420f84e68123 0x41c58a84610cf6 0xa7c08e81050216 0x9743c28c6b18ea) (w 0x21fc40b888309da 0x1430380130122 0x24609f802506a2 0x244c04b81051339))) (q (q (w 0x2ca456281a309da 0x24601280910b52 0x24426581c50591 0x186074809100c2) (w 0x246030806b0049 0x244164864500c1 0x140a048c34700c3 0x277c13c83e10986)) (q (w 0x1e0404ac15f012a 0x24204bc82910ba 0x24603088650c8e 0x172c2e4822b1475) (w 0x27541d7804281d3 0x13fc1ef83e106de 0x22a021c4950a0a 0x17242798a490906)))) (q (q (q (w 0x954361859102e6 0x324411a82d905b6 0x59463a82f9067a 0x11dc1d880148117) (w 0x4961ef8a4906de 0x14142e483c7160d 0xad43618173024a 0x29142b9808b057a)) (q (w 0xa7c34687210086 0x214341878113be 0x2c243af82ef19da 0x7dc4278c751806) (w 0x18ac306861906a2 0x20a442e80250026 0xbe422088610122 0x2194030885702ca))) (q (q (w 0x191c409402580c2 0x22e03080250087 0xf7c186808504cd 0x1d7c282824d02d6) (w 0x3143c0897f02b2 0x94409808b05e2 0x215c43080910026 0x18404b402580c2)) (q (w 0x218442b802510aa 0x96030804300c2 0xbd404d82410451 0x2192021c5b3035e) (w 0x21943228061004a 0x9603081ed00c2 0x2582030c54b0af5 0x32941f7408b8a2a))))) (q (q (q (q (w 0x6ec4928bd08123 0x98420785e8812f 0x57e1f3857e824b 0x41c5c641c58b96) (w 0x736002867b15ce 0x2f6c146820b08ad 0x11940de84170c12 0x6ec03f836c83af)) (q (w 0x10dc31384ab124a 0x11940de8417100a 0x520ddc1fb065a 0x2e2c3c941bd895e) (w 0xc2c01281d703db 0xdc3048a99020a 0x2c840344229804a 0x6ec02489250c3e))) (q (q (w 0x26ac22b8229100a 0xdc23288b303ae 0x4c01284170c12 0x20c0cc81ca80d3) (w 0x8a623c85048377 0x1a60128a9300d1 0x187c17985d30c7d 0xdd4110889b0322)) (q (w 0x45449283350106 0x119454c89ab08ae 0x9403484170c12 0x2a4c01240698026) (w 0x291c4dc406980d2 0x1a627680688323 0x20c1d585b506cd 0xd44569837106d6)))) (q (q (q (w 0x219a119c32d08ca 0x332c41542418492 0x159440f42499236 0x86431c42558ad2) (w 0x7e4486426185ce 0x9cc666827483f3 0xc04385863884cf 0x1bcc16a42898192)) (q (w 0xa360b2849b092e 0x125c14684c70511 0xb840b280f30936 0x29bc1058af68513) (w 0x105c2328bdb1702 0xa7e431828d8026 0x7c644f855903e1 0x12543c8849d053d))) (q (q (w 0x1e2c144878e855f 0x1904120849d0efa 0x906157875b0caa 0x10cc00a8b210199) (w 0x16d4080842d17b6 0x250c12040cd882e 0x22ec080c2af0c0a 0x18144a180c48483)) (q (w 0x52080c1010482 0x16040da424189ca 0x2e0406641b58a2a 0xba420b84671616) (w 0x195c42b40cd8c0a 0x19c2144c671019a 0x12541448bad0cae 0x231c21c42898202))))))) (q (q (q (q (q (q (w 0xaee5e68790855f 0x37407b879b10c5 0xa24442879101a2 0x34614488bb0202) (w 0x33207bc0c50ce1 0x26dc40b40cd892a 0x34406686591026 0x40611885cc819b)) (q (w 0x33606689e901ed 0x3de06684950519 0x221407b868910c5 0x191c45e40f7819a) (w 0xa26305835c8463 0x33606680f71175 0x3de411865f1175 0x33423880cd01a2))) (q (q (w 0x3464bf876c819b 0x240a146c0cd02d6 0xabe4318417055e 0x198a146c28d1169) (w 0x85e1738217174a 0xabe4318465055d 0x53c0a684510559 0x6bc1ed88ef03d2)) (q (w 0x5d400d89c114de 0x224c28a808b0aa6 0x22e00983510c16 0x1db41ef808515f5) (w 0xbfc045897f0a0a 0x8c4315828d055e 0x22d442488a9019a 0x22ec442879102b2)))) (q (q (q (w 0x53609780208117 0x70409c819903d2 0x2ec04d80990372 0x28441ef816b049a) (w 0x25fc28288930eda 0x212445480cd05fe 0x266118801302b2 0x1e4444288b5053e)) (q (w 0x2a92045c8bb0116 0xafc15b8139993a 0x164c12c80eb04e6 0x22f401f88930a22) (w 0x227c45484410c8e 0xc8c1dd88b503e2 0x264431403f8f22 0x1e4445a8885007e))) (q (q (w 0x119458e403f8116 0x26619184170c16 0x18ac17f809f1125 0x8c442488a9019a) (w 0xfc04c88630366 0x22ec0458791110a 0x107c08a8460807f 0x22ec17c819e8117)) (q (w 0x208a01fc03f0133 0x3dc01f8791179a 0x27e00981e8807f 0x1a0a066c01311dd) (w 0x4c3ae414f8026 0x67e009831c8333 0x2dba0d9c01314e9 0x4c17941b98026))))) (q (q (q (q (w 0x8c6009892483d3 0x62105c0130415 0x4c0fb40198026 0x4e009809683ef) (w 0x2cf201fc2bb007d 0x25e12c8a590aae 0x67a01fcb0d007d 0x43c03e419f883e)) (q (w 0x1e446748884851b 0x21d441188bb0cbe 0x21d408782d1007e 0x58c5ab429f807e) (w 0x91e123809e855b 0xabe1b98ac70075 0xfc01cc03910ed 0x219215dcce9053e))) (q (q (w 0x2c408e42bf8c82 0x1dec087864d0f2a 0x1e5432087928163 0x1e0c14f80b1188a) (w 0xea058c2bb007e 0x43c042824d1972 0x264c0b1874f04b2 0xfc15d87830162)) (q (w 0xfc67188688163 0x2c43c288eb04ba 0x113c14f403f853e 0xfe400a403f807e) (w 0xa7e27e84fe8163 0xaee041807f0041 0x19c2168c0230041 0x2444b42d58caa)))) (q (q (q (w 0x74c0d58aa685b3 0x1b3c33982c30d5e 0x141478149020e 0x4d40c8414983e6) (w 0x23e20c8c0050d7a 0x12042b68c850aea 0x64411b826114ee 0x1412c8149056e)) (q (w 0x86410b42ed83e6 0xc4037421784b2 0x2564139885510ce 0x1b2037c2591192) (w 0x25b412a896314ee 0x9ca177c16505c2 0x291c34d42f18676 0xa8c26088db0252))) (q (q (w 0x1430a83b505ca 0x38407589590062 0x1bfa094c25904e6 0xc40708b3d03ea) (w 0xfc12c895904e6 0x7bc6214031800a 0x17a45d1841483eb 0xa8e0c686a30a26)) (q (w 0xbce11d86cd0ddd 0xbd60758c790f7d 0x1e0a17fc5011141 0x2072185c7930212) (w 0x22c4456881f0cbe 0x205218ec5690aca 0x219a191c8770cbe 0xcae06e80f30f36)))))) (q (q (q (q (q (w 0x21b2123c063048d 0x21e2196c8a300d2 0x1a443b4339886a 0x1a440a433b917e) (w 0x1a44444347904e 0x1f34541435d90d2 0x15521b0ca591262 0x3394178436384b2)) (q (w 0xd041708b7f0126 0xd9e07080ef04b2 0x1c612c8b3900e1 0xdae43780691161) (w 0xcae01f80690655 0x13321b8c6fb1049 0x7cc48d43818c26 0x67424841f39056))) (q (q (w 0x12dc0de419d8572 0x2564181882a837b 0xcbc4d1890c8573 0x173c52482590572) (w 0x110c5818bdd0476 0x1b1c36186e70d82 0xc0e35e86a70d72 0xc0c095890d0571)) (q (w 0x2a0a181c6bd0d4e 0x13d418b842f0dee 0xcc07786af0d6a 0x24c5d881ab01ae) (w 0x4a42608a5912d2 0x17a197c3b505ca 0xc0a1c5c11b0232 0x2442e74303865e)))) (q (q (q (w 0x327c31140918886 0xde438485e90c5a 0x10bc09a89690122 0xc00080330476) (w 0xd7c0c681550276 0xae448680eb1236 0x1b0c373870504b2 0x1af435386b90d8e)) (q (w 0x10345f440038606 0xc5c39085e9099a 0x6ac35786b50d66 0xf1c52c89690126) (w 0x96c1da82e5172a 0xe18180030c2a 0x131c2e583e712bd 0x98453b82170c26))) (q (q (w 0xc048c59b01b6 0x15b41ce88f88277 0x166c53b82170b96 0x8dc17386130c72) (w 0xc2cd813b042f 0x3d410e882a8007 0x4ee12c80eb1716 0x29cc13380930291)) (q (w 0x87612c891b1056 0x173a05ac0b512d1 0x173a181c38f1492 0x121218bcba3159a) (w 0x170427c85230bc6 0xc0c1bc8329062e 0x18c43168bdd0476 0x1b1c36186e50b32))))) (q (q (q (q (w 0x2c0c52643038d72 0xc0c1568a4f0c46 0x49c4dc80510242 0x243434e8a4712b2) (w 0x1b0c36086bd0322 0x3bc07080b505ca 0x96409d821d01e6 0x96c15b8272855b)) (q (w 0x1b04581817284e7 0x56409582730d86 0xab400142b781d6 0x42c55a89b8855b) (w 0x3d448d882b05da 0xe9a176c25901d6 0x173c2f480a90a3a 0x24841c786f707d6))) (q (q (w 0x170c05940a98d82 0xca42f185230b82 0x2a41bc8485011a 0x1b942cc86310c5a) (w 0x236360868d0d86 0x2a6490838f0d1d 0x2be2e480af0b95 0x184c319803d0bd1)) (q (w 0x3ec2f4403d8152 0xdf41f286f70792 0x2bc2ba851b007a 0x4840b4808d00ba) (w 0x49c4dc805700a2 0x1a84523895902ba 0x64448687190d3a 0xb9436186c10d7a)))) (q (q (q (w 0x3cc07780e1016a 0xf612c82ed043a 0x2e24027c04f0245 0x13c08e405781d6) (w 0x2365668270809f 0x21a2054c5e504d9 0x51442b40af8646 0xc156803c8167)) (q (w 0x29cc3b58b04807b 0x96413082e700b6 0x4061f6810081f7 0x49e2cd8a4f01f5) (w 0x15602c8055043d 0x484028804d043d 0x136114870700aa 0x2e942e6821100bd))) (q (q (w 0x13408d811909ee 0x1ccc4ae86eb068a 0x1bcc1c186f50a46 0x24c431c80870bba) (w 0x166c5278a251916 0xa7a026c0eb01e6 0xd14046862f0716 0x1bac37c80a90586)) (q (w 0x1bd404386d712ba 0x3ac07986f30706 0x17341f08a4b01c2 0x85410d820f0b96) (w 0x74c5278127009a 0x166c10b804d8b36 0x5ca001c003007a 0x9cc3618205078e)))))))) (q (q (q (q (q (q (w 0x6ac4b4403d82b2 0x1adc13a818d0002 0x1ce439f825b0d4a 0x3292000c5a7040a) (w 0x1cac364857f0476 0x24c0d586af0d62 0xddc1e38bdd12d2 0x96413340018002)) (q (w 0x8ea000c03d0002 0x17242e586c707da 0x4ac13984430d72 0x172c0af85cc807b) (w 0x1cac364823b00a3 0x35c35786b102c6 0x2a9c08580b50356 0x20ac147810704ce))) (q (q (w 0x401e82491236 0x15fc587400184b2 0x1ca439a86c90476 0x1a9c1f683e107ce) (w 0x256415186a30d56 0xc6c36d82a10572 0x3cc07780e1016a 0xc2a000c2590002)) (q (w 0x1e5401ec02500d2 0xfc000813b00ab 0x2bc0348c288003 0x35c34040598676) (w 0x8340e2405f8246 0x83c0284087974a 0x1b54398808712d2 0x41c02f81590586)))) (q (q (q (w 0x20ac08082770216 0x40e982590432 0x17a028c03f00b2 0x42c083814902b2) (w 0x20ac539810104ee 0x14412c82191236 0x601f80590002 0xc00080eb00a9)) (q (w 0xadc3bd4001807e 0xaea001c03f068e 0x137422b8373083e 0x182c23489f702fe) (w 0x134048405186a2 0xd1c02888170006 0xfc000881b102a 0xb84036896c8003))) (q (q (w 0x2d2026c0c90007 0x13407780e105c2 0x1560648202809b 0x21e3ca80690f05) (w 0x25a2046c03f179a 0x20ac02a82fd00da 0x1a443540558192 0x3c43ca406d912e)) (q (w 0x13404640918846 0x322c59a823e809b 0x44417185cd0ada 0x2361178cb30b36) (w 0x168a054c16518e9 0x1c041f7837d0e1e 0x146c523867d001a 0x361ce825914e6))))) (q (q (q (q (w 0x10bc389840d0949 0x14840068a470856 0xe745af806d14e6 0x172c2e681830ae6) (w 0x24c52c891b0ade 0x2f3416f821911b6 0x2a411781d304b2 0x3ac043400d807e)) (q (w 0x134046832d001a 0x17a000c03f0002 0x15c0e480fb1a0e 0x1e2468280eb0276) (w 0x216a006c0091116 0x101c006804d8352 0x35c0e488ce801b 0x246c0ac813b00ae))) (q (q (w 0x8741978248811b 0x2240a1408d811a 0x1a6c582812d093e 0x2260ac835f00be) (w 0x2240a481890f0d 0xb9c02d861314b2 0x2340e980db04c2 0x246c4158183177a)) (q (w 0x197440a408984b2 0x68c66b88c114ce 0xb9435e8a471372 0x3ac07780dd016a) (w 0x101c006808901c2 0x2a4c07140a98002 0x2240548261097a 0x2a6000800d080e)))) (q (q (q (w 0x101c0548c150111 0x7b2054c001001a 0x21dc4328ad3020a 0x2a6000800d0152) (w 0x2d625e871512d1 0x9841738351020a 0x261c0468877051e 0x96404480a71192)) (q (w 0x34054840701e6 0x199c43e400d8002 0x2f6c0c040899036 0xa643b1408d9526) (w 0x55417a832105d6 0x2d413040a986a2 0x47435e810505ce 0x23405980a906be))) (q (q (w 0x2a61a880eb04e6 0x21ea05ac08d0111 0x52407c88190cbe 0x261c0da828f0216) (w 0x2a405a80b31192 0x221a044c08904b2 0x340578089136a 0x45608001080e)) (q (w 0x2261228788801b 0x13fc06e849514cd 0x2a4c08284bd023a 0xa5401f40a995a6) (w 0x21cc0288882816b 0x1dbc32d876281b7 0x246c0c181c304a2 0x29dc18281610232)))))) (q (q (q (q (q (w 0xbc40d182b30006 0x964170896d173e 0x91405a878901b6 0x22e2001c00d0002) (w 0x1a0205ac87300d2 0x13c0e482df045a 0x219c079812300aa 0x1a40b280d70152)) (q (w 0x15601f832d007e 0x189402a864310f1 0x34001833b016a 0x32a2000c001007e) (w 0x4944dc8c2d023e 0x2a4c230885d020a 0x17a42048633097a 0xdac12c83510c16))) (q (q (w 0x15942b3889910de 0xfc000856903aa 0x34144be80b88003 0xe2198495095e) (w 0x10bc24d84f503c5 0xcc06b8a5d0856 0x2682006c0f30296 0x564095849d0f4a)) (q (w 0xc42d878901e6 0x21f401f85bf142e 0x15aa001c81b0cbe 0x1af402ac1c105ce) (w 0x246c52380730306 0x9cc07a8123023a 0x222c3c48d0501d6 0x93c32f887d0012)))) (q (q (q (w 0xc203804d04b2 0x440d865f10fa 0x1404488a1000a 0x72402d88ce8007) (w 0x56415b891b01ae 0x154c0ed404d81d6 0x2f6c08289b90346 0xfc2af8ad31526)) (q (w 0xfc2af804c80b7 0x157c00687808113 0x1402d8089007e 0x34549886480b7) (w 0x211c0ba80d307b2 0x142df855f00b6 0x299a02dc03f00d2 0x68c06e8357037a))) (q (q (w 0x236c4dc82e704ce 0x2b4c0828b8b04b2 0x64412780548113 0x42c409818300e6) (w 0x29c48d80d70246 0x3ac0ac82731716 0x19740da881280ab 0x52407c87868153)) (q (w 0x23244c3828f0216 0x2a412c80550f02 0x22620380050112 0x13ac27282330029) (w 0x13d457c40a99526 0x10ac21781750bbe 0x3e401980d7112a 0x261c147810b0292))))) (q (q (q (w 0x219402a80f31192 0x101c04482590152 0xc002800100b6 0xbbc159812880ab) (w 0x794486405580aa 0x102409e823708c2 0x10ac21781050bbe 0x52c01980d7023e)) (q (w 0x23405980f31192 0x157c1a8860b04b2 0x206202dc03f000a 0x307c20340898cbe) (w 0x240a02dc05b011b 0x1cc2048c2d020a 0x3cc19083fb0856 0x27dc059827b02fe))) (q (q (w 0x16c4438469006e 0x12f449c405b86a2 0xb844b687230346 0xc02a805b06a2) (w 0x328a001c0050002 0x30b44dc811f02c6 0x11840928105119a 0x27fc549840910ba)) (w 0x9641a884bd10fe 0x226455c831d0c16 0x1400185690ace 0x1c03f00d2)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3837382181777008140332),(1,7932671964928648060972),(2,67),(3,1135024766794539060),(4,16175112405),(5,16979255381),(6,21103786607844871747792345083354193964),(8,1040455223477985427),(9,74357793343372403699499140),(10,14631420108),(12,837766298721116212),(13,139103590695085),(14,9298244507117942677609),(15,15906218120),(16,9798992004),(18,17114497145),(19,2147663877),(22,3390080793744088858916265813238012479551881221),(24,314470926044064350475848687662),(25,4630945797),(27,15101255893),(28,16711860310),(29,11812520072),(30,17113751580),(31,983093),(32,69825498456124),(33,140203236122769),(34,135800693096500),(35,139649050722388),(36,1031442526463115316),(38,2576145826152864645271294451220509),(39,2147647495),(40,15503990999),(41,544992186538917895),(43,29139205857287),(44,7121010732531832242240),(47,19949231522639378995347462),(48,153824911901545193779554964463298999074860),(49,12953460911),(50,1139534415615680718),(51,2576143350272675349010304511148038),(52,17114521721),(53,140203236532439),(54,1026889992394014806),(55,9371909876319452102709),(56,2150190453584844214883919878873092),(60,1117018615964434484),(61,609131789255338256202973634643),(62,4685981958111478079510),(63,1122439),(64,172882219891467664330893237083095238721542),(65,1122437),(66,1187977),(67,69277353426972),(68,1139536065150615616),(69,1108007568553853075),(70,139095737892928),(72,7084117244383674671132),(73,4161183751),(74,34156065550753897650855965),(75,17614360242809067790923380129114980356),(76,136355616661624),(78,9335065932723051700289),(79,12483674284),(81,299615645572639802021003141149),(82,16107708528),(83,477434892520013853),(84,127008023158837),(85,26939511439377),(86,262472608100423056806730104849),(87,117654187327552),(88,119860794851473),(89,116554675683392),(90,1080933187922559062),(96,35738289020960),(97,18777455061154226196068000936025464838),(98,138552692973661),(99,3911007016940120309782),(100,35738087759892),(101,572010483352567837),(102,12953575596),(103,72543998803594133030092852),(104,9150233644884560715868),(106,959364588171845684),(107,3557031941),(108,14161494171),(113,117653515968533),(114,12953354385),(115,50583239565331),(116,396184641297983610593089519720),(123,136354542321728),(124,55531041890309),(126,117107988783156),(127,117107988668468),(128,4169459613798484008977),(132,139102516093015),(134,152464114416257645017047235912217445679108),(137,32039928803547739469381652),(146,67076786659347),(148,572010483017015349),(149,62128917159965),(151,139101174456467),(152,623989487615682899805222371475),(153,4132561619849797025836),(154,32040297616812779986280454),(156,18777576767993062588794186793142927404),(157,32040260898976013754941469),(159,16913268821),(160,609133602644450525350775021620),(162,123709285892160),(164,2150187977100155124325871630991364),(166,1139516821147271300),(167,139100905914420),(169,1144053407936053374),(173,963876435008339984),(174,1567305453124878364),(179,8120885315),(183,4169459613798350053421),(184,17114800341),(185,1010193228122421062063626649629),(187,1139536064412590180),(188,69825498636373),(189,1139477233024032821),(190,8121049175),(191,15101280465),(192,122609976574048),(195,3984965149814423920645),(197,1315079681447600132),(199,11611185204),(201,1139528367697166352),(202,11074052148),(203,15369281588),(204,1139534415078260870),(205,1031432077814431796),(206,69823350874157),(207,118211661054084),(208,32039855012066195602448388),(210,71335072812815776356147252),(211,631424986976139913159822000214),(213,1324114368627269638),(214,11745419399),(215,15503581351),(216,15503515783),(217,119861197504711),(218,9335137995816191041589),(219,4685981958661636407358),(220,869299194305134737),(221,15369371781),(222,139103053717710),(223,117653516066849),(224,96768164659336),(227,11141415048),(229,11812503688),(230,14942299595602198052868),(231,1139516820543406132),(235,1148557009308278997),(236,124807187431476),(238,139096744730711),(239,572019281995743291),(240,123709823836305),(243,5838544903),(244,17114325164),(245,9224227824150619832372),(248,9150621005580275163241),(249,3557138452),(250,508967238012215341),(251,1148557008704413911),(252,314470019349523999667450642460),(253,131956026753228),(255,534855081272483060347640209431),(258,38085258954455229361668140),(259,1135039063399170237),(260,131957302001805),(261,9335052419175995318471),(265,13503521126143398363185),(272,126454844162182),(275,21103725760616665366321801553984733228),(280,118210855846020),(288,122609976590540),(289,572015433302417437),(290,477417848747499549),(291,12953534641),(292,32038895664267026485182484),(293,14905478176593689182237),(294,12953460881),(297,106114483273864),(298,8523702337),(302,15032918049),(305,12550823988),(306,12013690932),(307,262462633466142923903941705748),(308,1139547059529613432),(309,125351037247573),(313,32439150026772),(316,2292174755704676234238833056808989),(318,103366039732276),(319,103366039601204),(320,97867541938228),(321,846774597487591476),(322,103365100077108),(323,16711688304),(324,1040453574143393927),(326,572019281996030039),(327,32038895677776175495872534),(330,4686017988558100111425),(331,125909249589300),(334,131948576833616),(338,468430992672464943),(339,1008911875352051776),(340,35738289143837),(341,138546988720193),(343,76775645059163404664881288),(347,2576145826152753825188116450082845),(349,1196169),(351,140204444385364),(352,46731190476808),(354,1134965386723893314),(355,106115557187636),(356,16913187028),(357,139100906020916),(358,131955623329879),(359,139652339761278),(360,9798991877),(361,139100905906228),(362,16712081504),(364,1144046810798473316),(366,554003234286264358),(372,2040039),(377,12064458881523320717328),(378,382843355278876701),(379,9076798001593970106518),(381,74962108710752326002180216),(383,126458199482470),(387,76775645023141755679858834),(389,117662039351324),(391,15973802119),(392,534855082268683806469490794558),(393,11141185585),(394,123159530176599),(396,123153423269975),(398,17047494763),(399,572013784035155975),(401,123709420126272),(402,382851053470777349),(404,1459212463857246212),(405,9335065929419147616277),(406,1035897191648772182),(408,163427732444050894735359918084),(412,963839597006733376),(413,138546921807958),(414,53330676514864),(416,572014334193319983),(417,6912925703),(419,864760405808562240),(420,7895683898440275370050),(422,14363033628),(423,117654254436437),(428,15101255815),(429,864744460473876544),(430,1008875593884500054),(431,218256615145492),(432,172879727406391787289683950123651000483844),(433,262474420603587150628056825877),(435,314468810350093051878959390741),(437,69277353599062),(440,963875881494413376),(448,105785695243270312113651790),(449,15053020595190753755202),(451,125909248548916),(452,57181517570055),(455,279807395833728110513388732462),(457,3837386693622905561120),(470,126450682732565),(474,8523595835),(480,136355548889175),(488,4464575992128224919558),(494,53332421566486),(504,1139514613868953628),(509,1040455223410819208),(515,16107044928),(522,14351972260597132320786),(542,69825095983126),(547,136347495604245),(548,252566065176379990021716885508),(549,544994935452770372),(551,2040033),(556,999917878962077846),(558,4686017992406457950253),(559,123709488226454),(561,35737282281494),(568,16711950551),(585,999917878962077843),(593,1135039062928728169),(607,117653516066869),(613,712789),(616,136347495440417),(651,262474421304599456974683562005),(660,1842018981268160520),(667,1139533865389334624),(674,38387564214342983402913814),(683,46733606740021),(695,62126769553425),(705,2150173131189781296628164591108116),(710,1080994217999302828),(711,1135039063399170220),(722,486445941138726917),(725,139652339056725),(726,16913473753),(731,16911966261),(733,1080995317645164718),(734,69826572197905),(785,2292184664061653044444680373518352),(818,4058752127208774164559),(820,9335065932723589333078),(821,139101174472756),(824,16913473632),(825,1769950938648330244),(826,1787965337157812228),(828,1751958533056086060),(829,1823994134176776196),(830,1842008532686258180),(831,69825900986415),(832,2435051291319650533380),(837,9076838533990616522902),(838,3318029),(841,3350799),(842,262463238002875734110222065670),(843,1144031411797172311),(844,932341890627543176),(856,3252519),(860,1769972931565568044),(861,959370085729984564),(862,1783483730447679532),(864,1819512527466643500),(865,1842030525603495980),(879,2679109),(885,3252551),(886,3318087),(888,14794766178158820032578),(893,9335016377178527531072),(897,3318097),(900,15052948535398095282194),(907,3318109),(912,3318111),(925,3006759),(932,124807187562548),(939,123159664394325),(948,124805576818740),(966,508963937866588197),(971,1008885487810912285),(974,572010485164728349),(988,572010485164728385),(989,103366039478324),(994,544996034964398118),(1023,77078356169944826303676468),(1026,118211795263540),(1027,135802303840308),(1029,135802303709236),(1039,69827176546369),(1045,4026966036),(1047,125909249073204),(1049,139103723774005),(1051,508960088569397265),(1055,117110606028852),(1057,35735470219272),(1063,8855464092651978825812),(1088,116556286443604),(1096,123709421158593),(1111,17114603640),(1122,69825297276990),(1124,5704745013),(1128,572019281996062790),(1129,5838733332),(1130,572024230469492798),(1132,572019281995767830),(1135,9408839395470833500310),(1141,16710893632),(1147,1144032512986611838),(1148,262472306053458114634320543810),(1150,4464621033075656753200),(1151,8456699968),(1159,122060287959175),(1160,69827176415297),(1165,3557064724),(1168,262470492037476332793191841836),(1172,572019281996005438),(1174,1108004270019068039),(1176,69825498669118),(1182,9335065929974743187652),(1183,69823350849574),(1184,125909249728676),(1185,16712122581),(1190,544994935452770340),(1201,69823350833184),(1203,57181517258799),(1206,69823350874150),(1212,468430992672440327),(1215,62128917282833),(1219,5704687652),(1222,131948912222229),(1226,279806487847978706796485459974),(1229,5839142982),(1234,53332622876701),(1239,1148553160883396798),(1242,16175079488),(1245,69824558932006),(1248,76775866424604137023455430),(1263,508960089374457885),(1271,572024230469492830),(1275,127008694296791),(1277,495453140528439334),(1282,69219194500201977594020004),(1283,5435913577717680563731221985837072),(1285,1108012517093875847),(1288,136348636741648),(1290,98531513050719486512644174),(1291,1080990369707925609),(1301,14228299911),(1303,132506520928461),(1305,131948576833584),(1312,53332018757661),(1314,626472622134718654160500687036),(1315,218257487486980),(1316,123314603042287727034376258),(1321,968371786755506323),(1322,123314344747336099095494722),(1323,5838979091),(1324,507923),(1325,81919321194564),(1328,572010485097603104),(1329,5839044670),(1330,32038784983802034472189980),(1331,120960709206164),(1332,1139548160517439581),(1336,1823994134915096582),(1337,454892702778163205),(1339,8523227183),(1343,62129588469840),(1344,4169450606599095320655),(1345,53881573187643),(1347,1117010915222388856),(1357,58830852235300),(1359,32038969482773466383122454),(1363,4094124070),(1365,3837386691975785865248),(1372,8523702366),(1377,5838635016),(1381,572024229395554336),(1385,127008023158934),(1395,1824004582758588422),(1400,7969952820926124441736),(1402,1139540462862303419),(1407,14905446628856040955950),(1409,122408425186410819356295234),(1410,119688342092277903713206338),(1414,2040023),(1416,436895898266763281),(1418,8523395679381877997718),(1430,18777455061154226417482989511427604516),(1433,549493036985049138),(1434,53330676531248),(1438,2150190453584585924434242635448324),(1439,468430992672694351),(1444,55531511914501),(1448,4169450606599229415441),(1454,9335178527112722612397),(1455,129757876101284),(1458,56080931921940),(1466,52232909922324),(1469,5704802357),(1470,1144046262788145329),(1471,69823350849558),(1476,29139205857302),(1477,53329870954518),(1478,53330676203540),(1482,8523726907),(1487,69823350874134),(1491,130857387704535),(1495,14227628085),(1496,30830043577577798159613956),(1504,127008962683044),(1505,129757741752484),(1506,628947897750357090497287733383),(1509,69823350931488),(1510,4362510365),(1511,53332152655892),(1513,1139543212245663908),(1515,69826370871318),(1517,139102651064525),(1518,62128917299217),(1519,118761685901447),(1524,14757823148216879308818),(1525,9194176532),(1527,35736074240020),(1531,69826370846742),(1536,1139543211909054528),(1537,76473781971626089083576337),(1539,7896165820435117408342),(1540,262463237744553761983627837444),(1542,572017631654699070),(1544,47830500802579),(1546,14227513365),(1553,15089914069593136472110),(1559,107761266991175),(1570,69825498636353),(1573,1139531116745236676),(1585,88514981232656),(1586,139646433140757),(1588,140204645818480),(1589,123151745458197),(1594,62126769430560),(1603,9371981942711529709673),(1604,1842018981268070406),(1608,53330676531260),(1611,76171182104325591295041700),(1614,508963939410526255),(1627,135805055565988),(1629,797199263834374224),(1645,8855464099249048592480),(1646,436900846203306001),(1652,53332152852509),(1654,140203236384913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2721055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x219c02ac0a70f29 0xdac00280a900b7 0xfc001832d00d2 0x21442187708173) (w 0xd1c0bf83fb00e6 0x222432f832b13ee 0xc196833b0172 0x1e0a001c03f00d2)) (q (w 0x14640048407009a 0x101a026c86f000a 0x134435855f0cba 0x101a026c815007e) (w 0x3e4435800d036a 0x261c147810b0292 0x13442a806f014e 0x21bc002800104b2))) (q (q (w 0x18ac001887710da 0x3612287828003 0xc43780050002 0x425f80ae8003) (w 0x191c1a340018006 0x21bc006404d90f2 0x21dc000803f009a 0xc2a000c0050006)) (q (w 0xe1648b6501d6 0x914185400d8882 0x40bd800c809b 0xeb40f94001807e) (w 0x7cc0548c14801b 0x7ca006c001001a 0xbfc419800101c6 0x21da000c03f001a)))) (q (q (q (w 0x34000803f0006 0xe1ff80b08003 0xc40fa82b703f1 0x9641a08593172a) (w 0x1af42cb8100801b 0xd7c08380d70d02 0x15c13981f30246 0x140758b8b02b2)) (q (w 0x1e54018c03f0aba 0x15740028069001a 0xfb41794057807e 0x159c14e8a33142a) (w 0xdfc0e881d50aca 0xfc2df855d00ae 0x41c06b8c0880af 0x56413981f30216))) (q (q (w 0x1be00280eb1716 0x20ac124826706c1 0x2a6037800504b2 0x2a41b1826f0251) (w 0x25e41e881850312 0x19fc002855b0a22 0x1e1c054c03f04b2 0x964211867f00de)) (q (w 0xa9409d87948163 0x2c464382d90a22 0x2c6002803f0a6a 0x62419486df1429) (w 0x22344a6844b0ab6 0xdfc1bd85650ace 0x101c00480b10ac6 0x108c01f806900ae))))) (q (q (q (q (w 0x13dc02f40578002 0x4944bc80f307da 0x159c55c885d053a 0x16fc2ae800d0ad2) (w 0x17e12c803f175e 0x19fc037865d0ef5 0x17c203800104b2 0x2072037c00100ae)) (q (w 0x17c203806f0cba 0x16a02fc0570002 0x2ebc034805f06d6 0x3202bc03f00ae) (w 0x21ac00484070aba 0x21bc416803f0152 0xc43c1405b8846 0x4437805b0672))) (q (q (w 0xd3c42a403180ae 0x54a018c0570062 0x1104084802503ba 0x1c2018c03f0062) (w 0x2e7c0ce83010566 0x15e002825505c2 0x5945e680d70f2a 0x4018803f00d2)) (q (w 0x59406b805680b7 0x21ba02bc0310002 0xfc026805f82fa 0x1be0128152809b) (w 0x1bc084882d0099 0xc401f805b00ae 0xc3cb8b888063 0xcd41b68c4b0f0a)))) (q (q (q (w 0x41408a82bb0042 0x604105890f08b2 0x13601b8bdb08ca 0x4f401980e71679) (w 0x232412c835f05ea 0x15e07982730d7a 0x15c0fc85930119 0x96446481f30cfe)) (q (w 0x16e02680b301e6 0x16c038c31d10fd 0x4240a2405b8c56 0x23629b80af0996) (w 0x13402d8b7b0165 0xd1a026c03f011a 0x1104026805980b2 0x2442026c03f011a))) (q (q (w 0xe9c1c186131666 0x9642ce853b07e6 0x1774332405b92da 0x95440f82270c72) (w 0x58406b40af85c2 0x2bc2c9813300b6 0xcc539802f02ba 0x308c33d87030e2e)) (q (w 0x296404980c915fe 0xd9c48d882b0682 0x95412c82e1033a 0x1345e6804d0882) (w 0x1c7a017c0010062 0xf0c50a84cd0dd6 0x18e42ee86130a82 0xce2cf82e30c6a)))))) (q (q (q (q (q (w 0x10ac20684cd1189 0x1b0401a859d0e42 0x6744c38097015e 0x3cc019825505c2) (w 0x110401780338aae 0xbe0008031009a 0x1e0201ac4bf0099 0x13401a8109048a)) (q (w 0xca01ac03f00be 0x13401780350996 0x1e3a017c0010062 0x95412287850cb6) (w 0xbc2ae8031009a 0x20a2017c001007e 0x2dec418882d006e 0xbc019c03f02ce))) (q (q (w 0xdc433402f8062 0x21e201ac0691112 0x1bc29b81090c8a 0x24201ac03f006a) (w 0x132c1b58033048a 0x13417c8035007e 0xbe0008031005e 0x3620384a30019)) (q (w 0x213429a803f0012 0x2a444a4031915a 0x110400088ad0062 0x1e4a018c02f10ca) (w 0x16dc0184033848a 0x14d40064031805e 0x3601f88ad109a 0x16fc3c980eb00cd)))) (q (q (q (w 0xc7c456884d001a 0x4017803110ee 0xbc456884d0066 0xbc42688ad058a) (w 0xa46088680801b 0x2b0c1c4813702aa 0x3ac48d882b11a6 0x742514029909a)) (q (w 0xdc0148876803b 0xfc29a801d110e 0x3400088650f26 0x19fc02b401d805e) (w 0x2134079825903e6 0x164c2034029915a 0x7cc33f81f90cce 0x3cc45682591192))) (q (q (w 0xcc4438029104a 0x3400e88ad109a 0xcea000c02f0002 0x43c9803f19d2) (w 0x194c412400d805e 0x21340068033110e 0xbc00088bf115a 0x3627582408003)) (q (w 0x47200ec02510cd 0x441834029948e 0x206c02888148023 0xc64488814805f) (w 0x13ac5ef84930041 0x12bc0de83350366 0x105c2328a670876 0x4623480108067))))) (q (q (q (q (w 0x6da01ac1091049 0x78201fc929088a 0x2f6c019404d80ca 0xa540ef8a648067) (w 0x417082430082 0x1834004866c8083 0xbfa02bc4f105f2 0xdc43b405b9782)) (q (w 0x16a02bc057110e 0x110400488b711b2 0x40cb8057021e 0x2134051830a80b7) (w 0x702033c441115a 0x1aec06781b11416 0xec42c7820703fa 0x14545af8607052e))) (q (q (w 0x2445b806705fe 0x11040cb805b117e 0x24b202bc00100ae 0xccc0248465196e) (w 0x1260008197082e 0x1104003405b90ee 0x402b882500b6 0x2f5c082831080af)) (q (w 0x1e3a02dc59305c2 0x2cd406089670082 0x9541708165052a 0x11bc49e40918486) (w 0x150461785c88127 0x7a404281a70b22 0x24443c8b510ec2 0x424439855d00be)))) (q (q (q (w 0x1bec335874880bf 0x143c049886900be 0x16242c385f30bf2 0x32dc60389410ae6) (w 0x146400483331786 0x42402481970846 0x1a2a004c00100ae 0x2403c40498c16)) (q (w 0x32dc4a140098002 0x2400081970666 0x413280d48013 0xc24163801880af) (w 0x17e000860f100e 0x1e60008a690349 0x21a048caf5013d 0x25e4588093814e))) (q (q (w 0x28e0128c4510cd 0x28c0058179117d 0x90c3c0400b804a 0x24012886710ba) (w 0x1dc2c9823c8147 0x19d436585290356 0x2c145818a550d62 0xed45ca8aa71596)) (q (w 0x7bc24d8a650536 0x1b2c11e40a98002 0x2b46448ae71492 0x13fc28284c70226) (w 0x29dc0f7810b0152 0x31c1808a59014e 0xb8412a896314c2 0x9404b80a982ca))))))) (q (q (q (q (q (q (w 0x1400580090146 0x13c409f400b8012 0x1564588054812f 0x27c03181bb0205) (w 0x98c13282850012 0x6c000819704fa 0x65c432866b0e92 0x2440980010012)) (q (w 0x25e04b801b8016 0x6600081970031 0x18c00c81bb0041 0x9941318b5d013e) (w 0xfc43bd827d0bee 0x40cb8495093a 0x3741c3842e8033 0xd6c33582850e92))) (q (q (w 0x25c00081970032 0x2e00580050036 0x16045e985f905f5 0x1ee443a81971176) (w 0x218c24e8001116a 0x190c45d40198012 0x22d400c801b917a 0x208c04c88b48033)) (q (w 0x6600587910032 0x42c340802b1481 0x5945f78123020e 0x1e44223883700c7) (w 0x24431882305c2 0x39424e80d0812f 0x65c00488630f22 0xbdc29740998002)))) (q (q (q (w 0x40cb85fb0bfa 0x20bc0cf85fe8147 0xd940e040ad8002 0x26bc2dd82250446) (w 0x161c1a581b303d2 0xbec46f84610b12 0x65c05180ad0bf2 0x182445d81f70c32)) (q (w 0x218c265887509da 0xdba051c0010012 0xcdc1ef837508a6 0x20e54385050106) (w 0x3640f480a102a1 0x4c169814f0596 0x28c00b800f0282 0x21d430484ed0106))) (q (q (w 0x12740cb84cb1176 0x400488630f22 0x208c04b8165117a 0x16fc00580050132) (w 0x53404f400b8032 0x243c5ef8240801f 0x4517882f0042 0x132c58680388027)) (q (w 0xda400f82d6802f 0x1da40cd82630a5a 0x40cb8281050a 0x311415f88668033) (w 0x2c586800910aa 0x20e0bc8038803f 0x88204bc009059d 0x6406e8a2b17d6))))) (q (q (q (q (w 0x25c30086410c1e 0x240cb801f0106 0x2c340b282f905d2 0xe200cc0010016) (w 0x3143ce401f8996 0x196458688550f02 0x204c004864d10ce 0x2c00c80170012)) (q (w 0x66000827c8017 0xa0a041c00104fd 0x414240978002 0x28600080fc8133) (w 0x992051c00101fd 0x40c540ad8002 0x2c60008262815f 0x53a05cc0010cd5))) (q (q (w 0x43a440c58002 0x33e00087fe8193 0x1eea068c00114c9 0x440240d38002) (w 0x35e000880681ab 0x20ba06cc0011015 0x441f40db8002 0x1e000800681c3)) (q (w 0xa5a022c0010089 0x40cb40e38002 0x3ae00081ce81cf 0x762077c00103d5) (w 0x40ca40f18002 0x6000818e81e7 0x11a42fd80ad0025 0x35c64b8cb68027)))) (q (q (q (w 0xac403c40f58bda 0x2f4c3c285f30552 0xb842c0885701ce 0x2c00480251112) (w 0x220c443800b1802 0x2c3444240798016 0xc5203cc00b00f2 0x1e443480090016)) (q (w 0xac400c40798016 0x39c00987930552 0x110419d82e10cb6 0x1e4330865b1176) (w 0x2432d82c88027 0x1e44da801300f2 0x1b1c03b823c8027 0x29dc36086b90cf6))) (q (q (w 0x48c15e82b50216 0x55c1548bef060a 0x1452c878f131a 0x240098861114a) (w 0x11ac30740f985c2 0x4c07c840681f7 0x22d430080fa81f3 0x110407c80b51172)) (q (w 0xb3203cc01300f2 0x4c03c88730012 0x1e64dd842a8027 0x1a040e0802b0346) (w 0x258c091810b0456 0x1e14635825d17de 0x16f452c8763010a 0x39c0048857000a)))))) (q (q (q (q (q (w 0xae00582e10026 0x2b400480db0205 0x2e406480990032 0x2c073802b102e) (w 0x2fda015c00b110e 0x32631c863503fe 0x1d9206dc55d00b5 0x41411c845f009a)) (q (w 0x3b40ab811d060a 0x36c450878910b6 0x2812026c46905c2 0x1504215833f0642) (w 0x18206dc5dd0bbe 0x160c3ac83e502de 0x110424a84a103c2 0x1ea030cb750ef6))) (q (q (w 0x10bc2148321196e 0x3b406d89ef00c2 0x11a400285190ef6 0x2c03880090166) (w 0x137400985930c56 0x1dbc03982c080c3 0x197c07282210f26 0x324173835900c2)) (q (w 0x39c2c9855d172a 0xac02680b308d2 0x18600580090026 0x18440d865f1141) (w 0xac0098009009a 0x5b434c809c80c3 0x28443b6822b03c2 0x208c26885bd12c6)))) (q (q (q (w 0x4c03dc8bb0cbe 0x186030802b08e2 0x1c943398c890649 0xf0c47c84cd0e3a) (w 0x17742ef86130a82 0x18d452c89290216 0x18204ec59317ee 0x18ac00985bf0022)) (q (w 0x19c445d40118056 0x32616e863480c3 0x2442a81dd10c9 0xc140ab834c81b7) (w 0xb8407381c10456 0xc42de8193010a 0x25a07cc0090996 0x38c062832114b6))) (q (q (w 0x23544368515035e 0x24fc12b85e10bce 0xb8416480f90346 0x2406d84cb0062) (w 0x39c008802b0026 0x35c32b8c968063 0x11d430785ed196e 0x25e073800910c6)) (q (w 0x36e07380f50c1d 0x7e164801f04d1 0x25a06dc47501b5 0x16fc0048031003e) (w 0x46008802b0026 0x221200ec01d10c5 0x7843b8402b86ba 0x117c33d806500ee))))) (q (q (q (q (w 0x41c085824b0246 0x21c5f78157020a 0xdac02c833b18ca 0x1400480250063) (w 0x16600880130016 0x22f4005864500c1 0x2400e80590022 0x166008800b0056)) (q (w 0x16443a802510f1 0x7426580110012 0x1d5a02cc0090022 0x2224300860f08da) (w 0x164005800910ae 0x54c06d400b8022 0x16400584710c96 0x4400985bf0012))) (q (q (w 0xb24037801e8013 0x119448780208017 0x284006801181aa 0xaac006c03317b6) (w 0x8f403b81228027 0x42c52386c50d2a 0xad454f86bd0cf2 0xc0453b825503de)) (q (w 0x22ea00fc2e112c6 0xb43784033801a 0x2fa436286930cfa 0xb60b284150e12) (w 0x143c2888ba710b5 0x2b2c2c8802d1506 0x34430a8b95076a 0x29dc498810b03de)))) (q (q (q (w 0x7c063830114b2 0x216442e82e1166a 0x240b280050026 0x6ac39d82128027) (w 0x2b2c0168a830a22 0x18545538b95076a 0x24c408581ef01a2 0x31c1808a5914ee)) (q (w 0x21bc1708b35003e 0x140b2801310d6 0x3440940138012 0x4c016c815104a) (w 0x215c00688868027 0x4c032c86900b3 0x28405180208027 0x285c02d88a080df))) (q (q (w 0x16fc232800d15a6 0x354010405b8012 0x4c02d8117022a 0x31d402040338066) (w 0x10617081650182 0x4c019885d10c6 0x21d443780408067 0xb403280130066)) (q (w 0xb600280a88027 0x1e12019c4c719b9 0xb4002825d003e 0xc9c03c40418026) (w 0x92c15a867b026a 0xc0443d878518d6 0x304085800905c2 0x9741708c750a8a)))))))) (q (q (q (q (q (q (q (w 0x2741708a59000a 0x16fc0168cdb05c2 0x1400982550082 0x2c44490402d8012) (w 0x18c15e8165056a 0x131c065830514ee 0x24c43c88447134a 0x22a444282e102ca)) (q (w 0xa9c0028013005a 0x1632009c013000a 0x2405c86290cba 0x10600080cc805b) (w 0x2bc202dc0f30131 0x1394281801507be 0x8c400884bd09d6 0x4623280d50576))) (q (q (w 0x2b4050813114a5 0x343c981590022 0x202031c41708ca 0x19628888d11556) (w 0x16e01080a300b5 0x216c2fe8bc50511 0x19407580d901e2 0x18ac0258a2b06a6)) (q (w 0x2e4414885d10b2 0x1e6004884f10c2 0x291c33e8b0502e5 0x374027811d020e) (w 0x56401180f30132 0x1244e040238256 0x143c42d860b06a2 0x13c09180c300ca)))) (q (q (q (w 0x20c00c80dd0306 0x2fc056841f022a 0x4ac03c80230042 0x56432e8861109e) (w 0x20a443280b90f02 0x18ac031885910ba 0x16a00cc0090026 0x6402c402181c2)) (q (w 0x164465d803a8033 0xc32011c30f0362 0x10612680e50082 0x8a024c00904d5) (w 0x3224014402380fe 0x2c14294807500ee 0x2f74588803314aa 0xa6002816312fe))) (q (q (w 0xa43a78c630081 0xa600282f9014e 0xfb40c180e50ecd 0x157c0148a7f1536) (w 0x2e4024865d014a 0xa600c8013027e 0x6bc0074033910e 0xec00080f30362)) (q (w 0xb043b140018396 0x40a007c073010a 0x2c409780eb01a6 0x55431140418172) (w 0x4e41458b3f023a 0x27464e8b950f8a 0x126288859308ba 0x3c024800110f9))))) (q (q (q (q (w 0x21fc418887b05f2 0x2432e8cdb1106 0x1e146358041048e 0xa400c84230066) (w 0x6643b800f8026 0x8c00083ed02b5 0x4ac032886d0576 0x21cc02581590abe)) (q (w 0x197407080210f06 0x21bc41680190172 0x4c007886b10d2 0xd2442a40018012) (w 0x21a4437882d0002 0x3e45d8001801e 0x2f406682010395 0x1db4508816b0372))) (q (q (w 0x564282897f07be 0x10405c8247093a 0x197445a800d10c6 0x4c0078875110a) (w 0x2c34000c0010f22 0xdc2000c0010072 0x3e2658441188a 0x40078c451045)) (q (w 0x4e6228824801f 0x4c32a8c451041 0x208a009c00f0002 0x1c45d4019806a) (w 0x42432e88b48047 0x400984410046 0x11040ee82c88053 0x426588630067)))) (q (q (q (w 0x4e00982870052 0x2252014cc450001 0xd6004889302ee 0x43c014807d1035) (w 0x3c17480130002 0xa60628090801f 0xe1430e84950059 0x94c5be82470f3a)) (q (w 0x18ac03f830f0076 0x16fc146889f0362 0x4243c880b90042 0x4c00084410046) (w 0x19644504021801e 0x401082e9051a 0x218a009c00f0026 0x132c16480330cb2))) (q (q (w 0x4c00780010882 0xc6416a8884801f 0x3c441800f0002 0xc1415d83128027) (w 0x2f2c0d182b101c2 0x15642c982e10192 0x974174887d10f6 0x418c88850026)) (q (w 0x22144758009001e 0xc5400780010632 0x7a000c00f0002 0x196c3c9400f82ae) (w 0x26d40008005001e 0xdc05940138002 0x1bc0cc401f89e2 0x2114007878e8043)))))) (q (q (q (q (q (w 0x62007c013080e 0x13c40a2808d0046 0x132009c4cb0882 0x4007803700a2) (w 0x3c03d8000805b 0x7ea016cb0d005a 0x18a4014861b011e 0x2ec33482090136)) (q (w 0xac41158699017a 0x100c2df8301060a 0xb842b7876102da 0x24000802d001e) (w 0x15bc3b08085037e 0xb84016800f10ee 0xb61de81388053 0xce00480891129))) (q (q (w 0x24a431a83c30701 0x3c2c9800109e2 0x7c28b80aa806f 0x7e35c86c70476) (w 0xc8c00f802d11f9 0x144464e88d10b26 0xcc007845d0ab2 0xdc14580010052)) (q (w 0x32745ca86c10e42 0x13c4038845d0a22 0x15644fd88d10c56 0x164c00080290066) (w 0xba00fc005001e 0x2ba016c0010052 0x2282017c6790d46 0xc8c016865f00a2)))) (q (q (q (w 0x3dc0008029003e 0xc8c23880010052 0xfa00fc0010052 0x157c00f8bd705c2) (w 0x4009800f0b26 0x183400f8441006a 0x3c2cc8c0c8053 0xe3c0c3402d803e)) (q (w 0x179412f81351762 0x2dfc149805d0b36 0x43c531843d17ae 0x295c014817d02ce) (w 0xd4007855f005a 0xb84306801f0882 0x183400f80010026 0x422788928027))) (q (q (w 0x472014c0090026 0x142888c9d0d2a 0x1e4408788a90052 0x84025800f09a2) (w 0x2f2c0008013003e 0xd54157830e8053 0x3c2df862b0362 0x7c4014402d80fe)) (q (w 0x84237802d113e 0x3c000865709a2 0x427880610026 0x9a4030400f8026) (w 0x7c220800109e2 0x182007c00f0026 0x4c00084f10cae 0x195c07b400f801e))))) (q (q (q (q (w 0x4c00084f100c2 0x1a401a4001801e 0x40048893112e 0x48c2e085a4801f) (w 0x29c433d8505142a 0x92c08384990dda 0x1e0c4ca89df04f2 0x2aac029839306d6)) (q (w 0x190c05a851102ca 0x3429b88790ab6 0x21e432280050002 0x36000833b001a) (w 0x37c34a83310219 0x5940138b8d0f26 0x682009c2db021e 0xbc225878d0732))) (q (q (w 0xb6c0098b2d071e 0x2aac0638121004e 0x14440b283dd0726 0xd0c0be81090846) (w 0xc62009c10f0ab6 0x22fc009806718d2 0x1400680010212 0x24c015400d801e)) (q (w 0x445880050027 0x196c01888b8803f 0x2c002801f09e2 0x9445f801d0996) (w 0x22ea005c001001a 0x2c45e8875019e 0x2c3c8400d8002 0x42c5a481cc803f)))) (q (q (q (w 0x3b424e824b17de 0x59400e88a9003e 0x190c45a86450056 0x22f445d800f001a) (w 0x22f2006c0010016 0x2f3a007c0010c86 0x7c0b2824b14e2 0xf0445480050686)) (q (w 0x3400588bb001e 0x343228884801b 0x400588bb117a 0x22c402880128017) (w 0x2c451800110f2 0x35447b8ad2801b 0x443c800b1146 0x3c006801c801f))) (q (q (w 0x1a5a006c0050002 0x34265801d0002 0x4043400d8002 0x9e45248a80801f) (w 0x2dc0a380ee8027 0x162c115809f03d2 0xc00a80e90b96 0x4c1be8477040a)) (q (w 0xaf415a86c302e6 0x8242b980c50c32 0xe00480010c86 0x4c24c8483140d) (w 0xb6c11a86c302e6 0x15cc0018c91067a 0x10c0de80c5148a 0x1a343b0808519da))))))) (q (q (q (q (w 0x4ac63a824b1806 0x186432180b50abe 0x13c40b2800f0676 0xdac012806905f2) (w 0x4036800b065a 0x191419d40038012 0x34002800306ba 0x11244cd40038002)) (q (w 0x79c5d882910bce 0x484231802701be 0x43c01e815717de 0x34001800b000a) (w 0x26000801b0007 0x2c540e681b105a1 0x22c5f781050216 0xac223824b09da))) (q (q (w 0xd440eb806b1102 0x2c44f86071152 0x2445a8875117a 0x400184d10f22) (w 0x1e42005c0031176 0x2445a88a9012a 0x1600180050016 0x1444288af1179)) (q (w 0x312001c0010006 0x8840e380d7035a 0x15c17489430576 0x11c0008003117e) (w 0x5c4002c00110ce 0x1400182bf0006 0x1a001c003002e 0x15c00888790212)))) (q (q (q (w 0x209c023879502b2 0x22f400e80010006 0x214402a40058002 0x22fa002c0050002) (w 0x209c00288890cbe 0x2052002c0010006 0x1a400e80030032 0x8a003c001000a)) (q (w 0x1c00280690c8e 0x400188fe800f 0x191c45d4007800e 0x1c21180251046) (w 0x16b2002c0050006 0x209c300860f0c82 0xe0008003000a 0x11cc022805f00dd))) (w 0x193443380471286 0x1e00080050006 0x2c34003864d0b55 0x80050006)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h27 h28 h44 h58 h59 h62 h64 h76 h78 h79 h91 h92 h100 h116 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2721055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4043,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1108 85),(R u100 Z2054 100),(R u121 Z3026 121)⟩,⟨⟨(R u100 Z180 100),Z4136,(R u100 Z180 100),(R u100 Z180 100)⟩,(R (R Z1338 u92 92) u122 122),(R u37 Z2290 37),Z3351⟩,⟨(R (R Z506 u76 76) u78 78),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2459 u64 64) u176 176),Z3691⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1885 37),Z2790,(R Z3950 u78 78)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4075,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1156 85),(R u121 Z2109 121),(R u121 Z3144 121)⟩,⟨⟨(R u79 Z343 79),(R Z4152 u62 62),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u21 Z1462 21),Z2347,Z3473⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1712,Z2560,Z3755⟩,⟨Z934,(R u37 Z1911 37),Z2826,Z3988⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4093,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1214,Z2170,(R u128 Z3291 128)⟩,⟨(R u1 Z408 1),(R Z1522 u62 62),Z2385,Z3524⟩,⟨(R Z692 u142 142),Z1782,(R (R Z2615 u59 59) u179 179),Z3854⟩,⟨(R Z1036 u92 92),(R u37 Z1961 37),Z2862,Z4007⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4120,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2222,(R u128 Z3307 128)⟩,⟨(R u12 Z462 12),(R u27 Z1560 27),(R u79 Z2418 79),Z3635⟩,⟨(R u12 Z794 12),(R u100 Z1846 100),Z2700,Z3908⟩,⟨(R u85 Z1065 85),Z2019,(R u57 Z2925 57),(R Z4025 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4047,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1112 85),Z2064,(R u121 Z3037 121)⟩,⟨⟨Z262,Z4140,Z262,Z262⟩,(R u27 Z1355 27),(R u101 Z2311 101),Z3359⟩,⟨(R u12 Z516 12),(R u128 Z1647 128),(R u128 Z2475 128),Z3701⟩,⟨Z903,(R u101 Z1892 101),Z2797,(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4081,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1180,(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3209 u122 122)⟩,⟨⟨Z367,Z4156,Z367,Z367⟩,(R u85 Z1487 85),(R Z2355 u62 62),Z3495⟩,⟨(R (R Z640 u5 5) u15 15),(R Z1734 u36 36),(R (R Z2567 u58 58) u178 178),Z3767⟩,⟨(R u27 Z956 27),(R u101 Z1932 101),Z2837,Z3992⟩⟩,⟨⟨⟨Z87,Z4097,Z87,Z87⟩,Z1221,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u128 Z3295 128)⟩,⟨(R u65 Z434 65),Z1530,Z2394,Z3547⟩,⟨(R u79 Z772 79),(R Z1788 u36 36),Z2639,Z3870⟩,⟨(R (R Z1040 u92 92) u116 116),(R Z1983 u167 167),(R (R Z2880 u64 64) u184 184),Z4011⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4124,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1282 u91 91),(R u100 Z2254 100),(R u128 Z3311 128)⟩,⟨(R u12 Z470 12),(R Z1577 u15 15),Z2425,Z3644⟩,⟨(R Z801 u15 15),(R u100 Z1859 100),(R u37 (R u21 Z2720 21) 37),Z3913⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2026,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4029 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4066,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1132 21),(R u57 Z2076 57),Z3105⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4144,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u101 Z2322 101),Z3388⟩,⟨(R u27 Z528 27),(R u37 (R u1 Z1666 1) 37),(R u57 Z2490 57),Z3742⟩,⟨Z921,(R u101 Z1898 101),Z2806,(R Z3958 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4085,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1192,Z2147,Z3231⟩,⟨⟨(R Z375 u136 136),Z4160,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1500,Z2366,Z3501⟩,⟨(R u79 Z657 79),(R u100 Z1751 100),(R Z2592 u122 122),Z3814⟩,⟨Z972,(R u101 Z1937 101),Z2849,Z3999⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4101,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1227,Z2200,(R u128 Z3299 128)⟩,⟨(R u65 Z443 65),Z1541,(R Z2406 u15 15),Z3599⟩,⟨(R u79 Z776 79),(R u100 Z1799 100),(R Z2643 u116 116),Z3898⟩,⟨(R u21 Z1048 21),(R u101 Z1988 101),(R u128 Z2887 128),Z4015⟩⟩,⟨⟨⟨Z139,Z4128,Z139,Z139⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2261,Z3318⟩,⟨(R u12 Z474 12),(R u79 Z1589 79),Z2435,Z3661⟩,⟨Z830,(R (R u100 Z1868 100) u116 116),(R u101 (R u85 Z2746 85) 101),Z3917⟩,⟨(R u21 Z1080 21),(R Z2034 u36 36),(R u121 Z2938 121),(R Z4033 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4071,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1142 21),(R u121 Z2096 121),(R u121 Z3132 121)⟩,⟨⟨(R u79 Z331 79),Z4148,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1452 21),Z2333,Z3441⟩,⟨(R u12 Z566 12),(R u101 (R u65 Z1692 65) 101),Z2541,Z3749⟩,⟨Z925,(R u37 Z1906 37),Z2814,(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4089,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1202,(R Z2166 u122 122),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨Z403,Z4164,Z403,Z403⟩,Z1511,(R Z2377 u78 78),Z3517⟩,⟨Z683,Z1755,Z2604,Z3820⟩,⟨(R Z988 u91 91),Z1957,Z2854,Z4003⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4116,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 (R u27 Z1239 27) 57),Z2218,(R u128 Z3303 128)⟩,⟨(R u65 Z450 65),Z1553,Z2413,Z3608⟩,⟨(R u12 Z790 12),Z1809,Z2648,Z3903⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1998 101),(R u128 Z2905 128),(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4132,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1322,(R u37 Z2278 37),Z3323⟩,⟨Z479,Z1606,Z2450,Z3668⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1875 37),Z2769,(R Z3944 u78 78)⟩,⟨(R u85 Z1103 85),(R u100 Z2044 100),(R u121 Z2942 121),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4044,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1109 85),(R u100 Z2055 100),(R u121 Z3027 121)⟩,⟨⟨(R u100 Z183 100),Z4137,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1339 u122 122),(R u37 Z2291 37),Z3352⟩,⟨(R (R Z507 u76 76) u78 78),(R (R Z1630 u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3694⟩,⟨Z883,(R u37 (R Z1888 u5 5) 37),Z2791,(R Z3951 u78 78)⟩⟩,⟨⟨⟨Z35,Z4076,Z35,Z35⟩,(R u85 Z1159 85),Z2117,(R u128 Z3198 128)⟩,⟨⟨(R u79 Z344 79),Z4153,(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1470 u157 157),(R Z2352 u62 62),Z3488⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1729,(R (R Z2562 u58 58) u178 178),Z3756⟩,⟨Z936,(R u37 Z1912 37),Z2829,Z3989⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4094,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1215,Z2181,(R u128 Z3292 128)⟩,⟨(R u1 Z414 1),(R Z1524 u62 62),Z2387,Z3525⟩,⟨(R Z693 u142 142),Z1785,(R (R Z2616 u59 59) u179 179),Z3866⟩,⟨(R (R Z1037 u92 92) u116 116),(R u37 Z1969 37),Z2863,Z4008⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4121,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 Z1268 121),Z2250,(R u128 Z3308 128)⟩,⟨(R u12 Z463 12),Z1562,Z2420,Z3639⟩,⟨(R u12 Z795 12),(R u100 Z1848 100),(R u37 (R u21 Z2710 21) 37),Z3909⟩,⟨(R u85 Z1066 85),Z2020,(R u57 Z2926 57),(R Z4026 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4048 u62 62),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1129,(R u57 Z2067 57),(R u121 Z3039 121)⟩,⟨⟨(R Z270 u5 5),Z4141,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u27 Z1358 27),(R u101 Z2316 101),Z3372⟩,⟨(R u27 (R u12 Z520 12) 27),(R u128 Z1648 128),(R u128 Z2477 128),Z3703⟩,⟨(R Z904 u20 20),(R u101 Z1894 101),Z2799,(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4082,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1182,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3211⟩,⟨⟨Z370,Z4157,Z370,Z370⟩,(R u85 Z1490 85),Z2356,Z3496⟩,⟨(R (R Z642 u5 5) u15 15),(R Z1735 u36 36),(R (R Z2588 u116 116) u122 122),Z3774⟩,⟨(R Z959 u20 20),(R u101 Z1933 101),Z2838,Z3996⟩⟩,⟨⟨⟨Z88,Z4098,Z88,Z88⟩,Z1222,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u128 Z3296 128)⟩,⟨(R u65 Z437 65),Z1533,Z2399,Z3550⟩,⟨(R u79 Z773 79),(R u100 Z1796 100),Z2640,Z3871⟩,⟨(R (R Z1041 u92 92) u116 116),(R u101 Z1985 101),(R (R Z2881 u64 64) u184 184),Z4012⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4125,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1288,Z2255,(R u128 Z3315 128)⟩,⟨(R u12 Z471 12),(R u79 Z1582 79),(R u79 Z2426 79),Z3645⟩,⟨(R u79 Z811 79),(R (R u100 Z1865 100) u116 116),(R u101 (R u85 Z2736 85) 101),Z3914⟩,⟨Z1076,Z2027,(R u121 Z2935 121),(R Z4030 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4068,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1133 21),(R u57 Z2080 57),(R u57 Z3117 57)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4145,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2325,Z3390⟩,⟨(R u27 Z532 27),(R u37 (R u1 Z1672 1) 37),Z2511,Z3745⟩,⟨Z922,(R u101 Z1901 101),Z2811,(R (R Z3959 u62 62) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4086,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1196,Z2152,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨(R Z376 u136 136),Z4161,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1501,Z2367,Z3503⟩,⟨(R u79 Z660 79),(R u100 Z1752 100),(R (R Z2593 u116 116) u122 122),Z3816⟩,⟨Z981,(R u101 Z1939 101),Z2850,Z4000⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4102,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1230,Z2205,(R u128 Z3300 128)⟩,⟨(R u65 Z446 65),Z1544,(R Z2408 u15 15),Z3601⟩,⟨Z777,(R u100 Z1800 100),(R Z2644 u116 116),Z3899⟩,⟨(R u21 Z1050 21),(R u101 Z1995 101),(R u128 Z2893 128),Z4016⟩⟩,⟨⟨⟨Z141,Z4129,Z141,Z141⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u100 Z2263 100),Z3319⟩,⟨(R u12 Z475 12),(R u79 Z1595 79),Z2437,Z3663⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u100 Z1869 100) u116 116),Z2753,(R Z3941 u78 78)⟩,⟨(R u21 Z1081 21),(R Z2036 u36 36),(R u121 Z2939 121),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4072,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1143 21),(R u121 Z2100 121),(R u121 Z3137 121)⟩,⟨⟨(R u79 Z334 79),Z4149,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1456 21),Z2340,Z3445⟩,⟨(R u12 Z576 12),(R u101 (R u65 Z1698 65) 101),Z2548,Z3750⟩,⟨Z929,(R u37 Z1907 37),Z2815,Z3983⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4090,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1203 u20 20),(R Z2167 u122 122),(R (R Z3237 u59 59) u191 191)⟩,⟨⟨Z404,(R Z4165 u62 62),Z404,Z404⟩,Z1512,(R Z2379 u78 78),Z3519⟩,⟨Z684,Z1758,Z2607,Z3821⟩,⟨Z1016,Z1958,Z2855,Z4004⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4117,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1242 57),Z2219,(R u128 Z3304 128)⟩,⟨Z455,(R u27 Z1554 27),Z2414,Z3610⟩,⟨Z791,Z1810,Z2649,Z3904⟩,⟨(R u85 Z1060 85),(R u101 Z2000 101),(R Z2908 u116 116),(R Z4021 u20 20)⟩⟩,⟨⟨⟨Z173,Z4133,Z173,Z173⟩,Z1331,(R u37 Z2281 37),Z3325⟩,⟨Z484,Z1608,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3670⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1876 37),(R Z2775 u62 62),(R Z3946 u78 78)⟩,⟨(R u85 Z1105 85),(R u100 Z2048 100),(R u121 Z2943 121),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4045,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1110 85),(R u100 Z2056 100),(R u121 Z3028 121)⟩,⟨⟨(R u100 Z186 100),Z4138,(R u100 Z186 100),(R u100 Z186 100)⟩,(R (R Z1340 u92 92) u122 122),(R Z2299 u173 173),Z3353⟩,⟨Z512,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3696⟩,⟨Z901,(R u101 Z1889 101),Z2792,(R Z3952 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4077 u62 62),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1168 85),Z2135,(R u128 Z3199 128)⟩,⟨⟨(R Z349 u69 69),Z4154,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1475 85),(R Z2353 u62 62),Z3489⟩,⟨Z618,Z1730,(R (R Z2563 u58 58) u178 178),Z3757⟩,⟨(R u27 Z953 27),(R u37 Z1913 37),Z2830,Z3990⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4095,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1216,Z2188,(R u128 Z3293 128)⟩,⟨(R u1 Z415 1),(R Z1525 u62 62),Z2388,Z3545⟩,⟨(R Z695 u142 142),(R Z1786 u36 36),(R (R Z2618 u59 59) u179 179),Z3867⟩,⟨(R Z1038 u116 116),(R u37 Z1970 37),Z2869,Z4009⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4122 u62 62),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1271 121),(R u100 Z2251 100),(R u128 Z3309 128)⟩,⟨Z465,(R u27 Z1566 27),(R u79 Z2421 79),Z3641⟩,⟨(R u12 Z796 12),(R u100 Z1853 100),(R u37 (R u21 Z2716 21) 37),Z3911⟩,⟨(R u85 Z1068 85),Z2021,(R u57 Z2927 57),(R Z4027 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4049,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1130 21),(R u57 Z2070 57),Z3052⟩,⟨⟨(R Z272 u5 5),Z4142,(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u101 Z2317 101),Z3378⟩,⟨(R u12 Z521 12),(R Z1653 u92 92),Z2483,Z3704⟩,⟨(R Z906 u20 20),(R u101 Z1895 101),Z2802,(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4083,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1190,(R (R Z2142 u58 58) u170 170),Z3226⟩,⟨⟨Z372,(R Z4158 u62 62),Z372,Z372⟩,(R u85 Z1493 85),Z2358,Z3498⟩,⟨(R (R Z644 u5 5) u15 15),(R u100 Z1749 100),(R (R Z2589 u116 116) u122 122),Z3810⟩,⟨Z968,(R u101 Z1934 101),Z2839,Z3997⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4099 u62 62),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1225,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u128 Z3297 128)⟩,⟨(R u65 Z440 65),Z1537,(R Z2404 u15 15),Z3551⟩,⟨(R u79 Z774 79),(R u100 Z1797 100),(R Z2641 u116 116),Z3872⟩,⟨(R u21 Z1044 21),(R u101 Z1986 101),(R (R Z2884 u64 64) u184 184),(R Z4013 u62 62)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4126,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1296,(R u100 Z2257 100),(R u128 Z3316 128)⟩,⟨(R u12 Z472 12),(R u79 Z1587 79),(R u79 Z2427 79),Z3649⟩,⟨(R u79 Z812 79),(R u100 Z1866 100),(R u101 (R u85 Z2742 85) 101),Z3915⟩,⟨(R u21 Z1077 21),Z2031,(R u121 Z2936 121),(R Z4031 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4069,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1140 21),Z2086,(R u57 Z3118 57)⟩,⟨⟨(R (R Z321 u5 5) u15 15),(R Z4146 u62 62),(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,Z1447,Z2329,Z3417⟩,⟨(R u79 Z551 79),(R u37 (R u1 Z1677 1) 37),(R u121 Z2516 121),Z3746⟩,⟨Z923,(R u101 (R Z1904 u69 69) 101),Z2812,(R Z3960 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4087,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1197,Z2161,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨Z401,Z4162,Z401,Z401⟩,Z1503,Z2369,Z3505⟩,⟨(R (R Z669 u69 69) u78 78),(R u100 Z1753 100),Z2594,Z3817⟩,⟨(R Z983 u91 91),(R u101 Z1940 101),Z2851,Z4001⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4114,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1232,Z2213,(R u128 Z3301 128)⟩,⟨(R u65 Z447 65),(R Z1547 u78 78),Z2409,Z3602⟩,⟨(R u12 Z788 12),(R u100 Z1801 100),(R Z2645 u116 116),(R Z3900 u20 20)⟩,⟨(R u21 Z1052 21),(R u101 Z1996 101),(R u128 Z2899 128),(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4130,(R u12 Z146 12),(R u12 Z146 12)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u100 Z2266 100),Z3321⟩,⟨Z476,(R u79 Z1599 79),Z2439,Z3665⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u100 Z1870 100) u116 116),Z2765,(R Z3942 u78 78)⟩,⟨(R u21 Z1083 21),(R u100 Z2042 100),(R u121 Z2940 121),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4073,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1144 21),(R u121 Z2102 121),(R u121 Z3138 121)⟩,⟨⟨(R u79 Z335 79),Z4150,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1458 21),Z2342,Z3447⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u101 (R u65 Z1703 65) 101),Z2551,Z3752⟩,⟨Z930,(R u37 Z1908 37),Z2823,Z3984⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4091,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1205 u20 20),(R Z2168 u122 122),(R u128 Z3245 128)⟩,⟨⟨Z405,Z4166,Z405,Z405⟩,Z1514,Z2382,Z3521⟩,⟨Z687,Z1763,Z2610,Z3823⟩,⟨Z1021,(R u37 Z1959 37),Z2856,Z4005⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4118,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1245 57),Z2220,(R u128 Z3305 128)⟩,⟨Z459,Z1557,(R u79 Z2415 79),Z3613⟩,⟨Z792,Z1811,Z2652,Z3905⟩,⟨(R u85 Z1061 85),Z2009,(R u57 Z2923 57),(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4134,(R u100 Z174 100),(R u100 Z174 100)⟩,(R (R Z1336 u92 92) u122 122),(R u37 Z2284 37),Z3327⟩,⟨Z495,Z1609,(R (R Z2457 u44 44) u176 176),Z3689⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1879 37),(R Z2777 u62 62),(R Z3947 u78 78)⟩,⟨(R u85 Z1106 85),(R u100 Z2049 100),(R u121 Z2944 121),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4046,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1111 85),Z2061,(R u121 Z3036 121)⟩,⟨⟨Z247,(R Z4139 u62 62),Z247,Z247⟩,(R u27 Z1352 27),(R u101 Z2304 101),Z3357⟩,⟨(R u27 (R u12 Z515 12) 27),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2474,Z3697⟩,⟨Z902,(R u101 Z1890 101),Z2796,(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4078,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1169 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u128 Z3200 128)⟩,⟨⟨Z353,Z4155,Z353,Z353⟩,(R u85 Z1481 85),(R Z2354 u62 62),Z3491⟩,⟨(R (R Z639 u5 5) u15 15),Z1732,(R (R Z2565 u58 58) u178 178),Z3765⟩,⟨(R u27 Z954 27),(R Z1931 u166 166),Z2832,Z3991⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4096,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1219,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u128 Z3294 128)⟩,⟨(R Z429 u137 137),Z1527,Z2390,Z3546⟩,⟨(R u79 Z752 79),(R Z1787 u36 36),(R (R Z2619 u59 59) u179 179),Z3868⟩,⟨(R (R Z1039 u92 92) u116 116),(R u37 Z1972 37),Z2875,Z4010⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4123,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1280 121),Z2252,(R u128 Z3310 128)⟩,⟨Z469,(R u27 Z1571 27),(R u79 Z2424 79),Z3642⟩,⟨Z797,(R u100 Z1857 100),(R u37 (R u21 Z2719 21) 37),Z3912⟩,⟨(R u85 Z1073 85),Z2025,(R u57 Z2928 57),(R Z4028 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4065,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1131 21),(R u57 Z2074 57),(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨Z289,Z4143,Z289,Z289⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u101 Z2320 101),Z3380⟩,⟨(R u27 (R u12 Z522 12) 27),Z1659,Z2488,Z3706⟩,⟨Z920,(R u101 Z1896 101),Z2803,(R Z3957 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4084,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1191,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3227⟩,⟨⟨Z373,(R Z4159 u62 62),Z373,Z373⟩,Z1496,Z2361,Z3500⟩,⟨(R u79 Z656 79),(R u100 Z1750 100),(R (R Z2591 u116 116) u122 122),Z3811⟩,⟨Z969,(R u101 Z1936 101),Z2840,Z3998⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4100 u62 62),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1226,Z2198,(R u128 Z3298 128)⟩,⟨(R u65 Z441 65),Z1539,(R Z2405 u15 15),Z3598⟩,⟨(R u79 Z775 79),(R u100 Z1798 100),(R Z2642 u116 116),(R Z3896 u78 78)⟩,⟨(R u21 Z1046 21),(R u101 Z1987 101),(R (R Z2885 u64 64) u184 184),(R Z4014 u62 62)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4127,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1305,(R u100 Z2260 100),Z3317⟩,⟨(R u12 Z473 12),Z1588,(R u79 Z2428 79),Z3651⟩,⟨(R u79 Z813 79),(R (R u100 Z1867 100) u116 116),(R u101 (R u85 Z2745 85) 101),(R Z3916 u62 62)⟩,⟨(R u21 Z1078 21),(R Z2033 u36 36),(R u121 Z2937 121),(R (R Z4032 u20 20) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4070,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1141 21),(R u121 Z2093 121),(R Z3129 u62 62)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4147,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1449 21),Z2330,Z3418⟩,⟨(R u79 Z556 79),(R u37 (R u1 Z1678 1) 37),Z2537,Z3747⟩,⟨Z924,Z1905,Z2813,(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4088,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1198,(R Z2164 u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨Z402,(R Z4163 u62 62),Z402,Z402⟩,Z1506,Z2372,Z3506⟩,⟨Z674,(R u100 Z1754 100),Z2601,Z3818⟩,⟨Z985,(R u101 Z1941 101),Z2853,Z4002⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4115,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1235,Z2217,(R u128 Z3302 128)⟩,⟨(R u65 Z449 65),(R Z1550 u78 78),(R u79 Z2412 79),Z3603⟩,⟨(R u12 Z789 12),Z1808,Z2646,Z3901⟩,⟨(R u21 Z1057 21),(R u101 Z1997 101),Z2901,(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4131 u62 62),(R u12 Z152 12),(R u12 Z152 12)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2276,Z3322⟩,⟨Z478,(R Z1601 u91 91),Z2444,Z3666⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1873 37),Z2766,(R (R Z3943 u20 20) u78 78)⟩,⟨(R u21 Z1085 21),(R u100 Z2043 100),(R u121 Z2941 121),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4074,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1154 u151 151),(R u121 Z2106 121),(R u121 Z3143 121)⟩,⟨⟨Z336,Z4151,Z336,Z336⟩,(R u21 Z1461 21),Z2344,Z3449⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u101 (R u65 Z1704 65) 101),Z2557,Z3753⟩,⟨Z932,(R u37 Z1910 37),Z2824,Z3987⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4092,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1213,(R Z2169 u122 122),Z3263⟩,⟨⟨Z406,(R Z4167 u62 62),Z406,Z406⟩,Z1517,Z2383,Z3522⟩,⟨Z690,Z1765,Z2613,Z3825⟩,⟨Z1027,(R u37 Z1960 37),Z2859,Z4006⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4119,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u57 (R u27 Z1248 27) 57),Z2221,(R u128 Z3306 128)⟩,⟨(R u12 Z460 12),(R u27 Z1558 27),(R u79 Z2417 79),Z3632⟩,⟨Z793,Z1817,Z2658,Z3907⟩,⟨(R u85 Z1064 85),Z2011,(R u57 Z2924 57),(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4135,(R u100 Z177 100),(R u100 Z177 100)⟩,(R (R Z1337 u92 92) u122 122),(R u37 Z2287 37),Z3328⟩,⟨Z505,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3690⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1880 37),(R Z2778 u62 62),(R Z3948 u78 78)⟩,⟨(R u85 Z1107 85),(R u100 Z2050 100),(R (R u121 Z2945 121) u122 122),Z4042⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
