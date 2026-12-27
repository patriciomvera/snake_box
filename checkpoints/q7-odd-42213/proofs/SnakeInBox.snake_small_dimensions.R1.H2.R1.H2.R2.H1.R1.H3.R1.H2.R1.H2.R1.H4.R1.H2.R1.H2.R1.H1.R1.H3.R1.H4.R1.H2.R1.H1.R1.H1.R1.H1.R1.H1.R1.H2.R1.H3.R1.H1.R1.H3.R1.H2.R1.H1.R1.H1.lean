import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2695514 : Store4 := (node (node (node (node (node (lf 57349) (lf 11611185293) (lf 16040730831) (lf 2056419)) (node (lf 25840603766799) (lf 12550840499) (lf 1540278906820018198) (lf 3522833)) (node (lf 14429642887) (lf 8389107765) (lf 6510338135) (lf 3162443)) (node (lf 125905692598437) (lf 125908377182341) (lf 127008761233574) (lf 3219847))) (node (node (lf 9463472261) (lf 12819243183) (lf 12396716465226540220432) (lf 138555311210682)) (node (lf 7674638247921714299016) (lf 101716973625493) (lf 6241869907) (lf 3359007)) (node (lf 119859250970779) (lf 4228243487) (lf 122609976598687) (lf 3408215)) (node (lf 11745435815) (lf 14027382981) (lf 132507057823917) (lf 117658348077086))) (node (node (lf 2617434119) (lf 26941055115281) (lf 6107603027) (lf 1139548160517701820)) (node (lf 172051) (lf 12953526453) (lf 68725987057755) (lf 3195179)) (node (lf 10551960982613777399830) (lf 175926223028272) (lf 9445746397716005191888) (lf 3228003)) (node (lf 1333091880732508168) (lf 1794253) (lf 7449927759) (lf 1333091880732508168))) (node (node (lf 2751537157) (lf 106114751766673) (lf 1531274456545656852) (lf 3195139)) (node (lf 116558232961156) (lf 9224227824150620029082) (lf 123709890978005) (lf 3309887)) (node (lf 123156108132496) (lf 9445602264933595480224) (lf 130307497681061) (lf 3211631)) (node (lf 1532079) (lf 15906480325) (lf 1657386792661942320) (lf 1532079)))) (node (node (node (lf 1204357) (lf 15906218125) (lf 14966972559) (lf 1859763)) (node (lf 113809185431687) (lf 1482805) (lf 999917878962176198) (lf 3408153)) (node (lf 18790662164) (lf 139100906021045) (lf 6376087639) (lf 3293515)) (node (lf 125906229502117) (lf 56630687883271) (lf 68727060930661) (lf 3441021))) (node (node (lf 11074117765) (lf 16040452263) (lf 132506252353743) (lf 1711436586065559612)) (node (lf 1812127763) (lf 828761849185206420) (lf 6376087579) (lf 3309861)) (node (lf 4093812749) (lf 12953575599) (lf 1585320401457348688) (lf 3539287)) (node (lf 127004935774343) (lf 14564335753) (lf 139104127590605) (lf 1572928))) (node (node (lf 11208302727) (lf 35737416572945) (lf 14430150867) (lf 210014909087806)) (node (lf 172037) (lf 105565532881064) (lf 8389369947) (lf 3391789)) (node (lf 122606352326807) (lf 106115691323553) (lf 9445746397715736690848) (lf 3457381)) (node (lf 97318121808009) (lf 5436448837) (lf 132507192058031) (lf 97318121808009))) (node (node (lf 92918464454789) (lf 132504104607913) (lf 121510599237781) (lf 3293443)) (node (lf 2080563219) (lf 68723839311931) (lf 139103322218709) (lf 3440961)) (node (lf 55528357437477) (lf 55531042086981) (lf 129757741858980) (lf 3408241)) (node (lf 4094042157) (lf 15906480269) (lf 1153054011731837136) (lf 4094042157)))) (node (node (node (lf 872488965) (lf 4228259887) (lf 62128917192783) (lf 1024123)) (node (lf 927837190414786694) (lf 1387141674136125476) (lf 999917328870719638) (lf 3522841)) (node (lf 1269787) (lf 139100905971885) (lf 6376054815) (lf 3293521)) (node (lf 1026919682631049348) (lf 15503843527) (lf 68727060930605) (lf 3359103))) (node (node (lf 13221798021) (lf 8781505959783715618958) (lf 14027432081) (lf 139105067180253)) (node (lf 10403094675) (lf 12416508055) (lf 16846135515) (lf 3309863)) (node (lf 1279055281267048460) (lf 12819226783) (lf 193520556818512) (lf 3318163)) (node (lf 1035923583082487942) (lf 118760544960648) (lf 1135039063399170220) (lf 123159664394326))) (node (node (lf 11208417415) (lf 91882494582086001678942224) (lf 14430134419) (lf 141304224686273)) (node (lf 5704425477) (lf 4228341787) (lf 68725987057741) (lf 3375413)) (node (lf 8191210140627843104918) (lf 106115557171361) (lf 15504023779) (lf 3408231)) (node (lf 792726454291169416) (lf 6241755205) (lf 131957436039342) (lf 792726454291169416))) (node (node (lf 756683911430455428) (lf 8855234388183685070992) (lf 990910679573217428) (lf 3449251)) (node (lf 5838659591) (lf 35738221977645) (lf 1135030266232520916) (lf 3547567)) (node (lf 29140078338053) (lf 14295867589) (lf 1892455) (lf 3506545)) (node (lf 7315365933) (lf 7449747535) (lf 1153054011597390000) (lf 7315365933)))) (node (node (node (lf 2483134469) (lf 7449468967) (lf 62127843418129) (lf 1007675)) (node (lf 10035389090457605750792) (lf 1387141674136010772) (lf 15101272277) (lf 3391773)) (node (lf 10404369013426501148690) (lf 4362592315) (lf 123710025162959) (lf 3473749)) (node (lf 56627600613383) (lf 15503777927) (lf 13429788193594314162220) (lf 3473791))) (node (node (lf 1543577607) (lf 62125695688745) (lf 15101206673) (lf 139104127525053)) (node (lf 14161207443) (lf 104465954128022) (lf 14698569883) (lf 3457321)) (node (lf 1279072875734794252) (lf 1441187619047702576) (lf 141302345490593) (lf 3473761)) (node (lf 26940786647049) (lf 745549) (lf 62129856897103) (lf 1884262))) (node (node (lf 1122313) (lf 132504104607919) (lf 1531274456545771588) (lf 141304157438144)) (node (lf 5704687637) (lf 16845873339) (lf 6241820749) (lf 3506485)) (node (lf 123705863954577) (lf 141300197695649) (lf 1603340847750594628) (lf 3539303)) (node (lf 385069) (lf 7315496973) (lf 62129722499121) (lf 385069))) (node (node (lf 9887797121270329483268) (lf 3959857203) (lf 1761367) (lf 3244301)) (node (lf 14429642899) (lf 68723839311917) (lf 53332690034775) (lf 3211591)) (node (lf 10773348923201055662084) (lf 14295801989) (lf 1612345298024710182) (lf 3424627)) (node (lf 12685025453) (lf 7449862223) (lf 811091) (lf 12685025453))))) (node (node (node (node (lf 155653) (lf 15906218149) (lf 14966972615) (lf 2056403)) (node (lf 43432789811215) (lf 12148170899) (lf 1540282755446259734) (lf 3522835)) (node (lf 963857191810515078) (lf 8389107757) (lf 53332690001951) (lf 3195211)) (node (lf 99517145063557) (lf 1026937276964839556) (lf 130857387475110) (lf 3375485))) (node (node (lf 10000343173) (lf 16040468655) (lf 15101206735) (lf 2072701)) (node (lf 7674638256168252850316) (lf 103915996881045) (lf 8255152219) (lf 3522847)) (node (lf 119859250946194) (lf 11732417495893935505438) (lf 1004422578034032798) (lf 3424599)) (node (lf 96218610196615) (lf 14564253893) (lf 139104396091597) (lf 1294366))) (node (node (lf 4764917767) (lf 62125695672361) (lf 5704933395) (lf 1153060608667254972)) (node (lf 3556941843) (lf 12416622761) (lf 6510321755) (lf 3244331)) (node (lf 10551960982613777399822) (lf 175926223011888) (lf 8302034753247350751392) (lf 3375461)) (node (lf 1333091880732491784) (lf 1794255) (lf 7449927727) (lf 1333091880732491784))) (node (node (lf 2751602697) (lf 132504104607917) (lf 119311307530389) (lf 3227907)) (node (lf 116560313360530) (lf 1548349) (lf 139103322218715) (lf 3350935)) (node (lf 123158188531870) (lf 9445602264933327044768) (lf 125909316706469) (lf 3285391)) (node (lf 12483674284) (lf 13758931085) (lf 1657386792527724592) (lf 12483674284)))) (node (node (node (lf 1204359) (lf 8707709976289488437388) (lf 16040714383) (lf 1728691)) (node (lf 96217938927759) (lf 33538661834789) (lf 999917878962176150) (lf 3424537)) (node (lf 153933104447496) (lf 106115557138605) (lf 52232909938719) (lf 3342667)) (node (lf 125906229436549) (lf 1468220762757849094) (lf 62129722662989) (lf 3473789))) (node (node (lf 13221601413) (lf 12819226767) (lf 123709085573265) (lf 14020088513050138345532)) (node (lf 5570224147) (lf 846776247694688404) (lf 8255135771) (lf 3326245)) (node (lf 6241296397) (lf 12953575583) (lf 1585320401457348688) (lf 3359067)) (node (lf 11745419399) (lf 118761216065732) (lf 139104127590573) (lf 123159530176596))) (node (node (lf 13355786375) (lf 62126769446953) (lf 14698586323) (lf 210014908956734)) (node (lf 434197) (lf 1531963) (lf 53332555767885) (lf 3522863)) (node (lf 122606218076311) (lf 141300197744817) (lf 9445746396616225063072) (lf 3506533)) (node (lf 101716168319113) (lf 6241787981) (lf 132507191861423) (lf 101716168319113))) (node (node (lf 9731907717) (lf 132503030800529) (lf 119311307415701) (lf 3326211)) (node (lf 5838659603) (lf 4094124085) (lf 139103322218701) (lf 3473729)) (node (lf 29139809902597) (lf 55531042021381) (lf 125909249589412) (lf 3441009)) (node (lf 7315267629) (lf 1695823) (lf 1085498367919390896) (lf 7315267629)))) (node (node (node (lf 1409359877) (lf 7449485359) (lf 53331750412305) (lf 8389615707)) (node (lf 927837191354310790) (lf 1387141674136125460) (lf 123709622509781) (lf 3244315)) (node (lf 2080595987) (lf 864795044787683500) (lf 6375989279) (lf 3375445)) (node (lf 1368103) (lf 13893165191) (lf 68726792429645) (lf 3383707))) (node (node (lf 7231862348606289805445) (lf 1450033) (lf 132506252353741) (lf 139105067049149)) (node (lf 12013707411) (lf 12819259543) (lf 14832853147) (lf 3375401)) (node (lf 1279072873453092876) (lf 864796144299262110) (lf 193520556802128) (lf 3375457)) (node (lf 1384489) (lf 118761216065672) (lf 1135037413527748780) (lf 1753174))) (node (node (lf 13355901063) (lf 106114751783081) (lf 14698569875) (lf 141304224555201)) (node (lf 5704687637) (lf 8254873627) (lf 6510321741) (lf 3391797)) (node (lf 8191210140627843072142) (lf 106115557105825) (lf 15436906723) (lf 3424615)) (node (lf 828755251310133384) (lf 7315497029) (lf 131407076245678) (lf 828755251310133384))) (node (node (lf 1140957189) (lf 8855301943827497287824) (lf 972894631594852500) (lf 3514795)) (node (lf 10256777031044682629126) (lf 4362575925) (lf 1135030266232520908) (lf 3178821)) (node (lf 55528894341157) (lf 15369609413) (lf 61029808365639) (lf 3539313)) (node (lf 7315234829) (lf 6375989319) (lf 1007715) (lf 7315234829)))) (node (node (node (lf 4630618117) (lf 7449600047) (lf 62128917192721) (lf 16980599003)) (node (lf 10035389090457605734408) (lf 101716973740197) (lf 123159866687700) (lf 3440925)) (node (lf 102815008776339) (lf 4362592303) (lf 123710025162911) (lf 3490133)) (node (lf 1324083581899038726) (lf 127008023109831) (lf 13429788191944442740780) (lf 3506559))) (node (node (lf 2617319431) (lf 35737416622097) (lf 16174948497) (lf 1153060609606910172)) (node (lf 14161240211) (lf 101167016493206) (lf 9224371956933029675162) (lf 3506473)) (node (lf 1302559) (lf 1441187619047702576) (lf 123709890961569) (lf 3490145)) (node (lf 10920688686960707141640) (lf 745551) (lf 62129856897071) (lf 1966192))) (node (node (lf 1140924423) (lf 132503030849681) (lf 1531274456545771540) (lf 141303352131776)) (node (lf 117110136283283) (lf 16845889723) (lf 8389369941) (lf 3522869)) (node (lf 123708011454623) (lf 7121298999747529801888) (lf 1603340847750594596) (lf 3178861)) (node (lf 163831125229612) (lf 14832771277) (lf 1657386792662171728) (lf 163831125229612))) (node (node (lf 112159850864772) (lf 3557187603) (lf 52232641372183) (lf 3293453)) (node (lf 10671546503) (lf 8389140541) (lf 6510338139) (lf 3227975)) (node (lf 10773348927599370608644) (lf 15369543813) (lf 1612349146650951718) (lf 3252619)) (node (lf 11879686285) (lf 7449731087) (lf 811059) (lf 11879686285))))) (node (node (node (node (lf 141838207991812) (lf 12684992653) (lf 16040714439) (lf 2056371)) (node (lf 87420906365063) (lf 1532083) (lf 12617996332616565440534) (lf 3277079)) (node (lf 153933104447496) (lf 106115557187765) (lf 6510338127) (lf 3244363)) (node (lf 125906229469349) (lf 1630279) (lf 1071983720075411622) (lf 3391869))) (node (node (lf 11074084997) (lf 12819226791) (lf 16174948559) (lf 1711436586065690716)) (node (lf 7674638256168252850312) (lf 846777897163571364) (lf 6241869851) (lf 3178789)) (node (lf 6241345557) (lf 12953575611) (lf 1843297) (lf 3473751)) (node (lf 11342766215) (lf 14027382921) (lf 139104396091565) (lf 1376296))) (node (node (lf 4765048839) (lf 35737416605713) (lf 6107619411) (lf 7449862207)) (node (lf 5704425491) (lf 12953526441) (lf 68725718605909) (lf 3309867)) (node (lf 10551960982613777367054) (lf 106115691421857) (lf 9445746397716005191840) (lf 3391845)) (node (lf 101716168335525) (lf 14631420108) (lf 13503521126143398363182) (lf 101716168335525))) (node (node (lf 9731907719) (lf 132503030833297) (lf 121510330785941) (lf 3252619)) (node (lf 116560313360516) (lf 35738222026805) (lf 139103053766869) (lf 3375425)) (node (lf 1351717) (lf 9445602263833815416992) (lf 130307497435301) (lf 3342703)) (node (lf 1417261) (lf 15906611405) (lf 141303419347121) (lf 1417261)))) (node (node (node (lf 9798992004) (lf 1433647) (lf 8781650092566125265038) (lf 137454121795762)) (node (lf 113810124972175) (lf 33538661720085) (lf 972895731106496662) (lf 3473689)) (node (lf 18790662152) (lf 139101174472885) (lf 6376087583) (lf 3178833)) (node (lf 810742502202318980) (lf 1468229558850871302) (lf 62129722662957) (lf 3506557))) (node (node (lf 11074183301) (lf 16040583343) (lf 15101206733) (lf 14020088513050138345532)) (node (lf 82814444134824463330082835) (lf 846777897163456660) (lf 104576584825608357357961242) (lf 3211559)) (node (lf 6241624085) (lf 106115691307167) (lf 193520556818524) (lf 3391835)) (node (lf 15503581351) (lf 972891882010476680) (lf 139104127393965) (lf 1736788))) (node (node (lf 10134610055) (lf 62125695639569) (lf 14295916691) (lf 210014103650366)) (node (lf 696341) (lf 4228358203) (lf 68725987057749) (lf 3309873)) (node (lf 7010483411371519295630) (lf 141300197744801) (lf 6913040483) (lf 3539301)) (node (lf 6789194545579406164104) (lf 7315529805) (lf 131407143362735) (lf 6789194545579406164104))) (node (node (lf 11342520453) (lf 132504104607889) (lf 121510330671253) (lf 3350935)) (node (lf 2080563207) (lf 68723570860085) (lf 139103053717709) (lf 3506497)) (node (lf 55528894308389) (lf 1459212463857246212) (lf 1062975421309026468) (lf 3457393)) (node (lf 4094009381) (lf 5436465223) (lf 9445818464107209818288) (lf 4094009381)))) (node (node (node (lf 2483101701) (lf 4228243495) (lf 62128917192781) (lf 8389615675)) (node (lf 26939175837705) (lf 1387137825643986964) (lf 14564384981) (lf 3277083)) (node (lf 3959676955) (lf 1135012671898730668) (lf 123710025195735) (lf 3391829)) (node (lf 25841275035655) (lf 15503909063) (lf 68726792429613) (lf 3408255))) (node (node (lf 1105927) (lf 35737416622121) (lf 123709085556881) (lf 141304224653501)) (node (lf 14161191059) (lf 12819161239) (lf 16846151899) (lf 3408169)) (node (lf 1279072875734843412) (lf 1581121) (lf 123710025212121) (lf 3408225)) (node (lf 26940786663461) (lf 118761216049288) (lf 1957999) (lf 1835104))) (node (node (lf 13356032135) (lf 132503030849705) (lf 981902380739747986) (lf 141303419248833)) (node (lf 3556941829) (lf 12819341499) (lf 8389402717) (lf 3424565)) (node (lf 8191210140077751713934) (lf 106115288670369) (lf 1876069) (lf 3457383)) (node (lf 828759099802173576) (lf 5167947789) (lf 1974385) (lf 828759099802173576))) (node (node (lf 3020038157) (lf 8855301943827363070096) (lf 990909030104334484) (lf 3547567)) (node (lf 10671546515) (lf 68723839311925) (lf 1135030266232471756) (lf 3227973)) (node (lf 55528894275589) (lf 13758931077) (lf 1612349146651181126) (lf 3359091)) (node (lf 90673421238059478307602444) (lf 7449731143) (lf 1007699) (lf 90673421238059478307602444)))) (node (node (node (lf 4630683653) (lf 91277957943850287122137102) (lf 12396716473473078771788) (lf 16980598971)) (node (lf 6493974569610265067656) (lf 103916265447589) (lf 1794139) (lf 3490077)) (node (lf 102265185853586) (lf 4362592287) (lf 123710025097375) (lf 3539285)) (node (lf 1324114368224616454) (lf 127008023044231) (lf 139104396091621) (lf 3539327))) (node (node (lf 4764803079) (lf 62126769446959) (lf 1728595) (lf 1153060609606910140)) (node (lf 7748434236364146507923) (lf 104465954029718) (lf 1810525) (lf 3522857)) (node (lf 52231030431771) (lf 175926223028284) (lf 141302345474209) (lf 3514795)) (node (lf 1333091880732508196) (lf 181425459019852) (lf 7584211023) (lf 2064508))) (node (node (lf 2751537159) (lf 106114751766697) (lf 1531270608053633044) (lf 3162371)) (node (lf 117110136283269) (lf 12550824091) (lf 8389369933) (lf 3211583)) (node (lf 123708011454609) (lf 9445602264933595545776) (lf 1603336999258325028) (lf 3309933)) (node (lf 1433773) (lf 15906513101) (lf 1657386792662171696) (lf 1433773))) (node (node (lf 112161729937549) (lf 1378133375302656018) (lf 1540282755446358086) (lf 3326221)) (node (lf 118208171532423) (lf 4094074925) (lf 53332690034719) (lf 3293511)) (node (lf 99517413531813) (lf 125908377247941) (lf 130857387704518) (lf 3449251)) (node (lf 15906250925) (lf 14027448519) (lf 679987) (lf 15906250925))))) (node (node (node (node (lf 1106053) (lf 15906349229) (lf 13893165199) (lf 1859795)) (node (lf 96216999387271) (lf 1466515) (lf 122609976533143) (lf 3375385)) (node (lf 153933104447496) (lf 139101174472891) (lf 6510338079) (lf 3260747)) (node (lf 125905424130181) (lf 56630687948871) (lf 1941613) (lf 3416479))) (node (node (lf 13221568645) (lf 11745419407) (lf 14027448465) (lf 1711436586065690684)) (node (lf 1204243) (lf 846777897163571348) (lf 6376087635) (lf 3227941)) (node (lf 6241624091) (lf 106115691405471) (lf 53332690051153) (lf 3490135)) (node (lf 15503532199) (lf 14564237449) (lf 132507057627309) (lf 1474612))) (node (node (lf 10134560903) (lf 62126769446957) (lf 5839151123) (lf 210014909087838)) (node (lf 3556941843) (lf 106115288703145) (lf 6241869909) (lf 3326251)) (node (lf 88521357615255) (lf 106115691389105) (lf 9445746397716005126304) (lf 3424613)) (node (lf 101716168335497) (lf 1679437) (lf 132507192058063) (lf 101716168335497))) (node (node (lf 11342520455) (lf 106114751733905) (lf 121510599237829) (lf 3260675)) (node (lf 1237015) (lf 4362575931) (lf 123709890928845) (lf 3408193)) (node (lf 29140078370853) (lf 1613893) (lf 129757741859012) (lf 3375473)) (node (lf 3288703013) (lf 14832738445) (lf 132507057660081) (lf 3288703013)))) (node (node (node (lf 1089541) (lf 3288719399) (lf 1712209) (lf 2056315)) (node (lf 927828394321764486) (lf 11363464594523139899412) (lf 999917878962077846) (lf 3490073)) (node (lf 18790645768) (lf 139101174472877) (lf 6376054863) (lf 3211601)) (node (lf 1026915284316102788) (lf 14430101703) (lf 68727060930637) (lf 3539325))) (node (node (lf 13221666949) (lf 16040452239) (lf 16174948557) (lf 1711436585126035516)) (node (lf 10134659219) (lf 12819308711) (lf 14967087323) (lf 3227943)) (node (lf 6241624077) (lf 12819325087) (lf 1585320401457348688) (lf 3277149)) (node (lf 15503515783) (lf 114362498449544) (lf 1080994217999302828) (lf 138552693194836))) (node (node (lf 11208351879) (lf 62126769446929) (lf 14698602707) (lf 141304224686305)) (node (lf 3556941829) (lf 8254890043) (lf 6510321749) (lf 3227955)) (node (lf 8191075032088930599054) (lf 106115557171377) (lf 194620404039779) (lf 3359079)) (node (lf 828759099802173604) (lf 5436448781) (lf 131957436235982) (lf 828759099802173604))) (node (node (lf 11342585993) (lf 7084346957107568115856) (lf 990910679573217476) (lf 3416479)) (node (lf 5838725143) (lf 8389107771) (lf 1008927827197329612) (lf 3522881)) (node (lf 55528088969221) (lf 1459221259950268420) (lf 129757741613220) (lf 3482023)) (node (lf 3020201997) (lf 6376005711) (lf 1153054011731607728) (lf 3020201997)))) (node (node (node (lf 4630585349) (lf 3154436111) (lf 53331750395921) (lf 1007707)) (node (lf 44533509398541) (lf 11363464594523139899412) (lf 15101272279) (lf 3326235)) (node (lf 6107160603) (lf 1564735) (lf 123710025195679) (lf 3424597)) (node (lf 56628003282983) (lf 14430036103) (lf 13429734148748914294828) (lf 3441023))) (node (node (lf 1006706695) (lf 26941189333009) (lf 16175079633) (lf 141304224522429)) (node (lf 10403111059) (lf 104465954128038) (lf 14967070875) (lf 3424553)) (node (lf 1279072875734843404) (lf 35738356260913) (lf 123710025212065) (lf 3440993)) (node (lf 22542605918217) (lf 647245) (lf 7584211047) (lf 1867876))) (node (node (lf 7305658333200028598407) (lf 106114751783057) (lf 1744981) (lf 141304157569216)) (node (lf 5704425477) (lf 12685107355) (lf 68725718556749) (lf 3473717)) (node (lf 106113677910161) (lf 141300197695665) (lf 55531981545509) (lf 3506535)) (node (lf 828759099802157192) (lf 7315628109) (lf 62129856946225) (lf 828759099802157192))) (node (node (lf 5167521805) (lf 1466419) (lf 990910679573102740) (lf 3383707)) (node (lf 118208171532435) (lf 4362575917) (lf 1826911) (lf 3342661)) (node (lf 10773132750418941878276) (lf 15369674949) (lf 1612349146651181094) (lf 3391859)) (node (lf 11879686309) (lf 5302181903) (lf 1007667) (lf 11879686309)))) (node (node (node (lf 4630814725) (lf 11879702695) (lf 12396644407632502292496) (lf 16846119099)) (node (lf 7674566190327676371080) (lf 103916265447573) (lf 6376104027) (lf 3522845)) (node (lf 119857371898002) (lf 4228341791) (lf 122610245099679) (lf 3359063)) (node (lf 1324114368627269638) (lf 1035945575865442438) (lf 132507057823949) (lf 1179664))) (node (node (lf 1543626759) (lf 35737416605737) (lf 5839167571) (lf 1153060609606779068)) (node (lf 1220629) (lf 104465551376534) (lf 53332555817045) (lf 3162411)) (node (lf 10551960965571011592206) (lf 1441187619047702576) (lf 141302345375905) (lf 3539297)) (node (lf 1333088032240467976) (lf 1695949) (lf 7584210991) (lf 1333088032240467976))) (node (node (lf 1140924421) (lf 132503030833321) (lf 12544200348022960848916) (lf 3187075)) (node (lf 98966046916740) (lf 16845856923) (lf 105181121531399715726983244) (lf 3277119)) (node (lf 105563922088080) (lf 9445602264933595545760) (lf 1603340847750348836) (lf 3342701)) (node (lf 1532077) (lf 14832738501) (lf 13577312605488510795824) (lf 1532077))) (node (node (lf 112161729912964) (lf 1482931) (lf 1540282755446358038) (lf 3457297)) (node (lf 14429708439) (lf 68723570810925) (lf 53332690001999) (lf 3342663)) (node (lf 95119098552453) (lf 125907840311429) (lf 130857387704486) (lf 3187075)) (node (lf 12684992677) (lf 14966989007) (lf 1666398938913718322) (lf 12684992677))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1efe1c384ff08f9 0x1f06345877d0e6d 0x192a3e1c27f0571 0x10fc23f47c58c22) (w 0x1f262fa864a8f8f 0x1da43e5c7870e89 0x19dc38f84828f9b 0x1f4608687cf8d0e)) (q (w 0x140c24147d38a06 0x1f5e06982928fab 0x1e123ecc7930e3d 0x1f7639a87db8f0e) (w 0x1f8629687df8c4a 0x15fa3f1c59309a2 0x16dc32447e58c12 0x1fc04480a08fcf))) (q (q (w 0x1f643434089878a 0x11fa3f5c47f0fd3 0x180c23847ed8bfa 0x116a3f8c63b0fdf) (w 0x1e4c3c847f3887e 0x192c3fbc7830feb 0x1fe630885110c52 0x1fee28c838f091d)) (q (w 0x11ca3fec0cd0209 0x180c3ffc0dd06f2 0x200e3ed87689003 0xa4a402c5db0c4a) (w 0x17f417988078196 0xa1c14281229013 0x1f5607787d48247 0xcb6193832d03c5)))) (q (q (q (w 0x1a62405c54d0ae9 0x1e4c38946998f0e 0x56c3d4480d8e3e 0x1a6a407c7b50f46) (w 0xa3c09c86d50efa 0x20463c386e6851f 0x1cca409c7810e05 0x205e3c888158f26)) (q (w 0x1dd42ff48198a62 0x1e4432547758cee 0x1b5240dc6e50cee 0x1dbc392481d8efa) (w 0x1e1c38a481f8eaa 0x1c7a411c7351043 0xe542c04815902a 0x209e39e873a904b))) (q (q (w 0x204436948298dda 0x20b6413852e9057 0xb4e25582d30231 0x191a255c3950919) (w 0x1df438b482f8c22 0x4e422f869b1063 0x19cc36c82949067 0x17d432348358e36)) (q (w 0x20e640c864a906f 0x192241dc37108dd 0xe5c247483d8c22 0x21063c986e4907f) (w 0x1e4433b86e50681 0x1e0a422c6491087 0x129429748478f26 0x140429744a58952))))) (q (q (q (q (w 0x212e12e81e29093 0x191a426c37108ed 0x1e4c3b3484f8bee 0x190a429c74f10a3) (w 0x19cc34e48558b3a 0x215e3c387688d3b 0xef436287310e11 0xa0c153485983b6)) (q (w 0xe5c006485b81b6 0x217e186863e90bb 0x1b1e0ed866d0d8d 0x218619581a50579) (w 0x1572431c2870571 0xe1423e48658bf6 0x21a630e81e290cf 0x14c2435c5010a61))) (q (q (w 0x1932436c6730e76 0x7dc0f1486f8b6e 0x21ce3c386d290e3 0x1b6243ac5a30c85) (w 0x21e638d88778e7a 0x21ee3a4876f0e31 0xaf243ec55d08ba 0x21043c8487f8342)) (q (w 0x2206421864c9083 0x2012441c82b0685 0x221630885890b6e 0x18fa443c73d0e35) (w 0x161c32145398a72 0x222e3c9874e9113 0x17a2446c6170c95 0x182c15d488f8b3a)))) (q (q (q (w 0x224e2fb864a9123 0x150244ac61b0975 0x17f422e489789d6 0x1b1636281da9133) (w 0x174a428c8510f21 0x19542f7489b880a 0x192c2fb8294913b 0x19dc33787910da6)) (q (w 0x1e461a086e50dce 0x227e2d2825f0be1 0x4e2450c8430fcd 0x20743c448a389aa) (w 0x229e3be8788914b 0xa62454c8a50c51 0x22ae0b6824b1106 0x18a2456c4d50c51))) (q (q (w 0x20443c248af8c22 0x1ad2458c33d1023 0x1df437448b38f0e 0xddc2b548b58d6e) (w 0x22e6280847c916f 0x1d8245dc5fd0525 0xc6c2e283bd1026 0x1c8e3be87228ec3)) (q (w 0x22f623e88138f2e 0x198a45fc31d0681 0x1436188c18ef6 0x15ac10185b09187) (w 0x80c0eb48c58ace 0x78a463c5b103fa 0x1df435b48c98622 0x23223b5c76b0d6f)))))) (q (q (q (q (q (w 0x230438248c98612 0x14a2460c3bd000a 0x1e1431445298fbe 0x1f7431447df8cde) (w 0x1c12466c5331197 0x17cc2ad48cf8ef6 0x234e13f82a891a3 0x159a46ac4cf0a65)) (q (w 0x5b42ae48d78b52 0x236e40b864a91b3 0x20e618e85071071 0x2f2335c66d0cd5) (w 0x17e42ac466d8506 0x1c543a288dd88b2 0x7fc0f147458cde 0x1f0c15482a7065e))) (q (q (w 0xa1430648df84fe 0x1c9e39e872691c3 0x6f2471c5010a59 0xa140f148e582da) (w 0x23a6399852c91cf 0x11f433bc71f0cee 0x23ae266843f0e3f 0x1832476c6110c49)) (q (w 0x36422d48ef8c36 0x157a479c4cf11e3 0x208c296455f82da 0x23de458862891eb) (w 0x20ae149882b0679 0x17a2465c8cb0a59 0x189a47cc5ef03fa 0x23f61a188fb9022)))) (q (q (q (w 0x3bc3e948ff85ea 0x240626a852c8fa7 0x23fa348c6750d21 0x14c2481c24b0b12) (w 0x20c43c449058836 0x18a42fa845a920f 0x19cc3c4871b1213 0x1b5636a86d90ce2)) (q (w 0x198e33286630009 0x116a332c3010c51 0x1e242fe86710e2e 0x19c636a86290526) (w 0x1c5238bc689021d 0x87c1ae471b9166 0x17f422d48b3844a 0x24360c981be9217))) (q (q (w 0x243e112821f06c1 0x432488c5010e3d 0x141c3d0491380c6 0xbd433847a18a02) (w 0x161c2f5491581a6 0x6b447382b8922f 0x246605f846091cf 0x1af248dc27f0549)) (q (w 0xc5c32446bd8cea 0x247611985d706b6 0x76a33ac6750db5 0x33408746db9186) (w 0x247e2c386249187 0x34c2fb86d50525 0x76a48ac91505ea 0x241c22d46c38d86))))) (q (q (q (q (w 0x17d431249218c4a 0x1c1638283bc9247 0x18ba492c30503c5 0x17d431449279022) (w 0x1db63b7876c9253 0x14cc2f1892b8e72 0x24be02c810e925b 0x24c636987870d11)) (q (w 0xa52499c1ff054d 0x1f04299493581a6 0x16ac2b44937821e 0x24ee17988aa9273) (w 0x1a2249ec4cf0a59 0x1974002493f9042 0x133c22d465d8cbe 0x1ae63b786b88cbf))) (q (q (w 0x43c0dd89418d1a 0x23ae28088ea9287 0x4224a2c0e70905 0xd6a4a3c45b127e) (w 0x1df4345494982ae 0x4244a5c6e90d17 0x253e1038312929b 0x238a4a8c3810ad5)) (q (w 0x1bb4339c6730e76 0x33c087473b8686 0xa4c2fb862892a7 0x19bc369878512ab) (w 0x1b4e11989168cdf 0x21de34788770525 0x205624188150a61 0x245e22682870c19)))) (q (q (q (w 0x18aa488c4451221 0x255e2c3862b8c22 0x25663c686d912a9 0x232a4adc7930d65) (w 0x18444aec4d50602 0x18924b0c50712bf 0x112424549638b12 0xb7c16e860c92cb)) (q (w 0x164417f862685bb 0x246113809085bf 0x2492113c2490685 0x7fc18a49258616) (w 0x191c42885dc92cf 0x25a628d854290a3 0xd0a4b5c6bd0379 0x1124239494d929a))) (q (q (w 0x25be17d834292db 0x25c6288831d0c95 0x19c618084db0ce1 0xa544b9c5fb0ab5) (w 0x25de483862892eb 0xc0406c84db0fe6 0x25ee4a0810e92f3 0x12044bec5f90ae9)) (q (w 0x33426d87f292ff 0x260e05780e09303 0x18f430281f70549 0x1fa4083498583fa) (w 0x25de4bb845a930f 0x262e308898989b6 0x191a4c6c08b0149 0x136c22d498f8b6e))))))) (q (q (q (q (q (q (w 0x45408b88589323 0x26563be87969327 0x265e00480070205 0x1222453c8a70e8d) (w 0x12324ccc44f0a2a 0x324cdc0f908a2 0x39c083499d81f2 0x26862f98624933f)) (q (w 0x116a4c5c0cd1315 0x41a406c7c7101a 0x211c3a749a38d22 0x15342c485770c4e) (w 0x15ec40f8480908f 0xa040c782a4903f 0x15415d49a583be 0xb400649a780a6))) (q (q (w 0x9fc153891b015e 0x26ae20285d09353 0x26b62e085c310b1 0x211a4d7c5510afd) (w 0x1772423c6110b6e 0x16dc2ba49b18f9a 0x26d62db85dc9367 0x152a4dbc5f30ae9)) (q (w 0x26ee27589b9885a 0x1d1a483c9070c59 0x229c2ad47478efa 0x18b62ca81690c5a) (w 0x1d4a43dc87b0ab1 0x98c1964995932a 0x1d524dec35f06ca 0xc0c31647558ede)))) (q (q (q (w 0x10a428c85488c5b 0x1d3e4ad874e937f 0x16124adc5890c4d 0x270e2da89c1870a) (w 0x27160c980e70575 0x259a3a4c76f0e91 0x259e15482a705aa 0xc94194826303c5)) (q (w 0xada4e3c35f06ca 0xc940f149c9835a 0x273629d848a9397 0x18f24b2c49312c9) (w 0x88443849cf8b3a 0x2746025858090e3 0xa924e9c0270ad5 0x182415449d58c12))) (q (q (w 0x276621b85ee93af 0x124edc3e900fd 0x964492466b8cd6 0x277e0d782ba93bb) (w 0xd941b183291249 0xcce16a833293c3 0xaa23fcc31d0ff1 0x8a415b49e38316)) (q (w 0x1f0c11282ba93cb 0x18740f1822584fe 0x27a62a6857693cf 0xcce3e182250665) (w 0x1c562ee88570e29 0xaa24f5c3990765 0xc5c15e49339266 0x215c2ee49ed8326))))) (q (q (q (q (w 0x136c3fc47858f0a 0x1bc4377485785f6 0x27be3ce833f0ddf 0x19024f8c21f0579) (w 0x204c23f49f38c1e 0x204e308851112e2 0xa9c11288df0665 0x80c321433384fe)) (q (w 0x1036046840c91bf 0x276024804f0139 0x27d60ad832d06c5 0x2c4fbc00701c1) (w 0x27ee4ca864c93f3 0x11c23a9c77d0ea5 0xdcc2b349fd89d2 0xc1c0f149ff8b3e))) (q (q (w 0x3644c84a01861e 0x28162a8857c9407 0x27c619489f106c5 0x25e2406c43f1019) (w 0x1bc435149798c22 0x281e30889708d47 0xdbc1de88cf0de9 0x281c18e8842919f)) (q (w 0x27844ee89c69087 0xc2c131836493c3 0x18ec300856c9413 0x2836434863e9417) (w 0x63a507c5110f89 0x242100c0290402 0x125c3fd404f809e 0x1fee07d88608123)))) (q (q (q (w 0x19c2430c3111309 0x19a4002467181b2 0x198633080048cd3 0x2b2002c6670009) (w 0x1afc0ed40ad8d06 0x76e36081da8ccf 0x8720fac6c903e9 0x1b3c13e421d8d96)) (q (w 0x1a0e38083bc84fb 0xef235fc7030779 0x1c241de46c18e0e 0xef638583bc8d93) (w 0x12b2365c72b0959 0x1d042a744ad8e5a 0x1b3e3bb85fe8a9f 0x1a822ffc7790bfd))) (q (q (w 0x1e4c36546a18f26 0x7d63c381f48d97 0x1b3a256c7870959 0x1dbc33f46cf8f0e) (w 0x17fe3be85fe8cff 0x1a7a347c73d0d1d 0x1bc4340469f8de2 0x2b637880ac8d03)) (q (w 0x199a10ec6f10439 0x1dfc34146678efe 0x19863c086608d07 0x1afa0edc78103b5) (w 0x1dec35346bf8f02 0x1abe3bd86ae8d4f 0x1bea378c77b0de9 0x1dec13e46f58ef6)))))) (q (q (q (q (q (w 0x153e3bd854e84fb 0x1b02002c7630009 0x1cc433d46c18ec6 0x1bee39886fc8cf7) (w 0x19a237ec7310e21 0x1cc436446698e62 0x1aae37186aa8d93 0x19f234bc6e30d2d)) (q (w 0xb143fd467d8dc6 0x1c0647382bc8dc7 0x25d2044c0070111 0x2194148470382da) (w 0xde4006470782da 0x13a42388477089a 0x9ec13c86da8e13 0xa64149816b0e17))) (q (q (w 0x10dc1bb83b48e23 0x21cc3e587068e57 0x1b9c3e5855a8e0f 0x162448183430be6) (w 0x19bc373472d82da 0x36417984db0686 0x1d1c4b982908e63 0x189c3c787890cea)) (q (w 0x160239ec16d0b12 0x97c1894741834e 0x190c31d85f10c3a 0x81c31f47638b3a) (w 0xf84301876f8b5e 0x13a43f8847108ee 0x1de61b384728eef 0x15740f583d310b1)))) (q (q (q (w 0x60c154477b8ab6 0x18ea3bfc27f0efb 0x10a42a0476f8ede 0x11bc1f0876e8f03) (w 0xdac03988328f0f 0x1e4e0d3857e80e7 0x70c3b5c76b0bc5 0x1fc612680630836)) (q (w 0x1fee36b87490ab5 0x5b439e82910be6 0x9844e548658b12 0x239e1b2835f04ae) (w 0x95c481c32906c5 0x1cb24b9c8e71402 0x2192396c24b05ea 0xaea39ec73d0bee))) (q (q (w 0xd0a04ec101013a 0xb4152486585c6 0x26164d2828112eb 0x156a4d2c6f306d9) (w 0x26863e587db1342 0x272e22184411181 0x334087893f08c1 0x1054496493f899e)) (q (w 0xb3442c4a118b16 0xd042208169042a 0x116c0e181c10686 0x1a2c41086b90dd2) (w 0x284e08786890d1a 0x17e415681650ab9 0x1f2c2308459017e 0x1744e54a159042))))) (q (q (q (q (w 0x208444c8292942f 0x7f4434489990e6 0x1b6a50cc6430c7e 0x63a50dc1970332) (w 0xa94153802d0406 0x2876321863f0c0a 0xadc0b281930379 0xa9a50fc27f1236)) (q (w 0x78a4c2c281130a 0x2232510c26104ae 0x10541de488d89f6 0x28963358a238822) (w 0x1232513c58b0bb5 0x3240874a298c06 0x28b627e852c9457 0x28be2f086450a61))) (q (q (w 0x1dca518c24b0685 0x1940064a338d22 0x28843cf4a3580d6 0x28e63b985dc946f) (w 0x28be39f8773145d 0x3ce07980050d09 0x70406880c50082 0x1af4348810f021a)) (q (w 0x116c0308a168083 0x1a1626780cd021e 0xae450bc1011351 0x166a51dc27f0582) (w 0xef22cdc6c90eba 0x14cc29884cb0a0a 0x205c2964a3d9446 0x12fc27d888d147f)))) (q (q (q (w 0x3fc19582b89483 0x291613f82c11487 0x3b43354a478f46 0x43402080d1018a) (w 0x1a12524c691021e 0x26a2525c411082a 0x64c3cf82bb013a 0x70c0de834d00c6)) (q (w 0x246c0b2827f143e 0x12fc5124a1f8582 0x14c4030805d01d2 0x209c08781090a5a) (w 0x7dc50f86bb0d1e 0x804016818f017e 0xb04283891b054e 0x1eb40d98a4704fe))) (q (q (w 0x13ec2964a1f8f66 0x6f2527c4bf149b 0x27140844a51833e 0x27160b280bf037a) (w 0x178c529c4bd1111 0x12fc5164a558a66 0x3140748108945b 0x2966160891a94af)) (q (w 0x296e31e83e50b5d 0x20843fa87c908b5 0x297629687350e66 0xd743218317097a) (w 0xb40c788610406 0x141c15382a5017e 0x6cc523827f0582 0x287e3d68a1f0f66)))))))) (q (q (q (q (q (q (q (w 0x18402e8a570cc5 0x28b43828a231492 0x28b620a84110d22 0x2832524c58d0bb9) (w 0x1ee429681ad097a 0x163451c85b70c8a 0x293c51e86c703ca 0x293c51e4a398e7e)) (q (w 0x2ac410865e947b 0x2fc33487350212 0xaac36286c7147a 0x18402e816502d2) (w 0x1a4435e8041037a 0x3fc15f81931472 0xc7418c831b0f46 0x2ae13f87b3062e))) (q (q (w 0x1db44138a4b14a9 0x1bac37688210d16 0x2ac1a086e70dd2 0x1ea42ea85250cb6) (w 0x197e2658a108157 0x1eb450f80ab0f6d 0x28462618a4c8157 0xf8c03f4a1f9446)) (q (w 0x246c4e282a687c7 0xeb24e2c27f0582 0xf7c1e24a398726 0x292e276883a947b) (w 0x127424585210789 0x1b1c3d18a2301fe 0xb3417b831b063a 0x27143d483430682)))) (q (q (q (w 0x293637786910d7a 0x12f4527c0dd08e1 0x13dc080852d001a 0xe544cd8489091a) (w 0x3252ac4490aa6 0x297e4cd848d0202 0x2004530c3c5071e 0x1cfc52a860d0c36)) (q (w 0x112424a8a4b149a 0x147c1e24a4d84fe 0x3fc245851f8a42 0x271445f87a88a43) (w 0x1cfc37786910d7a 0x14824e2c5070a62 0x148622484951496 0x29344e28a638f46))) (q (q (w 0x19a2055c0ab0f66 0x28ec3d449c58182 0x26ca51dc317063a 0xe543dc89b38a9a) (w 0x10442994a4d870a 0x197e32f84cf0d0a 0x183408088010019 0x9fc52a899b091a)) (q (w 0x1eb42248495149a 0x1a2c41387b70cbe 0x1ba4376888b1042 0x1ea41a186e50dce) (w 0x2ac171830d0f66 0x197e30c83228157 0xae21adc2c106b5 0xcac1ad46858582))))) (q (q (q (q (w 0x133c20a853286b7 0x295618f864a9003 0x299602e80ed0219 0x1e20dcc1b9021d) (w 0x4de09a81370192 0x299e22484950915 0xa9c05f84cf14b9 0x9fc1608a3b0a0e)) (q (w 0x92c3d4830d148e 0xd3423486429477 0x269c04e82b9091a 0x63c00682030202) (w 0x246c06d80dd0402 0xc3413f82c1054e 0x3f441f409d8892 0x1eb4119809c907f))) (q (q (w 0x9343cf87b31476 0x6cc055824b0f52 0x2ae2c48558813b 0x288a51dc61112b5) (w 0x14cc30982cf0d8e 0x14c2167c62f0c4a 0x12542384a698a0e 0xb3c2ec853294d7)) (q (w 0x29b630a8628859f 0x291c3d44a6f85de 0x4da538c7b30496 0x288c33e86c705de) (w 0x1a7c53884fd1326 0x14cc3c78411082a 0x8e412682cf0a5a 0x1f6c47641378486)))) (q (q (q (w 0x1edc2c481370e6a 0x23b209bc09d0f7a 0x1de42ac42cf8b12 0x1ee4006854d01b6) (w 0x11243ff8395072e 0x1ef426a813689fb 0x28b45234137813a 0x116c38e88210e6a)) (q (w 0x24b431285f5019a 0x1ea23bcc5890f66 0x1624317877905f6 0x19141a047798f7a) (w 0x14b45168a470f52 0x1bbc3b688270bba 0x1de43c7878b0f1a 0x1ef42c487b3125a))) (q (q (w 0x3dc07e800c8c8b 0x1de6080899c81fb 0x1e243a384fd14bd 0x112424a87ff059e) (w 0x16243d986450f5a 0x4dc04e87bd0f6e 0x27604e87bd09aa 0x4de10882130c91)) (q (w 0x13f610882130c99 0x1c32322c0bf021d 0x1662386c4210d06 0x19ac37b48ed83d6) (w 0x1bde00e836d86da 0x264e13f82c1054d 0x1d162c983690e89 0x27a24cec2e914d9)))))) (q (q (q (q (q (w 0x43a109c213041e 0x272a516c06101a2 0x297e22d846106d2 0xfcc538c3f90ae9) (w 0x29d6186899294e7 0x156253bc3cd11d9 0xc3448d4a798a9a 0x11245354a7b8582)) (q (w 0x29f62d2832c94d7 0x1d7a53fc6050c7d 0x192a540c8ed0d8e 0x15f2541c3190c32) (w 0xfc43234a85872a 0xcf2543c5050a62 0x9fc3424a898632 0x2a2e018800c8d0b))) (q (q (w 0x70a546c5070a59 0x12aa547c16f00c2 0x422548c449092a 0x1ae40e04a938d1e) (w 0x25040e14a958d1a 0x17cc5434a97821e 0x2a6e18b864a9533 0x123a54ec0ff057d)) (q (w 0x18643244a9f89ee 0x1b243ae85969543 0x17163b285c49547 0x17c23b2c6f50e09) (w 0x2a2253ec36114fa 0x8fc36242e985d2 0x6b42bf4a89846a 0xca41ae4aa58b92)))) (q (q (q (w 0xd72554c2c1154f 0x25ba555c2c10656 0x2162556c73f0dde 0x1cd4377874505d2) (w 0x1d1c46e4aaf8e7e 0xf2431287891062 0x2abc299870d0b26 0x23763088a670f5a)) (q (w 0x26764ce881105d1 0x92411a823f11b9 0x2abe27d850509ee 0x22d61a088b50381) (w 0xbe442c831b032a 0x31406888af0cc6 0x18c0208a130f1e 0x1064ce87050e1a))) (q (q (w 0xd0417c831b11b9 0x105c3a286e70686 0x299c29987ad0082 0x13ec28284f7155a) (w 0x141c3d180ff155e 0xb8c45740418f66 0x65617d88ca818b 0x27426a86110082)) (q (w 0x122a020c7a90f6e 0x40424647458ef2 0xe3c51e48dd872e 0x266c2388473096e) (w 0x3407c80db017a 0x1ffc13f874511ba 0x1bbc19e44b78892 0x284e26787ac933b))))) (q (q (q (q (w 0xc6c51ec2f70d89 0x2ab61a083430632 0xb9c40dc81b0679 0x2a0c42c4aaf8c32) (w 0x1a2c374833c9507 0x1e8c2908a129563 0x4ca559c7bd0a0e 0x3cc38680a9079e)) (q (w 0x1a7c39a81090a66 0x297c38e88210d22 0x18402e8063019a 0x1cfc34888c2956b) (w 0x24fa55bc5331187 0x43a49fc70d06d2 0x3345568ab99296 0x24fc12484170d92))) (q (q (w 0x1eb45598ab5156e 0x13ec28387a30a42 0x24fe3de87b30a0a 0x284c25bc495096d) (w 0xc7422180f2955b 0x1a4452e845b0212 0x14b439a88210e7e 0x18402e8aad019a)) (q (w 0x2743d48041127e 0x1edc3d984b70f5a 0x230e461852c955b 0x230a559c0ff0f45) (w 0x12dc3d68aad099e 0x27402087b7127e 0x2972020c7a90f66 0x147c24748c3819a)))) (q (q (q (w 0x594486493f81fa 0x2fc07382ad0576 0x1a4435e810f021a 0x14b4465873f05c6) (w 0x243613f82c109aa 0x6fc0c98a170575 0x594087868d0d72 0xb0453a8a7b017e)) (q (w 0x291a50bc30d04fe 0x186c1e24aad8a0e 0x18944538558956b 0xd82453c5930792) (w 0x29f255bc26d02ae 0x1944136843b02ae 0x10455687b294fb 0xb8c50a8734955b))) (q (q (w 0x184426a88cb0a5a 0xab250ac6510f7a 0xe0c492802f0062 0x17c42f783e10b92) (w 0xe541d78367142a 0x1b1250ac7ad0f6e 0x19a42ca831f0642 0x1fd452b86250c96)) (q (w 0x1cd439986910fb6 0x184426a852d0e7e 0x1eb452386510f7a 0xe5c0d84abb896e) (w 0x9fc11282bb0922 0x15d41f6852a957b 0x1a1c345888b0e6e 0x17b42d383c48e6f))))))) (q (q (q (q (q (q (w 0xc942e9844f03c6 0x39c3428225157a 0xfac2e087370212 0x169e21d826d0582) (w 0x3342d388f514bd 0x1ee42a68abb099e 0x1eb416081b3142a 0x18402c87b7096e)) (q (w 0x1e7c21d826d00ba 0x1ef22d3c7bb00c6 0x18444864737942e 0x169e2d387378e6e) (w 0x78a486c4d50f79 0x18742c0857d0452 0x190c31f85a50c02 0x285e2e383c4942b))) (q (q (w 0x10404e85a70f65 0xc5c1ae45a7955a 0x18444658a5d05c6 0x1024005809294bb) (w 0x80401680a101c2 0xc3453a8a7b1552 0x133c0668a5d0f7a 0x2aec13687ad0582)) (q (w 0x174031879f0876 0x1edc0d9805900c2 0x24e39b84b7148a 0x806212842f0789) (w 0x10455680930b4d 0x1063d9809d0f76 0x22ba049c3c309e5 0x187431e409d9162)))) (q (q (q (w 0x12de51f87c48813 0x18f22d3cab90681 0x1cde0f188c90b4a 0x299452b8a2d0cc5) (w 0x28fe30888ca9163 0xbec47b4a458a0e 0x23ec19e48f789aa 0x141427d86c891f7)) (q (w 0x23de30888f694af 0x297628284fb0e09 0x1c4a461c4cf1185 0x20a42964a5f8eea) (w 0x25064a0810c94cb 0x78a556c4cd0a59 0x14c255dc26304b2 0x14a255ec10f0f82))) (q (q (w 0xe3c1e245298c22 0x2b0606d800c957f 0xed2561c4490ffd 0x249c1a14ac586ea) (w 0xd0a493c2f90b22 0x9c1d54ac79022 0xe0c1d540278766 0xc7428388809593)) (q (w 0x2b3606d84729597 0x2b3e283831d1185 0x14b4411c82308b5 0x25d64ba82a695a3) (w 0x1ac1ba84310759 0x228630888a095a7 0x1772258c4b10c41 0x1db42ad89e9036a))))) (q (q (q (q (w 0xe5c080848e95ab 0x14b440b864695af 0x184456cc5b7102f 0x96c04580a295b7) (w 0x2b7e19889c895bb 0x1742570c3850765 0x2341e24ae38802 0x84e109834095cb)) (q (w 0xe2a539ca730a61 0x221c22c4ae7808a 0xfb42ba474b8e96 0x28a539ca7307e2) (w 0xada574c0a50042 0xbd43134aeb8342 0x2bbe28188ca95db 0x13c627a83c109e1))) (q (q (w 0x1fa27ac4d50fc1 0x2bc605180a50042 0x2bce28e84230a91 0x21462db861110a1) (w 0x14e257ac403073d 0x193c31d45398a6e 0x2be6274847695ef 0x240a57dc59d0c75)) (q (w 0x271c1838a011576 0x274602489d0938f 0x1ccc57ec7d908fd 0x1f763ee852e95ff) (w 0x14b2580c5f508fd 0xf5409c4aff95fe 0xc042fa88ca9607 0x14b439a88211406)))) (q (q (q (w 0x19444e34b05899a 0x2c1e33e8a22938f 0x2c262f0892b0a65 0x2c2e46585f515fd) (w 0x197632e86f306dd 0x2bba379c22d13c9 0x12324f2caff0bea 0x17d457e4aef8892)) (q (w 0x20e629888390e66 0xaf2028c0510361 0x236c2964afd8326 0x2c362de864691b7) (w 0x11ba055c54d0155 0x44409a4b0f8892 0x12641bb846e9623 0x1f64445897e9627))) (q (q (w 0x2c5620785e092ff 0x190a58bc21f0361 0x10dc2f84b1989d2 0x2c7609381409637) (w 0x156a4b9c15d12e5 0x111457f4b1f8a9a 0x2c8e26084f91643 0x108c2a083590a85)) (q (w 0x129c22d4b258a32 0x2a4c36c44a7893e 0x11bc01784709527 0x2ca60658108964f) (w 0xa4a49ec5011279 0x125c2a04b2b90f2 0x136c04e4b2d886e 0xe442be4b2f85f6)))))) (q (q (q (q (q (w 0x2a162a88a849663 0x11ca599c2030319 0x9c5644b3586ee 0x10dc24b85a31593) (w 0xc3c31e4b379636 0x25ae4b5874c9673 0x2cee24584030919 0x2cf63ba86d10525)) (q (w 0x11da59fc2490681 0x14c2454b4189ce 0xf842d74b438912 0x2d1e2ce8568968b) (w 0x15662ac87cd0bb5 0x1f36003800b01bd 0x2d2622484951495 0x102241fc51b107d))) (q (q (w 0x8242d844098b3a 0x2d362a8856a9697 0x22525a7c51d0a85 0x194c42f48958a2a) (w 0x2cae595845c96a3 0x18ea5a9c8730525 0x81c2d84b558c06 0x2d6617d898a96af)) (q (w 0x1782338c6110ce1 0x20643264b5b8496 0x10941bb83aa96bb 0xffc1d64b5f871e) (w 0x2d8e281852c96c3 0x122a587c377161d 0x181c2b34b65889e 0x15ac599856696cf)))) (q (q (q (w 0x10dc1da4b338c0e 0x18be179862e96d3 0x26aa5b5c64f10a9 0x11ba5b6c7410de6) (w 0x69c15d4b6f89d2 0x2dce16182a696e3 0x2dd6161818511a5 0xeb25bbc46b0ad5)) (q (w 0xf841c14b7980d6 0xa925bdc3ab004e 0x212a5bec1850502 0x12c1cf484b84a6) (w 0x2dfe1d583b5080a 0xe0e017846d0705 0x23d626788f511e5 0x2e061eb849f0779))) (q (q (w 0x2e0e26686110fc1 0x1d025c2c0310319 0x109c2064b878aa2 0x13343088816881b) (w 0x113406d866c9713 0x138c22788949717 0x2e3621683c4912b 0x840e64b8f8846)) (q (w 0x1c2c14940218052 0x184418088ac8e17 0x20ee273883a915b 0x20325c8c3ed0719) (w 0x1e5c3254b93897a 0x13540ca45ff8bfe 0x2ac65588108832b 0x169a5cac68f021d))))) (q (q (q (q (w 0x1df22d3c0630492 0x1254561477d81ba 0x60c01181d29587 0x2e663fa87c8972f) (w 0x11fa4d7c1ad135d 0x18c0874837906e 0x2e7630582a89737 0x2cd25cfc1891271)) (q (w 0xb825d0c449092a 0x1d4c2bb4ba38162 0x27ee4fd8576974b 0x263a5d3c4f7131d) (w 0x2df25d4c6110a02 0x11d2182c2c7060a 0xa1415b4bab86ee 0x2ebe13381d4975b))) (q (q (w 0x11d2444c2e31111 0xffc2a54bb18c06 0x2ed618e833c9767 0x2ede21b84990a95) (w 0x2a1c1f685f51171 0x120c4e188369773 0x2eee43c845a9387 0x17c25dec2f30531)) (q (w 0x263a5dfc5a30866 0xfa45a54bc1932a 0xe0e1ef83829697 0x20fa53bc5d914ed) (w 0x1254587483f892e 0x1cae24c872a961f 0x2d7a3bfc2c30efd 0x12643844b5f892a)))) (q (q (q (w 0x2c9624b8b248e13 0x229a4f0c2c113c1 0x194c4b948a78796 0x1ce06b807292e7) (w 0x249a049c3bf0125 0x140441c40d7848e 0x249e3278b369073 0x9ce13981dd04e9)) (q (w 0x38e071800901c9 0x3963d2806f0f3d 0x9d63d280670019 0xef259bc17d14f5) (w 0x236225fc4bf0996 0x3244e248d98a9a 0x2f0e0ba8294938b 0x2f160cc805d037d))) (q (q (w 0x9962d282650be1 0xb8c22d88790531 0x21e631d863d097a 0x1d725e3c5530c19) (w 0x10e42a546fd8dfa 0x2f2621b85468ebb 0x1fa608487e90f8d 0x25de2fb85fd12ed)) (q (w 0x190a571c22315c5 0x15025e5c5a50622 0x11fa5e6c4370932 0xe1c4604bcf81d6) (w 0x1f1c23e80eb17a3 0x2b0606e8ac097a7 0x2b0423a83a308e1 0xcc1f3807c97ab))))))))) (q (q (q (q (q (q (q (q (w 0x23444ad446788ce 0x2ece5d9854491a3 0x2f5e19582c50579 0x2f6610782190bc1) (w 0x1c0a586c5f51619 0x20644c74bdb8f96 0x2dce13f8b729033 0x21625eec2f90c51)) (q (w 0x15742ad83d30b1a 0x2f861ca899897bf 0x191a5bcc37916f1 0x53a5f1c6170a12) (w 0x144441b4be582b2 0x142c23f4be781de 0x1bfc1c64be981de 0x1424287885897d7))) (q (q (w 0x2fbe13c87d697db 0x2fc63b785ab0c75 0x14b25f9c60708e9 0x20aa5fac5310796) (w 0x2fde18e85071126 0x19aa397c6c10e5d 0x31c0a08143007e 0xfc41de80d5024a)) (q (w 0x1a84296853117ea 0xcf437688270dca 0xc74283888d0c9a 0x91442c403f97ee) (w 0x34c41540c78e1a 0x4962a8879281ab 0xc7401f899d0f39 0x156c1e98598807f)))) (q (q (q (w 0x50e0b6854d11b2 0x17aa122c59d0cb5 0x27ea1e9c20303ee 0x1aa23c9c54d0b6e) (w 0x66a4cec1790cd2 0x19324fdc6c30d5e 0x10bc2f44bf78a1e 0x3e42454bf98b46)) (q (w 0x5b414a4bfb88a2 0x75401281ce97fb 0x3006302863a97ff 0xc4a601c0ef0fd1) (w 0x246a602c1dd03c2 0x13e43824c078586 0x3644aa4c0989fe 0x25563ed887309b6))) (q (q (w 0x1f5a03ec20900f9 0x8c1d647d785e6 0x1df2605c37908ee 0x37423a477d8586) (w 0x180430482e0981b 0x30463d087c4981f 0x304e2bf80550af9 0x305638286f50719)) (q (w 0x26b260bc6110fcd 0x306632487c50a1a 0x1dc260dc59110b1 0x14415c4771905a) (w 0x25ac2ad482d856e 0x1a1402882b692d7 0x18c0e0405184fe 0x2fae3358bea983b))))) (q (q (q (q (w 0x251615f83851289 0x307e2b48b850acd 0x1902610c4470d9d 0x2c400644ef89de) (w 0x11245934c23805e 0x12f44714c2589d2 0x7b40f8855a984f 0x30ae10d88589853)) (q (w 0x264426d897714bd 0x133448a4a5f85f6 0x21407d8056985b 0x9fc164405780ca) (w 0x3bc3e84c2f857a 0x30c650d81bc8fa3 0x1d3e472874f13d1 0x30ce4bf86870211))) (q (q (w 0x1cf261ac1650531 0x6d42bb4c378602 0x6d63e58753163e 0x1e2c445874715a9) (w 0x2b562a687830f12 0x2162532ca650685 0x263a61cc58d0b16 0x5b414848bd917a)) (q (w 0x27be4f78c169877 0x14261ec05903a9 0x9e414840518582 0x14142e08646987f) (w 0x310e03089529883 0x31160b7836b0ab9 0x25a2623c50f0779 0x2c3423e4969892e)))) (q (q (q (w 0x1b741914b0d87da 0x184c24f86249893 0x31363f682949897 0x14b429884c11445) (w 0x3ac078866a989f 0x1854176862698a3 0x263a62ac85918a7 0x288c2984c578c22)) (q (w 0x316e162836298b3 0x1b1262ec4390a8d 0x316a62fc31b0632 0x26dc3f34c5b8656) (w 0xa640b3871098c3 0x318e0c9857a8e23 0x263c632c5f30aed 0x287c2984c678b6e))) (q (q (w 0x85410d8576943f 0x174078810a98d3 0x31b63348c5e98d7 0x314433583890901) (w 0x2f4c1c38a7098df 0x11f41fa882e94e3 0x29c43824c718a1e 0x222c3ec843f0cc6)) (q (w 0x31ce21c83ae94e3 0xec41d784370935 0x11e41c2892f18eb 0x31e611789aa98ef) (w 0x189a63dc1590a95 0x83c0cf4c7d8b2a 0x38263fc1bf0386 0x320653a8a7b005a)))))) (q (q (q (q (q (w 0x12fa641c0630385 0x1140df44bf98a2 0x6fe078805d0902 0x321618686531439) (w 0x321e07880eb0cb9 0x43c644c0170cb9 0x233a645c0eb01e2 0x120408583f3002e)) (q (w 0x323e00b810e991b 0xf443e384a71919 0x129e21f845b08ba 0xa62646c16d1779) (w 0x116a648c2f102e6 0x243c15f4c93898e 0x243e32983611432 0x31f264ac43f11e5))) (q (q (w 0x10dc1d54c7d85f2 0xe342b98774992f 0x1fd41dd84a317c6 0xeee2ce85f0871b) (w 0x128e1c3819710b1 0x15ce63389ed10dd 0xae24f6c1af0b01 0x78a54dc60f1536)) (q (w 0xae464cc3250652 0x327611b86c29937 0x327e0b382f10531 0xef252ac61914a9) (w 0x193432583f50c2e 0x29de53b81c29943 0x1c0c14c81f10b31 0x29fc487459982da)))) (q (q (q (w 0x29fe195835e921f 0x328e30c82cd0c95 0x1b0a1f6c3ed0a61 0x1c12121c2430472) (w 0x3272652c4d7098a 0x16742b74c9d8482 0x30fe1768c3e994f 0x116c22e83d10cb9)) (q (w 0xb8c61a8a0a9953 0x2dae2ce8b6b0c9e 0xa6261ac28b0ee9 0x159a655c16705fa) (w 0x16ac0c64cad8c02 0x29460f68a50995f 0xaf2658c65513c1 0x65c0de4cb381f6))) (q (q (w 0x32de12585e2996b 0x2b265cc5a50cb5 0x16d42f740ad8226 0x9a450489f49977) (w 0x1db42ee4cbd8caa 0x3306183884a997f 0xd941af83251095 0x2804425890286cb)) (q (w 0x1202481c365060e 0x17dc1484cc3807a 0xb9417886c4998b 0x33166628628998f) (w 0x332612a825f03c5 0x2ca20bcc24702f1 0x6146034ccb81de 0xcc419781e2999b))))) (q (q (q (q (w 0x316e6608c5a999f 0x18f42f882231191 0x33062d1842f17f2 0x12b2668c3dd075d) (w 0x7c6544cd38c26 0x2b613d80ac99ab 0xcea66bca0106b9 0xbc44ce4cd9847a)) (q (w 0xdac4604cdb803e 0x337e2dd85e099bb 0x27625b8c27f16e1 0x32ca5bfc26916fe) (w 0x316c1b24ce1834a 0x78a1b2c65302b6 0x333c43f4c5b85c2 0x33961888ce39192))) (q (q (w 0x41c0d082551879 0xc1442581d6987b 0x21a431e4305830a 0x339e2df864890d3) (w 0x33a65c389ab0249 0x33ae32784290a8d 0x1772676c1370675 0x16746564cef8b7e)) (q (w 0x6440e74cad95f6 0xcbc4384cf197fe 0x7c2ab865c865f 0x155e22e829507a2) (w 0x280c26d8301120d 0x3ec07a800c90e3 0x241e4d5857e81eb 0x204a501c92b0bc1)))) (q (q (q (w 0x1f2c58f481381de 0x133c4114cf382ca 0x297a411c43f127a 0x24cc671493d8c22) (w 0x153449e87bd054e 0x9fc07a8b710f72 0x1dfe3bf8b750f6e 0x19341fd85f30ef5)) (q (w 0xcfc0a2897114aa 0x1bbc35187cb0f36 0x1c9c1718165041a 0x232426387290e42) (w 0x20343e382a70552 0xc7442b80ef0f7a 0x1edc3bf87a30a22 0x17ce13f843f16ea))) (q (q (w 0x1dfe30882fb1311 0x13641b480771065 0x23240d08b96927b 0x1ef413f80f512ea) (w 0x316a4c4c43f0efe 0x2c466789e710fe 0x25d460380e102fa 0x9fc22b898919ca)) (q (w 0x262621f877f0f7a 0x44c1fd80371181 0x51422e864d002e 0x20843cd81070282) (w 0x1c8439386910d46 0x1f1c26c84c70e52 0x144418e80ef101a 0x10fc2f989890f46))))))) (q (q (q (q (q (q (w 0x10fc3bf4037819a 0x1dfe05789f68be7 0x221c3c680c516e5 0x29d43de84db1322) (w 0x1eec4b187b69313 0x203c0628cbd199a 0x221c280878d0f6a 0x184426d8991101a)) (q (w 0x265c640813b0f7a 0x39c057877f001a 0x1ea44c4847908ae 0x326443f477f887e) (w 0x326a4c4c30b124a 0x1dfc4c48c0702fa 0x33401b827f0f52 0x1d543cd8c66806f))) (q (q (w 0x1e9a3bfc7250e4e 0x133c4064037806e 0x9d405782bc9313 0x2e5c0e781d30442) (w 0x6840c28b750366 0x1ef43db8ccd1192 0x27de16187a69323 0x200c4ad4037806e)) (q (w 0x297e21f8b589007 0x2d6626d80cd1241 0xf125b8c5c90afd 0x2bfa215c42b086a) (w 0x14741e244358a06 0x301e28e8cea972f 0x251a62dc5cb0bd9 0x2943cf4cbd819a)))) (q (q (q (w 0x2bee3278afa99c7 0x78a4dbc5b7136d 0xf0429149399272 0x2df44ea89388a47) (w 0x74c0eb821f1192 0x2df637787729273 0x24e23a5c74b0ab9 0x4dc6774939830a)) (q (w 0x33d60f385dc99d7 0x13fc20883871029 0x306e2c78c1a99ef 0x276243dc87b08b1) (w 0x33240f183c50b96 0x190c30e861b0b46 0x193c21b889f0c7e 0x33e63c686249993))) (q (q (w 0x1dba67dc4db1979 0xe2440f4cfd885a 0x3bc67287a2903f 0x15ba67fc2c301ce) (w 0x251a2cfc59f06e6 0x25e401b4d01899e 0x143c01e8c1492f3 0x1c8408587c70902)) (q (w 0x33b2681c43f0d12 0x5d43858ced8636 0x1c7433a82991922 0x117444c86e70f2a) (w 0x25e64bc87bc9a0b 0x311a677c23d19dd 0x10fc68187c718de 0xed41fe839e988f))))) (q (q (q (q (w 0x30d43894d078762 0x15ba61ac45d10fa 0x129a684c18706f6 0x1b643ec868f110e) (w 0x1a240854d0b8da2 0x343600f80151132 0x21cc3eb48c19182 0x344618d89fa9a1f)) (q (w 0x20a629988290685 0x208a4d3c9a70019 0x345601b8d1381b2 0x345e26b84c510b1) (w 0x14ca68cc2870019 0xd2c5d64d1b8836 0xcc415f434b9096 0x33a60d38ce9175b))) (q (q (w 0x21c24b0c9610f45 0xbcc59548718c22 0x2f461c48bd09a3b 0x117268fcd130f69) (w 0x208414a8ca9003e 0xda466e4d2190e6 0x194c28087b499bb 0x1a240844d238f52)) (q (w 0x3412692c0d31a1e 0x30d62fd85f7186a 0x33ba682c27b19ba 0x198c1de86c30b16) (w 0xb9433a8bc30cd6 0x1174595871d05e2 0x1da40758b2b99ba 0x10fc6828d0f1a4a)))) (q (q (q (w 0x42a66ec03701a6 0x3c434487211986 0xbcc62f8ab09987 0x324422e83690d92) (w 0x3c466188731042 0x348c069843f19ba 0x143c32787bb006e 0x33764bc87b50a12)) (q (w 0xa6413d84d91181 0x34c17987d7197a 0x348c069843f1a16 0x25e4284850f006e) (w 0x34c68e48c199ba 0xa4c66d893499df 0x323c6544cdb81a6 0x33bc66d86d9110e))) (q (q (w 0x6cc21f8d210d12 0x25e401b8d2301a6 0x323e46080eb19ba 0x1174654801f1779) (w 0x1d643a886751042 0x33a43dc85b70aea 0x11ec64782770bf6 0x10fc46080e701d6)) (q (w 0x1eec01b8d2301a6 0x1ed428887a30c9e 0x230666e87b712f2 0x1aac14c81791299) (w 0x116c1e883bd05e6 0x330c685882108ba 0x3374460800101e2 0x193c3dd850f0a12)))))) (q (q (q (q (q (w 0x34c0d9843f0f6a 0x601b89791a46 0x117422d836b097d 0x14040004179887e) (w 0x12fe06987e88003 0x1da459546ab806e 0xd0a3b4cd051a1e 0x21cc62f86e7048e)) (q (w 0x19a417987d71056 0x34c21f845d06d6 0x1782460c0f101d6 0xa4c5868bf7066e) (w 0x19d43ec87f50eda 0x230438e87130e32 0x3ac07887690b7a 0x10fc01b80d30d56))) (q (q (w 0x67411e821c9183 0x2f4c3628c5f07ee 0x1c8c3568c9108fa 0x1e5c33086690cea) (w 0x30d4323836b0f3a 0x16f446085f704f2 0x6cc21f8769076e 0x3c4075803701a6)) (q (w 0x317c2ff419d8d56 0x19a422d8c910aae 0x11f210ec45d06d6 0x87436887d9071a) (w 0x116c1b58c510dfe 0x3ac069843f08ba 0x192a10ec61701e2 0x1fd46488bc318da)))) (q (q (q (w 0x87438e87130cea 0x185c07880eb01a6 0xe362df8880843b 0xfde3628c5f047a) (w 0x32440b9858d0ff5 0x30d41b5866907ee 0x67410e85fb04f2 0x10fc35580eb01e2)) (q (w 0x319a0cec03701a6 0x2e1c3dc886f1a22 0x222c3fa847d070a 0xbc417287130fb2) (w 0x10fc66d829308ba 0x1edc01b80d30366 0x1ea432787bb033a 0x44bc87b50ca6))) (q (q (w 0x233a10ec0f101d6 0x1ee21fbc3d112a6 0x2e1c64483f7070e 0x117422d838507a2) (w 0x1f64347888708fa 0x34c21f86d10db2 0x5c1fb45578f6e 0x208422e845b1952)) (q (w 0xe1c3ce87950d22 0x33a43dc88bd131e 0x155c10e82770bee 0x12fc07380eb01e2) (w 0x34c60187a3087e 0x1eec0ce87b7006e 0x1ed432987a90c9e 0x1ee210ec00112f2))))) (q (q (q (q (w 0x2f8c4c785b5024a 0x322c25341258c2e 0x1a44410872308ba 0x4943ce87950f2e) (w 0x6743db821d0772 0x194c32787a90f76 0x34c4bc843f0f6a 0xeca10ec001006e)) (q (w 0x14c402c840f10ce 0x1a443ec8735021e 0x126c38e87131042 0x10fc22b84790a4a) (w 0x3ac64443f781a6 0x103c1d544a781e2 0x1cfc23e8531070a 0x43c34386910fb2))) (q (q (w 0x149424d843f094e 0x129e1b3845708f2 0x10fc00088f50439 0x13ac1e24001806e) (w 0x102c0a9421d89c6 0x17fe18e886e8817 0x12f406c8bbb0fad 0x1da62888c028d57)) (q (w 0x8ec19c47fb8f46 0x32445f78c5f0d8e 0x1a2434788730dda 0x3142433c2f301a6) (w 0x219c084810f00be 0x10fc49e83bd0d92 0x142428782f301a6 0x1a7c5888be4917b)))) (q (q (q (w 0xf14073871d011a 0x138c2758cbd08b6 0x1e7c0ac8c5d097a 0x34c21f84f7117a) (w 0x69c15f48bd85e6 0x227c2e98ccf1183 0x190c6008c0517f2 0x145c1e284330b46)) (q (w 0x333a586cbc9180e 0x4d40888151113e 0x1c7428e84290d3e 0x138c275845b078a) (w 0x54621f8b0d097a 0x3144433805f12a5 0xbcc49e83bd0d92 0xafa433c43f01a6))) (q (q (w 0xa1416b8155009e 0x333c30d863f0626 0x95446085d2809f 0x168c5fc8bbf1802) (w 0xf1428b804e82ab 0x10dc44f8ccf02aa 0xce662f833882ab 0x43c6488139012a)) (q (w 0x1bbc34886750d3e 0x116c039871d0cd2 0x219a039c2f301a6 0x12f4263815507d6) (w 0x5440ac879f00e6 0x39c07580f10f76 0x10fc45e87e9033a 0x34c00089790512)))))))) (q (q (q (q (q (q (q (w 0xdc17987b5066a 0x1ce01b80d30ff6 0x18241428b7103c5 0x1ca04acccf057e) (w 0x1bc41b740739a2a 0x1c1444c8d0d02a3 0x342c26c86890532 0x34c21f8cbd0212)) (q (w 0x10cc1e2415585e6 0x2bec3b1861b0852 0x186c5f8804e833b 0x151c211842d078a) (w 0x335414c404f98ba 0xdbe43988211132 0x93c378c3430dce 0x1eec02781590f3e))) (q (q (w 0x4144843f033a 0xbcc3db833501a6 0x3c407580e709ee 0x25e4287850902aa) (w 0x13e01b80730f6a 0x4408c86630d25 0x1a7c0878139026a 0x116c13c871d0d22)) (q (w 0x3c402784bd0d56 0x143c284815501d6 0xbcc03980d3087e 0xa62027c13b006e) (w 0x91c2ab870b002a 0xd0c08781250636 0x1b9c3448795067a 0x10fc0ce87bb06de)))) (q (q (q (w 0xbcc3db83350512 0x1ed43f480f101d6 0x7bc4ce411981a6 0x43c14c8139002a) (w 0x1c7434886750d3e 0x3c408c84bd08b6 0x10fc02787e901d6 0x34c00089790366)) (q (w 0x1fec01b82f300e6 0x129a027c03701a6 0xfdc22d845d0996 0x140425f80d3087e) (w 0x13e01b8073009e 0x190c3dd83531635 0x17ec2ad85870b1a 0x49c3628173052e))) (q (q (w 0x51409f831f0642 0x19ac33483bd0106 0x1f2c083805b00be 0x1a443518675015a) (w 0x136426387290e42 0x34c21f880d0f8e 0x240c4b9879f006e 0x1e8c28880ef0002)) (q (w 0x13c3d482c506ca 0x17c32e407392f2 0x2084083845d00b6 0x1ca43908691015a) (w 0x10fc40687c709b2 0xdc03980ef01a6 0x1e8c28889730f3e 0x13c3d482c506ca))))) (q (q (q (q (w 0x3bc2888b9312f2 0x25e416283650f46 0x13c3d4803701a6 0x1ce25e894680b7) (w 0xe7a02dc05b0f69 0x28045bd85cb0b92 0x17c41ae85ef0b3a 0x103c20d87bb04d2)) (q (w 0x133c41087350a56 0xcac0ab879f11e6 0x10fc23c84570dc6 0x2b628082c51206) (w 0x9a42d28c9906b9 0x3bc4c44107858a 0x140405687a30233 0x11e4292849b01a6))) (q (q (w 0x13c3d4805b08ae 0x64bc80370002 0x30ca01bc7550ae9 0x42202dc0f10712) (w 0x24ac29840ad81de 0x1c9c23e41258bb6 0x4fe41a845a824f 0x1fd423f80e70ae5)) (q (w 0x16ba0aac7d91116 0x1abc64e419d9376 0x24d463f81c304f2 0x1a2434688730d72) (w 0x18c3f4810f01e2 0x296c50c43f781a6 0x288412b82610c3a 0x1f045cd426186c2)))) (q (q (q (w 0x10ec65d449b920a 0x261c3e344a784da 0x132e1718298897f 0x239c1b183071441) (w 0x12fa295c32b02ae 0x326a2abc0ef0a22 0x1d2438145739306 0x16be38e87190cea)) (q (w 0x1c4232ec5030231 0x1a4e078871d0cea 0x19d43e585870e05 0x12f439487210c86) (w 0x1aae21f880d08fe 0x12fc685805d0e21 0x19d414c476381a6 0x1aac3e382e30e52))) (q (q (w 0x2224381483582da 0x7fc0c648678532 0x22262e385ee83ff 0x18741e282011576) (w 0xdcc5c28b390c36 0x15442ce85670ad2 0x159c657856a9183 0xdec0c5856a9257)) (q (w 0xf1421285f0927b 0x159c30d8abb06e6 0x260e42581d492f3 0x273c204860112f1) (w 0x2fc53a49798b3a 0xdec0c38b4c930f 0x222c3fa8c669313 0x600087a4933b)))))) (q (q (q (q (q (w 0x1e7c4ddc063152d 0x1ed2510c23304da 0x16943d18b1b0cba 0x1e7a32ecc990656) (w 0x203c0ab850107ee 0x19741b087690f46 0x25e43db816d1442 0x294c38143f781a6)) (q (w 0x21cc41087cb08b6 0x116c2c585ae8cbb 0x143c28484bd182a 0x52c35584810a8e) (w 0x23940c982bf01ce 0x10e430e828505c2 0x1ed44dd879f146e 0xd543b487a31a26))) (q (q (w 0x5b43dd8233068e 0x197466187210d6a 0x1aaa0a5c43f01a6 0x16be06980ef0a22) (w 0xd844ddcd13101d 0x52c2d787a30656 0x88c4d7414b87ee 0x15f4158840a8b5f)) (q (w 0xf141c8851d0b02 0x1e8c3da84eb09c6 0x16bc50c87691a26 0x1544069834706aa) (w 0x34c3b489ba868f 0x241e48385808817 0x102c1b08329055e 0x52c3db8551068e)))) (q (q (q (w 0x2e6a0a5c7b907ee 0x1e7c38e83478d22 0x1e8c407815711e6 0xfde069843f0ed2) (w 0x1e7c3d180630aad 0xfdc1af88e70656 0x52e000814b01a6 0x138c2758ae50149)) (q (w 0x18c3cf8c5d0872 0xb043d3440b80b2 0xf12473c14b0aaf 0x1e8a4ddc61b0846) (w 0x39c07787c30656 0x10fc50e84bd128e 0x320405787009443 0x1fea529c45714ea))) (q (q (w 0x15445cf8a53065a 0x3bc3d147fb9442 0x12f4430880d1556 0x288653d8a1d031e) (w 0x1ee447380cd0ff5 0x1fee0d9814b0f4e 0x2cdc473cc99056d 0x1e94163827f034e)) (q (w 0x1ee40a587a70ff6 0x11f41c285808297 0xef415f850f0c12 0xdac6818c5101ce) (w 0x116c22e84c709b2 0x1b6443987d9110e 0x1edc0b682990da2 0x1fee3dc81ad087e))))) (q (q (q (q (w 0x13dc394840b1345 0x268e21f87630902 0x54c0a685170245 0x1ed44d180e7057e) (w 0x160411783851a26 0x1e9c2aa8551135e 0x3343b487a3041a 0x1ee41a787fb035a)) (q (w 0xcb43d38a0105c6 0xc3406687690f46 0x9dc56f4123861e 0x43c34488730526) (w 0x48c1b18a3700c6 0xfdc3b487a3065a 0xc1c18782e30f72 0xc343d380cd1402))) (q (q (w 0x1e9a091c0010296 0x1ed4691843f11ea 0x48c32982c10297 0x52e329814a829b) (w 0x1e7c0ab8a3706b5 0xa9c08d80e0845f 0xc9c14082e112ea 0x126c3d1822f0c3a)) (q (w 0x261c08cc4570232 0x348c0a6814b045f 0x194c3da86510f76 0x344c3d3414d8246) (w 0x40a6830d064f 0x48e09186530f6a 0x187464c8a3706c1 0x12f4321863f0b56)))) (q (q (q (w 0x12fc40687b700c6 0x5363d380d30d56 0x234196cb9b0f3d 0x1c7428e869102a6) (w 0x138c275845b078a 0x1e8c195890f097a 0x1ed40a680e701de 0xfdc069843f064e)) (q (w 0x31cc3cf414d8f4e 0x120402c8063070a 0x1a2439083670216 0x15340b6865d10fa) (w 0x1e9c069843f0f6e 0x1ce21f80728217 0x18fc2a385a91375 0x34c08580730c86))) (q (q (w 0x1a4419640738f4e 0x116c1e2871d011a 0x243c25e84e309d6 0xcac03980e702a6) (w 0x140428887b50f46 0x10fc1fb814d09ee 0x203a039c7a701a6 0x326408c835f1806)) (q (w 0x28844bc81890f76 0x25d40668a7b0366 0x29fa085c2c104fe 0x140428887a3101e) (w 0x1ce03982c10216 0x3262085c2c506c9 0x1cc0004119966e 0x52e091814b00e7))))))) (q (q (q (q (q (q (w 0x52c00082c1045d 0x1ed432887bb1a46 0x1ce09180730ca6 0x10fc680869311e5) (w 0x53641a87628297 0x1f644438c9317a5 0xdac1b486d10db2 0x15340b6887d0532)) (q (w 0x10dc1dd422f887e 0x221c5168ca886bf 0xdbc34487110db2 0x53407880eb045e) (w 0x1e9c500820d087e 0x53618680cd05c6 0x18cc31c816d10f1 0x2aec1af8bc90f6e))) (q (q (w 0xc343d38307087e 0x9ec30c8b3c845f 0x1f643a48c4717be 0xda436886d710e6) (w 0x5b443e829906d6 0x207a1b0c43f0a9a 0xd8468587110332 0x2e521b0c5b7087e)) (q (w 0x1c441a786d90816 0xd8407380f113e2 0x143c284822f0f76 0x1da43d1814d09ee) (w 0x8340a587b507ee 0xc3406687a71402 0x4091807305c6 0x348c47a87b48003)))) (q (q (q (w 0xc343d380010ca6 0x33c2000c43f00e6 0x2b42039c2c50342 0x24c414c4123899e) (w 0x5362048aba8297 0x2222117c37311ad 0x43d44361884a 0xf141c88a148003)) (q (w 0x32f21b2c61b0c62 0x18fc38084bd01ce 0x16942d18365199e 0x13ac2718a1686cb) (w 0x10dc1b286430bd2 0x1da43d18d130f6a 0x10fc3d382c901a6 0x78a1b2c001066a))) (q (q (w 0x2a94321836f8b4a 0xeee31f86010c3a 0x209c45c83ed02f1 0x1b4436c87d9110e) (w 0x5b406982990fd2 0x11f20bcc501087e 0x5e43da8c77117a 0x2b422e87a306ce)) (q (w 0x1b643ec868f110e 0x115c06982990da2 0x5e60b68001087e 0x1e9a1f6c25b1319) (w 0xd943db82e302f2 0x193c68f87a682f3 0x171c598417982f2 0xfde3278d1e86cb))))) (q (q (q (q (w 0x1d24637875f0b31 0x1c7438c827b0cea 0xda41b5845b027e 0x10fc0b6854d10fa) (w 0x172c2f4413f81a6 0x120642088928817 0x19a450d8a8912d5 0x327c49a82e504f6)) (q (w 0x2c7c3a686750532 0x4fc25e86430b0e 0x153443e836b0c46 0x1ad40b68721037e) (w 0x175421f80010cba 0x333c57e413f81b2 0x50c47681e5037a 0x5b40738c510ebe))) (q (q (w 0x1da416487a30212 0x42ea83350c46 0x10fc43e836906d6 0x1e9c0b68b1f0a9a) (w 0x1b6435c87490d1e 0xb8c0b682990dae 0x5e43dc83f7027e 0x1e9c06c87a70f6e)) (q (w 0x307c0fb8568827f 0xb54164882c8287 0x15444e781f90626 0x88c0a186010c12) (w 0x1ed41af84370bd2 0x419a83270b3a 0x1e943d383f7027e 0x187455281e2827f)))) (q (q (q (w 0x26c458f41438c02 0x108c28e854082f3 0xfde6678700864f 0xdac547871b08b9) (w 0x1ad439081be8b33 0x172e3448b9a837f 0x253407880eb0de1 0x1b2462f4633887e)) (q (w 0x1a4e2db8cbe8cbb 0x92c1a08a2d18d9 0x12fa355c6910dde 0x225fc0f100ba) (w 0x1b1c62c46f185e6 0x1c6e02e810c8e33 0x1dba091c43f0245 0x3ac50d474d87ba))) (q (q (w 0x1d363a6863a8ebf 0x2eb22d3c3170b4d 0x8f46634763835a 0x1eec49d87a48ff7) (w 0x207e00087a7027e 0x18ca378c6f10f4d 0x1e9400087bb0496 0x1bc440f813f0f4e)) (q (w 0x1206240882a827f 0x4fe3d380d9027d 0x2ee05d84b908a9 0x1fd443988930525) (w 0x115619d86e50dce 0xa1447080bb05c1 0xae01583e28177 0x2f8203ec3e900f9)))))) (q (q (q (q (q (w 0x9fc3be43e3892e 0x18ce2498c248973 0xd7a378c64f177d 0x7ac540435f8c9e) (w 0x207e2228be88efb 0x240a182c2c70609 0xb0c4c84835858a 0xd2e1ab834a90f3)) (q (w 0x249a083c651020d 0x11a4233487d86be 0x22263028a9a88cf 0x1da245ec30112a9) (w 0x3bc21a48d7819a 0x23b621f8bd2886b 0x23d628b84e30a81 0x18fc321861d06dd))) (q (q (w 0x240e28885fe86df 0x2e5a487c605057d 0x13c09f45178a2e 0x208c3da413f8002) (w 0x23e4206826e924f 0xf142e3839106c2 0xeec27584e30a6a 0x193c13f87631192)) (q (w 0x28b4538426f886e 0xd8638e87130d22 0x43c23e805915c1 0x1c7438986910fb2) (w 0x33040a1839e881b 0x2da41d583c50096 0x12f41b38bcb064e 0x11e4206845b08ba)))) (q (q (q (w 0x10dc47a813f087e 0x232443441438c9e 0xac43d8add0b0e 0x31d40ac826506ce) (w 0x16403183850f3e 0x1a443ec810f08fa 0x10fc22d871d0e26 0x115c09f84370c9e)) (q (w 0x170401b402b88f2 0x23b45e883bd0e4a 0xd8422e836b0cd6 0x153401584d9098e) (w 0xcd421f826f0f72 0x3ac07387a5097e 0x43b487a30fd2 0x1e8c0a1813f124e))) (q (q (w 0x382015c9270ed2 0x2dcc4ba87371746 0x39c67f89e710fe 0x232201bc2c304fe) (w 0x1ca46648691187a 0x10fc406847f097a 0x1e8a0a1c13f0586 0x50c0778037199e)) (q (w 0x4fc22b802b113e 0xae49384370c9e 0x15e41b481b70e95 0x28b4087854d14e2) (w 0x9bc348888b0f72 0x3c423d871d0e26 0x251c22d80e701d6 0x4fc0008335087e))))) (q (q (q (q (w 0x1d419c40378f4a 0x19fc376809b025e 0x924087868d0d1e 0x1c3c3cf841d00c6) (w 0x151c35f86c902b2 0x1e9429284bd09b2 0x56401b85488287 0x1a4408780630f3e)) (q (w 0x1e940a1845b0e3a 0x10dc32785d5087e 0x1e8c284850f09ee 0x249c000802b0a22) (w 0x9545ff80f4806f 0xb0c4648ce50342 0x2c417087368287 0x26a407089e710fe))) (q (q (w 0x33840a18b7312ea 0xdc161889f199e 0x115c01585110f46 0x10dc327813f04fe) (w 0x18045cf402b924e 0x232420489cf03c6 0xd7c2ce85e90446 0x4fc21b802b0f6e)) (q (w 0x2942015c9270c9e 0x1af4355834303b2 0x5e201bc24b0dde 0xd0c2c681ed0b6e) (w 0x92c37786ab006e 0x16f42db8bea806f 0xda46508c5f1492 0x1dcc3ce845d08fa)))) (q (q (q (w 0x1ac401b871d0e52 0x1fa40758c510cd2 0x12fc21f824b0b32 0x43d2802b0f76) (w 0xdc38e845c81c3 0x19a41de86b106d2 0x166407580f118a2 0xd0201bc43f0496)) (q (w 0xbdc37686c918be 0x251c4a6868f09b2 0x92c21f80370212 0x1e94070850f0a12) (w 0x13c01587bb0002 0x187405d40378002 0x2e7c4648ccf03c6 0x13e13f85510ec6))) (q (q (w 0x28b40f887151951 0x1bbc34886ab0686 0x2a5a070c5b70496 0x1174654801f002e) (w 0x38612580e10e3a 0x39c075804f0f72 0x10fc22b84790fd2 0x1e8c01587bb0f6e)) (q (w 0x1e9425f80010ed2 0x4fc311803710f2 0x10fc07580e08287 0x197202dc5b700b6) (w 0x17741a083cd03e2 0x1a3c3b686ed16b6 0x16c084894d0d1a 0x1424287824b0b6e)))))))))) (q (q (w 0x13c49e80f480b7 0x50c02d87b90aa2 0x21e43d287690f46 0x422b862308f2) (w 0x1edc01587bb027e 0x5ac14a4001806e 0xde1c183ac8057 0x2027c4810679)) (w 0x302438f4001819a 0x198c33586ff1722 0xb7 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(2,220453289377796),(16,6789194545579405975685),(19,118761216065669),(21,11363433067675876753413),(27,68916926151806324590157960),(31,436884902009806879),(32,1026920227353051177),(39,3468280653922062213140),(40,8486371573100229017768),(43,891803996355960967),(45,16949624567796495982272113108771192836),(57,68915892971991016540569769),(62,15905980557),(68,539804728798110070748749037703),(72,123709488226454),(73,138553499295951),(74,8892371069611067826326),(78,563000535318773820),(85,13134644792563942072388),(86,153937466613780),(93,75566202618122521378521275),(98,208919893876828),(99,2271852729299684337512623165022254),(106,3136239260595290284082),(107,563012082002829357),(113,14228553877),(114,9194242064),(121,3172975101312455720964),(122,10671546500),(126,118208171532420),(131,9335137999112310849705),(133,1139534413736255647),(140,1139516821416091817),(145,436900846740611092),(146,4169459615997507649616),(147,1932095923027591238),(155,210014908588079),(165,1265544484197007380),(166,77380587593330981445533873),(168,1787984032748314628),(170,124828379785992976454049874),(188,34156213174254881670037540),(202,563017030140936257),(206,5192923328738999991462708691435680),(218,8539926918379562255679575762018345),(220,1261034836450385940),(223,15348082927576656674823),(237,216057927548972),(250,126034501461787381667758092),(255,851279296895164548),(256,16175022289),(265,108210667235642776568184879),(270,139103322218702),(274,101167217893526),(275,1441187618913329169),(279,139103590695117),(289,1783487578738401321),(290,9482765994899931922624),(304,5192923328738667792424151628906641),(306,9445872508950126370961),(313,1080969475564830864),(314,80273543823400),(318,1787960941393371154),(327,27807507699143586621849612),(359,1711436585461653596),(361,1270082716897075218),(366,124258908332187),(367,14020088513050473570349),(372,175930249584699),(386,1031430429688012936),(403,9445746396616225054879),(406,153941291900948),(407,105015240073375),(409,864792295672823956),(419,238047019040785),(421,1157531218985951398),(429,7121289988699447361695),(431,1139543212245655728),(434,132506655146191),(438,3099395315889243996164),(439,9445872508950931800238),(449,125359158239381),(454,4169387534761620537391),(477,9445872508951670259900),(478,224306412503116),(489,1085498366040055973),(497,127008694296791),(502,72845455265533977341075592),(507,1040432680536367254),(517,9445818463005819134127),(533,123709689569425),(538,436899747228958751),(554,28412155116929533650272276),(563,547235089448939859843935699077),(589,4169401061502011736081),(593,2089311044680134223620899460161575),(594,1585320401255923739),(595,1153054008711192687),(597,1040450275608510614),(598,126035018123768025208995866),(600,138555311235258),(603,563003286044246078),(604,117110136447109),(613,1387212592636002324),(631,626473226450000462390811525308),(632,138553499295956),(634,563017030879158366),(638,210013029539887),(651,123710025072799),(655,122609976574111),(656,139102651064479),(657,1004420378473898142),(660,4612172460519766851664),(661,9445872482560236576913),(668,9335178524913900683425),(679,218259904036963),(683,12953526324),(684,34156213174253781957345348),(687,13134568224770857803817),(697,64080189711547997661339780),(717,37480722248671019093557292),(719,132506520756388),(723,860223265707294737),(727,127008962388143),(738,15053047628335000698926),(741,228701170204689),(761,562997787881906196),(767,14093821435703147896863),(789,1711436585126035516),(790,37783433323428591448727593),(791,14020088505352482988085),(793,1139534415213011077),(802,18791702536),(815,11732683208822041722910),(816,216055242866692),(817,218254266122244),(818,1711436586065559605),(819,213858904293420),(820,222652312633348),(821,224851335888900),(822,7748447747163028619411),(823,15385147558008749203476),(824,8389304373),(825,235851754471511),(826,3547445),(827,188572754493532),(829,3318029),(830,3350797),(831,3481873),(832,3547409),(833,213861052039244),(834,106115624247446),(837,3449113),(839,3514649),(840,3547417),(841,1914091971288031280),(843,3350811),(844,3416349),(846,3514653),(847,3547421),(848,3383583),(849,3547423),(851,3252517),(855,3252519),(859,3449129),(860,3481897),(862,3547433),(863,216060075294796),(864,220458121805900),(865,217707194990636),(866,222105241501740),(867,224854020571180),(868,222657145061452),(869,124826092304153396034289690),(871,1878068121400131634),(873,1085498366039531569),(874,11400650838089163833364),(877,2140029502323630850052),(881,106114214781063),(887,3547457),(888,1139543211977056432),(889,131403989008559),(890,3252551),(891,3099395315889445421062),(893,3318087),(894,2990417),(896,1040435979876663446),(897,107605761626495690282967060),(898,217709342736460),(899,15385039458423552778281),(900,1139534415078260870),(901,762589200042650530362150666244),(902,4132476041012858945552),(904,93089501958331363368271878),(907,27917451272),(908,871543943390403564949710684204),(909,153934379532295),(913,3449175),(915,3514711),(917,1085493419378909320),(918,4612194980714980483113),(919,191870819483724),(920,562996687028002864),(925,3579082729298489475120),(926,4612194980714644938793),(928,127008761233577),(930,999917878962176132),(931,3449189),(932,3481957),(934,77380587633869427754893521),(935,33249260523574189116170278),(937,3449191),(938,3481959),(942,9445746396616224669841),(943,255041944369385448290287542276),(944,277332120254960645426268086335),(945,1040429382202810518),(946,179776191578188),(949,1337631218984419376),(950,3481969),(951,77380587633869427754893516),(952,1661881595122647120),(954,1860053722890649650),(955,633901773527669425848832401556),(956,14429642884),(957,7220787912409933663545093641322532),(958,37480832969660160073408558),(959,1544796801508032550),(960,77380144799411771899838671),(962,1715933587817988144),(963,42540427933789595742189732397735125202),(968,28412155116925685023932436),(969,4169428086951623770150),(976,117658348167263),(991,12618036870511105556559),(992,2892057),(993,104465954152598),(994,210015110283326),(995,1540282755446382614),(996,210013029818430),(997,3416421),(998,12080816263),(999,1265563178176659478),(1000,423386198426509320),(1001,436896997308620808),(1002,1540284404713701407),(1003,1387155418836803634),(1004,3383639),(1005,3416445),(1006,1715924790651093072),(1007,1878069772278267964),(1008,4612235516962065334364),(1009,4612235513113774637133),(1010,130857387319462),(1011,1720442135448969278),(1013,1265563178176757782),(1014,1540282755446104086),(1015,1130524467246309524),(1016,4169450602747180384273),(1017,1531274456680013844),(1018,3383679),(1019,3137917),(1020,4612100397426224365599),(1021,14905478154053432549425),(1022,153937332322312),(1023,972894631594729605),(1024,1585329197751640141),(1025,13614260143428863828028),(1026,37783433377478385121067088),(1027,169328817643570),(1028,169330361245749),(1029,1612349146651205702),(1031,88517129011230),(1032,3121473),(1033,562997787680579615),(1034,3579091736498750930966),(1035,549499634189058140),(1036,4501514517374382620752),(1037,549490835948290108),(1038,3449141),(1039,188022595969055),(1040,3416405),(1041,53332153114644),(1042,127008761372838),(1043,3514721),(1044,3579082725450198777904),(1045,2398355985748044693524),(1046,8486358059002610696360),(1047,210015110414430),(1048,3449173),(1049,27808430166961558508437516),(1050,1153060605781156000),(1051,14094852763866106617878),(1052,3579060207452061687830),(1053,1013428677710069965),(1054,210015110414398),(1055,123709487833223),(1056,3137857),(1057,562997786539589663),(1058,549499632041312304),(1059,4612194981816908087334),(1060,1585320401323090000),(1061,106115355779241),(1062,990910679573176468),(1063,210014103650355),(1064,4612194984565821653040),(1065,3023207),(1066,9445872508951536042172),(1067,562997787881906207),(1068,3320765255823988736044),(1069,959370087072440467),(1070,118210855846020),(1071,9445872513898734166197),(1072,9445872477612233072813),(1073,104465953898643),(1074,175934544551984),(1075,59156893428488453847937601113900220436),(1077,193520556761168),(1078,235851754487888),(1079,1720437186975481918),(1080,563009332754137141),(1081,3416373),(1082,9445872508950931939516),(1083,1265544484197122068),(1086,76473450434696951191093424),(1087,855785096015585430),(1088,495447640419844144),(1089,169878909059120),(1090,4612194981816908349520),(1091,3514709),(1092,1720513058714075230),(1093,3383655),(1094,210013231210558),(1095,9445872508952140095696),(1096,116010826121366),(1097,210013029646387),(1098,1139534415481462938),(1099,77380587521269540660576461),(1100,15384967400829514850324),(1101,131407076188334),(1102,8892402623948336406704),(1103,9445872508950126370985),(1104,4612194981814492184624),(1105,10478313637150787272716),(1106,3121461),(1107,4612235513113841639501),(1108,1391681012522254396),(1109,34155880939183128199897108),(1110,208915598680117),(1111,208915598639164),(1112,1788082989398564895),(1113,9445602263833815408807),(1114,2398355979150169522184),(1115,125909249728676),(1116,1540284404713799750),(1117,1387154318989631508),(1118,229256563695669),(1119,175926222913567),(1120,633901773564576426992613097640),(1121,53332622876734),(1122,9298240002969432588484),(1123,76171182140342292813521032),(1124,139100905971886),(1125,4612235510914550038588),(1126,4612235510914415722556),(1127,3689754181594427990020),(1128,940942028867029695485570416676),(1129,101167217803412),(1130,193520556744784),(1131,5839167519),(1132,13134545706772720951337),(1133,549492487162134590),(1134,118761685926023),(1135,9445872497403912102053),(1136,137454121795771),(1137,193520556802135),(1138,10920927384338698674214),(1139,869295895099048102),(1140,226505905651804),(1141,563003285574426694),(1143,1139534965237235890),(1144,1531274456545771573),(1145,1531277205324841013),(1147,68725986828350),(1149,4612235516959917588540),(1150,4612235516959917572144),(1151,4612235516959917514800),(1152,193522435891294),(1153,14093821435702678134815),(1154,1585329197751713809),(1155,1080990919329956006),(1156,114860497212360430753120276),(1157,1531274456545517588),(1158,16912228445),(1159,138001461330070),(1160,436899747497435206),(1161,153934379532305),(1162,563000536660975669),(1163,137454121820307),(1164,1531305793096949828),(1165,103366442524836),(1166,7748358370276404903083675552161841),(1167,1711498158918287452),(1168,37783433354950489835978772),(1169,1711436585126035539),(1170,106115557138606),(1172,1711436584052219964),(1173,76473007717332334281031812),(1174,4169450602750603296816),(1175,18791604244),(1176,2531609),(1177,828761849185280148),(1178,1387155418031472676),(1179,436899746758688776),(1180,9335083926778918805640),(1181,4169419059958408093716),(1182,125909249466501),(1183,7969961825925885845636),(1184,19931512840),(1185,1771072099553976156168),(1186,103370500236973927715029079),(1188,58337681405931764137058449),(1189,2629913),(1190,292766964349321236),(1191,1067458677488173236),(1192,1031448573777313925),(1193,153935184723973),(1195,1711498158918041660),(1196,15790975927630359339028),(1197,14020088513050473963580),(1198,563017030140936245),(1199,68725987065909),(1200,86869807996981),(1201,14020088513050473963612),(1202,1013431976379195542),(1203,76169411045734638519992468),(1204,8302025743298779676831),(1206,972895731307806868),(1207,175930249584688),(1208,1720442133703827487),(1209,1139534413736378513),(1210,846777897163571333),(1211,4612100396326377119764),(1212,9445872508951535820988),(1213,19931496456),(1214,1612349146651058246),(1215,15237506057473788264470),(1216,186925366042709),(1217,7121280983148990349448),(1218,8412562077158187901096),(1220,127008962322565),(1221,68725181661244),(1223,1720442135448969310),(1225,106115490029716),(1226,3137895),(1227,117658348609669),(1228,1013430327178879174),(1229,118761685827731),(1230,1860048775423967270),(1231,153941761490952),(1232,15385147566807594008612),(1234,1747442840008957956),(1235,896317492863058052),(1236,846777897163350150),(1237,131957435981998),(1238,4095641104608263618604),(1239,130857387729071),(1241,1612350795918647366),(1242,1657386792527913008),(1243,1612356294147891270),(1244,9445746396616225038496),(1246,77380144655277889709932703),(1247,77380144799408473029337248),(1248,1071983720075149383),(1249,945889561695021247652740915222),(1250,27179261958),(1251,1139543209829400736),(1252,1040435979876712623),(1253,3136320334185749331972),(1254,68010268703105347361185942),(1255,9445872513900143747260),(1256,127008760733831),(1257,1031448570488758405),(1258,1022420481855627428),(1259,1022418282630906004),(1260,1153054011731746992),(1261,130303671771268),(1262,1085473625753428145),(1263,1040432680938946695),(1264,1153054008711487648),(1265,8449437547608159715461),(1266,309514329740872988338164064278),(1267,9335183005970720981142),(1268,1612349146651205670),(1269,1040450275138142343),(1270,127008761233543),(1271,37783101291024319976538160),(1273,1139540462862303355),(1274,77379554359465331444252831),(1275,12416524340),(1276,14228299911),(1277,2140029502325107515398),(1278,9335065929974743187604),(1279,132506520928461),(1280,139101174472878),(1281,1589832798251384880),(1282,130857387729094),(1283,1720443782971269151),(1284,77380144655275690485457056),(1285,77380587570812985120686244),(1286,9445872497403912110252),(1287,1720443782971244575),(1288,23623114843),(1289,14227873885),(1292,9445872497403912134830),(1293,31131979875570177766735876),(1294,633901773084911518939671339176),(1295,1837662169597747294),(1297,1837530776884428881),(1298,34155733477832071730741252),(1299,13577312605488041033805),(1300,1130522268155822230),(1301,18790547461),(1302,153937332477957),(1303,15938495839774628634672),(1304,1441214007528095785),(1305,3023129),(1306,9799082121),(1308,7969930302377627287687),(1309,1711436585461653564),(1310,1819489987679698990),(1311,563003286044246076),(1312,53332421550142),(1313,968380035106226335),(1314,563003285909766175),(1315,118210453479454),(1317,1139529467276443853),(1318,1612406877454213221),(1319,8117540287063797440645),(1322,210013029621791),(1323,222657614962764),(1324,106115490029732),(1326,217709812637772),(1327,68725315903553),(1328,8043753311868471050372),(1329,139102651064350),(1330,3579091739246523285552),(1331,122060220833942),(1332,193520556703775),(1333,120960709206164),(1334,1711436584052031547),(1335,208915598639163),(1337,13209454080476299665487),(1338,139101174407316),(1339,901309813685691789857815560200),(1340,1603340847884836932),(1341,139101174407332),(1342,9335137974922719256721),(1345,945814603091556729632995000364),(1346,130857387729111),(1347,1720568579890094159),(1348,1819489987478298665),(1349,108312969494662),(1350,193520556802079),(1351,1333121018260430853),(1352,127008023158934),(1353,20736819220),(1354,1265537886321950728),(1355,216195324518236168),(1356,1720568578346590287),(1358,968378385436033183),(1359,972895730300797023),(1360,210014103388219),(1361,33853944789827131569438764),(1363,9445602263833815417007),(1364,9445602263833614090415),(1365,9445602263833614090399),(1366,1585335794821480533),(1367,51681409089595),(1368,292768064666255380),(1369,14429642782),(1370,139105066926284),(1371,77380144655278989489987729),(1372,21542109192),(1373,132504104681649),(1374,436900846270316552),(1375,119861197504711),(1376,117110136283270),(1377,118211795656837),(1378,972891882479747205),(1379,209461327659056),(1380,8412688191693260423366),(1381,495449289687171103),(1382,7969952822025031950483),(1383,53332018733087),(1384,3579091739247865643028),(1385,972890232742617221),(1386,115154353777909426801123369),(1387,122060287959175),(1388,4501514517374382620764),(1389,4612194981816639930460),(1393,131957436063921),(1395,1468220762757849127),(1396,7674638256168252850309),(1397,855785096216961193),(1398,14020088513050138124341),(1399,972895731307823254),(1400,62871669684270893737582734),(1401,9445746394416597434527),(1402,1035950524204638342),(1403,9335178533710866424028),(1404,9335065929974743072916),(1407,3579091739247999860758),(1408,1540298698834763798),(1409,10478165007368572076052),(1410,563003286044188725),(1411,1211530428679929937),(1412,4169459609949858037808),(1413,37782510954696409709248534),(1415,125908847091925),(1417,1031448024491663570),(1418,1657439569421647920),(1419,1035925232349929606),(1420,9445872506202488479932),(1421,1153054011597529264),(1422,86441664509200697687007254),(1423,1603340847884836900),(1424,3579091739248268337174),(1425,563003285842878486),(1426,8302025743298712838329),(1427,990910679573217413),(1428,18790916118),(1430,9445818456959444811991),(1431,68725181521982),(1433,8449559153044570308740),(1434,1031443076219551892),(1435,1139516820744937641),(1437,972895731106570390),(1438,36875853429412795251048468),(1439,1441187619047546897),(1440,8302007727800557535380),(1441,999917878962176135),(1442,1080994217999245484),(1443,1139543212245663908),(1444,139102651064525),(1445,138554573168781),(1446,127008962543780),(1447,68010194893607205894095007),(1448,9335178524913699397813),(1449,1878034033519509524),(1450,1153060608667254995),(1451,1135039063399170237),(1452,563017030879060050),(1453,13577312605486631624745),(1454,495449291633590334),(1455,1085493418707820751),(1456,8228220748206714683528),(1457,1585320401323089951),(1458,999919528296767638),(1459,129757741736132),(1460,1085491219751534728),(1461,6247608628430823146992894694826004),(1462,72544367761000754734055593),(1463,9335065929974743187652),(1464,1085494518957334694),(1466,125906229469332),(1467,8449626718586067517589),(1468,7969952820925654245509),(1470,3023169),(1471,42540184495352216104079571086353113257),(1472,1837528577726980174),(1473,563009333559541845),(1476,563010433071169621),(1477,959366236768223379),(1478,123709689569486),(1479,15101280465),(1480,1468229559052197894),(1482,28789866504),(1484,227055460048958),(1485,153934379515921),(1486,950360688592978068),(1487,1139536614974202029),(1488,125908511531156),(1490,1896075923175522342),(1491,1720497661390233703),(1492,14093875484396838723671),(1493,1031445275242807444),(1495,7121271967703196901512),(1496,1130524467044843668),(1497,9445746396616225054880),(1498,175926223011871),(1499,9445818456959310536864),(1500,115465403821309382422569039),(1502,1387144422915080212),(1504,1616859344019447902),(1506,1333122117302255623),(1507,1126026365982359730),(1509,9445872508950931742893),(1510,9445818456959444811989),(1511,1540282755446358035),(1512,31133160660864922755940356),(1514,8117526774614909689990),(1515,869287647956426902),(1516,1657386790648406055),(1517,126041880375618785197236244),(1518,14020088513049064382509),(1521,210014103625815),(1523,1720563081526566943),(1525,3763487110841554223108),(1526,3505273228957730586668),(1527,1387155418501308469),(1529,1022438075987951764),(1530,193520556818509),(1533,122060287959187),(1534,11363649242107862130708),(1535,828759099802173573),(1536,1153060608667254963),(1537,423386199433142292),(1540,1783478785128718412),(1541,8117540287063663362181),(1542,8117526774614708363397),(1543,1022421581635739802),(1544,14094276329504162717758),(1545,130857387704455),(1546,3763541157889266212870),(1547,1720443784716410942),(1548,7748189990480797316849609201778719),(1549,37783101318059662709833774),(1550,1333091880732508177),(1552,15385134050510213890067),(1553,108312298430598),(1555,193528878342231),(1556,1603336999258267693),(1557,33551012259561783922475052),(1558,563003285440045109),(1559,7084405506651234549910),(1560,6003848275860182703849140759183364),(1563,563012082606710825),(1564,34156176249234388490338350),(1565,11363649245956354228265),(1567,1387177408666705956),(1568,1720442134777831503),(1569,153935184994309),(1570,13134536697925339521029),(1572,14462535618802949144606),(1573,1711436585126060123),(1574,846844077627690162641904517140),(1575,15054128499942889365598),(1576,224855966539780),(1577,1711436585125765173),(1578,7707625167041774001019491640000556),(1579,1720443784716410974),(1581,77380144848943670346776751),(1582,9445746397716004733073),(1583,222105711403052),(1584,115465624150921100168577086),(1585,1612380483202375750),(1586,1612356293946564646),(1588,1612345298024652847),(1589,1261055727171174407),(1591,123625283092460846325055492),(1592,14094852772111974023247),(1596,131957435981967),(1597,77379554481080115716677777),(1598,14020088513049668362285),(1600,1139527266910773394),(1601,1333091880732491793),(1602,626466576952146184164456439976),(1603,3689740669695564111876),(1606,11363649248705133223956),(1608,11363649248705133256724),(1610,1531277205459083317),(1611,1085491219751551172),(1612,12953575596),(1613,869295895099048086),(1614,1783457341564592145),(1615,11363487112520941248532),(1617,210013029638203),(1618,1783494178157273166),(1619,1139543212245418148),(1621,1387137825308483604),(1622,9445872508951536042180),(1624,1085491218207908000),(1625,855785095411523719),(1626,10920936388789107236900),(1627,13577312604387119996969),(1628,9482765994899596116141),(1634,114859316620739711664037924),(1635,1819489987679658030),(1637,153937466794015),(1638,125906699329705),(1639,12819202207),(1640,1067465824917815432),(1641,126035128804232467466305562),(1643,77380587377136758250930350),(1644,11806425149670295044143),(1647,13577312601638340788271),(1649,7674638256168051474448),(1651,1720442135448633391),(1652,72544072604061986840633494),(1653,14094969864054763257903),(1654,14094753691269427855407),(1657,1878091761571389541),(1658,13577312605488510509093),(1659,4169428084752130891798),(1660,1927609368179474524),(1661,68725181661206),(1662,633901773896658352168423358673),(1667,8486475169086804394118),(1668,129757741392005),(1675,37782363340203724858834988),(1676,12013584516),(1677,1585329197751697425),(1681,1157564198831185984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695514,get4 s2695514 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695514 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf12070cc650fcd 0x8f4363413f8b5a 0x108c5a74143848e 0x7b630482b8836f) (w 0x19320f8c3990019 0x18242da82bf062e 0xe1407385810b06 0x1f643fa88b908fe)) (q (w 0x2324506426f8a02 0xd86300863e8673 0x14c2204ccfd0769 0x317c41386fb1722) (w 0x13c14c81e50db2 0x1e8c179816d07ee 0xb243d387a50f6e 0x14c21fbc3350ae2))) (q (q (w 0x2a1c5cd8bf50e1a 0x1b643fa868f104e 0x1edc0b682950da2 0x1faa206c7a70f4a) (w 0xfda20ec0ad01de 0x6fc23f88b901ce 0xa6436888730fb2 0x1e943db82f302da)) (q (w 0xfde280841d0f4e 0x17f42fa84450819 0x175428083f7081b 0x1206031879e88f7) (w 0x1e8c34781590659 0x13c14c831d0db2 0x2edc5e682e309ee 0x1edc274816d0776)))) (q (q (q (w 0x1ed43d687a70f4a 0x1ed2196c00108f6 0x1034196864f07ee 0xcb432787b50a02) (w 0x2a1c3b0432d8baa 0x1e745fa87c90c8e 0x219a1fbc5f50e7e 0x10360b688730f96)) (q (w 0x39c23dc7eb0211 0x14d6511886c897f 0x9ec0758a930529 0x331c4418c9e8a8f) (w 0x1e44334831b18be 0x18402e85010a8e 0x317c1c686c48af3 0x111c075847a871b))) (q (q (w 0xe34172845488f7 0x15e40b3866918be 0x11ec125805d00c2 0xbc41c644558a02) (w 0x1f3c084438d85ca 0xa640ba870a8af3 0x128423e45999922 0x170637d86c91722)) (q (w 0x11fa1c6c7fb0719 0x1b242e084a101e2 0x197662f804e8b83 0x339a355c87317b5) (w 0x24ec3db46b18bee 0xcb43d287a70f76 0xee01d819e865b 0x1c620cfc61b0edd))))) (q (q (q (q (w 0x1fd439f8c9f17c6 0x1a24343869110e6 0x220408783190636 0x1156125850108aa) (w 0x238437dc44b0789 0x15f40f183910c3a 0x22dc101822f135e 0x15f62a883770ace)) (q (w 0x1eec2be85b508a9 0x15441bb85670b3a 0x2be222ac0010f5a 0x22dc24c892b005a) (w 0x1ed437fc55106ee 0xcb400087ad08aa 0x14c2196c7a70f4a 0x213c14a44559406))) (q (q (w 0x1cfc39986750fea 0x6bc1cc80568e2b 0x1a4439f886a80af 0x1f040844719821e) (w 0x1c7e28180ef0a62 0x1e7a33dc67b0d89 0x14c40318715094e 0x17ba253c16d157a)) (q (w 0x9b450085c98b92 0x12f41dd472594fa 0x1cfc14c852d05c6 0x1cde344869110e6) (w 0x1e7c07787250f45 0x103c39b8b9b0212 0x1eec0b68501094e 0x1e9c3dd88c10f6e)))) (q (q (q (w 0x132c13044a78f4a 0x1cfc3cf867502ae 0x5b455e853100c6 0x1a3c49747258f6e) (w 0xa6404586d9014a 0x9841718a01069e 0x106c3cf852b02ae 0x17541958725081e)) (q (w 0x3132130c7b702da 0x1a2434388730fb2 0x9843d180ef0212 0x98628087b702da) (w 0x103c1d78c79013d 0x9401487150a62 0x22dc49585b502ca 0x15443d383770afa))) (q (q (w 0x12f45d8863e869f 0x1e8c3808b6306a2 0xb44cb87151932 0x16d40b2820302ae) (w 0x22dc1a7892b0ace 0x126c3cf83770afa 0x1eb423c82610aa2 0x14043d287a70002)) (q (w 0x2392130c4a70baa 0x175c2df86ad0076 0x1c5433086bd0d56 0x174030873f0e6a) (w 0xee0b68abd0a62 0x288c22284c300b5 0x11ec02e80610cd6 0x1764355405b882a)))))) (q (q (q (q (q (w 0x16c0878a970d12 0x11ec3db816d0076 0x80c4cb87008077 0x55c1a6892b0ace) (w 0xd3c1bb88b706b2 0x15c423c803b0aa2 0x1e7c3d380010f5a 0x1eec3d28d230936)) (q (w 0xcb43d482610ca2 0x16e01684768077 0x1722130c38112a2 0x2edc1dd8a0106a6) (w 0xd3e32984e9086e 0x12643cf880f0eb9 0x43c084806301de 0x1eb427487b50f4a))) (q (q (w 0x1ea43da86530002 0xd6620687b686a3 0x1e9c1a886890dfe 0x43d684e90f4a) (w 0xec3d487b50ca6 0x2ee4298403b865a 0xe0613b82be865b 0x31ea1fac3f51855)) (q (w 0xd0224dc4990872 0x129e62f833d0ff6 0x147628e808d02a5 0x11c2295c551116d) (w 0x112c48b8b2701be 0x1444580457d8c36 0x43d645c992e2 0xcf418b83808baf)))) (q (q (q (w 0x1bbc3d482f30526 0x1cfc4714381834e 0x12f407383810d5b 0x42434886ac8703) (w 0x14c21c0c4bd0702 0xe342968bf50b82 0x1eec391882707d6 0x16943cb879b078a)) (q (w 0x333c325804f0b5a 0x243c18b87a90f46 0x69c2b880e701de 0x270a1c6c61b0c1e) (w 0x42434387d90fea 0x190c31f8501071a 0x1eda1c6c1a706c2 0x331c3348175048a))) (q (q (w 0xa4c65c81e3041a 0x9dc1428641052a 0x9163d482bf121e 0xc5c28082f3009d) (w 0x39c07580f1048a 0x9163d4838d034e 0x17541fbc44507ed 0x1ea432d850108fe)) (q (w 0x42434386910fb2 0x15c41c0838d048a 0x13b41e242458076 0xc5c027438189ca) (w 0x9dc2fe84bf057e 0x8840f144bf8526 0x69c28084be8b4b 0xec12282e30f52))))) (q (q (q (q (w 0xa144a78c00848b 0xb8c19e8317057e 0x14b407384bd071a 0x69c28087a90212) (w 0x17541fb826e871b 0x1ea40d385710cb6 0x209c373838d0a02 0x1b6443986750d1e)) (q (w 0x1ed401d82450da2 0x16d441b42458f4e 0x1ccc2c187d90fea 0x140440a8531070a) (w 0x186c52583c4871b 0xa1418943f78c06 0x18ec1038ccf057e 0x126419383f70c7e))) (q (q (w 0x2ad2189c4e9034e 0x227c31d86f10852 0xeec04a820704be 0x5245e64095834e) (w 0x1eb42748095176e 0x1b420440958002 0x3d41fb83791312 0x13a424c8313064e)) (q (w 0x25600087ad012a 0x25c20a4c2e31769 0x1eb4274863f0c1e 0x1fd437681490002) (w 0xc4e05686870d1e 0x1ea418980950f45 0xc4e18e804e812b 0xa1c3a08b2703e1)))) (q (q (q (w 0x16620f8c6090c16 0x17dc3fa887319ce 0xcf441586e50dce 0x33a415f87b7062e) (w 0x69c07380f105e6 0x13a424c81f10f76 0x2ac21ddc0010f5a 0x7c40d382bf062e)) (q (w 0x2e320f8c4e90932 0xec41da844b0722 0x3d41bc806d164e 0x12641dd82f303e2) (w 0x1e9c00087ad09d2 0x16455c41f18c9e 0x7c43d443bb867a 0x10745cc868683e3))) (q (q (w 0x1e8c18e8511015a 0x9143d4809503e2 0x212c5ff40958076 0x2f5c15b80f5050a) (w 0x2b60d382c50656 0x41e13481070be1 0x106c3cf80e5175d 0xe3420781070f76)) (q (w 0x41e0d382c50366 0xc1c0b0806f1305 0x69c1628835020e 0x392083c0ad0f6a) (w 0x1eec1c681d50836 0x6cc08386510696 0x3bc3da81a7058a 0x15fa056c0ad0f46))))))) (q (q (q (q (q (q (w 0x18fc1b0860516da 0x11c68c4107834e 0x260c43f82b717fe 0xc1c500834506a6) (w 0x69c162834f020e 0x2b4329883509d2 0xec04a80010f5a 0x2561238c5e8077)) (q (w 0x16d42c187e51289 0x17d43e48647062e 0x1fd43ec850104de 0x182c3c38c00815b) (w 0x331c2cc41078c0a 0x9161738a3c83e3 0x9be19e80950685 0xd2e17582fd0d89))) (q (q (w 0x2bda1a7c0170ab9 0xd862d18a4b0c06 0x129c13781d9198d 0xe3613c829283b3) (w 0xc5c2c28609056d 0x20dc3e483850b6a 0x1f643fa847f0906 0x16d44e0847c8813)) (q (w 0x37a20ec64d0f92 0x13a45898477089a 0xd0a253c3770932 0xbc6178829903ce) (w 0x161225fc3710a2d 0xefc29145ad8b9a 0x170612481c28a47 0x1cfa2e6c37d0789)))) (q (q (q (w 0xea307c09b0d02 0x3c438d403b8196 0xee01d87a68c97 0xd0c19e83191511) (w 0x1424222847e8c9b 0x1ab612681c08d03 0x1c022e2c6c70b89 0x2d9c59a46ff9932)) (q (w 0x1bda380c59d06ee 0x11ba37bc29904f6 0xa4a38ac4e50896 0x1a1c43987d90fda) (w 0x32c38dcb290d12 0xada39bc0ef0e4b 0x103434447418c16 0x9a4163835c8e97))) (q (q (w 0x1d862d483c48ebb 0x32c594893117f9 0x1da43ec87ec8ed3 0x1da666580ef0d0e) (w 0x11ba0a5c14b021d 0x144439b47878c06 0x280455d8c5a8e6f 0x18c0824307860e)) (q (w 0xb044ba818e8f23 0x1f3e186827f14f6 0xdba043c0870141 0x9a4039436f9402) (w 0xb04642407383ba 0x126421185408fcb 0x1fae05780de8fd3 0x1fa658987e90df5))))) (q (q (q (q (w 0xd661ac87e50f4d 0x17343b08b5516dd 0x2f2c19c45cd89d2 0x1f4628887d08fdb) (w 0x4223fdc2890075 0x134c299480d8192 0x8d611a834090cf 0x2e6a434c587163d)) (q (w 0xde4606486b8196 0x8d618d823490db 0x816051820515e1 0x197e437865f131d) (w 0x5564c785f502a9 0x18fa43cc1af056d 0xe4c1d847878f0e 0x219e20a886690f7))) (q (q (w 0x5b461d86f70e0d 0x1c1e0308c508def 0xcb2441c0611455 0xd0a196c7f50fb2) (w 0x305244fc2f7047e 0x10e23e847f0086 0x15b245cc5f5131d 0x16dc5f148c18c0e)) (q (w 0x33c061866a91c3 0x23961bb83ae91c7 0x552476c28b163d 0x5d41a741558fea) (w 0x19443ae434f92a6 0xafa3aec30d0232 0x71630481ed038a 0x2fcc32080bf0995)))) (q (q (q (w 0x1e8423f48f58c02 0x1264274836091f3 0x245e2c389b486c3 0xeaa493c9c50489) (w 0xafa025c3b50096 0xd14575492b81f6 0x1e1c497c60b1402 0x24c641a802f164e)) (q (w 0x120a49dc0c308f5 0x2f3a4a2c0f10712 0xe244bf4447888e 0x91c2ee494781e2) (w 0x254e1268c82929f 0x237e46488df0671 0x2192495c1af1255 0x19443d448658496))) (q (q (w 0x25ae3358a1e92ab 0x28124bfc0dd13c5 0x3fc15c45c78b8e 0x261e45d845a9307) (w 0x257a4c4c0d30211 0xbcc01f498d8a02 0x26461ec8078807f 0x28244de89dd13e9)) (q (w 0x2dc16b811c932f 0x1d3208ec63f028e 0x138c30d84371626 0x225408e8b64828f) (w 0x47627185450c36 0x51e3d6844b028d 0x51c000811d0f65 0x177a08ec4e30a82)))))) (q (q (q (q (q (w 0x10e40af414796fa 0x22563778bb48e9b 0x317233dc67b00f1 0x15415f49a382b2) (w 0x145424b811c9363 0x24bc31f49bb8ca6 0x41413b8876937b 0x1bfc0d680e7056e)) (q (w 0x2c4c2a9857c8dff 0x21de4dd87b28afb 0x1eb424c844b0af9 0x217c43b80010076) (w 0x15f6329861b09c6 0x12645db830f0339 0x194c274863f0c76 0x12645d9419d8f5a))) (q (q (w 0x175c274863b0ec2 0x676329857d033a 0x13a424c8bb307ed 0x676329819d0f5a) (w 0x194c3ae807306dd 0x15943c3407389d2 0x194c53d830d1632 0x100c605436f89d2)) (q (w 0x194c3f484a70846 0xdbc2e683bf09d2 0x2e921b7c57d0ca6 0x16dc15d87970326) (w 0x2bc525876f1112 0x1ddc49880df089a 0xb1403981070f76 0x1edc2a684e90ca6)))) (q (q (q (w 0x1e943a5835080e7 0x1e9c3dc80cb00e6 0x1edc27486530076 0x203c288849906de) (w 0xee0ce8525066a 0x1874039c84b06b9 0xb043f2830d0232 0x12641b7803b16a2)) (q (w 0xee3d6865309d2 0x9c4083c8b3056d 0x62464c835d029a 0x29ec13f830d0ca6) (w 0x122208cc2c112e6 0x37c4fe419d871e 0x9c622484930c66 0x124c3198b4914c1))) (q (q (w 0xd463d9857d0892 0x1eb21b7c4970a91 0x3201dc03b06a2 0x3e464d435180da) (w 0xb1413f8b371902 0x2f419281208807 0xa1c22880f90572 0x14dc09f86428243)) (q (w 0x15f424b80910916 0xf1209fc653106a 0x180c4de84eb0122 0xae464d8345027e) (w 0x15f41628653106a 0xd1443f8a00827f 0x273431f4325858a 0x181430583250a72))))) (q (q (q (q (w 0x4fe3298835027e 0xb1414282b300e5 0xd74170884a80e7 0xad410181ce8567) (w 0x18f41598c990692 0x42c08f8835058a 0x1ce32980730afa 0x340bf80210415)) (q (w 0xd440e640218c62 0xad401086430406 0x1874425835d1932 0x40432982c500e6) (w 0x15f408582c50242 0x10141184021827e 0x14ec24483c5080e 0xf12039c4eb0a6e))) (q (q (w 0x12242a083fd07ba 0x168c41285ce823f 0x146404783c50462 0x300424b8073023e) (w 0x68415b860900e6 0xd141a98a01125e 0x38c09f81010042 0x42c41a89730806)) (q (w 0xec22b857d0ca6 0x43d94021858a 0x84047c03b00e7 0x190c2d583588043) (w 0xca45008c990ca6 0x29ec35587a68217 0x161c2d582030f6e 0x146424b819c823f)))) (q (q (q (w 0x47c31e86030243 0x43c344810b043a 0x8401d8653019a 0xca45008c99011e) (w 0x10f4090410b80c6 0x43c344882108b6 0x34c03184bd043a 0x16a459283c4823f)) (q (w 0xa4c1718643027f 0x34c20687b710e6 0x4fc505419d8ca6 0x2dac3dd895302ca) (w 0x6742fe845d06ce 0x1edc41088730d72 0x47c32980d3081a 0x4fc346810e827f))) (q (q (w 0x1e9c06980630afa 0x1c5c01d808f0582 0xec16087a701a6 0x286209fc79f00c6) (w 0x18fc1ae8605020e 0x66435687ba820f 0xd9c38887b916d6 0x10343db88990dfe)) (q (w 0x21cc085803b0ca6 0x43c34686b90d12 0x1e9a0cec20d00c6 0x28040ce82b3861a) (w 0x33408382e3061e 0x41e085803b0ca6 0x4643e7886106b9 0x41c08f87a7061a)))))))) (q (q (q (q (q (q (q (w 0x8401d8653027e 0xee047879f0216 0x57432984970a95 0x23c01d857d0856) (w 0x87428c836e820f 0xec0ae842b020e 0x1e94047857d0ca6 0x9c00640218042)) (q (w 0xe3c56b8bfb0077 0x23e28c84970846 0x15ba083c5150239 0x196c321410b86ee) (w 0x1e540da87968233 0x153462b85b710a2 0x275c4a8411d8b12 0x46c18a411f8316))) (q (q (w 0x4fe16b83148237 0x272a0cec4dd10b1 0x118422d8039002e 0x1c320dac109021e) (w 0x2f211dc23b047a 0x2f6228828701f2 0x289a16bc6590be1 0x184c60d42e1882a)) (q (w 0xbd419d430f8c2a 0x40e0578102862b 0x22b2192c3f310b1 0x139c4dc433b914a) (w 0xd263b2838a868b 0xd462bb8ae70ae9 0x17721acc24b152d 0x16242db86111006)))) (q (q (q (w 0xe2e127834286df 0x210a06fc28901bd 0x6940e643f38466 0x10c41d742c38586) (w 0x1534634821287fb 0x18ac4088a308427 0x25dc14b440385f6 0x1f6c66242978daa)) (q (w 0x25040e1440d90e6 0x10ae26885328847 0x16a1cdc39b0b8d 0xddc599405b8062) (w 0x2d842474431966a 0x32c180829888bb 0x129e2268acc8927 0x325a29bc51516c9))) (q (q (w 0x1541d94539872a 0x113406d84708a77 0x7a40f382988acb 0x7a62808a3e83cf) (w 0x2721bec37d1681 0x15f617d8575863a 0x1afc52e8617131d 0x30e22d1c6f90dea)) (q (w 0x27a455085dd032e 0x144c44587f50eda 0x220437286eb0a1a 0x16ae125831d0682) (w 0x23f22e3c4db0805 0x1736125861105f6 0x30722ebc0ff12c9 0x168c1a845dd849a))))) (q (q (q (q (w 0x181644587f50b47 0x53612c8a010299 0x122c30ac4b50c19 0x2312059c0af0166) (w 0x1fd463046318c0e 0x532319c5b71116 0x74467414d8ca2 0x7622c845b0792)) (q (w 0x95c0ab808b0409 0x9be122826e840b 0x160231dc1651969 0x17441ca85510452) (w 0xde41d645cf8b9e 0x3444e584588c87 0x11661ce848c81a3 0x123614380f90575))) (q (q (w 0x12ea2edc8530bb5 0x23ca25dc46f1846 0x19d406c86539176 0x1ab639a88210e7e) (w 0x2a422e8c22d0ba1 0x26ca36ac3790ef2 0x1b222ffc5ff132a 0x18a42878c5f07ae)) (q (w 0x2f8c41786490c4e 0x1b4433a87f50f1e 0x11c00646f98c22 0xcb237fc0af0046) (w 0x7e42d2432d8a02 0x318c54e41f985aa 0x122c247860b070a 0x3b433145a581fe)))) (q (q (q (w 0xe644f6471181d2 0xabc2e8857e8e2f 0x1d2e13f80bb054e 0x9fc15382b10cd9) (w 0x26bc11682be8cdb 0x27fc3a54761835a 0xafc20282d5078a 0x180c13f85510b02)) (q (w 0x2e405a8451089a 0xabc153474b88a6 0xf12157c27f05aa 0x15a41f085b106ca) (w 0xc2414e83658ad6 0x77c2a880bb0f86 0x2e4228844d0c06 0x1d2c2bf40bb88a6))) (q (q (w 0x154405a80bb055e 0x26ac4ff83c48177 0x187c2c0857f080a 0x154413f80bb0c1a) (w 0xa841b241e183c2 0x78433680af0f86 0x187416c861f05b6 0x77c05d860d05ba)) (q (w 0x1eea05dc27f0aa2 0x1eb43d487a50b8e 0xaac52c80db0f7a 0x15a42c382070b42) (w 0x6b40f18189173e 0x2ec13f8551034e 0x15a42d085d0835b 0xafc15d81e30542)))))) (q (q (q (q (q (w 0x2ec13f80af0ec2 0x6b42bf8581080a 0x81c15541df8aa2 0x2ad20f0c1890ad2) (w 0x23ac3d94207845e 0x15043de87ad0f6a 0x2f5446283a10746 0x188425883c1096a)) (q (w 0x2e430682070cae 0x1bcc3b082c101f2 0x77c0f081e316e2 0x16042bf8385080a) (w 0x154400580bb035a 0x154438b40b984fe 0x154449e80b9001a 0x2ee4a8800c8173))) (q (q (w 0x2ee05d818b0019 0x23ba0d6c39d13d9 0xdfc2b641df889e 0xc4415541e18316) (w 0x62452c42078312 0x2202157cc99124a 0x277a16cc31d0a22 0x174415f42db8202)) (q (w 0x1cc3d642dd8b0a 0x112c3e6847280e7 0xd9661782be8613 0xed21bfc24912dd) (w 0x198a1cec371085e 0x11821d0c8830c96 0x86c41740d181a2 0x139c1e243e18f8a)))) (q (q (q (w 0x7cc4c8444f89c2 0x114e28d85d683e7 0x47a258c1590a39 0x126441d411f81ba) (w 0x147624b8538896b 0x25e2157c329055d 0x194418345398ca2 0x15fe32a8996860f)) (q (w 0x1bda2a3c0c30a8d 0x8ec063458190e6 0xf8c1b983c4818f 0x2ed211dc51d0736) (w 0x2b621cdca071082 0xb04473451d8a02 0x174618088068b0b 0x2b222ebc6330dc9))) (q (q (w 0x2c4a1efc3ab07be 0xcb2306c44b09c2 0x187e34386910e7e 0x300a1fec37307f9) (w 0xf9c051462181a6 0xdcc66885668147 0x19b66048a1e87cf 0xaea37bc6630cd6)) (q (w 0x133c3d7471784fe 0x424383810e8e97 0xef4511842a8e0f 0x10ae62784ff09f2) (w 0x17323b0c6831349 0x13dc52a45cd8b12 0x16ec0cb85768ecb 0x1dbe379882c8b77))))) (q (q (q (q (w 0x184418e850711b5 0x1e1e1d08c088eef 0x181c5998025116d 0x8fc5638c7c8f5f) (w 0x209c19647c385f2 0x20a23e7c6e50dda 0x6523f2c2fb09aa 0x2eda3f4c6110a02)) (q (w 0x2312401c65502b6 0x2f42403c56707ca 0x1f540778447101a 0x11345d547d58a06) (w 0x82610489da9023 0x2aea412c7db14dd 0x9a4186814d130a 0x20a642a8a1c829b))) (q (q (w 0x18f2416c64f111d 0x24943d34307860e 0x20ee21b8b7e906b 0x5a4120807503e9) (w 0x7d63e585951852 0xab2120c0550761 0x1d2a425c9d516ee 0x193c44b474b89aa)) (q (w 0x21646738aa290a3 0xfe63e2864907f2 0x263a22cc4590019 0x17d44664853936e) (w 0x1cd4410830111e6 0x116a42ac4cd0a66 0x17d446d485f899a 0x124a430c50115fe)))) (q (q (q (w 0x136c454433b8676 0x139c42648778602 0x21fe1c983aa909b 0xeb2444c27b1841) (w 0xeb2447c0550092 0xf942d9489780a6 0x22ce4f087a6914b 0x22ee02480470579)) (q (w 0x3e44cd8537157d 0x126442648c5892e 0x1cde1808736909b 0x20a21f6c3ed1401) (w 0x1944160875d061a 0x108437e85968583 0x2afc248430d879a 0x76e0ed8c488843))) (q (q (w 0x2fba0a3c1470685 0x184447f459785ca 0x1b9c2fb8b528dfb 0x21cc249475d91fe) (w 0x17dc57648298d12 0x120e33b848291b7 0x19de126876b12a5 0xa4a3b5c4470741)) (q (w 0x1e3c51d48db91b6 0xca619489c891d7 0x50a22cc77908b1 0x1e3c215834318a6) (w 0x21cc33a88270dce 0x10aa477c2f50db2 0x6bc44848f38cd6 0x1e9a22cc459001a))))))) (q (q (q (q (q (q (w 0x135420140418082 0x1f2c3ed88d091fb 0x10fc49048d18b12 0xbcc06588aa924b) (w 0x2bb42da86d29157 0x1de425546d392de 0xa0c06d82aa925f 0x24c641389588507)) (q (w 0x23aa4a0c2df18a9 0x140429448eb8cea 0x25464e889ea8a53 0x2e72013cb8f004d) (w 0x16e52780dd00b6 0x29404f81fb00fd 0x7ee17d88fa813f 0x25960008a5f0f79))) (q (q (w 0x25ce27c84c31641 0x20aa4bbc5bd1835 0xf242f142e585ca 0x1f0468d455f8abe) (w 0x1fdc51d47c19736 0x3dc245497998ae 0x22a42e840f788a2 0xed2454c4db0602)) (q (w 0x26161bb860d171e 0x20143c184150c09 0x15342db858912c6 0x176c2d146058c22) (w 0x310430284d10a4e 0x1624308854d18ae 0x1844266851c8b47 0x168e2db85a28a3b)))) (q (q (q (w 0x91c2c6817302f1 0x5e630b881682e7 0x186c27284bb08e1 0x67e1e0819e848f) (w 0xb3a1e0c8271001 0x67a238c5a30fee 0x17d440b419f89ca 0x168e4ba87a68977)) (q (w 0x156a013c3e3004d 0x21422edc58d19ea 0x32c17844338866 0x74415081d48c0b) (w 0x1c743c78908900b 0x214434f813890a3 0x5f43d3490989b6 0xa9615287a682fb))) (q (q (w 0x1e9a154c2a90f4d 0xc2c3d342a7854e 0xaae15587a68617 0x1e9a156c2ad0f4d) (w 0xa7c3d340db81b6 0x37606e87a6853f 0x1e9a150c2a10f4d 0x60c3d342c7858e)) (q (w 0x9fe13f87a68307 0x1e9a14dc29b0f4d 0x6143d342818502 0x6260c487a6830b) (w 0xb220c5c18b0f4d 0xa240c642c98512 0x6461448190831b 0x1e9a14ec29d0f4d))))) (q (q (q (q (w 0xc443d342a38546 0x246e48d87a68623 0x1e9a499c9330f4d 0x23243d3496392ce) (w 0xcce19987a69193 0x1e9a4b3c9a90f4d 0x275c3d34225844a 0x264652387a692eb)) (q (w 0x1e9a342c6850f4d 0x29ec3d3499594ea 0x269655487a6932f 0x1e9a4d4ca590f4d) (w 0x264c3d349ab9556 0x1ffe3ff87a69327 0x1e9a1adc35b0f4d 0x2b0c3d349af9716))) (q (q (w 0x26e65ba87a6936f 0x1e9a469c8d30f4d 0x2f543d349bb9796 0x270656087a6937b) (w 0x1e9a071c28901c5 0x1443d344b98972 0x270e4f387a680a3 0x1e9a182c3050f4d)) (q (w 0x32c43d349c9999a 0x24f649e87a69397 0x1e9a19cc3390f4d 0x237c3d349399272) (w 0x1fb63f687a691bf 0x1e9a08fc11f0f4d 0xa243f5457f8afe 0x9c614482708fd7)))) (q (q (q (w 0x7fa2b2c5650f4d 0xb0c3d341ff8512 0x129e25387a68587 0x1e9a42dc85b0f4d) (w 0x7843d342af855e 0x2ee05d87a683c3 0xc22103c2070f4d 0xa243e643098512)) (q (w 0x25fe4bf87a68f9b 0x1e9a05cc0b90f4d 0x1c5c3d345858b0a 0x1ebe14487ae8e2f) (w 0x1e9a4e6cb9d0f4d 0xa0c3d3484b9096 0x21b643687a68507 0x1e9a0a6c14d0f4d))) (q (q (w 0xa2421842c18582 0x16e02d87a68513 0xd42218c8050f4d 0xa621a8c54d0b6e) (w 0x2fcc2b647a782ce 0xae067802a900b 0xbd4127875d0715 0xeac1cc80ba8ebb)) (q (w 0x23024e8c4a70aa2 0x37401984731696 0x11ce253800d0316 0x15aa102c2051069) (w 0x106c671456b92ea 0xf6c1e248c1881e 0x1f744564975895e 0x249c5cd47dd89aa)))))) (q (q (q (q (q (w 0x1cfc3778691046a 0x249e124852d14ca 0x1ba43ec868b0ed5 0x1c14326876b8dca) (w 0x134c26185010d92 0x198c4e2847a8c9b 0xc6462f86c30c96 0xcf444f82351106)) (q (w 0x140432687cf0c3e 0x28445fa8a828c9b 0x1a4430f87f50e7e 0x187e11a889f0d0e) (w 0xe824e2c0c108f5 0x187e4e2876b0c3e 0x39c07a85c90f45 0x236a2e4c7f50fb2))) (q (q (w 0x12d23b5c8730fb6 0x1e8a25ac8c50892 0x125c59348c58626 0x112446e800d0892) (w 0x151225ac4b5092e 0x30623a6c5410e9a 0x4841e248db8c22 0x12d427384e10892)) (q (w 0x138c2758abe8243 0x600087bc896b 0x261a16ec60705b9 0x152a271c8731042) (w 0x15ba273c9bf043a 0x13342384987830a 0x15fe0ad857e937f 0x19ba4eac23919bd)))) (q (q (q (w 0x28e24ebc30109aa 0x26343de49db884e 0x10dc3d987b513bb 0x2cd401187eb091e) (w 0xf1422584af09ca 0xec41d583db084a 0x1c541e243db86ee 0x27865af83771692)) (q (w 0x1c241dc6551075 0x1ebc0ae8b350046 0xddc57a883b0a92 0x20ee32a872b086e) (w 0x1b401187af1669 0x7240c647af86ee 0x1f742838ab293c7 0x103c53387bd0f6a))) (q (q (w 0x2e841bb8023076a 0x2fec00647dd8242 0x59419d47dd8fba 0x278425784f30b3e) (w 0x1f743de87b50242 0x18ba2cfc12113c2 0x19d42f5878f0b0e 0x1ea40c684930392)) (q (w 0x24c202883b07a6 0x341c1cf83a50f5e 0x167c1ed84bd06ee 0x1ed20c6c7bd02ca) (w 0x6341c8844f03d2 0xf6c25e87bd0602 0x17aa0c6c59f0f66 0x101468383d313c6))))) (q (q (q (q (w 0xe043fd8201005a 0x63438a87010b3a 0x167c3d983db06ee 0x161c11986fc831b) (w 0x1e544b887a28393 0x14f43378611029e 0x53e18080cb097a 0x1ea40a781c90bdd)) (q (w 0x3441d87eb0162 0x101c0498405166a 0x1ef430383a50f5e 0x15bc6838af5073e) (w 0x6342958ca7116e 0x167c1ed83770f66 0x27fc39584f28163 0x1c04144860700ce))) (q (q (w 0x1c3e68309166a 0x37a058c3770162 0x11dc303844d04c2 0x2c61bb80b108de) (w 0x53e1e2842510fd 0x2c40c6c4a70019 0x10bc02541c986ee 0x181c3ff414f829e)) (q (w 0x53c0e44261927a 0x53e058826106ee 0x2cd42b782a1134d 0x2c425382610c12) (w 0x7260a7844b06ee 0x1ecc3de85290f69 0x1c5430681c90b0e 0x2d0c025840f097a)))) (q (q (q (w 0x12bc2538261001a 0x112c1bb80b108de 0x1c643da41c9829e 0x103c05f860d0f66) (w 0x12c23784af1686 0xec402c844b166a 0x9840a7800d0392 0x7261bb80b1094e)) (q (w 0x1e7c3d28063126d 0x22dc0c282898f6a 0x12c207843b0392 0x2cd423780bf097a) (w 0x53c306844b001a 0xddc05884a704c2 0x53e119896e8163 0xafa0e4c357056d))) (q (q (w 0x9861d78049008e 0x15ba184c0531361 0x7221abc5a10312 0x182458b86591932) (w 0x7262b385eb0bd2 0x3042130c30904c1 0x1f521c8c317199e 0x128426886910e46)) (q (w 0x204c3bb879d0f2e 0x1ea43d187a10f8a 0x98418b8c99199e 0xddc1ab84990f6a) (w 0x12543d9852b0f72 0xe9645b86090162 0x321e9c0670609 0x26e425c83db81b6))))))))) (q (q (q (q (q (q (q (q (w 0x3d45b187a2880b 0x4fc3c689af104e 0x3414182e30c56 0x1e3209fc4d50c46) (w 0xaac171862b0ce6 0x12543d9813f01ba 0x15bc2c3860906ae 0x12643da83a509aa)) (q (w 0x112e45b83770162 0x234c08f80f50205 0x40e15785570d0a 0x2c424a83a50896) (w 0xe96233886c823f 0x39c342837f0f51 0x1fd43e28317021a 0x1cfc39986ef0d22))) (q (q (w 0x1e9403185010a62 0x40c09f410d8586 0x179c3cf83a5021a 0x47c207843b0752) (w 0x22dc2b786070b0e 0x12543d984990f6a 0x40e1bb83570162 0x39c4c982e31615)) (q (w 0x12cc49389af0f52 0x135400680db17e6 0x6143d2818b06ee 0x1f644a282010206) (w 0x10ec3cf85310e66 0x12643da8501081e 0x2e43dc84950f66 0x6ac2c2410d8162)))) (q (q (q (w 0x1ea208fc27f00a2 0xe44086811f0b82 0x1cfc39986bd0fea 0xddc1ab85010a62) (w 0x12543d980b902ca 0x18c24c87b5081e 0x6143d2843b0f3e 0xa22086c0b10206)) (q (w 0x47e3da80bf09aa 0xb8c17d89930f51 0x14cc39a87db0c56 0x161c08f8bab097a) (w 0x109437d810d0ace 0x1ed4207843b085e 0x6141bb80b10932 0x14043f0410d8206))) (q (q (w 0x161c26a811f8c22 0x12643da83770ace 0x4fe05884950f66 0x1443b782590bd5) (w 0x9fc05c82af0aae 0xadc58b85ea80a3 0xddc0e442018ede 0x303a0e4c0b10932)) (q (w 0x2c5c0f18365016e 0xa740e482d70446 0x1264130800d0402 0x188c1bb83570162) (w 0x14413f80b90316 0x614086813f0ac2 0xfcc2f840b78206 0x2dc66786590f46))))) (q (q (q (q (w 0x4fc2b080510f52 0x12543d98499021a 0x614311837706ae 0x1902028c0b10206) (w 0x232205bcbab0546 0xcf2081c6370816 0x8d436183191946 0x273c4aa889f0c3e)) (q (w 0x1ccc37787f50206 0x1094280852d0e7e 0x1e9405b84bd0702 0x159c4c386010c0e) (w 0x1443de859d194e 0x1ecc24c87b506ee 0x2552028c0b1092a 0x132c06589cf177a))) (q (q (w 0x1404296873f0cea 0x159c0b286010196 0x1ed41bb859d194e 0x2c424a87b30932) (w 0x1ed205bc4bd00a2 0x12543d98499131a 0x2c405b81038f7a 0x31c1a140b780a2)) (q (w 0x1ed419d8050818f 0x712086c0b10932 0x7fc2e4833d062e 0x1904179802d0dce) (w 0x18045f986d110e6 0x1ef42ce856711ea 0x1ecc1bb87a9021a 0x2dc02880b1092a)))) (q (q (q (w 0x1944656402d82ca 0x4fe26a81e8821b 0x59424c833b0f69 0x2c405b810d0f7a) (w 0xb6016837700a2 0xddc0168ca70205 0x3142016c0b100a2 0x1944ed4051802a)) (q (w 0x2de20d87188163 0xd2a081ca331735 0x5ac54b82990472 0x1044261866b0d92) (w 0x2af42968a1f128a 0x1a1c3ec88730a02 0x1ee4348873f10ce 0x1a244eb87bd0ff6))) (q (q (w 0x4360658059021e 0x29c08680b701c9 0x32c02c802301be 0x204205bc02d0f76) (w 0x1b468d800d097a 0x1eec3d280e500ce 0x309c5d5410d805a 0x166c2f141c9889a)) (q (w 0x93426184ff03ff 0x80620d8d1b120a 0x7241008a350f3d 0x155405b810d1956) (w 0x219c346876d10e6 0x1a244eb86910e7e 0x1eec0658059021e 0x19c20240b7805a)))))) (q (q (q (q (q (w 0x4ac68d410d8f4a 0x209c5cd812b8136 0x1bac376868b0cfe 0x72620d824b0dd2) (w 0x4b4094860f1a35 0x19fc04d41298836 0x43c3e0868d025e 0x106c0e4838b0252)) (q (w 0x219c37b409b8496 0x1aec07888270253 0xd640e184230192 0x1ea4125828302ca) (w 0x192c094412d814e 0x1bb434588271106 0x4b41718a310dd2 0x1ac032800d014e))) (q (q (w 0x1ea4086809b0f3e 0x2dc01687bb00b2 0x95c04580a28137 0x264c0ab8835040a) (w 0xea425e8b630f46 0x113425380711756 0x26c05b83770012 0x4aa004c0350366)) (q (w 0x1ac3cf841b049a 0x1a3433f8009001a 0x219c37b80350c96 0x2fc01687bb00b2) (w 0x1ee2004c0c90182 0x265405c87bd1752 0x2fc00487330fea 0x26c05b802d0f76)))) (q (q (q (w 0x18ac2ec81c28013 0x234c26a81650a66 0xb8c4ca85570f7a 0x22ec00680db10b6) (w 0xabc13f855712fe 0x1a443ed86b90e7e 0x2408786890d1a 0x2dc01687bb00b2)) (q (w 0x36c2b540098136 0x1b40c282c7001a 0x26c00487a507a6 0x315a004c377016e) (w 0xe043de89d70f2a 0x1ee43a28b3b09ee 0xddc25380af0956 0x1124587802d0f76))) (q (q (w 0x2e8401180bf092a 0x32038c0090f66 0x1254011807111ba 0x243d98ba10892) (w 0xabc2ab82bc8013 0x1b9c18787de80e3 0x65c1bf82fb0806 0x1ef41f5897b0382)) (q (w 0x1ea425e84e9089e 0x1ee43dd824d00e2 0x18345c7837713a2 0x1ed401680590932) (w 0x1a4c375409b8012 0xc5c2b68b3f0b0e 0x181c44882bf0542 0x1c43d4809b1626))))) (q (q (q (q (w 0x1ee43cf824d04fe 0x274403280470092 0x8c06f8275001a 0x12643dd8377017e) (w 0x1ed4016860d171e 0x18c459a409b8012 0xddc04d837d15f2 0x243da802d0932)) (q (w 0x1645ca89588137 0xc0423784bd0196 0x129c2268b6f0f7a 0x1ed424c83770136) (w 0x13544f240098012 0xa9c4ca82e30f7a 0x26e28180ef04fe 0x25aa051c7790d09))) (q (q (w 0x1a1c39989451106 0x14040aa877f138a 0x223c0108472815f 0x1ed424c860d171e) (w 0xddc0388193015e 0x1ecc05c87b90f4a 0xabc13f897f0146 0xb43dd8009060a)) (q (w 0x8444b8472815f 0xddc24c860d171e 0x1a1a05bc009005a 0x26c05f810902aa) (w 0x1e8c05b87b50a06 0x1ecc05780e701ea 0xabc3dc897f0146 0xb43dd80b904fe)))) (q (q (q (w 0x28e06086f68137 0x2be5d089b707b5 0x2de3dc8551100d 0x13a4227839308e5) (w 0xb43068b8f075a 0x32624c800906ee 0x2c4c02d860b134d 0x2e3c06484a7075a)) (q (w 0x241bb84990c1a 0x1c13f89a6821b 0x113405d400b8016 0x2c4e089bd17e6) (w 0x39c47c400b86ee 0x6f40c9889101f6 0x1b9437487d90d6e 0xb8c3d2824b1462))) (q (q (w 0xa9c0b28185001a 0x113423189cd12fe 0xb43dd860b087a 0x2c3c3d9809b0f52) (w 0x19b2094c10d0f6a 0x39c112412b90ce 0x2fc17188c9129a 0x6f4173875e825f)) (q (w 0x1af444f8a310212 0x1843b986ef0d22 0x5942c383590bc6 0x1ef4097884b0232) (w 0x1ea43dd824b0fca 0x231a097c0bf0f6a 0xddc4c3893907ba 0x2e43dc4197805a))))))) (q (q (q (q (q (q (w 0x103c0cb87a5025e 0xddc0948bab075e 0x43404d8009005a 0xec40058b0f0f66) (w 0x2e00483770016 0xb8c3d2824b0e75 0x273415387b3030a 0x1ed4305844908ca)) (q (w 0x1ea401687bb021a 0x4a600584bd0136 0x9fc15382e30e75 0x1ea4125800b097a) (w 0x1ed401687bb0136 0x1a2c3c3412f821a 0x2534374858f01d6 0xbec4b788fd14ca))) (q (q (w 0x1e7c4ed83810f7a 0x36c23487c1001a 0xddc09780bf01ba 0x12f408687b50012) (w 0x26c3d4824b0016 0x2ba04dc02d0f76 0x26c3d9849511ba 0xf94463409b8252)) (q (w 0x26c3d289871272 0x2401683770016 0x11a4120800c8017 0xaac141843101ba) (w 0xf942d88b5703fa 0x11a443d800c8137 0xe04155828301ba 0x182404d810d8c72)))) (q (q (q (w 0xddc0c28987116e 0x1ea204dc009005a 0x100c029805500e2 0x374234800d0762) (w 0x1ef45ab82ab0506 0xb43dd8377021a 0x26c3d284bd0012 0x1e7a029c3e50b0e)) (q (w 0xebc20784270cee 0x155c09640558726 0x2c213879f00c6 0x3243da809b0f4a) (w 0x2892038c02d0f76 0x4b4496805d00c2 0x1e7c05085570466 0xe1420389110fe2))) (q (q (w 0x2ec0538071075e 0xe043d9820900aa 0xa742b085b11742 0x5940c581890542) (w 0xb43dd837700a6 0x1ed425e800b0012 0x161c04d87a50192 0xa6c45b405387ca)) (q (w 0x155c32d40558c12 0x1fd45d440718c7a 0x12f420785330e66 0x1ef43dd87b50f72) (w 0x25bc18b85d68143 0x1ee43dd839f04c2 0x1ea41258093070a 0x1ef405083af0aae))))) (q (q (q (q (w 0xa745d087b300e2 0x15bc30085510542 0xddc02a80530ace 0x2c004802d0f76) (w 0x14e04d87a50192 0x1c1a02ac50115b5 0x1c634583a10182 0x25bc3de89170231)) (q (w 0x1a34347876d0dda 0x1eec3d4824b0a4a 0x5ec1738c308127 0x1bb435d889f1462) (w 0x209c095409b8496 0xe8433486a90136 0x220c084870701d6 0x155c3d287a90126))) (q (q (w 0x14ac01a87b913ee 0x36c150829f001a 0x2c2aa80bf01ba 0x1eec0298b0f0f66) (w 0xe84336409b805a 0x219c44180eb18a2 0x28405181088143 0x286441864b10ce)) (q (w 0x32dc006840f04c1 0x46415585870316 0x28c43de831705c6 0x1bbc3b6896f0682) (w 0x14941bb873f0e72 0x26c5d5844d0c16 0x155c3d4824b00a6 0x28e01687bb0016)))) (q (q (q (w 0x1a3c04986ed10c9 0x155c3d480a30142 0x14c58787b30016 0x1e9401687bb0f72) (w 0xf9c20086fa8017 0x2ec1cc8c13075e 0x22da049c44d06ee 0x2fcc049800b030a)) (q (w 0x241bb809b1756 0x12644c2400b80a6 0x2400580538f6a 0x14e00480528017) (w 0x24e383864b11c5 0x13dc2838ab314cd 0x2dc02a8c570f66 0x12f445687830fea))) (q (q (w 0x2c01687bb06ee 0x1ef204dc7bd00a6 0x159c2c384d5023e 0x1ecc3de83770aa2) (w 0x286029809b161e 0x30fc17f89d50db5 0x19d4206876d0c96 0x1cfc39a87390d22)) (q (w 0x28e2a3842b1446 0x29e30984f912b9 0x14c3de84c100a9 0x1eec04d8b0f0f66) (w 0x2de05087b9005a 0x20a40498c430145 0x26c58787b30f7a 0x1eec3d2800b00a6)))))) (q (q (q (q (q (w 0x2dc05087b9005a 0x222c4be847c8147 0x13fc2dc83870fb2 0x1ef426a80a2816f) (w 0xa340dc40a380a6 0x13442c7862b125a 0x2dc0538a23077a 0x1ccc34887db0126)) (q (w 0x1ee2053c73f0e6a 0x201202ac7bb00aa 0x314c1498587017e 0x149c23f40b784f2) (w 0x2ee2dd89d50bf2 0x2ec36382ed016d 0x1f64445876d00aa 0x1a1c34688730fb6))) (q (q (w 0x10ac0498c510d12 0x5940b3816b014e 0x2c1bb87a50146 0x14c01687bb0f7a) (w 0x2c3c3d980a10f72 0x275c3de40558136 0x2fcc05f80530016 0x10aa049c09b06ee)) (q (w 0x1cd4087810900a2 0x1eec3de80930d12 0x14c58787b3005a 0x59445b8bf3017e) (w 0x2392028c09b06ee 0x231c1df83dd073e 0x3d40f640a3805a 0xb1405185671a12)))) (q (q (q (w 0x2c3c00483770656 0x28e02a80a10136 0x3d43ca83910389 0x42c68480930302) (w 0x14c3de83770ace 0x24e02a809b161e 0x28c3d488ef0925 0x14c005802d0f76)) (q (w 0x26c58787b30f7a 0x28e049858700a2 0x19a447d809511fd 0xa6414880cf0bee) (w 0x1b8c3d482f511de 0x24c2c380a3006a 0x151c02a802d0f76 0x1ecc3de805100a6))) (q (q (w 0x146005809b161e 0x1a3c413880d11e5 0x20540098a2480ab 0x140c07787d30af2) (w 0x163c49184348027 0x251402a409389a2 0x135424140558e4e 0x2843dc87bd0712)) (q (w 0x1443d1850301de 0x26c58787b300a6 0x1c7c20788e4812b 0x4c3318385019e) (w 0x1e340498705012a 0x140c005800900aa 0x1e8c0778cf71646 0xb43dd87bd00a2))))) (q (q (q (q (w 0x14c04d8b0f0f66 0x2c49d80a10f72 0x14c02887a30a06 0x4e04d8b0f0f66) (w 0x8e439f86c7143d 0x2a5c34882fd05d6 0x1840b588830296 0x11f2028c0cf0f4a)) (q (w 0x103c47283851172 0x1f643fa873f0a62 0x14c00486870d22 0x1fec3dc802d0f76) (w 0x252202ac0130016 0x1ea416282670656 0x263a049c2e305e6 0x4c450f869705a6))) (q (q (w 0x1b643fa869d104e 0x1e7c04982990da2 0x1e8c00a801100be 0xc02a8ccb021e) (w 0x1fec3dc8051019e 0x1eec00580530026 0xe0298501005a 0xe041c787eb08b9)) (q (w 0x1ecc5d08b0f092a 0x241bb800f0006 0xec2001c0130016 0x2c3c24a8381071e) (w 0x26009800906ee 0x1fd428085b7106d 0x3144084400f8fb2 0x2c0658501143e)))) (q (q (q (w 0x14c00487b30006 0x1ccc343802d0f76 0x134c1ec813280a3 0x1a7c3b687050bbe) (w 0x1cfc39c84fd0f7e 0x197c51185f505a6 0x16dc5f1898f143e 0x198c37086950a02)) (q (w 0x3bc6288669000a 0x3c19a80f101d6 0x1eec02980030196 0x2c3fd87b9005a) (w 0x1f6400487b30026 0x14a002c0510fea 0x1ee401687bb001e 0x243d980130ff6))) (q (q (w 0x1bb2007c00b00a2 0x16dc0ec8be30a6a 0x3ac62886690a02 0x143d4800f01e2) (w 0x14c00180510fea 0x1fec3dc802d0f76 0x4c00580090f66 0x160ac85428007)) (q (w 0x19d437c878f05bd 0x1144fd400b8c22 0x11620a8a56801f 0x1082028c64f1659) (w 0x1804301861b13fe 0x15642b800080a7 0x24e23083c90369 0x1f5a04ac9190555)))))))) (q (q (q (q (q (q (q (w 0x117c2fe85f510ee 0x7ca04dc959110e 0x13ac43a40a18cf2 0x29e28a83c48147) (w 0x156c00b858b06d9 0x2f044d940b78aba 0x28ec3fb8a068177 0x222c3fa80e08183)) (q (w 0x8c4b640c98b6e 0x3861ff8379075a 0x52a085c9c90f49 0x2b42086c0cf00c2) (w 0x36404d41198976 0x3660eb87a48137 0x1e9208fc1850f49 0xb34550412983a6))) (q (q (w 0x2d241238abe8257 0x18fa096c3970892 0x28a097c38107ee 0x260400040a38c9e) (w 0x59e1ff89748263 0x16120b5c4990689 0x48443e418184fe 0x2ce05a80b2830b)) (q (w 0x1daa05ac5bf12ed 0x1de422c418b85ea 0x6d63088cec832f 0x157a0dcc651060d) (w 0xc0404d41c58b16 0x7262db85aa8137 0x1e920e9c25d0f49 0x5fc3d241d784be)))) (q (q (q (w 0x5f60be87a482ff 0x1e920ecc2530f49 0xb143d241ed84d2 0x7f613587a483e7) (w 0x1e92100c2550f49 0x1a43d2406f80de 0x19e03387a480d3 0x1e920c1c1830f49)) (q (w 0x6843d2420593ee 0x68e0d187a48343 0x1e920d4c1a90f49 0x61c3d241a7834e) (w 0x1b603687a4830f 0x1e920e3c1c70f49 0x6943d241cb8396 0x73e0e787a4834b))) (q (q (w 0x1e920e6c1cd0f49 0x7443d241d583aa 0x6c60d981b083a3 0x9ca0c7c1b3031d) (w 0x6cc16442098366 0x9060f681d48367 0x91e0f681f306c5 0x2f9a126c3a10e09)) (q (w 0x32129c7290f3a 0x72e01281cb091a 0x3262120c1f30481 0x7cc09482b702fe) (w 0x12441d1848a84ab 0x15bc1b9851f04af 0x3f62b7837b01fa 0x1a24087803901e5))))) (q (q (q (q (w 0x97605480d309c6 0x4414785fd1065 0x194a008c015002e 0x4d434d8831103a) (w 0x1a24087801104ba 0x6e200bc0d309c6 0x2a4451487b910d2 0x2600487b7092a)) (q (w 0xd9c4b686ff0759 0x12543de800911b2 0x1d5c429400982da 0x146405341b98f36) (w 0x32340a886c2814f 0x2140d84151993e 0xfa4014856c810b 0xc5c304841c8053))) (q (q (w 0x102407382bd0576 0x9763fa87d9034e 0x97e0d281010579 0x173c20089510075) (w 0xee1ca8a850aa2 0x30e061827b0529 0x2afa0c6c9b70319 0x2bbc2a982870c2a)) (q (w 0x1de436a8257001a 0x112446e837906e2 0xe640d4858284af 0x99e0fe80d884c3) (w 0x9520c6c2570319 0x7640c881e3050a 0x69c0ea812903a6 0x2374057818c8323)))) (q (q (q (w 0x16dc00540af8892 0x95608f88d2831b 0x73a12bc2ed0719 0x99a134c2b703f2) (w 0x170c41e406980d2 0x31a419242678636 0x26b4324880b105e 0x2512135c6110a9a)) (q (w 0x6840c042738a02 0x9020c0c30b106a 0x1e02141c067034a 0x22c04242898a32) (w 0x15142708b8e810b 0x246a045c4990a92 0x40438b428d82fa 0xa32147c205034a))) (q (q (w 0xef2146c2050622 0x2e3c4b441438286 0xd9c30480948523 0x217a04ac56f0ad2) (w 0x133441087db1252 0xad40fc81cc852b 0xa6e2438ad283f3 0x1b0a151c1dd0361)) (q (w 0xbb453642b59162 0x1de4431800c8587 0x71e0e382b8858b 0x280212fc32b04bd) (w 0x86c0ed42c78342 0xb2613c82e48437 0xbc2169c01f119d 0xb4a16bc6ef0cea)))))) (q (q (q (q (q (w 0x21cc44c82991922 0x1e7454c8a7285a7 0x24fa172c73f0eb2 0x2d24593851f025a) (w 0x112401f87a3092a 0x4b625e84cf0f5a 0x2c3c1e285530165 0x1fac06f8b3b1692)) (q (w 0x4b448640b38892 0x1db464f81fe81bf 0x92c37386eb10e6 0x1db42dc8b5a825b) (w 0x2ff2096c6eb025a 0x89a0ffc7f5109e 0x742113cb9b1296 0x342d7818713a6))) (q (q (w 0x69c2a881ad120e 0x13dc28d88c483a3 0x1eb2173c0cb05e6 0x37c3da84db08a6) (w 0x37c24b87b485e3 0x41c14483c4860b 0x1eb2144c64f0866 0xc1e3de84db0242)) (q (w 0x1ed417383050512 0x1ee2144c4bd01be 0x12741f184d9025a 0x103c09082910f5a) (w 0x1ed417380cb0a86 0x28c445584bd01be 0x188c17982890f76 0x1ed4113879f02b2)))) (q (q (q (w 0x4b617980cb01be 0x1f5c2cb86b110b1 0x2fec13887ad09b2 0xc74189849f0a26) (w 0x1ed4173812d0f46 0x32ac37287f501be 0x1eec51886e710e6 0x4b606582f30512)) (q (w 0x95c2a080b51629 0x1ef432b84c90dfa 0x21cc3b68497025a 0xcd451886e70dd6) (w 0x1ed417380cb05e6 0x1eec12584bd01be 0xa43db40b58512 0xdd403689b30066))) (q (q (w 0xe5442e8abf0f72 0x222c439829902ca 0x1e7c1c586e50dce 0xe14303829102b2) (w 0x2fec247848b0a6e 0xbcc22980e301fe 0x1eda014c2e70196 0x21643dc8c9103a2)) (q (w 0x165c2fb8ce70fce 0x9c43d684d901aa 0x144c3fa887317f6 0xc4c37286e7093e) (w 0xa43d1831d176a 0x1ed417380cb05e6 0x1eec05a84bd01be 0xbc43a640b58512))))) (q (q (q (q (w 0xcd405a87bd0cae 0x12f406f87b505ce 0x37c3da84970512 0x267400781b8816b) (w 0x4b617f87a681bf 0x164416f81e70f09 0x2c9c36a80b283cf 0x112424a8a6b08de)) (q (w 0x7640f98aa68167 0x7440d3848c83b3 0x89e0f9825e83a3 0x9d212fc4bd0165) (w 0x644246827180da 0x84406f4275834e 0x1ccc41386190b1a 0x2064092845516ba))) (q (q (w 0x284a06fc5b70a62 0x1ed448687b504be 0xc0439e87b6824b 0xa2626d87ac84bf) (w 0x2d43d48021060d 0x2c3c3db40b5824a 0x7cc0e88274824b 0x5fc03680d883a3)) (q (w 0x6840f181d301b3 0x290c15e82c5050a 0x1e8c07f82270656 0x2d42db81190a0e) (w 0x1ed40f980cb0f76 0x1ee4059817f8f5a 0x11c409241d383a2 0x1ee43d680b508f2)))) (q (q (q (w 0x12a458341258f76 0x7bc00c813500f2 0xa5c34f84150836 0x214442a8909160a) (w 0x74c3de8301024a 0x1ed43dd80b503a2 0x1b432141258196 0x2cec244877902ce)) (q (w 0xe042768495157e 0x1ee40bf844909ca 0x1eda0b3c1d1024a 0x11e43dc800308e2) (w 0x13c43de81d1016a 0x1eec3da812502ce 0x59e20a8858824b 0x5fe15e82c706b9))) (q (q (w 0x7460f980ff0656 0x335a0bfc1f302fd 0x90413281a11932 0x7cc0f6843b00de) (w 0x271c0e8806f82c2 0x7cc0f6833512aa 0x3406c81e283a3 0xaf414382850342)) (q (w 0x3fc113832b1486 0x1ef44b081f303da 0x36609287b503a2 0x299c3de84f712bd) (w 0xfc3d180ff0a42 0xb5c38541258f52 0x84401c80110cea 0xd0c4c4810f0e3a))))))) (q (q (q (w 0x1a241f78093067a 0x138c29685330dce 0x2d409287ad0d5a 0x4606587a905e6) (w 0x1de201cc0d90f6a 0x2afc59d848901c2 0x2d2405984e50702 0x12543db8c370f7a)) (q (w 0x11243dd80390006 0x5c344898881b3 0x233a00bc0d309c6 0x15dc28287570782) (w 0x1ee42db8a1b0232 0xac3db8165169a 0x11041b38bfd126a 0x11842fe85f90886))) (q (q (w 0x34c439882108b6 0xae17582fd0f5a 0x1c7403c869f0265 0x3cc049867d0152) (w 0x14cc02e85051446 0x43c4008a110a5a 0x1a2439a8a2d1312 0x1f0400b82fd0056)) (w 0x11e405a87ad01a6 0xbb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8322211925),(1,1876181),(2,68010268698602297355395217),(4,32521098963087243336769159130368045823624556748841),(5,765084727379687571499856134197),(7,2619698892536864374823),(8,118210385682485),(9,16913309909),(11,29319845713920621269131294),(14,841829453254155232924540739662),(16,16980385985),(19,8523409190731657035909),(20,4564086919728838487985225216729128),(21,1032506070001847785015971586089),(22,16175112405),(27,68916926151806324590157960),(28,123159731150888),(29,8855477612803086016658),(31,53330676457503),(32,1026874047126208553),(33,846781817947993538733074399308),(34,1824019978002358353),(37,118761216049287),(39,3468280653922062213140),(40,9335137992517187502295),(41,76473819441643716672675990),(42,47834460594207),(43,127004264505479),(45,8117540287062052216884),(46,64987584732733658754261022),(51,9195020328),(52,8892159396029125402664),(54,9195003944),(55,633901773564544882001864540200),(56,1896240319893790761),(57,16980295892),(62,15905980557),(66,8486254462465070981161),(67,62870636662084321626095751),(68,539804728798110070748749037703),(69,1153045214564884640),(71,15101255887),(72,123709488226454),(73,102769025258302657597653012),(74,841870561786871402707760619572),(77,4612100396326914105397),(78,563000535318773820),(79,62871669612198455084646532),(80,1783485376896278532),(81,1139543211977056444),(83,123710025162956),(85,13134644792563942072388),(86,1860113650837889111),(87,118761685950516),(88,972891332120027271),(89,1139531666433941557),(90,14429167669),(91,7220817623877866052297343509798918),(92,15504023604),(93,4501514517374651056198),(94,118207835963539),(96,37783101282029215551029279),(97,169328347742227),(98,208919893876828),(99,6490648398941154126036351932923962),(100,1860048775423705126),(104,102762089251001896788328454),(106,3136239260595290284082),(107,563012082002829357),(108,1080987070301380661),(109,117107988783156),(110,117107988668468),(111,34155954888309353340338216),(113,14228299829),(114,9194242064),(122,10671546500),(123,999917878961758355),(126,8707894645317170397343),(129,202862646951953),(131,9445872500154771898583),(133,125906698272808),(134,270245117452124165),(140,4058720597063177510932),(141,76169411036720840718901395),(142,4612194981816908365865),(143,125905154768936),(144,15101255893),(145,436900846740611092),(147,1932095923027591238),(148,828753601908244520),(149,210014103380027),(150,11363757328498583478292),(151,9445872495206566838460),(152,22817726549),(155,210014908588079),(159,68725987008572),(161,34155475169369098644045873),(163,34156213174242234870497328),(164,175934544551967),(165,270245117116448776),(166,9335137974922450968628),(167,175933739737153),(168,51176819471704511239761036094136811524),(170,15237839329344845758551),(179,279803768650400364607071174700),(181,1153045213960839328),(185,34156213151735781605679149),(188,495449291633688667),(190,95118829191208),(191,77380587377136757713846312),(192,106115556081704),(193,90718635196456),(194,9335137992516717559984),(195,125905155432488),(196,125905692565556),(197,15385147566805177770004),(198,765084727379656046302464540725),(199,1026915284114505769),(200,69823878667338338674319400),(202,563017030140936257),(203,8523368657783174086788),(206,37782363362721722995687468),(207,9445872508401713111253),(208,11745419304),(209,96218475716648),(210,11208286248),(211,15503515688),(212,127004801294376),(214,127008761372807),(216,1035923583015108649),(217,105565531840553),(218,14094753692918695297071),(219,8302025743848468381855),(220,1927602769834524742),(223,15348082927576656674823),(226,911231467481404650877782196265),(227,7010564480562589933608),(228,4169428086949677441055),(229,7932847639952155000872),(230,6789194543930004275240),(231,828759099600830504),(234,828759099600601128),(235,132503030833192),(236,1153027620096827432),(237,2361467000100271521822),(239,1139534965237276850),(240,8707894651364148551732),(243,762608847633171727719290216468),(244,563003285909987388),(246,132504104607784),(248,1000348642757232654570198564870),(249,12953526312),(250,126035128835760960305438737),(252,57733181584610906826932264),(253,563017030878896190),(254,132503030603816),(255,1022631563796573044972198371348),(256,132503030849576),(258,12415565864),(259,9335083923479846879284),(260,1080969475564634153),(265,13209309965288424874031),(269,4095465449378181120030),(270,139103322218702),(274,101166815035444),(279,139103590695117),(282,175926222905385),(285,1085494519159070935),(288,1085473624209555496),(289,1783487578738401321),(290,222105711386670),(291,9445818439365110792232),(294,84628128178813363584049170),(297,237501894287391),(298,1031425479670136872),(299,1387177408666705940),(302,15238051037559390920744),(303,1026889442100944937),(304,130857386958888),(307,1720443784045010991),(308,6973698020061322969128),(309,7748766871445798781374069129822252),(311,1819630178901958702),(312,9799016488),(313,1540287703919812615),(318,1787960941393371154),(319,1466420),(320,12550823988),(321,132504104263720),(324,14228103261),(326,139099831173160),(327,118206560108584),(330,15385147560759206051860),(333,67405584405342048977297541),(334,103916265316404),(335,103916265185332),(336,101715899752500),(337,1035923033259294761),(338,846777896962129972),(339,846777896961998900),(340,828760198978109492),(341,846774597487591476),(342,846777896022474804),(343,125907034955828),(345,139101174472756),(346,84627943580750642961260575),(352,1139543211641413684),(353,1711436584052023349),(356,292768064599400468),(359,1711436585461653596),(361,69287834907626452061644096440023490580),(364,495443792129032223),(365,1040449723772059783),(366,594281042108519126278685900950),(368,13577312605488041173069),(370,237501424607311),(371,1013432526133796917),(372,175930249584699),(388,109414159106183),(389,106115557072948),(390,33853944789822183766851600),(392,139100905906228),(393,3468280652822080643092),(394,11806479192865823432752),(403,9445746396616225054879),(404,1040437629144154287),(406,1860180166660776015),(407,105015240073375),(409,864792293592432692),(412,9445872497402972569652),(413,68725986730020),(419,238047019040785),(420,3320801285721727492102),(423,13135342843908778795013),(424,108210888641608759284252750),(427,1085493417432424500),(429,7121289985949594542132),(431,1139543212245655728),(432,1139543211977121997),(439,4612194981816908087344),(447,1441220604597706769),(448,139103053717710),(449,125359158239381),(453,1441214007528095761),(461,562997786539687967),(462,1085486271747956872),(464,1788082989532782610),(477,617028887238901780),(478,224306412503116),(495,8412710711890688999622),(496,210015110283311),(502,5132046379694072084992626099626120),(506,33551012250551835888664620),(508,63473172402020505893931246749171007532),(510,1031437027898433672),(516,124830114099726113311481878),(537,9335137992517187469517),(538,436899747228958751),(547,188022797295635),(551,123709890928846),(553,123709488275615),(573,51682885140499),(576,9664012297),(577,3579091739247999762454),(582,118209849376915),(585,169333179719716),(589,9445746396616023335057),(593,2089311044680134223620899460161575),(594,1585320401255923739),(598,126035018123768025208995866),(600,8301967182756440096913),(602,1139534415615680711),(603,563003286044246078),(607,1013432526000660639),(627,633901773564549398249499918496),(631,626473226450000462390811525308),(634,563017030879158366),(651,123710025072799),(654,4612194981816639873109),(655,122609976574111),(656,139102651064479),(657,122609909473438),(667,1013430327178879126),(668,1139543212245393596),(669,972891879929610375),(675,47832312872979),(679,218259904036963),(683,12953526324),(684,34156213174253781957345348),(690,990910679572701236),(697,64080189711547997661339780),(698,563000535318757407),(702,68725651283999),(703,8892344059559383654452),(704,1032472521240347729596321701894),(715,1387155418836852789),(716,762601591975086493424551100422),(721,846777896961876020),(722,886432171481282706973655941223),(723,860223265707294737),(726,8523413689382341042342),(733,13208377720165357707305),(738,33854018585804027250196524),(739,4612194984564613455913),(740,1860069668090994753),(741,228701170204689),(742,563012082606809129),(744,169333179719730),(749,111234309995293603084910637),(750,1333127614860410897),(761,562997787881906196),(767,34155954888307702462160927),(770,1441321209911746605),(783,14647151695372124430377),(784,423386199433322527),(790,37783433323428591448727593),(793,1860048775423770686),(797,10921215642202641129513),(802,18791702536),(806,3579087232898116845609),(814,122104976061730368726073364),(816,216055242866692),(817,218254266122244),(818,1711436586065559605),(819,213858904293420),(820,222652312633348),(821,224851335888900),(824,8389304373),(826,3547445),(829,22971730602180277816107012),(831,3481873),(832,188022595969046),(833,213861052039244),(834,106115623993396),(837,3449113),(839,3514649),(840,3547417),(844,3416349),(846,3514653),(847,3547421),(848,3383583),(849,3547423),(851,3252517),(853,15385071001762416369684),(854,1589824000480477237),(855,3252519),(859,3449129),(860,3481897),(862,3547433),(863,216060075294796),(864,220458121805900),(865,217707194990636),(866,222105241501740),(867,224854020571180),(868,222657145061452),(869,124826092304153396034289690),(871,1878068121400131634),(873,7708108003858232444808992957931573),(887,3547457),(888,1139543211977056432),(889,131403989008559),(890,3252551),(893,117112150016204),(897,107605761626495690282967060),(898,217709342736460),(899,1842126185061228564),(900,1139534415078260870),(902,4132476041012858945552),(904,218255138676740),(907,101166211055668),(909,3468379732013882720276),(913,3449175),(914,423386197755600918),(915,3514711),(918,4612194980714980483113),(919,191870819483724),(920,562996687028002864),(923,68725315641375),(926,4612194980714644938793),(928,116011228922022),(930,999917878962176132),(931,3449189),(932,3481957),(933,138552692973661),(935,33249260523574189116170278),(937,3449191),(938,3481959),(942,37783101313542317509083153),(944,3320792278522472734724),(945,1040429382202810518),(946,210021686665247),(948,3726665689086615167007),(950,3481969),(952,1661881595122647120),(954,1860053722890649650),(955,563003285909807135),(956,14429642884),(957,7220787912409933663545093641322532),(958,37480832969660160073408558),(959,1544796801508032550),(968,1261030437128667153),(969,4169428086951623770150),(991,12618036870511105556559),(993,4612235513111626752041),(994,210015110283326),(995,1540282755446382614),(996,210013029818430),(997,3416421),(999,176478126530639),(1000,47833453682696),(1003,1387155418836803634),(1004,3383639),(1005,3416445),(1009,4612235513113774637133),(1012,68725987008577),(1014,9445872508950931685428),(1015,1130524467246309524),(1017,1531274456680013844),(1018,3383679),(1020,4612100397426224365599),(1021,139103723774005),(1022,153937332322312),(1023,972894631594336308),(1024,1585329197751640141),(1025,8892344074404737065119),(1028,169330361245749),(1029,1612349146651205702),(1031,88517129011230),(1035,549499634189058140),(1037,549490835948290108),(1039,188022595969055),(1040,3416405),(1041,53332153114644),(1042,229256563753019),(1043,3514721),(1045,2398355985748044693524),(1046,9335137999664482885840),(1047,210015110414430),(1048,3449173),(1050,106115557081140),(1052,3579060207452061687830),(1055,123709487833223),(1056,3137857),(1057,562997786539589663),(1058,549499632041312304),(1059,4612194981816908087334),(1060,1585320401323090000),(1062,123709353992340),(1064,15938549880221713530900),(1068,3320765255823988736044),(1069,959370087072161844),(1070,118210855846020),(1072,436899747228794902),(1077,153935184994321),(1079,1720437186975481918),(1080,563009332754137141),(1081,3416373),(1084,1040435979876712583),(1088,495447640419844144),(1090,4612194981816908349520),(1091,3514709),(1092,15385134050510213914643),(1093,3383655),(1094,210013231210558),(1097,210013029646387),(1098,238048629981215),(1100,15384967400829514850324),(1101,131407076188334),(1102,8892402623948336406704),(1104,4612194981814492184624),(1105,10478313637150787272716),(1106,1135037413527888044),(1107,4612235513113841639501),(1108,563017029335294002),(1109,508962287592579113),(1111,208915598639164),(1113,1153054008711315508),(1114,2398355979150169522184),(1117,104465953792135),(1118,229256563695669),(1119,175926222913567),(1120,53198639660733192204984401),(1121,53332622876734),(1122,5829594501395346006036),(1124,139100905914420),(1125,4612235510914550038588),(1126,4612235510914415722556),(1127,3689754181594427990020),(1128,15385147569556372815908),(1130,193520556744784),(1131,5839167519),(1133,945823972746265074029241401375),(1134,118761685926023),(1135,9445872497402972512308),(1136,1720437186975457367),(1137,224853684822022),(1139,869295895099048102),(1140,226505905651804),(1141,1391681011918348348),(1142,107598382906348208862437427),(1144,1531274456545771573),(1147,68725986828350),(1149,4612235516959917588540),(1152,193522435891294),(1153,14093821435702678134815),(1154,1585329197751713809),(1155,1080990919329956006),(1156,562996686692188172),(1157,1531274456545517588),(1159,138001461330070),(1161,153934379532305),(1162,563000536660975669),(1165,103366442385460),(1166,7748358370276404903083675552161841),(1167,1711498158918287452),(1168,37783433354950489835978772),(1170,37783433354950489970221076),(1173,1040435979473903751),(1175,1040450275608510596),(1176,13023964316573926596628),(1177,828760199582089268),(1184,63140865403075486146672815893079564334),(1185,1771072099553976156168),(1186,1540287703718486023),(1187,1860047126156468231),(1191,13577312605488510672941),(1193,1333127614860394513),(1194,141304224686144),(1195,1711498158918041660),(1196,15790975927630359339028),(1197,14020088513050473963580),(1199,68725987065909),(1201,76169411045734638318420020),(1202,5839167553),(1203,846777895149944884),(1209,53332421566486),(1212,4612194981816908365884),(1217,968378385838784671),(1221,68725181661244),(1223,1720442135448969310),(1224,118210452422686),(1226,139101174136884),(1227,139101174267956),(1228,1013430327178879174),(1229,118761685827731),(1230,1860048775423967270),(1231,153941761490952),(1232,15385147566807594008612),(1233,9445746397716004724881),(1234,9445602263833278537780),(1236,106115489890356),(1237,9445602263833278406708),(1239,959351393092788276),(1242,1657386792527913008),(1245,9445872508950931677236),(1247,37783101291044113534861397),(1249,9335183005970116821044),(1250,6308945939),(1251,1139543209829400736),(1253,1085491218207735860),(1260,1153054011731746992),(1262,138544975372341),(1263,1040432680938946695),(1268,1612349146651205670),(1271,37783101291024319976538160),(1273,1139540462862303355),(1276,14228299911),(1277,2140029502325107515398),(1278,9335065929974743187604),(1280,139101174472878),(1287,1720443782971244575),(1288,23623114843),(1293,31131979875570177766735876),(1302,153937332477957),(1303,15938495839774628634672),(1304,1441214007528095785),(1306,9799082121),(1309,1711436585461653564),(1312,53332421550142),(1314,563003285909766175),(1318,1612406877454213221),(1323,222657614962764),(1327,68725315903553),(1329,139102651064350),(1330,3579091739246523285552),(1332,193520556703775),(1335,208915598639163),(1339,901309813685691789857815560200),(1340,1603340847884836932),(1347,1720568579890094159),(1348,1819489987478298665),(1349,108312969494662),(1350,193520556802079),(1351,1333121018260430853),(1354,1265537886321950728),(1355,216195324518236168),(1358,968378385436033183),(1359,972895730300797023),(1361,33853944789827131569438764),(1366,1585335794821480533),(1367,51681409089595),(1369,14429642782),(1371,77380144655278989489987729),(1373,132504104681649),(1374,436900846270316552),(1375,119861197504711),(1378,972891882479747205),(1379,209461327659056),(1381,495449289687171103),(1383,53332018733087),(1385,972890232742617221),(1386,115154353777909426801123369),(1387,122060287959175),(1393,131957436063921),(1396,7674638256168252850309),(1401,9445746394416597434527),(1409,10478165007368572076052),(1412,4169459609949858037808),(1413,37782510954696409709248534),(1421,1153054011597529264),(1422,86441664509200697687007254),(1423,1603340847884836900),(1431,68725181521982),(1437,972895731106570390),(1438,36875853429412795251048468),(1442,1080994217999245484),(1443,1139543212245663908),(1444,139102651064525),(1452,563017030879060050),(1453,13577312605486631624745),(1460,1085491219751534728),(1468,7969952820925654245509),(1472,1837528577726980174),(1473,563009333559541845),(1476,563010433071169621),(1479,15101280465),(1485,153934379515921),(1491,1720497661390233703),(1498,175926223011871),(1506,1333122117302255623),(1507,1126026365982359730),(1510,9445818456959444811989),(1516,1657386790648406055),(1518,14020088513049064382509),(1525,3763487110841554223108),(1526,3505273228957730586668),(1530,193520556818509),(1533,122060287959187),(1534,11363649242107862130708),(1547,1720443784716410942),(1558,563003285440045109),(1564,34156176249234388490338350),(1565,11363649245956354228265),(1570,13134536697925339521029),(1573,1711436585126060123),(1576,224855966539780),(1579,1720443784716410974),(1581,77380144848943670346776751),(1583,222105711403052),(1588,1612345298024652847),(1589,1261055727171174407),(1591,123625283092460846325055492),(1592,14094852772111974023247),(1603,3689740669695564111876),(1608,11363649248705133256724),(1610,1531277205459083317),(1613,869295895099048086),(1614,1783457341564592145),(1618,1783494178157273166),(1621,1387137825308483604),(1625,855785095411523719),(1639,12819202207),(1641,126035128804232467466305562),(1644,11806425149670295044143),(1651,1720442135448633391),(1653,14094969864054763257903),(1657,1878091761571389541),(1660,1927609368179474524),(1661,68725181661206),(1675,37782363340203724858834988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695514 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a3439a802b0d59 0xae3d680b500ba 0x21cc410890b17f9 0x1ed401587ba80bb) (w 0x22015c03901b2 0x4bc004c5c5071e 0x103c20986470642 0x17dc13c889305c6)) (q (w 0x32ac5fe82990a5e 0x21cc3e587f50e7e 0x2d434486870d22 0x1edc0b684950baa) (w 0x1e628386230006 0x39c0598b3b0701 0x22054c4950892 0x191c190812f07e2))) (q (q (w 0x17dc13c889305c6 0x2ff414c852f0876 0x1fd439f879f1956 0x1a4403c88730f96) (w 0x175405a86890d0e 0xc3db816d092a 0x1de2004c5070c46 0xe0455f8b3b16f2)) (q (w 0x1e7c21d80b309ca 0x2a4004810500c6 0x1ea44aa85210f46 0x32c3da84490072) (w 0x260158b49092a 0x1ed4004803f14c5 0x2419d87bc8013 0x1ed400187b702da)))) (q (q (q (w 0xcac55b40098072 0x1e7c02e85ca807f 0xb8c29c803f0f6e 0x34c23c813b002e) (w 0x1ef44aa87a9016a 0x1eb401c87b50ce2 0xad200bc02b0012 0xc7c190869105fa)) (q (w 0x2a34461873f0d5a 0x2d400b87a30a0e 0x243d680390f6a 0x2419a80108013) (w 0x55c1f640098f6a 0x19c43d64011807e 0x1ea401087bd0242 0x14dc1e240178012))) (q (q (w 0x1f2015c4970122 0xcc1da856f0872 0xce036837b030e 0xb9c11786070e89) (w 0x125c00b87790056 0x38c24b80330012 0x2162019c0090242 0x339c648845f06d2)) (q (w 0x17f43fa88731042 0x1b9c28685130bee 0xc4c16480d50dca 0xe6069831d176a) (w 0xa407f80910439 0x125c05a80390f46 0xbcc00481210f5a 0xcc3db87bb002e))))) (q (q (q (q (w 0x1bc455f81848053 0xe624b864f020e 0x146c02884b507bd 0xcc01c81fd02be) (w 0xa4327843709ce 0x125c0908017066a 0xf5433d40298012 0x4d409c82d10036)) (q (w 0x8f4373869d067a 0x26c45e8959049e 0xbcc3dd80d70e62 0x71c5b4401b8f7a) (w 0x9dc1b380ff153a 0x22a404d83170f46 0x125c308809d0aea 0xa400d87bd05e6))) (q (q (w 0x2409087ad01a6 0x9a00dc0b5002e 0x16ec3dc4027872a 0x2f41ea803b02a2) (w 0x44400c845f0bf6 0x20243eb85970532 0x21cc41081350272 0x1b94373888b0d32)) (q (w 0x38c00d84971462 0x1eb406987bb05e6 0x2d400b80090242 0x6445587b68033) (w 0x6600b801b0f76 0x20b4111808f0ba5 0xa621b835f0476 0x23c10e82e700a1)))) (q (q (q (w 0x6600c80170012 0xc5c3d182771305 0x184404e85751152 0x2409087ad016a) (w 0xbcc19a801b0366 0x2600c87bd002e 0x5e64d82a30575 0x222c3fa8ba70b49)) (q (w 0x23ac2e840198b6e 0x2140a9401b8602 0xd3c62840338562 0x55434387430212) (w 0x134c26183bd03e6 0x243d985010196 0x1ef401087b50a9a 0x17d439387be8077))) (q (q (w 0x14041c380bb0372 0x843da803b007f 0x1edc00487b30f7a 0x243de80730006) (w 0x1a1c43981fe8077 0x11ec38283a10d12 0x130c28080cb09a6 0x16dc3db803f0076)) (q (w 0x843dc80030f6a 0x1ecc3de87fb00e6 0x15da01dc7a90012 0x1e0c44589470336) (w 0x17638286af1282 0x19d412b81e710b1 0xa2203cc9410f1e 0xdba03ec6230026)))))) (q (q (q (q (q (w 0xc0403c8847041e 0x16242db86110196 0xf441e5855880f3 0x16242a68079010b) (w 0x143c05d40798b6e 0x1b3a04dc611070e 0x25e43ca87cb11da 0x1e428484a111c2)) (q (w 0x1edc2c4854d0136 0x184400487b300fa 0xaec02c899e80f3 0x7cc0d386910322) (w 0x6c51d82770f1e 0x6e3db80cb0602 0x1ea403c87b900fa 0x97a03cc7bb0076))) (q (q (w 0x1eec01d807900fa 0x1e639784de8077 0x1e203ec3d70109 0x1e6000849f0a02) (w 0x1b2417980cb0cb9 0x84c4fd408580fa 0x1b3c3a9827913d2 0x1e543cb83890dde)) (q (w 0x128447080bb0f3a 0x5cc03c80850c2e 0x26e2db854d00fa 0x2ec0dc85f5024d) (w 0x2ce1c3850f0153 0x1f2c44480b70385 0x1e743ca81990d7a 0x5b430b88e10e9e)))) (q (q (q (w 0x1e404d80850496 0x15340b9807d0166 0x1ee42db80030f6e 0x1ef400087fb00e6) (w 0x17203cc0090f66 0x16dc2a688e100fa 0x184400487b30f72 0x28ec3c187f50b12)) (q (w 0x2b424d87b480bb 0x6d43cf805d034e 0x1e0c37787f50716 0x1edc3968a3b0f1e) (w 0x1e8c31184bd0026 0x243d982f50736 0x5c43908c6e80bb 0x9ec4f78c5f05a6))) (q (q (w 0x165c14982990286 0x10fc06982f5031a 0x10a042c3bd0d92 0x1e7c39089a309ee) (w 0x10fc069875d0316 0x30b43da80090f66 0x210418a40438f5a 0x2cf413c814307f2)) (q (w 0x16242c8854f18be 0x329436480850086 0x34c21f84d7098a 0x184425e805d0f5a) (w 0x1e8c19a86230cae 0x243d982f50736 0x10e3dd803b00f2 0x226414c801f190d))))) (q (q (q (q (w 0x4c3d680d30f8e 0x1f6c391895b0f6e 0x2c41787950f2e 0x10c1db85bd0a1e) (w 0x1e431182f50c22 0x243d987bb0076 0x9cc47182928017 0x8540aa877f0da2)) (q (w 0x186421a832303e6 0x263c43785f70bea 0x1ea401087b50a02 0xee00487b30f7a) (w 0x238c33181750531 0x19d43918273088e 0x10e280879d0f2e 0xc8c368888b18d1))) (q (q (w 0x17d430c8c3b086a 0x263c437803b0bee 0x843da85010086 0x243d987bd0f52) (w 0x554474403b8a9a 0x843da850103e6 0x1d3a02ec7bd0f52 0x10d41918239042a)) (q (w 0x263c437812b0bea 0x29da03cc5010b6e 0x30c58f8849016e 0x19d43e58827178a) (w 0x1e743ca879b0d7a 0xec02e816d00f2 0x1a0c1de86df0eb6 0x153400087050d82)))) (q (q (q (w 0x1cc00187b7007e 0x1ef43d480210f6a 0xb8201dc0090f66 0x5e202ec4150ee2) (w 0x1ed428087bb0b6e 0x1edc02e803b0042 0x843da85010006 0x16dc039800b0f52)) (q (w 0x1ecc3de87fb0f72 0x20aa01dc7bb0012 0x1b942fb894711c6 0x16dc127838b108a) (w 0x126421c800480f3 0x14443da87a309d2 0x7c2042c4f70a02 0x107c4a28bd911c6))) (q (q (w 0x10c33a87230eda 0x1e4c3ce87970f32 0x1e43cf808510de 0x1b241de870f18be) (w 0x1edc0b987050d7e 0x1ecc2db80730006 0x1edc05982f30012 0x243d980730006)) (q (w 0x93c20c81468087 0x162c042879f00f3 0x12042c0030f6e 0x225412940058a2e) (w 0x1e7c21c80050f46 0x1ed4274849900f2 0x162c1e3808500ba 0x10c17980030f6e))))))) (q (q (q (q (q (q (w 0x1fec3dc85b700e6 0x1ef400580090f66 0x3362021c03b0f76 0xbcc2c089fb0636) (w 0x27a4367838904f2 0x1edc2a681730176 0x1e5c37787530006 0x1114470879d0f2a)) (q (w 0x10c1dc86170a12 0x1cc3dc85b70076 0x1eec3de80010ff6 0x1fca01dc0090f66) (w 0x6a021c7ad01a6 0x1edc39e86230026 0x17618086230026 0x31ac0dd80610cd5))) (q (q (w 0x9ec1458907034e 0x4dc2a782150eea 0x1c141de83f9041a 0x31c4161862910b2) (w 0x1f643fa878d0aa2 0x221c3db86910d7a 0x16242c8871d0e26 0x34c21f892108b6)) (q (w 0x243d9805d0f5a 0xec30887bb0016 0x6c3dd405d8f72 0x6e01d86230026) (w 0x4c3db87bb0e7a 0x198a030c03b0c46 0x90c06785f9037e 0x714381855b0186)))) (q (q (q (w 0x184176801b02da 0x243d980130f6e 0x19d43ed87b90c46 0x1db43c487470f1e) (w 0x1742c786250f16 0xec30887bb0f52 0x34c492401b8016 0x1742c7801b0f5a)) (q (w 0x1eec00580090f66 0x6e3d4803b0c22 0x1b7433081710925 0xb44078832303b6) (w 0x207c22387c507c2 0x1f643fa86cb0d02 0x18443c787830cea 0x243d984450a12))) (q (q (w 0x18647887ac80bb 0x1844005805d0cc9 0x1d8200dc01b0076 0x2ac58f88a7003e) (w 0x1edc2c4854d110a 0x184431184570026 0x1d1c62b850f0086 0x1e0c3c487f51062)) (q (w 0x199400fc0090f66 0x2c01d801b0c22 0x4c03040438f76 0x20843ed82cf0f6e) (w 0x10c22288e10f2a 0x2c00487b30036 0x6e3dd803b0c46 0x5640b585170115))))) (q (q (q (q (w 0x1cb40d380ad0f6a 0x243d980130f6e 0x238400f40138c46 0x24543d680130f72) (w 0x1bbc3fa838b0f3e 0x1fe43c787830f46 0xcd417a88af0cae 0x2c01d86230036)) (q (w 0x2e3dd80090f66 0x2772009c2f30e49 0x6e00487b30ff6 0x7e0f6895502fd) (w 0x3d40d0806d0481 0x1ea4195801f1402 0x7c09f87bc803f 0x243d9835d05c6))) (q (q (w 0x1ea40f981ed0656 0x7c32889dc803f 0x243d987a90016 0xbac3be86aa803f) (w 0x52c3448417046e 0x18c5cd8abd152e 0x52a01dc0cb02da 0x2adc00882e300b2)) (q (w 0x140401d40118876 0x17543de80110f3e 0x243d9832b0016 0x228a008c0cb02da) (w 0x18c58f83a10142 0x4343a4868f0d3a 0xc0436b86d90296 0x5b42a380cb0926)))) (q (q (q (w 0x1ef44aa80108077 0x2c00487b30076 0x1edc00f87b90f52 0xef2008c00b005a) (w 0xc341ec8135094a 0xec18087070272 0x1cd434f84cd10e2 0x4b43488b9b1042)) (q (w 0x34c000871d0cea 0x325438987d90f7e 0x7c00887ad087e 0x1ecc00585d50f72) (w 0x113a008c01b0012 0x1954401849915e6 0x9b4435879e8037 0x1c742c386911636))) (q (q (w 0x2c32a813110e2 0x1ecc21f80210f7a 0x91c00d87ad0012 0x443da880f0caa) (w 0x1ea4005813b0656 0x255403789c68023 0x6e3d481f30f7a 0x1ecc3d1850312bd)) (q (w 0x2400885250036 0x140c3b4401b8016 0x18843d6802d0f6e 0x443d185030016) (w 0x6e00d80090f66 0x1ecc00887370f45 0x1ed401087bd0012 0x672008c7a90036)))))) (q (q (q (q (q (w 0x143c45781b50c0a 0x1fd43ed82f50a12 0x95c34786ed0d0e 0x6e34488730196) (w 0x13744ac869d0271 0xbd4284850f0e0a 0x2e040f586c6803f 0x189c13382e90686)) (q (w 0x1f6c3fa86ed115e 0x184434486870d1e 0x13a43278bcc8077 0x1dc00f404380e6) (w 0x17c6288663077a 0x6c087850f0a12 0x7e07580f10196 0x1404f808d089d))) (q (q (w 0xde400f879f02b2 0x1eb424c8b69073a 0x14443d186710212 0x6c0878059086e) (w 0x14043da80430f7a 0x44065800b09ee 0x31a00dc0090f66 0x14c45fa832d1422)) (q (w 0x1b6443988270dce 0xc6c18c85990da2 0xb43db82f3009e 0x32c00585d500e6) (w 0x4400d801301e2 0x2402009c0090f66 0x4c3de84d51262 0x32c00882f30036)))) (q (q (q (w 0xd8428b88c48027 0x2c00480730086 0x32c00882f30036 0x20ba00fc0130f6a) (w 0x1fd4373878f0da6 0x166436888730cea 0x19c43d6802d0f6e 0x10dc308804f0636)) (q (w 0x1ef400580130f6a 0x32c38d80f1003e 0x1ecc00882f30036 0x2b8c0ea40098012) (w 0x45c669400b8766 0x13a403940118a16 0x6e01087a88027 0x12c1cf401f8f7a))) (q (q (w 0x182416d402d8756 0x9040e781cb035a 0x13e0d381ed03e6 0x123a02ec1ad0019) (w 0x333c54e405f81fe 0x1b60f6889c80c3 0x2c0a037c0ff0055 0xcbc0ea407789ba)) (q (w 0xaaa03cc2bd0252 0x216004864108da 0x4622284c90021 0x2ba045c3cd1545) (w 0x1e8a04dc009092a 0x242ab857f0fa2 0x2861258842813f 0x22a056c6cd04a1))))) (q (q (q (q (w 0x2a1c296853309f6 0x1f6c48f80948117 0x189204ac0091042 0x181c07e408b8116) (w 0x33e2057c59d168e 0x24c3868887079a 0x2415240939736 0x2d600482a88167)) (q (w 0x155a05bc009054d 0x2418540bb8012 0x30e00482aa817b 0x36a063c0090559) (w 0x2414f40cb8012 0x34e00480dc819f 0x5da06ac0090541 0x2413f40d78012))) (q (q (w 0x36e004828081b3 0x62206ec00902f5 0x2414e40e18012 0x3ae00482b281c7) (w 0x246a078c0090621 0x2441a40f38012 0x42600488b281fb 0x258a086c0091265)) (q (w 0x24464410f8012 0x49600489668223 0x2642093c0090449 0x2413e41298012) (w 0x4be0048684825b 0x265a099c0091329 0x244d241378012 0x4fe00489a88273)))) (q (q (q (w 0x1ffa0a1c0091355 0x241ad41478012 0x10600480408297 0x26ba0a8c0090b45) (w 0x244dd41538012 0x5ae00489c282af 0xce20b6c0091395 0x2446f41718012)) (q (w 0x5d600487ec82e7 0x216a0bbc0090ac9 0x2415741798012 0x5fe004833282f7) (w 0x81a0c2c00903c1 0x2405c41878012 0x62600487168173 0xb020a6c0090299))) (q (q (w 0x2402d418b8012 0x636004857e80b7 0x47a0c8c00906ad 0x240c1411f8012) (w 0x66e00482048307 0x42a0bec00902f9 0x2412a410b8012 0x6b6004828c833b)) (q (w 0x6020d9c009051d 0x31404a40098012 0x63204ac6110fb6 0x45c25640c583e6) (w 0x185c28684c70882 0x6d600187ac8303 0x33ec0dcc0730f79 0x22fa0ddc7b3087e)))))))) (q (q (q (q (q (q (q (w 0x68413441bf8496 0x47c06c87bd0222 0x1e7a0e1c10b0336 0x1a418e88db00ea) (w 0xae407f87790f46 0x6440f182cb05aa 0x20c4230836700ee 0x21443c487950d3e)) (q (w 0xb8c45780951212 0x2e43dc819d017e 0x47c13481a109b6 0x1eec08580d90336) (w 0x1eca034c1b50386 0x66c0ce80bf0be6 0x1a60da80690386 0x1d608580090f51))) (q (q (w 0x8c0fc406980d2 0x68409382b70ef2 0x47c06c87bd0222 0x1de0cd819d0216) (w 0xc5c15c831d1565 0x1e0c3fa8c17012b 0x1ee426d80d9115e 0xb8c05c81b500ee)) (q (w 0x1a6034819b0216 0x1a43d989650369 0x14743da406980ea 0xce0ac803280eb) (w 0x22203bcacf0369 0x1241fe83c3030e 0x6c444d85d313f2 0x1e7c21d85eb0452)))) (q (q (q (w 0x36400182330492 0x1262ce80690172 0x2260318a951735 0x147c0ef805309dd) (w 0xc1d783fd0ac6 0x36415c80e30b3a 0x2bc0708ccf01fe 0x8a42f540538876)) (q (w 0x14c1cb81b104b6 0x164031879f0876 0x1842ce80690172 0x250c06c80af01c2) (w 0x1840c98049019a 0x1e8c057816501c2 0x1ed403480d900ee 0x1263dd87bd036a))) (q (q (w 0x16a4303818510b9 0x1bc245848f17f6 0x14e28d80ff092e 0x1243dd80290f79) (w 0x2354293801c8053 0x17d42828821104e 0x220452086e70dda 0x6d42aa8341108a)) (q (w 0x2e43dc85b70496 0x34200ec7b500d2 0x2004293803d119e 0x15ec27d81c1145a) (w 0x1a2c4138a2f05ca 0x222c4ce88210d6e 0x1b9c37486ed0dde 0x16dc03485550dca))))) (q (q (q (q (w 0x2c240228118807b 0x6d406684cf048a 0x16dc034824b0f6a 0x7418d80b90f72) (w 0x64c01e8a310052 0x36400e8317153a 0x1ed456587a3036a 0x1ee42db80690496)) (q (w 0xd2200ec0290172 0x6644da85e1079a 0x144c06486330eda 0x220437286eb0c2e) (w 0x92c18e88bf108a 0x14c3d1403d8b6e 0x1ee43de801d007a 0x1a401484790172))) (q (q (w 0xa63da88f7003b 0xec27d80cd0125 0xcdc46588cd0a0a 0x133401480690c22) (w 0x2e43dc81b5003a 0x209c045403b8f6a 0x1acc35d87db0fea 0x372022c6110d6a)) (q (w 0x1140de81c1002a 0x1a42aa86c30d4e 0xbe45638bdc802b 0x64c01d8015008b) (w 0xc5c18d8319153a 0x13343bb87a30052 0x18440da80d90f6a 0x2cbc00e4015803a)))) (q (q (q (w 0x2e40194029836a 0x334044403b80d2 0x64c01d879f0492 0x3fc28d8a9d0572) (w 0xa418b831d0f46 0x1a40da80d9002a 0x141427d8166802b 0x13345c48b09008a)) (q (w 0x62014c6110f6a 0x1e7c2ee86b3092e 0x64c014851b0076 0xc6407f8a9d0572) (w 0x22843d183170636 0x5412585b7007a 0x11e403480d90c22 0x2e43dc801d036a))) (q (q (w 0xb8c05b40158f66 0x208c26688cb017e 0x430880d90a02 0x6d44b280148033) (w 0x1ef43a58a44802b 0x40409282e301d6 0x1ed40bd80bb025e 0xc3d487b30f46)) (q (w 0x19544ec401d802a 0x305a014c0150f52 0x1fd44ce8135027a 0x18a43c787830d3e) (w 0x33426d80290f76 0x6c417186f3043e 0x4040c98611024a 0x8409782b70f7a)))))) (q (q (q (q (q (w 0x1ecc3d1817b0176 0x6d400e87a90f72 0x5403480b901b2 0x1e8c07781ba803b) (w 0xc00e84790f5a 0x1ea409487b2803b 0xa600e813b002a 0x1ed200ac0150f51)) (q (w 0xa400e818d0032 0xc3d680150176 0x2fb448e863a8033 0x1af43fa8155027e) (w 0xb8c17783030b1e 0x262c5ac871d0e26 0x1eec03a815b0262 0x7403486110032))) (q (q (w 0x2e43dc80150176 0x1eb421f84790372 0x32001c0290006 0x3200ac17902a2) (w 0x2d200cc0cb01a6 0x5fa00ec0d30306 0x743bc800d0196 0x104014c19b0366)) (q (w 0xee00180d90f5a 0x6840d281110029 0x3640d68ccf057a 0xec3d940458336) (w 0xa606c80288077 0xec3d5809b0f61 0x12606c80948077 0x99c52b80970159)))) (q (q (q (w 0x1b9c3ca83cf067e 0xbec14a8909119a 0x1ee43de89bf0c22 0x333c0d381e5035a) (w 0x1e8c07f82b90312 0x133c02488c30a0e 0x1ed4020819b019a 0xec06c87a90f6e)) (q (w 0x31a01dc7b30006 0x2400a40538306 0x1a60f980d90366 0x14e00680d300a5) (w 0x4cc0d681510ae5 0x1d607581f301b2 0x1ee2029c17900a5 0xbbc3dd826b009e))) (q (q (w 0x16240c0888b0fea 0x1cd43998a450b2a 0x1f8c55684cd1706 0x4a403485070f5a) (w 0x1ed43de87b70c22 0x1ecc3da80410006 0x1d2027c0030076 0xec02787b300d2)) (q (w 0xee00187b50082 0x63a020c58909e9 0xcc415e404f83ee 0x32ca03ac19b0342) (w 0x75203bc19b034a 0x14c32080670bca 0x14a044c11102ea 0x17ac2f780670c6a))))) (q (q (q (q (w 0x224100822d03aa 0x5ac23c8073057a 0x14a045c19b035a 0x66c0d081a50222) (w 0x103c25e808a8127 0xc5c077883910c2 0x1ea402282bd0f46 0x11e403980930336)) (q (w 0x1874044408b8076 0xe9c23a408983c6 0x9c400c844d02ee 0x22410081d500ce) (w 0x1ccc29684bd0113 0x1ea4280808b0b92 0x66c06c801d035a 0xec23c80730126))) (q (q (w 0x1ea2045c7bb0f7a 0x14040458611032a 0x1fa401d408b8076 0x25e5fa824c812b) (w 0x8fc17b864d14c9 0xc64361409b8a02 0x223404b40ad8636 0x1f3c3fa868b104e)) (q (w 0x8d437286e90dda 0x14044e28aaf0d86 0x187c04d80ad0136 0x1ea401d80978a02) (w 0x2543d4408b8116 0x26e086818e812b 0xe041c184690161 0x4cc0a1801502c2)))) (q (q (q (w 0x19444e3814d0316 0x36405d87bd01d6 0x2b6001808b0f76 0x120c166830307e9) (w 0x2c2c3f184b7102e 0x184428084d512e6 0xb34181821a815f 0x7a440b84b701de)) (q (w 0x18443db84d5015e 0x22c19a8501015a 0x48a045c0030076 0x140404587ad019a) (w 0xc3db408b8076 0x5c4106826e815b 0x284429686c9097a 0xfc20a86e50e66))) (q (q (w 0x66c28080df02aa 0x394052403f835a 0x103c0b882210456 0x14c40b1879f097a) (w 0x1ccc66789050a5a 0xfc3dc825d056e 0x66c3de8093035a 0x22c2ea865b0a02)) (q (w 0xec3d480ad01b2 0x1eb401d87a9012e 0xfe04a803b0002 0x36404981ad11cd) (w 0x24e01f81f30f7a 0x1941d7846b0765 0x2414298879f081e 0x2a40aa83850e66))))))) (q (q (q (q (q (q (w 0xd3446040658a02 0x1ccc25e8a6902e6 0x13420488610f46 0xc5c19580e7008e) (w 0x140443c89df035e 0x11e09b80bb01b2 0x7dc02380650f71 0x54400a818f03ba)) (q (w 0x1ef407581370266 0xec05680d90176 0xc049803f0116 0x140402080ac807f) (w 0x1844045803b0083 0x43d6403f807e 0x10201fc03f0076 0xec045803f0c22))) (q (q (w 0x1b3c222877a8077 0x19a4096816f151e 0xec3da403f8f96 0x18e42148c5a8077) (w 0x96c088864f043a 0x10dc03640418222 0x196219806e808f 0x12340b581a7178d)) (q (w 0x544006845101f2 0x3640cd81b3035a 0x684088406d8006 0x6b43d1806d00c2) (w 0x181c02e406181b2 0x9c1ca892f1336 0x3f40294027892e 0x22e00c870880bb)))) (q (q (q (w 0xe2049c18f0165 0x24410e817504b6 0xbc06140398c9e 0x28c55f83ad0062) (w 0x193c24b8107086e 0x14414d80a68063 0x1de403580310082 0x10dc273815f0072)) (q (w 0x3643de864f092e 0xc428d80648063 0xec19a87bd092e 0x1ecc01d87bd0036) (w 0x18942c988da8037 0x1a2434387db0fea 0x86444040318c22 0x19a43618a89116a))) (q (q (w 0xe618e80ed0e22 0x2402381d90ba5 0xec32a8027011e 0x286c64e81c08083) (w 0x311453780e90e22 0x1af43e587db020a 0x136c3ce87950d22 0xc2023c0630a9a)) (q (w 0x39c3c88689104a 0x1f1427b8ad7002e 0x2ec01d849701b2 0xb8c3ed8956802f) (w 0x4e437986890bda 0x4040d8879104b2 0xc5c09782b701ce 0x10dc06c8047002e))))) (q (q (q (q (w 0x2ec01d8655004e 0x184426d80410c5a 0x5b40ae879f0a9a 0x33426d857d0f52) (w 0x48401387ad0f72 0x6c05687a30076 0x1e7c0138032802f 0x2a740cd86ef06fe)) (q (w 0x22bc18b80490f1e 0x1eb417d84db013a 0x4a406c84530f52 0x5c01d851b0276) (w 0x5e3dd87b30036 0x5d404581a30111 0x11200dc64f02ae 0x6c039402781ea))) (q (q (w 0x11e401d87bd0026 0x69403380788037 0x43408d81528063 0x740298019001a) (w 0x2fc1dd81cc8067 0x333c087817d03ae 0xcc0d28077062e 0xbec1cd87a301ea)) (q (w 0xcd431180d9003a 0x10600b819b0036 0x6c0208a5f0f59 0x2f32020c0170336) (w 0x17c445285b30a46 0x116001803b086e 0xa0c02280bd00a5 0x7b401d80c50caa)))) (q (q (q (w 0x3143d188d70f5a 0x6c31180410f52 0x5c23c803b0336 0x10605d818c8037) (w 0xd5406d805b0125 0xc55d826306a6 0x1fc51a8086808b 0x5dc003815f04b6)) (q (w 0x22c2a5817502ae 0x10dc327801306c2 0x1ef417d839a8027 0x11e401d84990026) (w 0x1eb2009c7a90f46 0x1e8c3d4801300aa 0xc04d80b48027 0x15dc251880a808f))) (q (q (w 0x8c453c85b50b26 0x222c237804d06ce 0xaf40fa87cb0022 0x153434486870e82) (w 0x3f43dc87910356 0x11c1ae8879017e 0x5dc02d8045001a 0x42405d80ef01b2)) (q (w 0x1b0c01f86c48023 0x454041808103ea 0x1ef43088141028a 0x1a244e280ad0042) (w 0x17e434686b90d42 0x51c0238019006a 0x1f6423f843d0932 0x5743cf89130d0e)))))) (q (q (q (q (q (w 0x3bc28886550212 0x4c46b87ad0176 0x1e8c01d801b01b2 0xdc008403f802e) (w 0xfc18b831f1176 0x12640a380470032 0x1ef405d80ad086e 0xe1446b87ad0042)) (q (w 0x11fc21e8063013e 0x1e7c48986870fb2 0xec32a810902ba 0x144400d80d90026) (w 0xc00b87a301de 0xd8428b80428023 0xfc41fd80988027 0x13741de8bed0c8e))) (q (q (w 0x1f6c33f86290992 0x1b9437386eb0fea 0x1844031824906fe 0x6201bc6c705f6) (w 0x21341b883ad0612 0x3640bb8005146a 0x1bbc0a78ae8800b 0x234258878f01ea)) (q (w 0x1425e844f115e 0xc6401b879f02b2 0x1c12002c3170636 0x164c3748b8100e2) (w 0x27419e850f0a12 0x184400b881b11f6 0x1f0c00282fb015a 0x4c3de861105f6)))) (q (q (q (w 0x11e405684370932 0x1043d4801b002e 0x1eb2002c03b0022 0x1043d4800512ca) (w 0x1600b803b0022 0x7407a80310065 0x143dd401181b2 0x1b40a48060800b)) (q (w 0x10b4562800c8027 0x125c037883f01ee 0x30a00bc03b0a36 0x3dc00680250046) (w 0x36424b883f002e 0x1e8c171803b0a36 0x1400981bf1462 0x1640fc40138f7a))) (q (q (w 0x39c3bc87fd0306 0x4440d08127056e 0x66c014806d0f5a 0xb7200bc0d9066a) (w 0x40446e81af0122 0x125c06c80050baa 0x2a7c01c40198076 0x18c3c880e701d2)) (q (w 0x6c3b2848e8037 0x254c3c8816901ce 0x6e002824b151e 0x181c08882b10b59) (w 0xbc24480c3016a 0x29c01583c51516 0x3640358ad3075a 0x640068999171e))))) (q (q (q (q (w 0x3601d84971336 0x334006801b0f3d 0x1adc3fa803d0f72 0x1edc52681210f5a) (w 0x1a2c00b86e51116 0x143de80130dd2 0x36001803b092e 0x343d1851b00bd)) (q (w 0x222c3db8497149a 0x1401d80130dca 0x1240fd400d8006 0x1edc2c486110336) (w 0x1eb2009c003000a 0x4c01d81210b8e 0xc00287b70b12 0x35a006c7b3001a))) (q (q (w 0x65a009c6670d4a 0x125c1ca899b02a2 0x3f400bc0d90076 0x7c01d40198652) (w 0x176c009401b801a 0x153418f8c6906d6 0x305c0558b1f0b6e 0x1fd43a3876d0f72)) (q (w 0x1e243c580171116 0x1eb426d82cf0f06 0x1ea409480690012 0x3405685890336) (w 0x343d44013800a 0x33ac0958d16801b 0x1f2c3b387990bb6 0x1eb43a8888b0eaa)))) (q (q (q (w 0x1624308812106a2 0x2b42a680050b6e 0x1f438286f50076 0x312c2898a3b059e) (w 0x16dc2a6811d15aa 0x2b400280130b12 0x4e00d800d0252 0x2ec00980190f71)) (q (w 0x363d980d9001a 0x544059804f0295 0x4e00180bb01b2 0x6a41cc800b04c1) (w 0x2e03380050baa 0x10fc5ac40178932 0x253c00740198f5a 0x45c08a82171872))) (q (q (w 0x1a8c3b68141028a 0x1e4c3ce8799070e 0x1ee42db89030bfe 0xc7428887b7000a) (w 0x9c3d180ef003e 0x1eb40cd80d9003a 0x3401d87bd0002 0x5c045400f8006)) (q (w 0x1eb4007819b0076 0x3e00687bd0002 0x2e3c1e283710059 0x142ea819f064e) (w 0x1264274800d08f2 0x191200bc0030076 0x1bec3b989fd0d22 0x1264207842d16b6))))))))) (q (q (q (q (q (w 0x6e00285b70076 0x22c2a184bf0095 0x1ee40e487a30932 0x7c002800f0f6e) (w 0x1eb401d87bd09d2 0x8e001800d0002 0x8c21c84810035 0x7243d18499036e)) (q (w 0x1400787b70f72 0xec3de84e9003e 0xc00680010f5a 0x243c0d581e28037) (w 0x33c042820b0c3a 0xafa012c0d901aa 0x1fbc32081110356 0x22c27480d9004a))) (q (q (w 0xd1a012c03b0932 0x26d40618773017e 0x161c31a8b450406 0x1412580d90baa) (w 0x3c44f940278006 0x9418b8ccf108a 0x12c1b8807b004e 0x56429f82090f3e)) (q (w 0x1264010824b0036 0x22c07d85b7000e 0x1ee40e487a3002e 0x3c274801f0f6e) (w 0x43d680050baa 0xc01d87bd001a 0x2d6c081879e802f 0x1ee42db840f0872)))) (q (q (q (w 0x11c05f801f000a 0x22c00380d9002e 0x1ef400680010f5a 0x14ea00dc00f0076) (w 0x1e7c2d382bd1176 0x2fc00d802302b2 0x1e8c07d8017008e 0x1edc06c87b90392)) (q (w 0x1264002800f003e 0x43d6808b000e 0xc01d87bd001a 0x44c5f58484800f) (w 0x1adc0a087c9151e 0x1ba435087d90fea 0xb640df85bd0dca 0x34288831d01de))) (q (q (w 0x30a00bc0050496 0x1a2c4a981650c8a 0xd0403186e90d6e 0x1d8c18b879f0222) (w 0x1e8c07d892b00ae 0xd40038571002e 0x1ef43db80d90116 0x92c00680010f5a)) (q (w 0x14007803b003e 0x443d140018006 0x1419a82fb0182 0x431187b7001a) (w 0x3ca003c0030336 0x263c171879519e6 0x42c4861112f2 0x3e00187b7000a))))) (q (q (q (q (w 0x66c005800900a5 0x172004c03b0932 0xcac07a807700ea 0x1ee400785110f46) (w 0x3400387a90012 0x1e0cd80d9003a 0x42c4861116b1 0x1eb421f87b7000a)) (q (w 0x1e001800d000e 0xbec3d4880f0025 0x144451d87a305c6 0x14942db811d15aa) (w 0x42c4800d0076 0xc00280070f6e 0x3405080048013 0x2342005c0070002))) (q (q (w 0x1e5435189a1163a 0x21e418b8a0f0f3a 0x3f409f801502ca 0x2c3d480bb0652) (w 0x162406c851101de 0x3400080050f6e 0x2e00180090f72 0x1400085cd0f6d)) (q (w 0x4a007c003000e 0x203c05d832901fa 0x36401d85250f52 0x1e8c00487b9000e) (w 0x162400c800f0016 0x143db80010c22 0x3001a 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h16 h27 h28 h36 h44 h52 h58 h59 h63 h64 h91 h100 h116 h122 h123 h124 h188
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
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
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
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2695514 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1108 85),(R u101 Z1987 101),(R u121 Z2939 121)⟩,⟨Z308,(R u121 Z1268 121),(R (R Z2194 u44 44) u59 59),Z3399⟩,⟨(R u91 Z558 91),(R u14 Z1519 14),(R u63 Z2388 63),Z3661⟩,⟨Z922,Z1758,(R (R Z2644 u116 116) u123 123),Z3868⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1157 85),(R Z2034 u36 36),(R (R Z3155 u117 117) u127 127)⟩,⟨Z402,Z1328,(R u37 Z2281 37),Z3460⟩,⟨(R (R Z668 u69 69) u78 78),(R u63 Z1573 63),Z2426,Z3718⟩,⟨(R u91 Z967 91),(R u100 Z1845 100),Z2792,Z3971⟩⟩,⟨⟨(R u1 Z102 1),Z1194,(R u57 Z2070 57),(R Z3209 u122 122)⟩,⟨(R u14 (R u12 Z460 12) 14),(R u91 Z1421 91),Z2332,Z3519⟩,⟨(R Z747 u16 16),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2482,Z3769⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1891 101),(R u63 Z2823 63),(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u12 Z155 12),Z1222,(R (R Z2143 u44 44) u58 58),Z3319⟩,⟨(R (R Z507 u76 76) u78 78),Z1496,Z2356,Z3611⟩,⟨(R (R Z825 u76 76) u78 78),Z1656,Z2574,Z3820⟩,⟨(R u85 Z1066 85),(R u101 Z1937 101),(R (R Z2884 u52 52) u64 64),(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1112 85),(R u101 Z1999 101),(R u121 Z2943 121)⟩,⟨Z333,Z1288,(R Z2217 u123 123),Z3433⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z1533,(R u63 Z2394 63),Z3668⟩,⟨Z927,Z1785,Z2764,Z3876⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1168 85),Z2045,(R (R Z3181 u58 58) u64 64)⟩,⟨(R u1 Z417 1),(R Z1338 u122 122),(R u37 Z2291 37),Z3495⟩,⟨(R u14 Z688 14),(R u91 Z1584 91),(R (R Z2456 u44 44) u64 64),Z3724⟩,⟨Z972,(R u100 Z1862 100),Z2796,(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z117 65),Z1199,(R u121 Z2093 121),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨(R u14 (R u12 Z470 12) 14),(R (R Z1446 u76 76) u124 124),(R u14 Z2339 14),Z3528⟩,⟨Z757,Z1640,Z2486,Z3780⟩,⟨Z1027,(R u37 Z1906 37),Z2839,Z1027⟩⟩,⟨⟨Z179,Z1226,Z2156,Z3325⟩,⟨(R u12 Z513 12),Z1504,Z2367,Z3616⟩,⟨Z896,Z1729,(R (R Z2589 u116 116) u122 122),Z3827⟩,⟨(R u21 Z1078 21),(R u101 Z1941 101),(R Z2906 u116 116),(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u21 Z1131 21),Z2019,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R Z349 u69 69),(R (R Z1310 u28 28) u58 58),(R Z2222 u123 123),Z3439⟩,⟨Z618,Z1544,(R u63 Z2401 63),Z3694⟩,⟨(R Z934 u81 81),(R u100 Z1797 100),Z2768,Z3880⟩⟩,⟨⟨(R u65 Z71 65),Z1180,(R u100 Z2050 100),Z3192⟩,⟨(R u65 Z437 65),(R u91 Z1375 91),(R u101 Z2310 101),Z3505⟩,⟨(R (R u14 Z692 14) u16 16),(R u91 Z1596 91),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3756⟩,⟨(R Z985 u81 81),(R (R u100 Z1868 100) u116 116),(R Z2803 u117 117),Z4124⟩⟩,⟨⟨(R u65 Z128 65),Z1205,(R u121 Z2106 121),Z3305⟩,⟨(R u12 Z474 12),(R u21 Z1461 21),Z2343,Z3563⟩,⟨Z773,Z1644,(R u121 Z2516 121),Z3786⟩,⟨(R Z1038 u116 116),(R u37 Z1910 37),(R (R Z2856 u117 117) u127 127),(R Z1038 u116 116)⟩⟩,⟨⟨(R Z188 u76 76),Z1231,(R Z2166 u122 122),Z3333⟩,⟨(R u12 Z521 12),Z1511,(R Z2378 u78 78),Z3620⟩,⟨Z900,(R u100 Z1749 100),Z2594,Z3831⟩,⟨(R u21 Z1085 21),(R u37 Z1961 37),(R Z2911 u116 116),(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u21 Z1142 21),Z2027,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R Z378 u16 16),(R (R Z1314 u28 28) u58 58),(R u100 Z2260 100),Z3452⟩,⟨(R Z644 u5 5),(R u63 Z1557 63),Z2413,Z3712⟩,⟨Z946,(R u100 Z1801 100),(R Z2777 u53 53),Z3884⟩⟩,⟨⟨(R u1 Z90 1),Z1189,(R u100 Z2055 100),Z3204⟩,⟨(R u65 Z447 65),(R (R u91 Z1390 91) u123 123),(R u101 Z2320 101),Z3512⟩,⟨(R (R u14 Z697 14) u16 16),(R (R Z1627 u16 16) u28 28),Z2471,Z3761⟩,⟨Z1001,(R u37 Z1875 37),Z2812,(R (R Z4151 u60 60) u124 124)⟩⟩,⟨⟨Z141,Z1217,(R (R Z2138 u44 44) u58 58),(R (R Z3313 u124 124) u127 127)⟩,⟨(R u14 Z478 14),(R u85 Z1482 85),(R u14 Z2347 14),Z3569⟩,⟨Z812,Z1651,(R (R Z2562 u52 52) u58 58),Z3792⟩,⟨(R u21 Z1044 21),(R u37 Z1915 37),Z2875,(R u21 Z1044 21)⟩⟩,⟨⟨(R Z270 u5 5),(R u57 Z1242 57),Z2170,Z3375⟩,⟨(R u91 Z554 91),Z1515,Z2383,Z3644⟩,⟨(R Z906 u17 17),(R u100 Z1753 100),(R (R Z2618 u52 52) u59 59),Z3837⟩,⟨(R u85 Z1104 85),(R u37 Z1972 37),(R u57 Z2926 57),(R u85 Z1104 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1109 85),(R u101 Z1995 101),(R u121 Z2940 121)⟩,⟨Z309,(R u121 Z1271 121),(R (R Z2195 u44 44) u59 59),Z3410⟩,⟨(R Z560 u76 76),(R u14 Z1520 14),Z2389,Z3663⟩,⟨Z923,(R Z1763 u97 97),(R (R Z2645 u116 116) u123 123),Z3873⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1159 85),(R u100 Z2042 100),Z3158⟩,⟨Z403,Z1331,(R u37 Z2284 37),Z3467⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1574 u27 27),(R Z2434 u127 127),Z3719⟩,⟨Z968,(R u100 Z1846 100),Z2793,(R (R Z3978 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z103 1),Z1195,(R u57 Z2074 57),(R Z3210 u122 122)⟩,⟨(R u12 Z462 12),(R u91 Z1422 91),(R u14 Z2333 14),Z3521⟩,⟨(R Z748 u16 16),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2483,Z3775⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1895 101),(R u63 Z2824 63),(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u12 Z158 12),Z1223,Z2147,Z3321⟩,⟨(R (R Z508 u76 76) u78 78),Z1500,Z2358,Z3613⟩,⟨(R (R Z826 u76 76) u78 78),Z1657,Z2577,Z3823⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1938 101),(R (R Z2885 u52 52) u64 64),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1128,(R u101 Z2000 101),(R u121 Z2944 121)⟩,⟨Z334,Z1293,(R Z2219 u123 123),Z3434⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1537,Z2395,Z3670⟩,⟨Z929,(R (R Z1787 u33 33) u36 36),Z2765,Z3877⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1169 85),Z2046,(R Z3182 u64 64)⟩,⟨(R u1 Z421 1),(R Z1339 u122 122),(R u37 Z2296 37),Z3496⟩,⟨(R u14 Z689 14),(R u91 Z1585 91),(R (R Z2457 u16 16) u44 44),Z3733⟩,⟨(R u91 Z979 91),(R (R u100 Z1865 100) u116 116),Z2797,Z4115⟩⟩,⟨⟨(R u65 Z118 65),Z1200,(R u121 Z2096 121),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨(R u14 (R u12 Z471 12) 14),Z1447,Z2340,Z3543⟩,⟨Z763,Z1641,Z2487,Z3782⟩,⟨Z1029,(R u37 Z1907 37),Z2842,Z1029⟩⟩,⟨⟨(R u100 Z180 100),Z1227,Z2158,Z3327⟩,⟨(R u12 Z516 12),(R u14 Z1506 14),Z2369,Z3617⟩,⟨Z897,Z1732,(R (R Z2591 u116 116) u122 122),Z3828⟩,⟨(R u21 Z1080 21),Z1958,(R Z2908 u116 116),(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1133 21),Z2020,(R u57 Z3111 57)⟩,⟨(R Z352 u69 69),(R (R Z1311 u28 28) u58 58),Z2250,Z3445⟩,⟨(R u14 Z619 14),(R Z1547 u78 78),(R u63 Z2402 63),Z3707⟩,⟨Z936,(R u100 Z1798 100),Z2770,Z3881⟩⟩,⟨⟨Z87,Z1182,Z2051,Z3194⟩,⟨(R u65 Z440 65),(R u91 Z1379 91),(R u101 Z2311 101),Z3508⟩,⟨(R (R u14 Z693 14) u16 16),(R Z1603 u127 127),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3758⟩,⟨Z989,(R (R u100 Z1869 100) u116 116),(R Z2804 u117 117),(R (R Z4130 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z129 65),Z1213,(R u121 Z2109 121),Z3306⟩,⟨(R u12 Z475 12),(R u21 Z1467 21),(R u14 Z2344 14),Z3564⟩,⟨Z775,Z1646,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3787⟩,⟨(R Z1039 u116 116),(R u37 Z1911 37),(R (R Z2858 u117 117) u127 127),(R Z1039 u116 116)⟩⟩,⟨⟨(R u14 Z258 14),Z1233,(R Z2167 u122 122),Z3337⟩,⟨(R Z538 u27 27),(R u14 Z1512 14),(R Z2379 u78 78),Z3632⟩,⟨Z901,(R u100 Z1750 100),Z2606,Z3832⟩,⟨(R u21 Z1086 21),(R u37 Z1969 37),(R u57 Z2923 57),(R u21 Z1086 21)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u21 Z1144 21),Z2031,(R u121 Z3137 121)⟩,⟨(R Z379 u16 16),Z1316,(R (R Z2272 u76 76) u124 124),Z3454⟩,⟨Z656,(R u63 Z1562 63),Z2415,Z3713⟩,⟨(R (R Z957 u17 17) u27 27),Z1808,(R Z2778 u53 53),Z3885⟩⟩,⟨⟨(R u1 Z91 1),Z1190,(R u100 Z2056 100),(R Z3205 u122 122)⟩,⟨(R u65 Z450 65),(R (R u91 Z1391 91) u123 123),Z2325,Z3514⟩,⟨Z724,(R (R Z1628 u28 28) u64 64),Z2474,Z3762⟩,⟨(R Z1010 u28 28),(R u37 Z1879 37),Z2813,(R (R Z4162 u60 60) u124 124)⟩⟩,⟨⟨(R u12 Z146 12),Z1218,(R (R Z2140 u44 44) u58 58),(R (R Z3315 u124 124) u127 127)⟩,⟨Z495,(R u85 Z1488 85),(R u14 Z2348 14),Z3570⟩,⟨Z813,Z1653,(R (R Z2563 u52 52) u58 58),Z3810⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1933 101),(R (R Z2880 u52 52) u64 64),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R u57 Z1245 57),Z2188,Z3378⟩,⟨(R u91 Z555 91),(R u14 Z1516 14),(R u63 Z2385 63),Z3645⟩,⟨(R Z908 u17 17),(R u100 Z1754 100),(R (R Z2619 u52 52) u59 59),Z3854⟩,⟨(R u85 Z1105 85),(R u37 Z1974 37),(R u57 Z2927 57),(R u85 Z1105 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1110 85),(R u101 Z1996 101),(R u121 Z2941 121)⟩,⟨Z331,(R u121 (R u91 Z1274 91) 121),(R Z2196 u59 59),Z3427⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z1527,(R u63 Z2390 63),Z3665⟩,⟨Z924,Z1765,(R Z2646 u123 123),Z3874⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1166 85),(R u100 Z2043 100),(R (R Z3179 u58 58) u64 64)⟩,⟨Z404,(R Z1336 u122 122),(R u37 Z2285 37),Z3488⟩,⟨(R u14 Z678 14),(R u91 Z1580 91),Z2435,Z3721⟩,⟨(R u91 Z970 91),(R u100 Z1851 100),Z2794,(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z104 1),Z1196,(R u57 Z2076 57),(R u63 Z3231 63)⟩,⟨(R u12 Z463 12),(R u91 Z1425 91),Z2335,Z3524⟩,⟨(R Z749 u16 16),Z1635,Z2484,Z3776⟩,⟨Z1017,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2829 u53 53),Z1017⟩⟩,⟨⟨(R u100 Z174 100),Z1224,Z2150,Z3322⟩,⟨(R (R Z511 u76 76) u78 78),Z1501,Z2361,Z3614⟩,⟨Z883,Z1658,Z2586,Z3825⟩,⟨Z1076,(R u101 Z1939 101),Z2900,Z1076⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1129,Z2009,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z335,Z1305,(R Z2220 u123 123),Z3436⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1539,(R u63 Z2398 63),Z3689⟩,⟨(R Z930 u81 81),(R (R Z1788 u33 33) u36 36),Z2766,Z3878⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1170 85),(R u100 Z2048 100),(R Z3183 u58 58)⟩,⟨Z429,(R Z1340 u122 122),Z2299,Z3500⟩,⟨(R u14 Z690 14),Z1587,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3735⟩,⟨(R u91 Z980 91),(R u100 Z1866 100),Z2799,(R (R Z4121 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z125 65),Z1201,(R u121 Z2100 121),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u14 (R u12 Z472 12) 14),(R u21 Z1449 21),Z2341,Z3550⟩,⟨Z771,Z1642,(R u57 Z2490 57),Z3783⟩,⟨Z1036,(R u37 Z1908 37),Z2851,Z1036⟩⟩,⟨⟨(R u100 Z183 100),Z1228,Z2161,Z3328⟩,⟨(R u12 Z517 12),Z1507,Z2372,Z3618⟩,⟨Z898,(R (R Z1734 u33 33) u36 36),(R Z2592 u122 122),Z3829⟩,⟨(R u21 Z1081 21),(R u37 Z1959 37),Z2909,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1140 21),Z2025,(R u57 Z3112 57)⟩,⟨Z365,(R (R Z1312 u28 28) u58 58),(R u100 Z2251 100),Z3446⟩,⟨(R u14 Z621 14),(R Z1550 u78 78),Z2409,Z3708⟩,⟨Z942,(R u100 Z1799 100),Z2771,Z3882⟩⟩,⟨⟨Z88,Z1187,Z2052,Z3199⟩,⟨(R u65 Z441 65),(R u91 Z1384 91),(R u101 Z2316 101),Z3509⟩,⟨(R (R u14 Z694 14) u16 16),Z1606,Z2462,Z3759⟩,⟨Z990,(R (R u100 Z1870 100) u116 116),Z2806,(R (R Z4138 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z130 65),Z1215,(R Z2112 u97 97),Z3310⟩,⟨(R u14 Z476 14),(R u85 Z1475 85),(R u14 Z2345 14),Z3566⟩,⟨Z776,Z1649,Z2541,Z3789⟩,⟨(R Z1040 u116 116),(R u37 Z1912 37),Z2859,(R Z1040 u116 116)⟩⟩,⟨⟨(R u14 Z261 14),Z1234,(R Z2168 u122 122),Z3339⟩,⟨(R u91 Z550 91),Z1513,(R Z2381 u78 78),Z3635⟩,⟨Z903,(R u100 Z1751 100),(R (R Z2615 u52 52) u59 59),Z3833⟩,⟨Z1102,(R u37 Z1970 37),(R u57 Z2924 57),Z1102⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1154,(R Z2032 u36 36),(R u121 Z3138 121)⟩,⟨Z400,Z1325,Z2276,Z3456⟩,⟨(R (R Z665 u69 69) u78 78),(R u63 Z1563 63),Z2417,Z3715⟩,⟨(R (R Z960 u17 17) u27 27),Z1811,Z2790,Z3886⟩⟩,⟨⟨(R u1 Z92 1),Z1191,Z2064,(R Z3206 u122 122)⟩,⟨Z455,(R (R u91 Z1392 91) u123 123),Z2329,Z3515⟩,⟨Z740,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2477,Z3763⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u63 Z2814 63),(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨(R u12 Z149 12),Z1219,(R (R Z2141 u44 44) u58 58),Z3317⟩,⟨Z505,(R u85 Z1490 85),(R u14 Z2349 14),Z3608⟩,⟨Z823,Z1654,(R (R Z2565 u52 52) u58 58),Z3816⟩,⟨(R u85 Z1060 85),(R u101 Z1934 101),(R (R Z2881 u52 52) u64 64),(R u85 Z1060 85)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R (R Z1256 u17 17) u27 27),(R (R Z2191 u44 44) u59 59),Z3380⟩,⟨Z556,(R u14 Z1517 14),Z2386,Z3649⟩,⟨Z920,Z1755,(R (R Z2641 u116 116) u123 123),Z3861⟩,⟨(R u85 Z1106 85),(R u101 Z1985 101),(R u57 Z2928 57),(R u85 Z1106 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1111 85),(R u101 Z1997 101),(R u121 Z2942 121)⟩,⟨Z332,(R u121 (R u91 Z1277 91) 121),Z2214,Z3432⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z1530,(R u63 Z2392 63),Z3666⟩,⟨Z925,Z1782,Z2753,Z3875⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1167 85),(R u100 Z2044 100),(R (R Z3180 u58 58) u64 64)⟩,⟨Z406,(R Z1337 u122 122),(R u37 Z2287 37),Z3491⟩,⟨(R u14 Z681 14),Z1582,Z2437,Z3722⟩,⟨(R u91 Z971 91),(R u100 Z1859 100),Z2795,(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z116 65),Z1197,(R u57 Z2080 57),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R u14 Z465 14),Z1431,(R u14 Z2336 14),Z3525⟩,⟨Z751,Z1637,Z2485,Z3778⟩,⟨Z1023,Z1905,Z2838,Z1023⟩⟩,⟨⟨(R u100 Z177 100),Z1225,Z2154,Z3323⟩,⟨Z512,(R u14 Z1503 14),Z2366,Z3615⟩,⟨Z894,Z1712,(R (R Z2588 u116 116) u122 122),Z3826⟩,⟨(R u21 Z1077 21),(R u101 Z1940 101),Z2901,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1130 21),Z2011,Z3105⟩,⟨(R Z348 u69 69),(R Z1309 u28 28),(R Z2221 u123 123),Z3437⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1541,(R u63 Z2399 63),Z3690⟩,⟨(R Z932 u81 81),(R u100 Z1796 100),Z2767,Z3879⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1171 85),(R u100 Z2049 100),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u65 Z434 65),(R u91 Z1372 91),(R u101 Z2304 101),Z3501⟩,⟨(R u14 Z691 14),(R u91 Z1591 91),(R (R Z2459 u16 16) u64 64),Z3746⟩,⟨(R u91 Z982 91),(R (R u100 Z1867 100) u116 116),(R Z2802 u117 117),Z4122⟩⟩,⟨⟨(R u65 Z126 65),Z1202,(R u121 Z2102 121),Z3304⟩,⟨(R u12 Z473 12),(R u21 Z1456 21),(R u14 Z2342 14),Z3557⟩,⟨Z772,Z1643,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3784⟩,⟨(R Z1037 u116 116),(R u37 Z1909 37),(R (R Z2853 u117 117) u127 127),(R Z1037 u116 116)⟩⟩,⟨⟨(R u100 Z186 100),Z1229,(R Z2164 u122 122),Z3331⟩,⟨(R u12 Z519 12),(R u14 Z1510 14),(R Z2377 u78 78),Z3619⟩,⟨Z899,(R (R Z1735 u33 33) u36 36),(R (R Z2593 u116 116) u122 122),Z3830⟩,⟨(R u21 Z1082 21),(R u37 Z1960 37),(R Z2910 u116 116),(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1141 21),Z2026,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z369,(R Z1313 u58 58),(R u100 Z2254 100),Z3449⟩,⟨(R u14 Z622 14),Z1553,Z2412,Z3710⟩,⟨Z943,(R u100 Z1800 100),(R Z2776 u53 53),Z3883⟩⟩,⟨⟨(R u1 Z89 1),Z1188,(R u100 Z2054 100),Z3200⟩,⟨(R u65 Z443 65),(R (R u91 Z1389 91) u123 123),(R u101 Z2317 101),Z3510⟩,⟨(R (R u14 Z695 14) u16 16),Z1608,Z2465,Z3760⟩,⟨Z992,(R u37 Z1873 37),(R u63 Z2811 63),(R (R Z4145 u60 60) u124 124)⟩⟩,⟨⟨Z139,Z1216,Z2117,(R (R Z3312 u124 124) u127 127)⟩,⟨(R u14 Z477 14),(R u85 Z1481 85),Z2346,Z3568⟩,⟨Z811,Z1650,Z2551,Z3791⟩,⟨(R Z1041 u116 116),(R u37 Z1913 37),Z2863,(R Z1041 u116 116)⟩⟩,⟨⟨(R u14 Z262 14),Z1235,(R Z2169 u122 122),Z3341⟩,⟨Z551,(R u14 Z1514 14),Z2382,Z3641⟩,⟨(R Z904 u17 17),(R u100 Z1752 100),(R (R Z2616 u52 52) u59 59),Z3835⟩,⟨(R u85 Z1103 85),(R u37 Z1971 37),(R u57 Z2925 57),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1156 85),(R Z2033 u36 36),(R u121 Z3150 121)⟩,⟨Z401,Z1326,(R u37 Z2278 37),Z3458⟩,⟨(R (R Z666 u69 69) u78 78),(R u63 Z1569 63),Z2421,Z3716⟩,⟨(R (R Z962 u17 17) u27 27),(R Z1817 u97 97),Z2791,(R (R Z3915 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z99 1),Z1193,(R u57 Z2067 57),(R Z3207 u122 122)⟩,⟨Z459,(R (R u91 Z1393 91) u123 123),Z2330,Z3517⟩,⟨(R Z746 u16 16),(R (R Z1630 u16 16) u64 64),Z2481,Z3764⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1889 101),(R u63 Z2815 63),(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u12 Z152 12),Z1221,(R Z2142 u58 58),Z3318⟩,⟨(R (R Z506 u76 76) u78 78),(R u85 Z1493 85),Z2350,Z3610⟩,⟨(R (R Z824 u76 76) u78 78),Z1655,(R (R Z2567 u52 52) u58 58),Z3817⟩,⟨(R u85 Z1062 85),(R u101 Z1936 101),(R Z2883 u64 64),(R u85 Z1062 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u121 (R u91 Z1265 91) 121),(R (R Z2193 u44 44) u59 59),Z3395⟩,⟨(R u91 Z557 91),Z1518,Z2387,Z3651⟩,⟨Z921,Z1757,(R (R Z2642 u116 116) u123 123),Z3866⟩,⟨(R u85 Z1107 85),(R u101 Z1986 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u85 Z1107 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
