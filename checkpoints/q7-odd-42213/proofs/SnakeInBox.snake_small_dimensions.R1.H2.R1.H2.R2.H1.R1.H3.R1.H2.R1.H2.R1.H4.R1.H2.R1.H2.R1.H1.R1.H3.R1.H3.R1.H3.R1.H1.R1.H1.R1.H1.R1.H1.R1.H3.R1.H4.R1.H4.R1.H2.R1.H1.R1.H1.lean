import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s2508504 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15772319828) (lf 155653) (lf 155653)) (lf 8707709976289488437388) (lf 5704925252) (lf 1121531563521933528)) (node (lf 918828892453732493) (lf 2039991) (lf 105181121517887267174711324) (lf 3178789)) (node (lf 180232) (lf 1597507) (lf 1892455) (lf 3342701)) (node (lf 125906229469349) (lf 6241787981) (lf 1957999) (lf 14228455508))) (node (node (node (lf 2483134469) (lf 15033262176) (lf 2483134469) (lf 2483134469)) (lf 16040452263) (lf 47834259308566) (lf 68726792364093)) (node (lf 97316511015053) (lf 16845856923) (lf 140202833862871) (lf 3326251)) (node (lf 51131384602653) (lf 97926681115943859833552900) (lf 9076843046387410583718) (lf 123154966773776)) (node (lf 127004935774343) (lf 7449747535) (lf 1076488969238724782) (lf 123157382692916))) (node (node (node (lf 2617434119) (lf 138553901154406) (lf 2617434119) (lf 2617434119)) (lf 3691421747) (lf 123159866687700) (lf 69827176546398)) (node (lf 12013756563) (lf 139100906021021) (lf 53332555735073) (lf 3350935)) (node (lf 999903581619568782) (lf 127008023109831) (lf 136904835915945) (lf 123155772080156)) (node (lf 385069) (lf 1712209) (lf 2007251) (lf 12214689846))) (node (node (lf 73735) (lf 12148056213) (lf 53332555816989) (lf 3285391)) (node (lf 3691175943) (lf 17114325179) (lf 8634112179769926238370) (lf 3277139)) (node (lf 123705863938193) (lf 745551) (lf 68727060930661) (lf 1597603)) (node (lf 1417261) (lf 5839167571) (lf 16980549845) (lf 1925187)))) (node (node (node (node (lf 1204357) (lf 139652204838996) (lf 1204357) (lf 1204357)) (lf 7449485359) (lf 1098997070630109380) (lf 8389615675)) (node (lf 113809185431687) (lf 2039977) (lf 53332690001999) (lf 3326245)) (node (lf 1270064576834273307) (lf 811075) (lf 61029808136231) (lf 3342703)) (node (lf 125906229436549) (lf 7315628109) (lf 69826572574799) (lf 15436415078))) (node (node (node (lf 13221568645) (lf 138553498501216) (lf 13221568645) (lf 13221568645)) (lf 8781505959783715618958) (lf 119311441649815) (lf 68726725247036)) (node (lf 7674638256168252850316) (lf 68723570860085) (lf 17114603743) (lf 3260721)) (node (lf 720662262378037388) (lf 125908377182341) (lf 62129454243941) (lf 9664593936)) (node (lf 6715398561535624495238) (lf 7449862223) (lf 508967238012370992) (lf 15772057652))) (node (node (node (lf 11208302727) (lf 16643981419) (lf 11208302727) (lf 11208302727)) (lf 3691405331) (lf 1794139) (lf 1148555360443678942)) (node (lf 117110136283283) (lf 12684992669) (lf 53332488618016) (lf 3162439)) (node (lf 2214830097) (lf 963883583311200390) (lf 136355080093864) (lf 15771861020)) (node (lf 876591) (lf 6510223437) (lf 2023635) (lf 138550679928886))) (node (node (lf 139273) (lf 34638307581975) (lf 53332555767885) (lf 3260687)) (node (lf 47832446984199) (lf 17114325167) (lf 486445941139456068) (lf 3244383)) (node (lf 319523) (lf 1695949) (lf 68727060930605) (lf 15302156388)) (node (lf 4094009381) (lf 5839151123) (lf 16443416757) (lf 1597552)))) (node (node (node (node (lf 1335431) (lf 14362173526) (lf 1335431) (lf 1335431)) (lf 4228243471) (lf 1098995421161226388) (lf 16980599003)) (node (lf 13892706439) (lf 4094124059) (lf 69825364418639) (lf 3260711)) (node (lf 120409073885339) (lf 1859779) (lf 495453140528185382) (lf 85771570872336)) (node (lf 1368103) (lf 14027432077) (lf 110620845065368920025317422) (lf 16644374648))) (node (node (node (lf 11074183301) (lf 15772450916) (lf 11074183301) (lf 11074183301)) (lf 11879702697) (lf 9076798002144061571222) (lf 139105000128700)) (node (lf 3422740499) (lf 68723570810909) (lf 140202699579599) (lf 3277117)) (node (lf 10403111055) (lf 5839118407) (lf 7584161895) (lf 10940022812)) (node (lf 128104984289447) (lf 14966989007) (lf 1007667) (lf 139650057355316))) (node (node (node (lf 13355835527) (lf 17046683755) (lf 13355835527) (lf 13355835527)) (lf 12550824083) (lf 8255168603) (lf 1148553160883421374)) (node (lf 117110136283269) (lf 139100905971869) (lf 123709958062240) (lf 3162443)) (node (lf 1297089471455658000) (lf 5436399625) (lf 909419) (lf 139648446742556)) (node (lf 1532077) (lf 6510223377) (lf 2056371) (lf 14362001475))) (node (node (lf 92368641532038) (lf 34088551759894) (lf 53332555702301) (lf 3195163)) (node (lf 118209782145171) (lf 12819292335) (lf 130307766132933) (lf 3342687)) (node (lf 1466531) (lf 1695939) (lf 110016382146554406048989228) (lf 1335408)) (node (lf 11879686309) (lf 14698586323) (lf 17114783975) (lf 16913031292)))) (node (node (node (node (lf 873787397950718084) (lf 138552827412566) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702671) (lf 52232641470487) (lf 16846119099)) (node (lf 1187857) (lf 12819341499) (lf 123710025195735) (lf 3195179)) (node (lf 981886983818403986) (lf 5167947781) (lf 131407143297191) (lf 100065222246416)) (node (lf 10847144907794593103878) (lf 1062963875027648652) (lf 140203773452463) (lf 12080144436))) (node (node (node (lf 1105927) (lf 139653278580836) (lf 1105927) (lf 1105927)) (lf 97318390276241) (lf 123709622509781) (lf 2089087)) (node (lf 10403094675) (lf 12685107381) (lf 1843297) (lf 3244351)) (node (lf 14966841499) (lf 6912794631) (lf 8121032805) (lf 10469531676)) (node (lf 11342749833) (lf 16040714439) (lf 67076786634802) (lf 117659958689846))) (node (node (node (lf 7305658333200028598407) (lf 17046683760) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4026966066) (lf 16846119067) (lf 3195139)) (node (lf 954862087519248516) (lf 69823216672815) (lf 1859683) (lf 3293515)) (node (lf 1319057) (lf 57179302821896) (lf 1958123) (lf 12080930868)) (node (lf 1925295) (lf 123709085556881) (lf 16980582645) (lf 15301640259))) (node (node (lf 112710479126669) (lf 1499317) (lf 68725718556701) (lf 3178785)) (node (lf 118209782145159) (lf 1564849) (lf 8707908163813707907236) (lf 3309923)) (node (lf 55528894341157) (lf 1925339) (lf 130307497500845) (lf 12080971828)) (node (lf 15906218149) (lf 1744981) (lf 16577781943) (lf 123159530176596))))) (node (node (node (node (node (lf 155655) (lf 14227996756) (lf 155655) (lf 155655)) (lf 1433647) (lf 6174711876) (lf 2056315)) (node (lf 918828892453707908) (lf 16711606441) (lf 1826911) (lf 3195173)) (node (lf 2147663880) (lf 565315) (lf 61029942616103) (lf 3211631)) (node (lf 125905424130181) (lf 7315529805) (lf 69826572574823) (lf 14362673238))) (node (node (node (lf 4630814725) (lf 15772418144) (lf 4630814725) (lf 4630814725)) (lf 12819226767) (lf 51682885550102) (lf 68727664902236)) (node (lf 6493974569610265067656) (lf 9224227824150620029082) (lf 15101321431) (lf 3178801)) (node (lf 270233571774644236) (lf 125908377247941) (lf 9076870068535266164902) (lf 125353990062096)) (node (lf 127005875364007) (lf 6375989319) (lf 1144045712696787118) (lf 125356405981236))) (node (node (node (lf 4764917767) (lf 139653412798566) (lf 4764917767) (lf 4764917767)) (lf 3959857203) (lf 136354006221012) (lf 69827176546366)) (node (lf 7748434236364146507923) (lf 12685058221) (lf 53332622934096) (lf 3178821)) (node (lf 999903581619536014) (lf 118211393151111) (lf 136904835899561) (lf 125354795368476)) (node (lf 483373) (lf 6510223439) (lf 2007219) (lf 15772074038))) (node (node (lf 1140924421) (lf 9002857884217955877012) (lf 68725718605909) (lf 3293443)) (node (lf 5838659591) (lf 1564855) (lf 1876069) (lf 3178845)) (node (lf 15100813469) (lf 876623) (lf 62129722662989) (lf 14228414548)) (node (lf 3288703013) (lf 6107603027) (lf 16980549813) (lf 1597547)))) (node (node (node (node (lf 1335429) (lf 123159664394326) (lf 1335429) (lf 1335429)) (lf 4228243495) (lf 972894631594852500) (lf 8523833435)) (node (lf 11745239183) (lf 136351657132200) (lf 69825498701911) (lf 3162407)) (node (lf 10537361555) (lf 1614019) (lf 495453140528414790) (lf 3252619)) (node (lf 6641602578041397330052) (lf 3984911095072614285324) (lf 69826572574767) (lf 1376363))) (node (node (node (lf 10000375941) (lf 139653010145376) (lf 10000375941) (lf 10000375941)) (lf 1450033) (lf 118211661586583) (lf 139105067180221)) (node (lf 7674638256168252850312) (lf 68723570860061) (lf 140202699612375) (lf 3309873)) (node (lf 846764701413228692) (lf 954875284410613892) (lf 66527500755045) (lf 136349106503696)) (node (lf 8486285992611741450374) (lf 7449731087) (lf 508966138500743216) (lf 12080513076))) (node (node (node (lf 13355786375) (lf 16644923512) (lf 13355786375) (lf 13355786375)) (lf 12282405043) (lf 6376104027) (lf 1148555360443678910)) (node (lf 99516339626117) (lf 16980091053) (lf 123710025179345) (lf 3211591)) (node (lf 6509830173) (lf 1035941177349128326) (lf 136355080077480) (lf 10469900316)) (node (lf 10994736881380318609442) (lf 7583965261) (lf 2023603) (lf 139650191573046))) (node (node (lf 92918464454791) (lf 34088551858214) (lf 68725987057749) (lf 3162391)) (node (lf 10256777044238822162438) (lf 2089151) (lf 486445941139456036) (lf 3277151)) (node (lf 811043) (lf 1679555) (lf 62129722466349) (lf 15436374118)) (node (lf 3020201997) (lf 6107586579) (lf 17114800375) (lf 16643981379)))) (node (node (node (node (lf 1597575) (lf 15772336214) (lf 1597575) (lf 1597575)) (lf 7449600047) (lf 1098997070629994644) (lf 16980598971)) (node (lf 113811198697607) (lf 8254890043) (lf 12913153249393756520526) (lf 3309863)) (node (lf 12550627475) (lf 1613893) (lf 131407277777095) (lf 10939924496)) (node (lf 56628540203047) (lf 15906480325) (lf 110621361578709332567638062) (lf 16912810108))) (node (node (node (lf 13221666949) (lf 15301738596) (lf 13221666949) (lf 13221666949)) (lf 97318524493969) (lf 9076770979996205891734) (lf 139105000063164)) (node (lf 5570224147) (lf 68723570745373) (lf 14967038159) (lf 3309885)) (node (lf 12819062935) (lf 6912860231) (lf 8121032807) (lf 11275567132)) (node (lf 11342766217) (lf 16040730831) (lf 811091) (lf 12214362166))) (node (node (node (lf 11208417415) (lf 17047576702) (lf 11208417415) (lf 11208417415)) (lf 6863008549520194945170) (lf 6376087579) (lf 9408965512754617893054)) (node (lf 810733704834072708) (lf 139100905906333) (lf 123709957996704) (lf 3195211)) (node (lf 10805813393) (lf 7047012361) (lf 876643) (lf 1376291)) (node (lf 1925293) (lf 7583965201) (lf 1859795) (lf 14362894422))) (node (node (lf 92368641532036) (lf 12282388647) (lf 68725987057693) (lf 3277083)) (node (lf 12282159239) (lf 17114325175) (lf 130307497435301) (lf 3162467)) (node (lf 1859747) (lf 1794255) (lf 110016824868412175078228012) (lf 16644333688)) (node (lf 15906250925) (lf 14295916691) (lf 17114783959) (lf 17046683715)))) (node (node (node (node (lf 1089541) (lf 139652339056726) (lf 1089541) (lf 1089541)) (lf 16040468655) (lf 52232641372183) (lf 9372081034554964132026)) (node (lf 26940249612297) (lf 12819325107) (lf 140202833862875) (lf 3244331)) (node (lf 1286173) (lf 6778691653) (lf 9076870068535266394310) (lf 13087408144)) (node (lf 96218610196615) (lf 1695823) (lf 131407143362735) (lf 13087703092))) (node (node (node (lf 1543577607) (lf 15772467302) (lf 1543577607) (lf 1543577607)) (lf 11879686289) (lf 136903762043093) (lf 69827243663455)) (node (lf 12013707411) (lf 12685107357) (lf 53332690051153) (lf 3277119)) (node (lf 855771900466610318) (lf 56630687948871) (lf 8121098345) (lf 13087506460)) (node (lf 15637749925) (lf 13893165199) (lf 2023669) (lf 123157516910646))) (node (node (node (lf 1122313) (lf 138555109113976) (lf 1122313) (lf 1122313)) (lf 3557179428) (lf 1126021967331868826) (lf 3227907)) (node (lf 1237015) (lf 1432179320012849198) (lf 6913040483) (lf 3342667)) (node (lf 15100813457) (lf 57179973926920) (lf 1925347) (lf 12214255651)) (node (lf 1532067) (lf 123159329751244) (lf 16712114405) (lf 15302418532))) (node (node (lf 112711552868493) (lf 12282405033) (lf 68725718491165) (lf 3211553)) (node (lf 963870385950048390) (lf 1548465) (lf 9003056068993060733092) (lf 3342691)) (node (lf 55528894275589) (lf 1053962173398220994) (lf 139104127393965) (lf 12215189558)) (node (lf 12684992653) (lf 51132995625029) (lf 16577650871) (lf 125358553464916))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136353669906516) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719399) (lf 119311307530437) (lf 8523849851)) (node (lf 1216014783430647814) (lf 1482921) (lf 53332690034775) (lf 3227941)) (node (lf 262152) (lf 581699) (lf 61029808365607) (lf 3244399)) (node (lf 125906229502117) (lf 6241755205) (lf 62129856897103) (lf 15033761888))) (node (node (node (lf 9463472261) (lf 15033303136) (lf 9463472261) (lf 9463472261)) (lf 16040583343) (lf 119311441748167) (lf 68727664902204)) (node (lf 7674566190327676371080) (lf 1548349) (lf 140202833862863) (lf 3211569)) (node (lf 103914386186381) (lf 117111747289221) (lf 9076870067985174806694) (lf 126453501706256)) (node (lf 127005338427527) (lf 7449731143) (lf 508967238281003088) (lf 126455917625396))) (node (node (node (lf 4765048839) (lf 917611) (lf 4765048839) (lf 4765048839)) (lf 3557187603) (lf 136354476007638) (lf 69827176415294)) (node (lf 99516339626131) (lf 12685058205) (lf 53332622934048) (lf 3227973)) (node (lf 999903581216882830) (lf 127007486173319) (lf 136355080093924) (lf 126454307012636)) (node (lf 876589) (lf 7583965263) (lf 2056439) (lf 12214730806))) (node (node (lf 1140924421) (lf 1499191) (lf 51133398294557) (lf 3326211)) (node (lf 5838921751) (lf 17114325175) (lf 55531981545509) (lf 3277149)) (node (lf 15100813457) (lf 876635) (lf 62129722662957) (lf 14362632278)) (node (lf 4094042157) (lf 5704933395) (lf 16443547861) (lf 1925315)))) (node (node (node (node (lf 1597573) (lf 125358687682646) (lf 1597573) (lf 1597573)) (lf 3154436111) (lf 1098997070630109332) (lf 8523833403)) (node (lf 13892722831) (lf 4228358203) (lf 69825498701903) (lf 3211559)) (node (lf 12550643867) (lf 1630403) (lf 495453140528414758) (lf 3187075)) (node (lf 8412490009117514285188) (lf 14027432133) (lf 69826438291535) (lf 1925288))) (node (node (node (lf 11074117765) (lf 126459138850916) (lf 11074117765) (lf 11074117765)) (lf 1369121227842879504) (lf 9076798002144061571270) (lf 139105000128748)) (node (lf 7674638256168252833928) (lf 33538661785629) (lf 14967070935) (lf 3326257)) (node (lf 846764701413228684) (lf 1026932878448541828) (lf 7047274597) (lf 138548129792016)) (node (lf 11342766245) (lf 4058707078566841466894) (lf 1007715) (lf 136351522422836))) (node (node (node (lf 10134610055) (lf 16912449643) (lf 10134610055) (lf 10134610055)) (lf 12148170899) (lf 6241869907) (lf 1148555360443547838)) (node (lf 117108525670533) (lf 16980091037) (lf 123709958062288) (lf 3227975)) (node (lf 53328528777233) (lf 5436399685) (lf 1925227) (lf 136349911810076)) (node (lf 1433773) (lf 62128917192781) (lf 2056419) (lf 14227767363))) (node (node (lf 92918464454789) (lf 34088551858198) (lf 53332555767837) (lf 3227927)) (node (lf 12282159251) (lf 12819325111) (lf 468429893160960036) (lf 3293535)) (node (lf 1351843) (lf 1794253) (lf 68726792429645) (lf 1335403)) (node (lf 7315234853) (lf 102157552558725185994768402) (lf 16712130791) (lf 16644595832)))) (node (node (node (node (lf 1335443) (lf 14362214486) (lf 1335443) (lf 1335443)) (lf 4058562945784431820814) (lf 1761367) (lf 17114816731)) (node (lf 13892968591) (lf 4228341811) (lf 12913288357932669026382) (lf 3326247)) (node (lf 14698111123) (lf 5704884293) (lf 128108608413863) (lf 11275468816)) (node (lf 56628540137479) (lf 13758931085) (lf 110621361574202983892762670) (lf 17047027838))) (node (node (node (lf 13221798021) (lf 136354743648356) (lf 13221798021) (lf 13221798021)) (lf 11879702673) (lf 9076798002144061472918) (lf 1139548161054703804)) (node (lf 369322658980085779) (lf 11658617006051033448476) (lf 17114587351) (lf 3326269)) (node (lf 14966546583) (lf 6912925767) (lf 66528037642341) (lf 98966515908636)) (node (lf 15637749927) (lf 14027448463) (lf 811059) (lf 13087719478))) (node (node (node (lf 13355901063) (lf 16643981424) (lf 13355901063) (lf 13355901063)) (lf 1482805) (lf 4501428942933745877018) (lf 3162371)) (node (lf 954862087519248530) (lf 1564735) (lf 1013431976446263456) (lf 3244363)) (node (lf 1319069) (lf 5436383241) (lf 1007723) (lf 1376419)) (node (lf 1433763) (lf 62128917192721) (lf 1728691) (lf 15033172035))) (node (node (lf 86321394720901) (lf 12819292327) (lf 68725718556749) (lf 3293467)) (node (lf 14429642887) (lf 17114325167) (lf 9003074085041039229124) (lf 3195235)) (node (lf 1351717) (lf 1925327) (lf 139104127590605) (lf 16912769148)) (node (lf 12684992677) (lf 14698602707) (lf 17114783927) (lf 17047249022)))) (node (node (node (node (lf 2483101701) (lf 125359358771296) (lf 2483101701) (lf 2483101701)) (lf 12819226791) (lf 51682885648454) (lf 2072701)) (node (lf 44532435656713) (lf 12819325083) (lf 15101321435) (lf 3260715)) (node (lf 33537319477275) (lf 5704818693) (lf 9076870068535266394278) (lf 116557896908816)) (node (lf 127005338443943) (lf 5436465223) (lf 140203773255855) (lf 116560312827956))) (node (node (node (lf 2617319431) (lf 15435956326) (lf 2617319431) (lf 2617319431)) (lf 11879653521) (lf 136904298930391) (lf 69827243532351)) (node (lf 10403111059) (lf 16980091067) (lf 53332690051105) (lf 3309887)) (node (lf 999887088542466190) (lf 56630687883271) (lf 136904835916005) (lf 116558702215196)) (node (lf 15637815465) (lf 16040845519) (lf 2056437) (lf 125356540198966))) (node (node (node (lf 1140924423) (lf 139654620758136) (lf 1140924423) (lf 1140924423)) (lf 4026966052) (lf 53332555817045) (lf 3252619)) (node (lf 3691175955) (lf 1432213954964701230) (lf 106993846205060452603936802) (lf 3162451)) (node (lf 1843361) (lf 57179973910536) (lf 2056427) (lf 12215148598)) (node (lf 1925307) (lf 114912791199888) (lf 16712114389) (lf 15435874371))) (node (node (lf 112710479093893) (lf 16711606453) (lf 105180088500219139439820828) (lf 3293473)) (node (lf 2214780937) (lf 1548449) (lf 9003074083391570215076) (lf 3244397)) (node (lf 10773348923200854310916) (lf 1679437) (lf 1067481769849749676) (lf 1376323)) (node (lf 15906349229) (lf 50583239802948) (lf 2039929) (lf 126458065109076))))) (node (node (node (node (node (lf 1106053) (lf 138552693194836) (lf 1106053) (lf 1106053)) (lf 4228259887) (lf 119311307415701) (lf 8389615707)) (node (lf 9731956871) (lf 2039989) (lf 69825498701915) (lf 3309861)) (node (lf 1269787) (lf 680003) (lf 56631493189671) (lf 3285391)) (node (lf 125905692565637) (lf 7315497029) (lf 62129856897071) (lf 15302197348))) (node (node (node (lf 10000343173) (lf 136354475212896) (lf 10000343173) (lf 10000343173)) (lf 16040452239) (lf 122610110881991) (lf 68727664771132)) (node (lf 7674638247921714299016) (lf 33539064504349) (lf 15101321423) (lf 3244337)) (node (lf 103914654638229) (lf 125907840311429) (lf 1908841) (lf 15771762704)) (node (lf 127005875298439) (lf 5302181903) (lf 508967238281003056) (lf 12080472116))) (node (node (node (lf 10134560903) (lf 1925232) (lf 10134560903) (lf 10134560903)) (lf 3959873587) (lf 136354476007636) (lf 69826371108926)) (node (lf 117108525670547) (lf 16980091061) (lf 53332622835744) (lf 3342661)) (node (lf 1318945) (lf 127008023044231) (lf 128108541542568) (lf 10469859356)) (node (lf 483375) (lf 62128917192783) (lf 2023651) (lf 136351656640566))) (node (node (lf 73733) (lf 34638307680279) (lf 68725718605853) (lf 3350935)) (node (lf 47832446984211) (lf 1564847) (lf 59930162274341) (lf 3211615)) (node (lf 303139) (lf 12175328519692063703106) (lf 68727060930637) (lf 15033720928)) (node (lf 7315267629) (lf 6107619411) (lf 16443547829) (lf 917571)))) (node (node (node (node (lf 1204359) (lf 126458199326806) (lf 1204359) (lf 1204359)) (lf 7449468967) (lf 9002984002601856041108) (lf 17114833147)) (node (lf 11745222791) (lf 4094124083) (lf 69825364451415) (lf 3227943)) (node (lf 14698127515) (lf 1728707) (lf 468430992672604198) (lf 3219847)) (node (lf 8412526037914533249156) (lf 15906513101) (lf 69826438291503) (lf 1376368))) (node (node (node (lf 13221601413) (lf 15301697636) (lf 13221601413) (lf 13221601413)) (lf 1369155862660497452) (lf 8191327264458147414166) (lf 1139548161054703804)) (node (lf 1204243) (lf 68723570810925) (lf 17114587355) (lf 3178813)) (node (lf 846764701413179532) (lf 1630279) (lf 66528037642343) (lf 139647641436176)) (node (lf 11879653543) (lf 14027448519) (lf 1007699) (lf 138550545711156))) (node (node (node (lf 11208351879) (lf 16913358972) (lf 11208351879) (lf 11208351879)) (lf 12282388627) (lf 6376087635) (lf 1148555359906676926)) (node (lf 117110136348821) (lf 139100905971885) (lf 1013431976446263456) (lf 3342663)) (node (lf 6509830161) (lf 4765294601) (lf 893035) (lf 138548935098396)) (node (lf 1417379) (lf 7584096337) (lf 2056403) (lf 14228676692))) (node (node (lf 92368171745412) (lf 30239925518358) (lf 68725987057741) (lf 3277079)) (node (lf 14429642899) (lf 17114325179) (lf 486445941139210276) (lf 3318163)) (node (lf 1368227) (lf 1925325) (lf 68726792429613) (lf 1925283)) (node (lf 7315365933) (lf 14430150867) (lf 16712130775) (lf 16912449603)))) (node (node (node (node (lf 1597587) (lf 136353804124246) (lf 1597587) (lf 1597587)) (lf 11879702695) (lf 52232641470535) (lf 17114816699)) (node (lf 927837190414786694) (lf 8254906427) (lf 12913288357382577635406) (lf 3162411)) (node (lf 14698373275) (lf 6778626117) (lf 127008828350631) (lf 98965710602256)) (node (lf 10846928735012479320070) (lf 15906480269) (lf 140203773452495) (lf 100067638165556))) (node (node (node (lf 7231862348606289805445) (lf 138553766936676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686313) (lf 9076798001593970114710) (lf 139104597409980)) (node (lf 10134659219) (lf 11658900734477227884572) (lf 17114587343) (lf 3211583)) (node (lf 12819062927) (lf 5839052807) (lf 7584161893) (lf 100066027552796)) (node (lf 11879653541) (lf 14966972615) (lf 679987) (lf 116560447045686))) (node (node (node (lf 13356032135) (lf 16912449648) (lf 13356032135) (lf 13356032135)) (lf 32988906012708) (lf 16846151899) (lf 3187075)) (node (lf 954862087049461892) (lf 69823216705591) (lf 123709555343520) (lf 3260747)) (node (lf 15100813469) (lf 57179973926980) (lf 1941739) (lf 12080021539)) (node (lf 1532079) (lf 123709085573265) (lf 9224480056518695862450) (lf 15033983072))) (node (node (lf 95118293082253) (lf 9076653868811560468630) (lf 51132995575837) (lf 3326235)) (node (lf 14429905047) (lf 1564861) (lf 9003074085041039229092) (lf 3228003)) (node (lf 29140078338053) (lf 1794243) (lf 139104127590573) (lf 17046986878)) (node (lf 11611185293) (lf 14430134419) (lf 16577781975) (lf 117661971955796)))) (node (node (node (node (lf 4630585349) (lf 126458870415456) (lf 4630585349) (lf 4630585349)) (lf 11745419407) (lf 51682885648406) (lf 68727732019261)) (node (lf 2951695233922430500872) (lf 12550824091) (lf 123710025162959) (lf 3309867)) (node (lf 33537319477261) (lf 6778560517) (lf 8781695141208057757862) (lf 117657408552976)) (node (lf 127005875314855) (lf 6376005711) (lf 1144045712696983758) (lf 117659824472116))) (node (node (node (lf 4764803079) (lf 136354877866086) (lf 4764803079) (lf 4764803079)) (lf 1466419) (lf 136904298930389) (lf 69826438225983)) (node (lf 12013723795) (lf 139100906021045) (lf 53332689952801) (lf 3326271)) (node (lf 999903581619568790) (lf 98531217821735768159698950) (lf 128108608659625) (lf 117658213859356)) (node (lf 8560081976655523119240) (lf 16040714383) (lf 2007267) (lf 126456051843126))) (node (node (node (lf 1140924423) (lf 139654889193596) (lf 1140924423) (lf 1140924423)) (lf 12148170917) (lf 68725987057755) (lf 3260675)) (node (lf 5838659603) (lf 1564859) (lf 15504023779) (lf 3227987)) (node (lf 10805813393) (lf 647245) (lf 1941613) (lf 1335363)) (node (lf 1053944579064430754) (lf 1728595) (lf 16980549861) (lf 15436636262))) (node (node (lf 112711552966797) (lf 1499305) (lf 105181121531399715726917660) (lf 3326241)) (node (lf 262166) (lf 104466222547104) (lf 9003074085041038983332) (lf 3309933)) (node (lf 125905692598437) (lf 5436448837) (lf 1135037413930401964) (lf 1597608)) (node (lf 15906218125) (lf 6174711890) (lf 16712016089) (lf 14227955796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1912430c3350839 0xf8420f48638c0a 0x188c2d783fc90cb 0xb8417481de90cf) (w 0x21ae2d7864490d3 0x18ce31b85bd0c65 0x13fa31bc24104b1 0x5f227cc4f90b7e)) (q (w 0x1432a86570d02 0x21b607280fe89ff 0x40a437c5830c85 0x16c4136487180d2) (w 0x129c24e837a90e7 0x21de2db841e90eb 0x102e20985c10815 0x178431685cf0819))) (q (q (w 0x21e6120826c8827 0x178443dc60f0c59 0x21fe1f083fe90fb 0x10d2440c5f30861) (w 0x1a42217c42f0b92 0x176443d44358e0e 0xb7c17381de8d23 0x220e307863090f7)) (q (w 0x1b4a442c15d104d 0x178c44148878e1e 0x17743004889858e 0x57425484d09117) (w 0x223e29785a8911b 0x224617582e30f95 0x10c2449c6050c81 0x16bc32048958946)))) (q (q (q (w 0x100244cc41d112f 0x1814321489b87c2 0x19863308668913b 0x77a334c70f0ce1) (w 0x90412d4671846e 0x844106826a913f 0x178c2f0879c841b 0x22862c1888e8423)) (q (w 0xd9c34f86ef0db1 0xeac44c48a38396 0xb1c31843a7874e 0x199c35043ab8bc6) (w 0xbac0a146a18396 0x13b62da84ec9133 0x229616885e30c61 0x19b2453c61303bd))) (q (q (w 0x160c323466d8e16 0x22ae2f0840c9153 0x1fb63b987ed0031 0x30a456c10b0031) (w 0x182c32248af8216 0x22ce308845a9163 0x72a45ac5b70801 0x12a444c469f8d3e)) (q (w 0x75c129489982ba 0x5bc14482870352 0x11cc1588626916f 0x22ee03a80a29173) (w 0x189a45ec19f0f05 0x18642eb48bf8c0a 0x230e15882569183 0x122c462c3cf098d))))) (q (q (q (q (w 0x23260a38142918f 0x16441b388870e05 0x233618983569197 0x1922467c24104d5) (w 0x1c2c32d48d18c1e 0x2356002869b11a7 0x13d427d81f90afd 0xafc16781de91af)) (q (w 0x1446986d4857f 0x90412b42cf86ce 0x23662d684ea91a7 0x116a46dc48b0839) (w 0x15d427b48dd821e 0x23862da826a91bf 0xb0616082d303bd 0x13a2332c6670cc9))) (q (q (w 0x238e1fe86678b66 0x2396302855f0c45 0x22dc2eb84590c35 0x5040a180bd0856) (w 0x2f407d442b80ae 0x239e3028622817b 0x175a474c3cf0985 0x11b41ff48eb8c22)) (q (w 0x23be220860091db 0x10aa478c46b117d 0xb54467442b82aa 0x23d6186834891e7) (w 0x1e0a47bc2890ef5 0xf3c26448f98512 0x23f614481a891f7 0x192c21385bd0c01)))) (q (q (q (w 0x10ec30048ff8ca2 0x9d447e49018bba 0x15c0b788ff043a 0xedc175865084eb) (w 0x15c18682750692 0x9d62f685150a32 0xede10b81af0351 0x23f247fc61703bd)) (q (w 0x1e0a45ec8bd02de 0x22f602b88bd033a 0x1dec47ec0e50845 0x1e54197848b1207) (w 0x23f624588fc920b 0x1892483c2811209 0x241c45e49098ad2 0x241e120826e917b))) (q (q (w 0x1e0245ec2891179 0x22f4480890b8512 0x22f613a85150bda 0x100a1eac3d5098d) (w 0x243e235890d8636 0x196e32e865b0009 0x13d232ec2a50c6d 0x5540a149118bb6)) (q (w 0x245614487949227 0x16dc1ff491784ea 0x85c17f491984b6 0x53c264491b843a) (w 0x87c10e842a923b 0x1ccc14081a903ae 0x180421386270562 0x1e0c48787870bb6)))))) (q (q (q (q (q (w 0x245c302887f0f1a 0x145402b816f0bda 0xa24235861d0a2e 0x30a215c275117a) (w 0x175c00c861b08b2 0x75c12f82610312 0x11640a2425f83b2 0x2445b85d70c36)) (q (w 0x87c10e825f0316 0x6a40e681d703b2 0x5162ed861d02de 0x1e3c130c5610c45) (w 0x11ac3c387950c0a 0xdb40e8861a923f 0xcac2eb87a90316 0x51401a827304fa))) (q (q (w 0x188c2af84f709ea 0x51630e816f0c0a 0x13ec2af831310cd 0x9f40d4825f09ee) (w 0x18740b781450f62 0x4fa0a2c46b07f2 0x10a40a2425f821a 0x18042208425084e)) (q (w 0x145c25c85ed061a 0xa24215891f07f2 0x15c28a8275117a 0x22f4144891f0bb6) (w 0xfd4460414584ea 0x9f618d87a284eb 0x188a212c31b0f79 0x6740ef442b870e)))) (q (q (q (w 0x22f6086812c8a2f 0x100a460c8d50395 0xa243c348d588d6 0x24861448778923f) (w 0x1e3a491c8fb0f1d 0xf3c48e4925879e 0x249e1e78356923b 0x23ea34dc69b0395)) (q (w 0x16bc311492988d6 0x16b4274492b87fe 0x1b5636a8366925b 0x189a15cc2b903bd) (w 0x14dc1ab492f8b5e 0x12bc46e49318636 0x15e427b49338c2a 0x24de1448792926b))) (q (q (w 0x22de2eb8281116d 0x94a49cc8c50f1d 0x43415140c18182 0x24f603487149277) (w 0x50c0ac893f820a 0x6a410f821d1192 0x180421384290502 0x145402b816f0bda)) (q (w 0x13da464c2890bb2 0x16c432249418aee 0x251623483fc9287 0x195632b86550009) (w 0x24da32bc10b027d 0x1312464c1451192 0x52c262494788da 0x252e07284209293))))) (q (q (q (q (w 0x21fa4a6c2e50c95 0x1814130494f88d6 0x254e1f0894a92a3 0x23e247fc55d11fd) (w 0x255649b88c9129e 0x192a4abc10f06f5 0x5bc1db49598c1e 0x256e16a8270876f)) (q (w 0x23ba4aec46d0e6d 0xfe446489550bb2 0x232628a84b90bda 0x1e0a477c0670209) (w 0x1764300843b120a 0x6a410e878112b2 0x5bc2f682890502 0x232428c851500ae))) (q (q (w 0x10842db826e843b 0x13ea4aac0e5120b 0x554097495f8652 0x258e179865292c3) (w 0x23d2464c8c91215 0x42c095496580ae 0x25a603b80a892cf 0x9644b5c5b10c4d)) (q (w 0x25be2b0878692db 0x4bc09580751159 0xac412c48ad880e 0x102a4b9c24112e3) (w 0x122c3ca49758652 0x31c45749778f06 0x50405e8142915f 0xa0e1418792817b)))) (q (q (q (w 0x20640c889550f91 0xcbc1a081450506 0x24041a44145843a 0x14544648145061a) (w 0xf6a0a2c5ed00ae 0x87605580a30722 0x4f2141c10f0255 0xfbc21843498172)) (q (w 0xa8414f85d69193 0x15a415786248543 0xd9c44386e692f3 0x13224bdc497110f) (w 0xb0c15c497d88d6 0x4fc1dd89568573 0xb0e18688750286 0x255e27d839309ed))) (q (q (w 0x13aa4bfc3af099d 0x11e443f49818b6a 0x11061a084409307 0x10844c2c5b30a15) (w 0x26261e9835a930f 0x19024c5c08b0155 0x11e41ff498d8b06 0x14f426f8520931f)) (q (w 0x16640ef49918bda 0x265624f842c9327 0x265e1fa84990859 0x2666163884f0571) (w 0xaee15d82c903bd 0x13f24cdc4a90c99 0xee42d1499d8626 0x16342c788a2933f))))))) (q (q (q (q (q (q (w 0x268e2d9850e9343 0x142a4d2c4df0a39 0x1ea443a49a78b5a 0x126426848758f36) (w 0x26ae2b086249353 0x14824d6c08b0451 0x10824d7c191065e 0xcd421149a39346)) (q (w 0x232621c88c89363 0x26ce40185830ff9 0x14824dac3350841 0xf4c1ae49b78096) (w 0x26ee2fb85249373 0x20a4dec38f09ad 0x199400249bf872e 0x270619a85108ccb))) (q (q (w 0x14324e1c08b0285 0x160c2d349c589b6 0x27261e985aa938f 0x272e2af86030c69) (w 0x2736024804f0145 0x273e16582bd03bd 0x18b24e8c4df0a35 0xb5432649d389e2)) (q (w 0x27562d8860304da 0x18b44ebc5cd09f9 0x77c177864c93b3 0x171432849db91fe) (w 0xc6c41b464f8c9e 0xb40fb818c8ca3 0x5c4129402d82da 0x7de2ae861a831b)))) (q (q (q (w 0x1682129c5590b3d 0xc341a5459f8ab2 0x138618884e08697 0xcb2195c30b0655) (w 0x5bc0d4432d8616 0x6ae0b781aa8353 0x15f22d0c5590b45 0x155c2bf457d8aae)) (q (w 0x62e0b6818a8aff 0x24020c7c16d031d 0xa7c06045a38bde 0xa7e2ac899e8183) (w 0x15c22b9c54f0ae5 0x5a40cb45718a9e 0x5a60b48198832f 0xc820ccc30707d9))) (q (q (w 0xc1419f43218606 0xfb62a88592867f 0x16422c9c5510b29 0x154c26e45918aa2) (w 0x5f60b3817c89bb 0x25022cac5df11bd 0x17944af461b8bbe 0x24062ef89d891bf)) (q (w 0xe9a161c1570585 0x15444d043a78922 0x22b618588ac9283 0x13fa4afc7c310f5) (w 0x198c00244ff82ce 0x196632c80048cc7 0x72a002c65f0009 0x1a640e5465f8d2e))))) (q (q (q (q (w 0x72e34e81ca8d2f 0xd9a34cc6d106cd 0x1b5c1b3469d8da6 0x1b4e36c83668da3) (w 0x6621b3c6db06cd 0x1b840cc46d78dbe 0x66636e81988db3 0x137236dc6f709b9)) (q (w 0x1bd426e46dd8df6 0x1b8637c84dc8dbf 0x19aa26ec6f309b9 0x1c34345466b8e1a) (w 0x1b2638686c88d17 0x1a6232fc70d0cbd 0x1c340cc46998e1a 0x137638684dc8333))) (q (q (w 0x1962341c70f0d05 0x1c3c34b46598e1e 0x1a76387869c8d2f 0x1a1236fc70f0dbd) (w 0x1c2c34746858e16 0x1b1638586c48d1f 0x1b5a366c70b0d99 0x1c2c36d46d78e16)) (q (w 0x1aa638386a88db7 0x72a002c7070009 0x1c1c36841cb8e0e 0x19d637786748da3) (w 0x1bb233ec6ef0cf9 0x1bbc33146ed8dde 0x1b4e37786d28cc7 0x1a2235fc6c10d7d)))) (q (q (q (w 0x1b0433b46898d82 0x1a5636086948cef 0x19fa35ac6c10d69 0x1b04356467f8d82) (w 0x1b063f280188d5b 0x621b8c3710031 0xc2c00c430f861e 0x1bbe3f180188617)) (q (w 0x62180c3010031 0xc4400c430d861a 0xdae1b580188623 0x621bbc3770031) (w 0x1f6c00c46f38efe 0x1bde3e780188deb 0x6237cc7f10031 0x1fa400c46fb8fea))) (q (q (w 0x1c2e3e980188e0f 0x62386c7b50031 0x1f5c00c470f8fbe 0x1e6e3cd80188eff) (w 0x6238dc71b0031 0x5c1bd40198e76 0x1cee3b0837a802f 0xdea006c00d06f5)) (q (w 0x1dbc39d40138026 0x1b063b786c086f7 0x302270c17309c1 0x1db437740c182e2) (w 0xc063af83008ddf 0x1b72188c1730621 0x5ac37046dd82d6 0x13760b584dc8dc3)))))) (q (q (q (q (q (w 0x1b6a36fc16b0dbd 0x1d54379416b82d6 0x1bce3b486f48db7 0x1be237ac7630ded) (w 0x1ddc37d46f78eea 0x1bee3b887068df3 0x1c32383c7650e15 0x1dac387470b8eba)) (q (w 0x1c3e3b3877e8e1b 0x1c6a39dc7590f35 0x1cc400c47138e26 0x1c6e0a988ac8033) (w 0x96a3b0c75d12bd 0x157c27e477f8b6a 0x91412188c08f37 0x4c00b87ec8f6b))) (q (q (w 0x14823e7c84b001a 0x18c23e9c19f0bf2 0x1f6e2be87d783fa 0x103420583930b9e) (w 0x1e923efc4130bc2 0xcdc32d47e3866a 0x1f9620f842307d2 0x1fa63d585830f49)) (q (w 0x1f123f8c31b1071 0x18b23fac7bd0a6a 0x14e43d147db8fb6 0x230629d89c8915b) (w 0x190a4afc19f0a39 0x173430185250b02 0xf941f182ce933f 0x26861e7835c859f)))) (q (q (q (w 0x9624e4c46d0805 0x7cc45348b5916a 0x1932453c6330c62 0x8d40ef49d98c1e) (w 0x37432d49dd8476 0x22c624388b093bf 0x27861e383cd06cd 0x10ca4f1c5630b49)) (q (w 0x15442d349e58b9e 0xfd446e49e78a9e 0x30a4f4c611095a 0x9344f5c3f701de) (w 0x1caa126c0c50216 0x27b63b9884b13ba 0x1607580050cdd 0x19be36986ff0ae5))) (q (q (w 0xffa4f7c3870805 0x92413649f187c6 0xff24fac0dd13e7 0x121c26249f788ba) (w 0x27ee2f989d893f3 0x16e24fec0230805 0x16dc13649ff89ca 0x280e30986309403)) (q (w 0x27ea502c0870285 0x27e2503c4b505d6 0x120c32249f988c2 0x12cc25687ce9413) (w 0x28362c1850a9417 0x139c2d54a0f89b6 0x16944e586409423 0x284e03a80ac9397))))) (q (q (q (q (w 0x1be250ac5b104d5 0x285e429800d0026 0xbfa50cc55f0b49 0x1dc0514a1b85d6) (w 0xf342644a1d810e 0x153c2a885a4943f 0x277e07089de9443 0x1692511c2eb13b1)) (q (w 0x15842744a258b06 0xc243ec87ef144f 0x18144d547d98606 0x28ae35782b49453) (w 0x72c35d4a2d8d32 0xbfa517c28d05ba 0xbc1964a3185aa 0x4bc2088a33872a))) (q (q (w 0x16e251ac5e9019e 0x18243134a37848e 0x28ee17586529473 0x28f607780f50fd9) (w 0x28fe10382090c85 0x290610382090c8d 0xd6a50dc1551435 0x285451f4a43865e)) (q (w 0x26b250ac207040a 0xbcc4ec49ad85e2 0x291e3568366948b 0x2926103820504e1) (w 0x18a2525c28f0b71 0x10c2874a4d83ca 0x294626d84ea949f 0x294e1d183a90a15)))) (q (q (q (w 0x217a527c041149d 0x136c2744a55896a 0x29661e186d494af 0x98c52dc5d10c61) (w 0x15542a8864094bb 0x2134444885094bf 0x298e1c484e894c3 0x104252ec5e314b9)) (q (w 0xe843204a6587de 0x1892533c48d098e 0x1892534c56f03ca 0xf0c1ad4a6b925a) (w 0x29be01a830a94db 0x29a2538c3d106b9 0xffa46cc56f11b2 0x17dc21b4a698166))) (q (q (w 0x4c3794a73868e 0x293253ac00d002e 0x1dd44cc4a4d83ce 0x33c2084999858e) (w 0x5b45374a7787de 0x29e607b827694df 0x29ee2a7855309d1 0x219a53ec60d0c85)) (q (w 0x15c253fc37f0706 0x1b52540c6d30dfe 0x1c1a541c33f0d9a 0x204c00b800d0026) (w 0x2a1e1f78436950b 0x18d2544c3e307f9 0x282c2174a8b8c26 0xbac3274a0b947a)))))))) (q (q (q (q (q (q (q (w 0x2a3e18f8358951b 0xcb2548c32f085d 0x121c3694a93801a 0x121c36a4a95891a) (w 0xf8c4fb4a97891a 0x214c00b8a1693ef 0xfbc21d840c942f 0x2a6e2b085aa9533)) (q (w 0x131254ec3af07b5 0xf442634a9f88d6 0x36c19784369543 0x2a9623587c89547) (w 0x238a133c2670b71 0x62471c46b0ac2 0xc32553c0cf01a2 0x181c3114aa98192))) (q (q (w 0x2a9e0648aa69557 0xc340b888eb06f5 0x8840d44aad8622 0x1382557c5210a36) (w 0x8942cf44e18ab6 0x2ace4fd88d11563 0xc3a55ac60510dd 0x22c0544ab787ee)) (q (w 0x2aee04380a29573 0xb601685d504c5 0x29c255ec3b30b41 0xe8c2634a7180d2) (w 0x98a55fc3c306ae 0x15b42744ac1819e 0x12d4329456d862e 0x2b161c9832c9587)))) (q (q (q (w 0x2b1e1ab8061067d 0xd5a564c3a306ad 0x2b1c1ae4acb8666 0x2b360ca826e958f) (w 0x1a7c34d866313be 0xe841ce850a959f 0x2b4e197835695a3 0x2a256ac339032d)) (q (w 0x147256bc0ab004a 0x17ac31c851b122e 0x2b661dc834a922f 0x53c5504adb8a26) (w 0x2ac012808295bb 0x88c04b40258152 0x13e2111c13f027a 0x1244db4adf8abe))) (q (q (w 0x1e1c29a878e8093 0x88428c81aa936f 0x22c09d41ab80ae 0x1614199850a95c3) (w 0x2b96166873295c7 0x1472573c53b0f1d 0x1b6a0a2c51b028a 0x10ca574c0ed01e6)) (q (w 0x32436d4aeb87de 0xb344414aed81a2 0x14f426f814495df 0x162432041458bda) (w 0x37c071866495e3 0x2bce36a83670fca 0xcc41d3c3a70759 0x1a1436a43ad8b12))))) (q (q (q (q (w 0x291e523822c95eb 0x26e257bc5eb13b1 0xc6c2004af980d2 0x2bf6034898895f7) (w 0x100257fc0f915d5 0x14a42754b018cce 0x113c1ff4b0389b6 0xc144a54b058896)) (q (w 0xc1c2004b07860e 0xa143be4b098606 0x2c3626f85d69617 0x1032587c6050b71) (w 0x1774588c4090066 0x2c56144877c9627 0x132258bc14b01fd 0x2c1c3e84b198296))) (q (q (w 0x2c6e12085b8960f 0x50a58ec309060e 0x2c1a58fc64f044e 0x16ec2064b078872) (w 0x14ec4934b218862 0x962493c303060a 0x2c963188b23854a 0x1f9a593c15b099d)) (q (w 0x2540a14b29924e 0x25fe24f897e9657 0x2cb618383050841 0x10ca597c4a50c9d) (w 0x7e40c54b318bee 0x2cce166863283f3 0x104259ac2cd0c61 0x129c59544f389e6)))) (q (q (q (w 0x2cde254864e9657 0x18d259cc4b70c9d 0xb2c3174b3b8bc2 0x2cf62bb85df0c1e) (w 0x225259fc68502f9 0x1a40824b4181b6 0x13561eb84d49687 0x2d162f7843b0861)) (q (w 0x18025a3cb090f99 0x10fc2064b498bda 0x18144c64b4b8bb2 0x2d2629e8b48969b) (w 0x134a5a7c4a30fa1 0x4cc3264b5182c6 0x10b402a843096a7 0x17bc1f7843b16ab))) (q (q (w 0x2d6607a843696af 0x62a5adc0530865 0x55c26845798af2 0x1724278860096bb) (w 0x1932209c4130816 0xf52558c6491562 0xd0c21b4b5f829e 0x2d8e0d0851c96c3)) (q (w 0x2d525b2c23f0bad 0x18ca5b3c5c50b9e 0x2c1c5a349bd937a 0x2da625484d2960f) (w 0x1032583cb070f65 0x7fc2bf4b6b87e6 0x2dbe26f84fa96db 0x2bba459c4991165)))))) (q (q (q (q (q (w 0x10745a74aef8bc2 0xc1c18284d10906 0x116a583c157160e 0x193a5a7c49b0c2a) (w 0x220a5b8c3b10766 0x1fba5b9c5e11646 0x2dce1208b7312e2 0x18143f785e11649)) (q (w 0x180c1208b730fe6 0x2c1c39c8b47163a 0x1ce63d98b0b0f32 0x2c3a3d9cb550619) (w 0x18b2583c309060e 0xe3c585c4090b9e 0x16a2587c5e1071a 0xc1420e4b1d87a6))) (q (q (w 0x2ca43ea4b25860e 0x1ce658a87eb0e72 0x10b258ac17509f1 0x14ac2744b298696) (w 0x9ba5b9c3090606 0xfd42184b7581b6 0x13ec0fc84f496ef 0x9da0fcc5c10ba6)) (q (w 0x17d44b14b798bf6 0x2dee2f0840892c7 0x2832324c4a10c91 0x142a506c309060a) (w 0x44c1514b7d8a66 0x1ce413f877c8547 0x2e0643b826e96ff 0x4c00680170de9)))) (q (q (q (w 0xd1c55b4b839002 0x2ade2fb842f0862 0x16825c2c0790251 0x8c43384b878436) (w 0x2e261f084208ce3 0xd9a5c5c5f10a35 0x228a5c6c3890896 0x222a5c7c2d705b2)) (q (w 0xd40c5488b887e 0x143c10781969723 0x137c3e9450f8a16 0x188c1c283568fa7) (w 0x131a5c9c5670796 0x2b8a5cac35b01fa 0xb045454ae38a62 0x2dc1a44a8b83be))) (q (q (w 0x22ce1fa88b28693 0x20f214ec29d0231 0x9b25cbc5330a76 0x77a5ccc0e510ee) (w 0x18c431681fd0532 0x1ed63da82588533 0x22e214ec29d0279 0x14fc3e948b98c0a)) (q (w 0x2cfe59f869a8fa7 0x167a5cdc1ed0c51 0x95a5cec227077e 0x10825cdc2af1736) (w 0x2e7e074826f008a 0x26925d0c483083d 0x225c20f49a58346 0x2e8e1428752912f))))) (q (q (q (q (w 0x25625d2c1850c35 0xe1c1ab4ba78be2 0x1604241864e9753 0x2eb61c9832a9757) (w 0x2ebe32985cf086d 0x19025d8c4831319 0x19325d9c6050916 0x5240824bb58be2)) (q (w 0x2ee61f185b8976f 0x14745ddc3b911e9 0x2efe2c085a4977b 0x15f25e0c38f09e9) (w 0x287a5e1c39703fe 0x173c2084a1f88d2 0x262e119898a978b 0x26925e3c3b109ad))) (q (q (w 0xb944ac49a58bf2 0x11ac4b64bc98bea 0x2f363628a969797 0x28ca5e7c0350655) (w 0x1034097840b0bca 0x1d6c0b3889e9467 0x59e5d1875704fe 0x1d4a3abc4831189)) (q (w 0xc24370416782ce 0x5ae184816a8dc3 0x137236ec3090db9 0xc2436f44dd8612) (w 0x1d4e1cb8b6c8dbf 0x2d123adc5dd1531 0x17a453b4a9987de 0x2d162f5864c94ef)))) (q (q (q (w 0x2e1257fc5fb15fd 0x153c5c64b6d82c2 0x283e2948a0e970b 0x19ba295c52b14a1) (w 0x17cc559466f8a9e 0x2ace29a8a2694a3 0x23624cfc5c5133d 0x12441d648d983c6)) (q (w 0x1c40038072875b 0x35400480d880e3 0x147c2e3852280e7 0x36623a8a7e81ab) (w 0x4b21d6c3c50759 0x11a41b3451f872a 0x173c279452388ba 0x13ce318863314ba))) (q (q (w 0x2b1253fc0cf05a2 0x18cc2e78411006a 0x33c16888a514ba 0x2f0c09748a58bc2) (w 0x96a5c6c63314bb 0xe4c3194ba382f6 0xfa406f842097a3 0x13425eac33517a7)) (q (w 0x17d45224bd78886 0xa34147826a948b 0x81c470850c97b3 0xcd428548e18412) (w 0x4025eec4db17b7 0x183c5da4bdf81ca 0x86e10d8abc976b 0x175a53ac83114e9))))))) (q (q (q (q (q (q (w 0x16cc1ff4be18bea 0x2f9606f841e97c7 0x2f9e34e86e70929 0x16cc18b856309d1) (w 0x3460688aa897d3 0x2aa62f983f5086d 0xff623a842b07f9 0x20ca5f5c20f0b25)) (q (w 0x194a5f6c53b0a72 0x15644c94bef8b32 0x4024c9c5f10a4a 0x5c3894bf180ce) (w 0x2fce3938013001a 0x130a5e3cbc709a1 0xc741674bf588d6 0x18842b383ff0806))) (q (q (w 0x128421b4bf782ce 0x113c2614bf98be6 0x83c2d44bfb889a 0x16bc5784bfd840a) (w 0x2ffe21c8b7a95e3 0x19ba600c2eb1335 0x300e2d285a903ce 0x2ada602c44f0db1)) (q (w 0x5400484a301de 0x182c2478640980f 0x302e43986429813 0x59c24784911145) (w 0x303e29c8356981b 0x32608c24304b1 0x18b2609c3d907ae 0x131260ac7db0aee)))) (q (q (q (w 0x250260bc4c70702 0x59c32a494182ce 0x19660b386588cab 0x1992167c167059d) (w 0x59c32d466582ce 0x198e0b386628cb7 0x1a8234fc1670d3d 0x59c34d46a182ce)) (q (w 0x197e0b3865e8d37 0x72a34bc1670d2d 0x59c3f241cb82ce 0x160b380048fcb) (w 0x28ba451c1671145 0x59c4ef4a2f82ce 0x2b3e0b38ace93bf 0x2e3a579c16715e5))) (q (q (w 0x59c3da4b8f82ce 0x59e0b38b3e8f6b 0x13a259fc0c70db5 0x5a260cc8a3062e) (w 0x1b9260dc6630d26 0x198c34f4c1d8da2 0x67c29f851c983f 0xf3c42a4c2189be)) (q (w 0x1a6c34781969847 0x309e1e785a8984b 0x5c00680130e1d 0x19941b3470f9046) (w 0x64c16c88ce9853 0x17ec07884309857 0x5bc28b4c2d87ee 0x1a64371847c8a2f))))) (q (q (q (q (w 0x2adc1a5842e985f 0x7f40f982fe9863 0x227410788ce9867 0x11d42318b8f1146) (w 0x169261ac2af0552 0x30de2c48641073e 0x17dc0d083470a41 0x122424286d49873)) (q (w 0x30f623c896c9877 0x1e3261fc3151851 0x3941364c418a82 0x67c2924c438482) (w 0x311e11e878c988b 0x2f3e27a8bcf09ed 0x2b4a624c53b108d 0x17e44af4ad38626))) (q (q (w 0x147402b851a92bf 0x31362ad85591897 0x14940d8c1b10f19 0x2d661a38b58989f) (w 0x155c2ae85e30c5d 0x314e297884698a3 0x1c9a62ac5c1086d 0xfbc5944c47988e)) (q (w 0x228a594c5ef16ae 0x16d45ed4c578ad2 0x316e2f5864a98b3 0x223a62ec63f04e1) (w 0x31862c18c5f87a6 0x2e0421185090b4d 0x213c53a80e50ac2 0x120c31784f71026)))) (q (q (q (w 0x192c32785bb0be6 0x212c6298c6110a6 0x6dc17d82890f86 0x1574115827f037a) (w 0xbe42ad85570ab2 0xde41ba823d17e6 0x6de3c6884706de 0x2b0a629c2a90c6d)) (q (w 0x15642ae8ac38be6 0x318e19a835698c3 0x20ea1dbc281076d 0xeda620c1b71882) (w 0x1564620851d189a 0x6dc41d85ed0ab6 0x31062f8864a876f 0x6a411e80970179))) (q (q (w 0x2f617c837503b2 0x2f402780530285 0x352027c48302ba 0x3945c040bd865e) (w 0x17dc409848b189b 0x156406a851b0322 0x8f43934c658ab6 0x31241ad878d00d2)) (q (w 0x1f0a1dbc3b71096 0xcbc28d85f918ca 0x1c3c42383cf076e 0x156c1bc837506de) (w 0x6dc41d8c4110a6 0x1c9e2ae855905f2 0x204c072804f1701 0x6442fc85f70f86)))))) (q (q (q (q (q (w 0x20ec2ad80d50a36 0x1c9c2ac82f9036e 0x211c1e98c46809f 0x13c393c32f076e) (w 0x311c0348bde809f 0x17dc6274c418f86 0x20ec2ad8c41150a 0xde40278559036e)) (q (w 0x1c9e393836f06ea 0x2fcc42383d3076d 0x1494197878d047a 0xdd41bc804f0362) (w 0x17e42ad855906de 0x13e0db883b0e4e 0x213c0ec899918a1 0x13dc5c884f48363))) (q (q (w 0x76631e85b8836f 0xc321bcc0e7083d 0x30a21dbc0330172 0x17843164727873e) (w 0x257a4ccc5570aba 0x9aa4afc55b0ab2 0x28044a54b919286 0xfbc5ff4a0181ca)) (q (w 0x17841f78b1097ff 0x15642fc8c449883 0xcd44c34c458ab6 0x15742508652988f) (w 0xf9c20e4c4f8ab2 0x7a40f784ea98a3 0x15742f9864889d7 0xac09546498ab2)))) (q (q (q (w 0x179427b402b825a 0xcf407489a298cb 0x181c23186229347 0x2d6e02b8b5a98cf) (w 0x228a634c6a10e11 0xa243c64c6b8b0e 0x31be302862498db 0x1692638c31b1135)) (q (w 0x2e542114c73879e 0x31d61e783350a62 0x31de28786630d25 0x97263cc45f1281) (w 0x122c2614c7b82ea 0x158c4514c7d879e 0x1441a54c7f8aca 0x320e59186329903))) (q (q (w 0x15642ae85f51299 0x321616a8c42929b 0x1f0a643c06713bd 0xa143c64c8984fe) (w 0x3236018818a9917 0x1a6a647c175113d 0x277c44f825903d2 0x9043f0854d00ce)) (q (w 0x324e22f84c29923 0x324264ac0dd01fd 0x9fc3c64c9198a6 0x32661218256992f) (w 0x326e246858d0c81 0x133a64ec31b1169 0x30a264fc4a30872 0x118c5444ca1891e))))) (q (q (q (q (w 0xf9c247841c9513 0x9140024ca3866a 0x93c07688ae994b 0x277c07f40ed87e6) (w 0x22be5348004849f 0x52c3a482cd1675 0x2192534c5570aba 0x17cc6274ca781ca)) (q (w 0x181c2258622989f 0x37c07186649953 0x1ea42f485d69957 0x18241548624995b) (w 0x14bc4af883a995f 0x394644495f8a4e 0x1e344cc880110ca 0x257c4254999909e))) (q (q (w 0x257e3c6884718da 0x18dc152815d05fd 0x6c43d48c970f86 0x320a658c04f05aa) (w 0x6c442987a91286 0x26644098cb10c92 0x266642788230aae 0x20c2658c1e51145)) (q (w 0x149c29f869d17d2 0x20ec0b480d50d1a 0x15342ac898d15e2 0x6443c688470fc2) (w 0x26c441d4cb38b5e 0xf9c65988531326 0x6441058045065e 0x3945c08423083e)))) (q (q (q (w 0x1dbc0e98c970f86 0x1f0a0e9c55b03ba 0x74e0e98c971732 0x11d42318569171d) (w 0x1f842a688bf0c4a 0x159c1b341dd8c0a 0xffc31186a107c6 0xa143d48c35055e)) (q (w 0x1e343f0854d03ba 0xb5c16c8605108e 0x20c42f28b1083bb 0x28ca3b7c6051356) (w 0x1ea41588749019a 0x1b043b782a5050a 0xfbc21c8c0716aa 0x211c3c681dd1002))) (q (q (w 0x16242fb84a302ba 0x18144c686411076 0x211c0e988131046 0x214c64b87c31332) (w 0x204c41182d5189e 0x90465646c183a6 0x232406d826d047e 0x1dbe2ad855d07de)) (q (w 0x218c324c64910a5 0x74c40989991046 0xf3c5ca46c18d82 0x311419784231327) (w 0x211c360895f0f1a 0x24c4534880092bf 0xcbc41883cf118a 0x1e342ac8c451842))))))))) (q (q (q (q (q (q (q (q (w 0x16924ccc8470d82 0x3fa622c5a903ce 0x1b04432880114d2 0x212a627c0e5109e) (w 0x228a624cc6d1892 0x227c20081e915e2 0x20c43d4831b193a 0xb3431a85df0bc6)) (q (w 0x52c234845d0e92 0xb5c1e788c50986 0x15745d3885305b2 0x1f842ab854d0ab2) (w 0x20c642386c105aa 0x794656c4691145 0x309c57186370986 0x182c14287a9079e))) (q (q (w 0xb5c2c1898d0b5a 0x1e343f0854d05b2 0x3124418883b108e 0x213c64b87c30d82) (w 0x200453488c49063 0x204c63088531062 0xb5464b87c3189e 0x20c642786c1108e)) (q (w 0x20ec454894d10a5 0x204c62787c312be 0x20ea4afc8471062 0x213c42388a91332) (w 0x17ec4a688531062 0xcbc4c9494d92be 0x64441d85f70a4a 0x19145c888a910e6)))) (q (q (q (w 0x211c360855b0ab2 0x214c1758c609327 0x25343e189931333 0x20c6624883112be) (w 0xbfc5c782a51211 0x130c0a3845f08de 0x19042c483cf118a 0x13c3f0854d0c0a)) (q (w 0xb5442386c11062 0x214a027cc970f86 0x157416a804f1586 0x13e0e988130ab2) (w 0x204c02788631331 0x2522027c83103a6 0xc5c1ab41d388e6 0x1ea41208c828d83))) (q (q (w 0x1f0c42785570362 0x11a426441b1992e 0xfc01e89048aaf 0x2c8c31a483181ca) (w 0x241664587a8909f 0x1692484c6970d19 0x25262b386230702 0x18fc4a48979171d)) (q (w 0x15343028491091e 0x211c0d8804f0fc2 0x193c429494d9886 0x1f0c621894d05aa) (w 0x15644098905192e 0x20ea482c04f0906 0x1dbe55a876f0bee 0x23224a6c39f1591))))) (q (q (q (q (w 0x27f40be495f81ee 0x30dc34085610c42 0x153416c81dd0cbe 0x7760d88605108e) (w 0x162c484c90902d1 0x190c55a826d0082 0xabc15481dd119e 0x18142a68637113e)) (q (w 0x77612088470362 0x1f0a4c9c09907b9 0x322c3d48c9703ba 0x257e2fd895e83bb) (w 0x2004411804f0906 0x1a8c4c9822c9333 0xb6431f865f0b52 0x13c2a6837506de))) (q (q (w 0x133c3b783c1108e 0xaa4158874902c6 0x26643e1824104b2 0x774400843912f2) (w 0x6c402784830c0a 0x1ea44828823108e 0x208c48286491916 0x25245c78c8883bb)) (q (w 0x121c246863f12f2 0x1e343f0854d0c0a 0xdbe42381b1009e 0x15344bc8a2f0c6d) (w 0x394120826f0416 0x17d43e185f31026 0x13c24182d50ca6 0xdbc42985590aba)))) (q (q (q (w 0x211c0d88c8b0f52 0x11bc5cd437583ba 0xb7435b869d0d2e 0x9bc10583750c12) (w 0x9040728489090a 0x17d42f987c31026 0xb541b788530ca6 0x1f842a685590aba)) (q (w 0x6c40ee804f0906 0x14921b7cc8b0f52 0x9b40c88c911486 0x9fc3e18241119e) (w 0x162c41d85f7079e 0x122c3218ab51026 0x1e342ad85590c0a 0x322c3d4836f009e))) (q (q (w 0x6c60ee88470362 0x7762ac855d12c5 0x310c40985f31475 0x6c442981dd0f86) (w 0x157464587a906de 0x14ec02784830ab2 0x13e636884b108e 0x21ba0d8c3e107f9)) (q (w 0x3344ba41dd8c1a 0xdd60c8827086df 0x14321fec02f025d 0x160c4c6854d8b5a) (w 0x156e10985a88ab3 0x268a2aec0e90cb5 0x84c2864649832a 0xc7420147498416)))))) (q (q (q (q (q (w 0x1e360f785aa8edf 0x1ea61d4839f0b51 0x1a7a3e1c4a91489 0xe9444947e183d2) (w 0x1b44372847e9003 0x1b96303862688ff 0x32ac291481388c6 0xffc25e848901fe)) (q (w 0x1adc16e482387c2 0x211e13c877a9077 0x1902425c2eb1769 0x2112429c6350c06) (w 0x8ac17f486f8b4a 0x258e0f285aa920b 0x25d63e488890f95 0x264e210834f0201))) (q (q (w 0x208c25e801f0209 0x208e1f0840107fe 0x211a09dc10d0275 0x264c200499981ca) (w 0x26664cc899387c2 0x268e1b383370cc9 0xb7251dc37f0991 0x1adc35982b50382)) (q (w 0x9720e0c6590cc6 0x72c35846b38c42 0x48412e4a69856e 0x2b2619883669587) (w 0x124430281b106cd 0x32ac56441b1891e 0x26f41ee4ac9860a 0xb3404c84d7178e)))) (q (q (q (w 0x1ccc0a887930886 0x196423284630cf6 0x1df420a83f91592 0x38c06f83850f16) (w 0x9da5c8c78502ba 0xbfc2e288a71236 0x246e02785df0c62 0xd3c082831d1721)) (q (w 0xffc2008865083a 0x2f5a5c8c5fd07c2 0x2e442418bb582ba 0x17f420a83f90f0a) (w 0xd9c35f82da9723 0x19044a183a50426 0x90c15288830f2a 0x8c12d825d0b62))) (q (q (w 0x31c43c38ac90bbe 0x219420e879301ca 0x2e44411845d08d6 0x1e2c1ff8401070a) (w 0xf844cc87790efa 0x2b2634486dc9333 0x2e4618e83311851 0x1692624c3c106b9)) (q (w 0xd9a1cec39d074a 0x19141d28c4f8c16 0x177c52d4c618c8e 0x21c02c491b9236) (w 0x1834146864494b7 0x20743e1883898db 0x1b842dc4c898f7a 0x322e16687368dc3))))) (q (q (q (q (w 0x324623a84630da9 0xbfa64bc2a91931 0x29843d34c99859a 0x240663d890094c3) (w 0x2e4618a83371721 0x16aa63dca450f75 0x31ec4154cb3870e 0x2784659836698f7)) (q (w 0x32d652287bc9967 0x13ea65bc0e70169 0xb943264cb98bbe 0x25d43cb4cbb8bea) (w 0x124463d882892eb 0x1b8263dc4830912 0x1e5a31dc63b0b06 0x27ca370c7b1148a))) (q (q (w 0x15dc0c549f381ce 0x21a60278868997b 0x21ea0efc04f03bd 0x13c160487b809e) (w 0x235e02788d68583 0xaea15cc04f0571 0x13c16142bb809e 0x273e02789ce8587)) (q (w 0x276a15fc04f057d 0x13c00649db809e 0x229e02788a6801b 0x4a4eec04f13b9) (w 0x13c00b4013809e 0x2a4e0278a92802f 0x19c214cc04f0531 0x13c5454671809e)))) (q (q (q (w 0x304e0278c129517 0x1e92027c04f0a2d 0x28da28bc7b11096 0x3439d484b8c12) (w 0x28ae32f8a2a946f 0x1eba65fcb8f17cd 0x5c3854cc18dc2 0x4c3864cc3801a)) (q (w 0x1d2a662c00d002e 0x5543884cc782aa 0x9fc3cb4cc982b2 0x33361208b9e9997) (w 0x333e0aa815d0e81 0x28da668c6091455 0xd6a51bc0170026 0x5c36d405f80be))) (q (q (w 0xa740a14cd3801a 0x143e527850e853b 0x2dba12bc5b104ad 0xcdc2104b6f8a7e) (w 0x2e740a14cd581d2 0x77c2f882ef0c9e 0xbd458f42ef93b6 0x17c417a8bee963f)) (q (w 0x335e2c0864e97df 0x330a177cb1f05dd 0x2dba66cc70b00fa 0x2f9a66dc5e70302) (w 0x21fc225846b08ea 0x21b24a9c9530746 0x22c0514cdd828e 0x338613f877899bf))))))) (q (q (q (q (q (q (w 0x254c671c27f0f75 0x21fc23587850faa 0x208e584882292a7 0x2f9a672c0e51325) (w 0xe1467287d518f6 0x112c1f088230802 0x77a411c95310fe 0x4ac03b8953821a)) (q (w 0x2ed263dc2c1025e 0x120c2fe841507f2 0x1f0c3bd48239046 0x29143bd47c38f26) (w 0xbb40ef4ce78f26 0x9fc3e542ed85e2 0x210a675c79519d3 0x9fc3ca4ced8fa6))) (q (q (w 0x33c61428cca99df 0x2c242008b910839 0x21fc22e886501be 0x24ea679c82307c2) (w 0x23c02c493b8b86 0x4c00c40598336 0x18ca00cc00d002e 0x181c22a408f83ea)) (q (w 0x207c3e9881c8337 0x107419783350636 0xf8465387bb0802 0x33ce67987851046) (w 0xfe420a84a91769 0xbfa5daccf30bfa 0x33ce15d810d0ce2 0x330a669c01319a5)))) (q (q (q (w 0x11b43a84cc38026 0xcd467687f099eb 0x1f2c20e8401065e 0x1e5441183e1194e) (w 0x82c0b44823976a 0x6c665581b0976b 0x26664cc8ce519e1 0x1002676c15d0f75)) (q (w 0xc7461f4cf7863a 0x33e634a8168987f 0x100461fc303187d 0x33f61c0835699f7) (w 0x308267fc58b0c85 0x1f4e2fc87d3053e 0x97e176825f03bd 0x6c2610c58b0b4d))) (q (q (w 0x208c1f0899319ee 0x4120d8c89b0606 0x32ac00f80231586 0xe141b389991326) (w 0xc0c4118491091e 0x123c245838508fe 0x226c18188230922 0xf841ff81b18362)) (q (w 0x1a5c35b82da9587 0x340634786d499ef 0x16e4109824305b5 0x302463086dd0d72) (w 0xcd4655865b0c16 0xf8418e831b1722 0x208c07180df0606 0x1074432889b070a))))) (q (q (q (q (w 0x21fc56183e11332 0x208e0f4817c8d73 0xffc0d88ca70d71 0x9fc3e041b187c2) (w 0x154c1f085b90482 0x6c42aa89990f16 0x15045de85208363 0x21fe14f851c8d73)) (q (w 0x84c44dc1ef1455 0x2b0e5ce81409333 0x1caa5c8c17f0c35 0x11c07d4bbd80d2) (w 0xf5c1ec87ce808f 0x341625387ce9a07 0x18b4683c38f09a5 0x342630784a90fb6))) (q (q (w 0x287267cccf90a45 0x160c4d34a1d80d6 0x342e2bb81de934f 0x3082496c92d04c1) (w 0x162c60d4d0d947e 0x2eb2687c64300ce 0x2eb627d84f70066 0xffa50ec2391439)) (q (w 0x64c2864d1188d6 0x159c62b4d138b0e 0x2d161758b4498af 0x306a68ac2cd0e69) (w 0xcac46b4d1797fa 0x126c25287ce9a33 0x346e034835a894b 0x38c68ec0610201)))) (q (q (q (w 0x34862c080d49a3f 0x16aa691c335141d 0xc4c56f4d258456 0x50c5ce865295bf) (w 0x34a6343817c9a4f 0x9ba695c0231169 0x8ac2d44d2d8322 0x311e2c18c469a5f)) (q (w 0x34c623a84631145 0x28ba699c4e50801 0x310c69ac26f0416 0x33ce67981409a6f) (w 0x2d7269cc14701fd 0x43c0944d3b8952 0x1ae62f686b89a7b 0x9bc10581e9145d))) (q (q (w 0x348269fc637113e 0x741ac4d21865e 0xffc18a847e9a83 0x22c0ef4d438802) (w 0x8e411981de9a8b 0x3526152812e9a8f 0x2f5a6a5c231114d 0x574241841507f2)) (q (w 0x7a45344d4d904e 0x33ca6a8c28d1a9f 0xb3417f8b9d0462 0x27642f8864f02aa) (w 0x120c245885d05d6 0xf441ad4cf38ee6 0x354e085812c87a3 0x11fa6aac29f0289)))))) (q (q (q (q (q (w 0x12dc661447f8796 0x32143264cc3895e 0x183c2f588650906 0x355e43d813e990b) (w 0x193459ecb3d10d1 0x192c1de89d89ab3 0x2eec5574d5b8c1e 0xbfc11a88a69777)) (q (w 0x357e43d82fe9abb 0x59a6b0c2870ef1 0x19c16b82d903d2 0x31c40808c43113e) (w 0xa043bd80e50c6e 0x32126b1c2891ac2 0xa043bd4c8581ca 0xa243ca8c851acb))) (q (q (w 0x32161448d611ac6 0x321664282890f15 0x13ea6b0c8ed0e69 0x32f62ef84f5197a) (w 0x358e41a853710a9 0x2e9a6b3c9cf05fd 0x21fc2904ba78b32 0x33cc476874c9ad3)) (q (w 0x21a45d34cf39a9a 0x329a5d3c9cf0596 0xbfa1f0c3e119e6 0x3946764ca79a96) (w 0x227c411863699e7 0x1fd42ef88829a97 0x9fc3ae47f58f96 0x20cc297882c9a9b)))) (q (q (q (w 0x35b613f87c49ad7 0x1e4413f83e10f8d 0x13da1f0c1b1190a 0x34820f8c1b703e2) (w 0x167c4ac4c858322 0x34862418a4492b3 0x18b2685c6131a15 0x17340db4d6f8aea)) (q (w 0x1f6a6b9c62d1ae3 0x342c3194d75871e 0x2562685c2c10c62 0x35d431649599ab6) (w 0x77c2bd86329aeb 0xcac65e4d778582 0x186a6bcc007197b 0x2b5a047c577011e))) (q (q (w 0x7d427e461b9826 0x31ae2c28c6a83eb 0x2aa26bdc5d91105 0x10e46204aa98956) (w 0x2d262ed8b489883 0x29fa5f4c53717d1 0x55c64f4a7f8bce 0x35be2ef8d6e9afb)) (q (w 0x271a167c307059d 0x10ec59449c78a5e 0x32de1248cb69653 0x315a685c5df1a15) (w 0x153c63f4c578a9e 0x31ae2a88c6a98ff 0x29f2470c19311c1 0xc146304d7f85ae))))) (q (q (q (q (w 0xc0e1818cb298c3 0x22920e0c28d0381 0x14b45ee48a594fe 0x2f761f48cb694ff) (w 0x30f250ec1531439 0x297c6304c3d8562 0xc0e4f3830298c3 0x146a5fbc54f17ed)) (q (w 0x4842014cb3875e 0x17142e88276996f 0x341624e8d049b03 0x97a6c1c1ef0b4d) (w 0x1f824e1c2ed1386 0x31a42c947e18cc6 0x14f42cb89169b0b 0xf5c2694d8789be))) (q (q (w 0x55c68284d29b13 0x18be2df862e9b17 0x116a6c6c38d0655 0x14cc3d24d8f822e) (w 0xafc50181de9b23 0x14e46b542bf8bc6 0x35ae29c87689407 0x16fe2e685bf0c61)) (q (w 0x1eaa6c9c53b0f89 0xf843c04d958a76 0x3666122825a9b2f 0x22aa6cdc6110fb5) (w 0x145a1f9c0c707e6 0x25da28bc4830916 0x220a6cec483148a 0x35943c84d9f974e)))) (q (q (q (w 0x183c3eb887c9b43 0xf9c46d47d78bc2 0x19c1e1835115e6 0x131c6cf87951b47) (w 0x17846ce8105182e 0x1df43c587550f02 0x36763bd83e1082a 0x178417182cd1ab9)) (q (w 0x1d543c087150e66 0x52c0a7814707c2 0x36842fe8d9d0516 0x369611f82769b3b) (w 0x1f86146801d0fc1 0x96417681a31b49 0x17e415282cb139e 0x369e0d181de9b4b))) (q (q (w 0x36a603a80cd025d 0x2aa6d5c08d0285 0xec604681430762 0x17842ba832309f9) (w 0x229c0d18d809b5b 0x1e126d7c2ff0c62 0x5bc6c04d9d9b3a 0x9da6d7c6311b5e)) (q (w 0x36bc6d2817102de 0x36c1718da58bf2 0x17846ae893c9b5f 0x78c2d54db18eaa) (w 0xf041a98db383da 0xfc26987b50f1e 0x16dc43b84210906 0x273c12c825d0406)))))))) (q (q (q (q (q (q (q (w 0x2ba400d8db1054a 0x1e2c3be82e31b4a 0x4042f08daf0eaa 0x5742f087791b5e) (w 0xd4e3bd8d971b3a 0x2e326cbc581112d 0x16926cec157019a 0x1b40514da58796)) (q (w 0x18d40178bc49b5f 0x55c0668a5d025e 0x9fc14487c69b63 0x60c46f4db586a6) (w 0x86c06a4db789be 0x120c19781bf09a6 0x40443b842100b6 0xd14009421b8b6e))) (q (q (w 0x18c46bb8611133e 0xf2c1c54d778582 0x11521c5c563062e 0x115624783e70c16) (w 0x30241b385631b49 0xa9c156869e9b4b 0x9740bc87b49b73 0x198c6d2858b1b72)) (q (w 0x36ee07180df1956 0x5ec5d1831f09d9 0xfa412280b489db 0xe2c22a83670cca) (w 0x47e090811f023a 0x19943da858b1b49 0x96412e824502f2 0xf9c5f486d48717)))) (q (q (q (w 0xeb46dec41f0fca 0x11c46144dbf8916 0x37c0718489090a 0xd4a6e0c8c511f6) (w 0x35dc3854dc384fe 0xb5417382df018e 0x322c6d882ff171a 0x17846cf87cb0e6e)) (q (w 0x47c0da8d778eba 0x18438c823d0716 0x3fc080814700d2 0x1f1429387c10e72) (w 0x367c3e5853f0f7a 0x1d741f087b70bc2 0x6d40de8d769b63 0xeb46d88cf31b76))) (q (q (w 0x1ce425c8d9f0f96 0x1edc2f087c10eba 0x1ef43e2852707c2 0x2bbc39b4d778a7e) (w 0x3fc6df814b0f96 0xf843db87c10e72 0xb6c18b8c609b63 0x162c07e8c6d1342)) (q (w 0x36944628b950716 0x32ac1e7848b075a 0x13b406f86590d6e 0x367c3e54c6181c6) (w 0x1eec6d88c611b7f 0x1f143de84ed1aee 0x1d7439c85270a7e 0xf843db85e10f82))))) (q (q (q (q (w 0x131c60b8da29aef 0x2d8e5b1870a9b47 0x33432180c70b02 0xb542e2860314ba) (w 0x16fc31886330e6e 0xe2c152811f1aba 0x1f2c3e087390f7a 0xf843db85e11b3e)) (q (w 0x47e3e281470eba 0x97402781750435 0x51c15282bd04b2 0x137c5c88d5f01fe) (w 0x19c38c823d023e 0x18429d83ad00d2 0x17846cf87cb1aee 0x4043ae83e10f6e))) (q (q (w 0x47e3e280ff028e 0x16042e280c716c5 0x16fc3188d9d171a 0x32ac15287371b4a) (w 0x1ef4276838b1b76 0x1edc2f087c10e72 0x86e3e280e307c2 0x90c0a182db1411)) (q (w 0x964101808b0b62 0xe2e6ae82a5139e 0x322c685823105fd 0x1a5a504c75d0e6e) (w 0x80c32c824302ee 0x273c35b825904ba 0x5de6ae838b054a 0x1c641c5c1491685)))) (q (q (q (w 0x2e4443d8a0902ee 0x14ec1d6821b09be 0x1f2c6bb87c10e72 0xf843db85e11b3e) (w 0x12e467980db0eba 0x1f1408f80e301be 0x96c10987e0823f 0xfa4435803f04b2)) (q (w 0x107c2118877112e 0x1cdc57787cb0916 0x1ce407f81010296 0x5de1f087b70f82) (w 0x17240d0804914b5 0x1ef4204870b09be 0x318418983f3065e 0x14ec4d0844506b6))) (q (q (w 0x1ce42fe8415079e 0x1eec6bb85e10f82 0x1f2c1f087b701b6 0x1cdc6458aef1b52) (w 0x53c0a580fd0e32 0x5dc1f087b7028e 0x5de3e2811f0f76 0x86e2f0875d1b7d)) (q (w 0x122c0bb8da30209 0x1edc08f87bb0436 0x370c39c87970f82 0x47e1a983e11b6a) (w 0x5de22986690211 0x2f7a10dc06b14b5 0xcdc13889f31a1e 0x21cc13287391402)))))) (q (q (q (q (q (w 0x2f4500435381ca 0xdd40728c0b0b02 0xd4c3d540bd81ca 0x107c08e817686a7) (w 0x5a41f48bdd0d1a 0x184033828d1836 0x2f7c07f86370416 0x1ce41208c4304de)) (q (w 0x3ea0bbc0e504ca 0x20c0a18009000e 0x262c05183d910ea 0xb3416589cf0116) (w 0x20e11e87591aba 0xd4e280817706a5 0x107c1bac3e91835 0x20c3d085171702))) (q (q (w 0x1c5c1a982d505b2 0x1840338069028e 0x10545ef80ff00b6 0x84407282650e72) (w 0xf84280811f02ee 0x20c6cf87b08107 0xf840bb87590422 0x225a041c11f0a02)) (q (w 0x23f45c08211990a 0x114e063873a86a7 0x140404181770ef1 0x31c4b34083823e) (w 0x107c16c8374823f 0x99439c8b991702 0x3941a9437581ca 0x367c3ca43538916)))) (q (q (q (w 0x11421145178eaa 0x19a60478d728b93 0x16923f0c3b30a49 0x5c18548758a76) (w 0xca4191837b0026 0x5c187841092cf 0xdec009800d1526 0xd6c18b89a293e7)) (q (w 0x9fc3c049a386ba 0x1e1252ec7b71413 0x1cca549c7bb04fe 0x1bd25b1c73704fe) (w 0x4ac09780750216 0x2f7613f8790971b 0xdfc1ac4c618f8e 0x18441f888dc990b))) (q (q (w 0x2e042e4837499e7 0xa243c2437581ca 0x231e0a588c68b93 0x2762687c5e11b3d) (w 0x45439d4d738906 0x14940da851a9aef 0x17e1e9805e9b3b 0x123c6d1c3e7083d)) (q (w 0xde61f483789b63 0x296263dc15318f5 0x296660b84c713f2 0x36e26dac0870149) (w 0xecc0094dbb8cc6 0xcb45bd4dbf871a 0x26762af899c9b87 0x37162f083f10811))))) (q (q (q (q (w 0x1e3a156c2ad145d 0x21b46e3c7c504fe 0x3726577874b0296 0x1b026e5c0e5162d) (w 0xf9c1b346c18792 0x373e1f885d69b9b 0x37460b8817306f6 0x4c18780d30821)) (q (w 0x259c1bd8017001a 0x6326e9c5e10aea 0x37562eb84110176 0xf4259ac5e11669) (w 0x347c3da4dd780d2 0x37662e784089a3f 0x323627e8c8d0821 0x21c26edc2e9165d))) (q (q (w 0x13b468f4ddd8292 0x9ba68fc25d02f2 0x2c446e14ddf9836 0x91c60f4dc38bc2) (w 0x2eae5d58986983f 0xa9430e86370f85 0x22243bc85e11106 0x376e2ce8dda9bc3)) (q (w 0x166c0d283450a49 0x378e31b87aa868b 0x2f5457183e71851 0x19242748023136a) (w 0x367c3d284db0a56 0x18dc3d18a610eb2 0x99407287391bc6 0xa942af86390c3a)))) (q (q (q (w 0x1f6c1be88891106 0x14ae43e85e10c1e 0x2dcc53f85511a3d 0x80c13f87bf1912) (w 0x157c31c8d9f139e 0x178444182a510fa 0x353413f87970a56 0x280a295c8890a56)) (q (w 0x17842958d6b1b3e 0x193c2c089868a57 0x367c43487a50fc6 0x178407286370eb2) (w 0x3162501c8890fae 0x1efc32782590b02 0x35343708d9f10d2 0x1f5c31c85e11406))) (q (q (w 0x367a370ca451112 0x1b845cb85f11ba2 0x14ac2ba8dd30936 0x220c5778889054a) (w 0x14ae2f0860f10fa 0x3532370c2850f61 0xa944e787590c6e 0x178444188891bb6)) (q (w 0x261c16a8cd69407 0x34a530c0e51402 0x173c6e14b73816e 0x322617e84d698b3) (w 0x2f4266bc6311aea 0x370c2048b0f1912 0x32262f08cd70b9e 0x1c5266bc5cf16f5))))))) (q (q (q (q (q (q (w 0x2c3c62c40a7814e 0x222a62cc5e11aea 0x104c5a54d1f8b8a 0x3712209c43f0bc2) (w 0x274e2f0861113a6 0x18cc31884f119ad 0x374c58544f18bc2 0xc3a585c5e112ce)) (q (w 0x173c6b7801306f6 0x2c2c5bd83f306de 0x13c468f43f392ce 0x13c621f85e10c62) (w 0x2c2e3c785310f11 0x108a5a5c0510285 0x29860728a610906 0x1e225bdc2550105))) (q (q (w 0x83c4514cd78106 0x353623884c89a3f 0x52c3984d6f8792 0x2a40fd80249aeb) (w 0x18dc3ab8ce6804b 0x1e3c3ca81fb8ef2 0x2ae2673c2a50c3a 0x1ccc0a6871513ba)) (q (w 0x1d5416682bd139e 0xe3c6738dc5828e 0x339e0fe857d072e 0x277404581590151) (w 0xf5415e89cf0e2a 0xe3c24587550f1e 0x339c0fe857d072e 0x15f41c783971b8a)))) (q (q (q (w 0x69447a41fd83fa 0x1e242a5851d0a36 0x1d543c7898d139e 0x122c3208581082a) (w 0x17142e686030f2a 0x17840fe887d0c5a 0x335a0d2c2c70bfa 0x1e54245878f131a)) (q (w 0xda43ed860f0c06 0x6960d282c70bc2 0x7f6174859d1671 0x1dea174c5e11105) (w 0x1ccc13c814b10da 0x26343c48083114a 0x1e3c2f086310c06 0x105417489770f2a))) (q (q (w 0xf56619857c85d3 0x7ea0d2c1a505d1 0x18743c78795058e 0xb1c68a41fb854a) (w 0x7f41ed802485d3 0x2774045887d0aea 0x273c399814d0e2a 0x1d543ca82cd057a)) (q (w 0x960fd8147034a 0x942f088830f29 0xb344638732804b 0xa5c16d414d8f1e) (w 0x21820fdc8a9131a 0x920fec98d0b5e 0x122c49c414d829a 0x21ec4824025804a))))) (q (q (q (q (w 0x18cc2af85770b56 0x18c22cec53b079e 0x1672463c5e11bb2 0x28c22cec1470eaa) (w 0x16743c749058456 0x96012814d034a 0x13ca0a6ca1910f9 0xd1466941a58bc2)) (q (w 0xafc2e2861115da 0x1d542f08631034a 0x943c2434589be 0x13ce1e68d4c804b) (w 0xb651a802d025d 0x2142240cc1d0901 0xfa4210459d94be 0x22a410581fa9273))) (q (q (w 0x12e401241fb8ab2 0x190410985909463 0x2ce62d7886b0b23 0xcd42d9850f0845) (w 0x6444ad4c1d90c2 0x335e090863692b7 0xf9c3478c9b0da9 0x297c4308c1d0b5e)) (q (w 0x30761988dbc90c3 0x18da073c0e70ab9 0x9b4105855d855a 0x35bc61d80e704de) (w 0x13b627682410916 0x21be2a7855110dd 0xd6c1ab801f0641 0xcd45f5826e99cf)))) (q (q (q (w 0x1c0c6018ce70836 0x122c61d869d0d8a 0x34561e784850912 0xe1467386c51875) (w 0x11c46014d4d86ae 0x35366a684c89b7b 0x30ec32d80e71271 0x19241ab831f062e)) (q (w 0x173429240e7866a 0x13b46b78d149273 0x21bc12082650e72 0x2a32276c8c5079e) (w 0x12041c485a50b02 0x122424284c909da 0xf8430e88c50906 0xf3c43782650e72))) (q (q (w 0xcd453044ed9b92 0x52c57787451a2b 0x13b612a808309da 0x37162d283890901) (w 0xcd460d806717bd 0x2f7e02282650e72 0x2bbc17f823d0e21 0x52c0a782e905d6)) (q (w 0x28c4276886d028e 0x1ce40738d4c89db 0x13226a6c33504ca 0x82c5ef4dc59b8a) (w 0x2e645c083790846 0xb546ae437981ca 0x1cbc37082cd1886 0xde424587770ea2)))))) (q (q (q (q (q (w 0x21b40a3814b029e 0xde62768a310bc2 0x2162276c8c51b91 0x13b460b837910c2) (w 0x302434e4861964a 0x33a40fd85830d6e 0x131c60b8861078e 0xde45188b250b3a)) (q (w 0x9fc51841fb89da 0x13b61bc87bf078f 0x1f120fdc1fb0106 0x1dfc28748619a42) (w 0x41420d8cab003a 0xd9c347850f81fe 0x13cc24284891876 0x1dfe24284891b8a))) (q (q (w 0x1dfa287c6950a1d 0x143e287848513c2 0x142a3bfca450f81 0x1dfc28783050612) (w 0x18744308a8d0b02 0x33a4241837907c2 0xde4518861d1982 0x7ee0fd848b0906)) (q (w 0x13b2182c0950451 0x28c4142808303f6 0x287443d8ca683f7 0x1c646d4811f0e16) (w 0x17843ae87371916 0x52c0a383791462 0x7ee1e381fb029e 0x14ec42c43098a66)))) (q (q (q (w 0x1efc0bb87a486f3 0x7ea184c0830612 0xe3427a41fb972e 0x13b61ed83c7871e) (w 0xc2618482851461 0x20a287c53b0e95 0x28c418481fb04f6 0x7d60fa8c8c83f7)) (q (w 0x1e1c6f08d230f29 0x29843e143098f1e 0x157c43a477f8c3a 0x134c26c83c10cd2) (w 0x160c2418bdb02ba 0xc243bf879503fa 0x17843c4878f066a 0x942fe854915ce))) (q (q (w 0xc2618480248cd3 0x120c0ae82d50281 0x160c0fe80930c86 0x1e546698aed057e) (w 0x1e3c06481190eaa 0xc240d285750aee 0x184c3018889114a 0xeac16386330c22)) (q (w 0x963c480250cd2 0x220a049c3f11265 0x2982064c5e10cba 0xa143ac41a58fc6) (w 0x2bbc2ae87408613 0x310c0fd88210c72 0x19a60338a8e8abb 0x1dfe071833d0845))))) (q (q (q (q (w 0x31da1f4c3e917c9 0x1f9a3e1c33517aa 0xcf44c347e3941a 0x280c295433d81c6) (w 0x261c13485108a57 0x141c20b81d890c3 0x20ac2c18861112e 0x90413781930aba)) (q (w 0x338c0fd80e51886 0x1e820ecc1fb104a 0x14cc0fd81d9050a 0x2c8c66e8ca683b3) (w 0x310c53082d50eee 0x7ec295455d8482 0x7642f0855d19d2 0x26c431f89868abb))) (q (q (w 0xcd40728c4310c3 0xf2c033835a912f 0x65c346869d0cb2 0x16b42a986430416) (w 0xcf46048bdb0a22 0x225c6b68583075a 0xcd45ea855d0fc6 0x7ec29586e0832f)) (q (w 0x766012819703b2 0x7ee07288611401 0x7640cb833519e2 0xd620cbcb97004a) (w 0x1b9c32c831900ce 0x15441d4849517ce 0x1ce44c3842307ce 0x99407286491296)))) (q (q (q (w 0x1efa0eccbd5066a 0x1e9218cc17704fe 0x65c0128319050a 0x65e24e8cc4804b) (w 0xc6628d89650a39 0x9224acc1d0845 0x6445c0452b8106 0x169c5c3863f0a3a)) (q (w 0xbfc1ea822b06d2 0x2f443682d5028e 0x17142af851701ca 0xeac3c786330b7e) (w 0x942f082c71112 0x211c29585fd0a96 0x23bc33140bd8a56 0x1576142852a8a2f))) (q (q (w 0xf0443a40bd817a 0x2f65f680bc8c93 0x18cc2ba85770689 0x9405e852b058e) (w 0x2f63c880258aba 0x25dc3c781fd0f29 0xd1620a87850f12 0x3945778b170e65)) (q (w 0xd163c283450a57 0xd161a280251b41 0x943c8843f1911 0xa1c0414345868a) (w 0x191205ec345017a 0x167a1a2c60d05ae 0x10dc11085190772 0x193432785cf1b02)))))))))) (q (q (q (q (q (q (w 0xc6c47145198bea 0xf3c437455d8a6e 0x11ac3134847908a 0x1f0413f878a90c3) (w 0xfbc21c842c90df 0x238e2e0842c912f 0x2df24b2c3df086d 0x111a4f0c5530aa2)) (q (w 0x280e217843707de 0x133a506c0411835 0x129c26a4a31893a 0x24ee2de893a951f) (w 0x147428d80570351 0xdb41b983dc95db 0x13440ad84cd16fb 0xc6c2968a5697bf))) (q (q (w 0x15f62ef857c97cb 0x2a8e0818aa306b5 0x17f40ab89e917ad 0x305e29d880297cf) (w 0x32925f3ccf317cd 0x96401d80670482 0x1e0a60ec0ff020a 0x32363dc8c7784fe)) (q (w 0x329615282590482 0x1fdc3cf85e10c62 0x17f45eb4ca78c22 0xeac0ae8ca7004a) (w 0x306c4794bd78c22 0x169450780dd0b16 0x9fc1e088030f6e 0x8f40b284d305fe)))) (q (q (q (w 0x10dc3c0871d065e 0x36c01d806900ce 0x300440480ff020a 0x16ec2ef855f0ff6) (w 0x1e743e686310c66 0x7ac09148f38756 0xec03387b504ba 0x273c10180ff020a)) (q (w 0xeac3ce88f3054a 0x305c3e687630ffe 0x7ae2f98c008247 0x2e8c2c585831419) (w 0x16944fa88cf04da 0x177c2af82d50ff6 0xa94318863305fe 0x1f343db86370482))) (q (q (w 0x202450483ab0f3a 0x45c4ee880303d6 0x524269871d0782 0x1cf460b8123028e) (w 0x22cc21c81070ec6 0x18445f38bd707ea 0x110c5ef410797be 0x48e08385fd07f2)) (q (w 0x1ed60ae82e307a9 0x1ed4479c2cb0c65 0x9f458087a28f6b 0x1ed61b687b4941b) (w 0x77c3da85df1829 0x22cc08b861106da 0xb8c5bc47b58246 0x3dc3da817102de))))) (q (q (q (q (w 0x3dc22141238246 0xf723dac3f90bfa 0x57426981430116 0x48c3da82f106e6) (w 0x48e1b68bdf020e 0xbc60b881730bad 0xf7404589dd1acd 0x45c17180f70286)) (q (w 0x134c459836d06e6 0x48c3b947b58932 0x12645ef843d0f6a 0xf843cf412382ba) (w 0x943c047b58f3a 0x32ea5ebc3e116f3 0x1a438e4be78936 0x941f086f4982b))) (q (q (w 0x33065eb8782994f 0x2f72091c12318ed 0x9fc5eb4bdd8502 0x2f72091c12317ba) (w 0x22aa5ebca09004a 0xfbc21c8c4101a6 0x2f445e3837a99bb 0x2ffc66e82cd02c6)) (q (w 0x543b287630872 0x1e0c21c8c8899d3 0x1eca678cbd70f02 0xfcc24f8897185a) (w 0x17ec1f784391882 0x33c43c081230f06 0x2f5c091827919d2 0x2f5e2ba86328f67)))) (q (q (q (w 0x1e0a3d9c27f0f65 0x9fc3d98c2d87c2 0x10042af86669883 0x22d4674c2a50c66) (w 0x26dc3bc87870636 0x9fc13c8bdd0f66 0xbb407b891a97bb 0x58c620812306f6)) (q (w 0xb3459985770aea 0x33c607b84369237 0x246c24f84d3075e 0xb340b186310b9e) (w 0x246e2ef8c410bf6 0x17ec31885cf19e1 0x14940b78da699e7 0x7e46784d2189be))) (q (q (w 0x9741898175006e 0x2046908549116a 0x33cc15282bd0596 0xf5c1d983af00e2) (w 0x1cc14085fb09a6 0x177c13c891b07f2 0xda43d9827f17ba 0x24fa01bcc41093e)) (q (w 0x9fc01b8165028e 0x22d41898900806f 0x24fa038c633054a 0x15d400c8bf30292) (w 0x2d9412c401980e2 0xc446ae82a50c56 0x5c00682ed061e 0x15d42bb837b0026)))))) (q (q (q (w 0xdc00c816500e2 0x246c62085fb0246 0x1ecc13f8bdd0bbe 0x6613f82790ef2) (w 0xde13f82790ef1 0x1d8a038cc2d0f01 0xf845c1407387c2 0x4c1a54081950a)) (q (w 0xc2c5ff4123875e 0x2e0c009801706f6 0x13520fcc3d91826 0x12645ef42ed893e) (w 0x18ae2dd88e289ab 0x191a3d9c5c513c9 0x240624688e38b12 0x2e2a48dc53118c5))) (q (w 0x27624f2c5970682 0x25ea5b2c5f30942 0xaf41514b838896 0x259c20442a38c26) (w 0x1717 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,25994340335139282386731012),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,16980385975),(18,139102516093015),(21,846764701413228677),(22,4949472508331158402343103928443028),(27,1499188),(35,963870385950048393),(36,9076843046387410083975),(39,1040433780048076967),(44,7305698876042572267655),(47,508963937195270151),(56,139102583947432),(57,139102449328215),(64,9335034403677772824780),(65,139103724535895),(71,1139538264443338925),(73,140202431127709),(83,62870636630557474967060496),(94,1139536064345866327),(96,100067639189659),(100,1148557007495028789),(104,7859209291242790887558),(106,1071984270166769830),(108,68725181653069),(115,17614380569795092138529380177107501111),(118,117110270566547),(131,9335065933273679994964),(143,959370085461631123),(145,1035947775090065607),(157,7010605009111415439502),(162,1121527164602982497),(166,77078356012262757340348496),(179,32040223829836485148057604),(180,1324114368627269638),(181,218259904036963),(187,56080931938357),(190,1315106069726666756),(197,810742502202318980),(198,837769598330101906),(199,1026919682362613892),(203,8486515706431924699238),(204,14351972260597132320786),(205,4612109407376003186714),(210,631418939911468078903471824948),(212,819750800968704134),(213,131404995559591),(216,8120885333),(219,604186074354943536044875022504),(224,2555747037188128539523617407418372),(229,1806001728584532012),(233,68725987065885),(236,4649047937567345532983),(238,572019281995743291),(239,102266259734690),(245,140204511600855),(248,604186074354943536044875063464),(250,40546241087151246078557398428865167528),(251,1144052860663316666),(252,626465669999504546960073957460),(253,4685941425714160517175),(254,572019281996005463),(262,30239925592079),(264,574473998380395573308752715798),(269,7305671852795540676743),(270,67707446749699107198189704),(273,67102983767830900373586054),(294,118209647976595),(295,1787965339641053188),(297,139654017630414),(299,67623992074276),(303,549700692219197857197966205078),(304,563017031214735452),(307,4501446951832817950743),(314,74357940935341591244529842),(318,1026919676791791668),(321,986391683225854100),(332,9335178535357113548962),(334,67103426489689768914469006),(335,139654017376430),(336,9076897086833086128283),(337,1139515171880190099),(342,38085074311364760614322205),(348,103915996954786),(349,103915527094429),(351,1139510223205400738),(352,1139514621251829917),(353,8301953676907440742550),(359,32039670540121858879045636),(372,139100904914972),(374,8302007728900203085969),(375,9408839371278020509846),(376,1126035163149123747),(384,80273342496835),(385,1010193228048634083570570797104),(386,8781582528674029494438),(388,11342733364),(389,887298196832829572),(390,896305396087570564),(391,950348591616016516),(392,124804368744580),(396,74357719601440902302318798),(400,11953940565911115702276),(405,116561924366468),(406,125358017388676),(414,495453140528324615),(415,12027736550504854511622),(418,69825297080375),(420,999887088206897294),(421,126457663250566),(425,8560329651540653170743),(435,15053020595190753755202),(437,923326993851793540),(439,1031443076219117701),(440,932334193106534532),(442,4685932413567103328260),(443,986377388634980484),(444,139646433435753),(445,119860593524899),(453,237585),(462,508966138500735047),(467,38387453479846891496267846),(469,16980590773),(470,69826572378191),(472,62568921720526574835605640),(475,7342691439533838475398),(483,9003056068993060839629),(488,468427692258238472),(490,1067478469704138912),(496,16979255381),(500,6308945939),(502,13503584177088541343790),(505,76473007681314534593249460),(510,7268863929742976516229),(517,118761551593620),(521,9335174023513430990996),(530,1026920776303419446),(533,563017029805252677),(535,999917878962077846),(538,3285287),(544,8523404687681584226503),(553,64381941429492603098791988),(554,572007736318550042),(575,20605326109423714648438051064443846684),(576,2515281262251981731506388558430236),(586,279806489139381418887819214852),(594,9408956494009484279928),(618,123709756735703),(622,213861857525859),(624,15436906723),(629,468429893160902701),(630,73753035317191155404906702),(632,9335174023513430991036),(633,508960089374457885),(636,1062977070777794724),(639,30225580658762184805892100),(647,85770027999260),(651,1823994135116398598),(652,9408839394919399743638),(655,7564052382712339865754),(657,123314344747336099095494722),(661,77078356012292993037557815),(678,554003234286264358),(683,436895898468458528),(684,4685981958661636603942),(685,4169432579004298559535),(686,563012082607071317),(694,563007134804754509),(696,13429734148748914294828),(697,13429788191944442740780),(700,71637304344289428509073540),(702,1139545411805610156),(703,138554371571884),(712,906210496653181138927253831743),(713,13503584176538181550126),(714,9335097462319832735908),(718,17046528094),(719,131407076245678),(720,139654017433774),(721,136904768676053),(735,16980402364),(740,16711942240),(781,68010120926460533521105029),(789,1103503968993730758),(791,1139548160517759164),(793,16980476092),(795,4026982453),(797,1000293939306824141793743487026),(804,941318850158116972),(807,140203706269886),(808,1135032458745126981),(810,1751936540138848260),(811,8191210140627708854419),(812,1769950938648330244),(813,1787965337157812228),(814,12684025909),(815,1751958533056086060),(816,3285263),(817,1823994134176776196),(818,1842008532686258180),(819,486445941139333188),(820,57181383213061),(821,3186967),(822,3252503),(823,307042076661112988414421516332),(824,102266461036706),(826,3318043),(827,3350811),(830,3318049),(831,3350817),(833,3219749),(834,3252517),(836,3350821),(837,3186983),(839,3252519),(840,140204713124076),(842,3350823),(843,1769972931565568044),(844,14352044320389790793794),(845,1783483730447679532),(846,14499618272979467206722),(847,1819512527466643500),(848,1842030525603495980),(852,3285297),(854,3350833),(857,563009883046584356),(858,3350845),(860,75264155684703894810968198),(863,3350847),(864,468429893093924934),(866,3252549),(868,3187015),(870,3252551),(872,14794766178158820032578),(873,14942340130748496445506),(874,14610298737421724516418),(875,14647120165776485146642),(876,14757800630218742456338),(877,92368775725188),(878,224307217989731),(879,216060880781411),(880,139649319157812),(882,68725651497020),(886,3318111),(887,80273342496875),(889,1026900988382969956),(890,954843394345042004),(891,1134987379439861884),(892,1143994578694602878),(893,80273342496880),(899,963850593599782998),(901,819735405523927094),(902,1035908187637710950),(903,1008926177124515936),(905,657604719426961424),(909,537330359618613449152261136518),(915,2150170653798360943369593620054020),(924,1491011),(925,810728206269186100),(932,468430992672546863),(937,16913375373),(939,122603130593312),(941,136903627808916),(944,105015575674934),(951,6174711813),(959,56631157776391),(966,4169432579004164341805),(973,9003042556542897651821),(980,508963938873499696),(985,1130522268155822230),(986,1139528367697461300),(993,257522661627167861782427516932),(999,1117012568181407864),(1001,9371986446864738533545),(1003,140204712829101),(1004,1135032458007085123),(1005,1139548161054638284),(1007,1139536064547561620),(1008,74357461319990176701268134),(1009,69825968529475),(1010,14647138180723541983236),(1012,1035926878865449012),(1014,1116972980930379896),(1016,1144039658134085701),(1018,76471494886121419626586166),(1024,572025878461669447),(1033,68725584339004),(1041,1315106070867517444),(1048,47832446869511),(1053,1765480327390117934),(1059,7181500513),(1061,563003834994483255),(1063,9335178535360132456498),(1065,76473561164686140237529182),(1072,563017030140862524),(1073,69827377741886),(1074,51682885672982),(1075,563009333223923780),(1076,140200551743650),(1077,69825297276990),(1078,5838921760),(1079,876598),(1080,2147663889),(1081,67624126308374),(1082,544997684701659216),(1083,51682885394454),(1084,34088551882774),(1085,12819202210),(1086,140204713017557),(1087,628947897455209185316324098214),(1088,9408839395470833500310),(1089,140204713083068),(1090,136350247354464),(1091,12950091770787864870978),(1092,17114833077),(1093,1121531562716569813),(1094,17114603736),(1095,4464621033075656753200),(1096,12818825270),(1097,69827377872990),(1098,9076811512942943682710),(1099,9076811516241478590662),(1100,140202833264782),(1101,32947139568993738032529436),(1102,69827377872958),(1103,3691421732),(1104,4686017992406457778224),(1105,262470492037476332793191841836),(1106,139102516584605),(1107,9335151482972084224162),(1108,572019281996005438),(1109,1139529467276443796),(1110,1026919679208005684),(1111,227806962269875444903082770436),(1112,69825498669118),(1113,1139534415481462938),(1114,46733808074805),(1115,5071218969410422660700352806011014),(1116,572025878662783005),(1117,53198639728292136364343429),(1118,846779545021554828),(1119,69827377725500),(1120,544997684566949905),(1121,562979093835186205),(1122,62128917299232),(1123,1139529467276329148),(1124,9076811516241478590614),(1125,2271904730338006202848682145497134),(1126,108308875313222),(1127,34088551882790),(1128,1148557009711120606),(1129,32989040255012),(1130,68725986992196),(1131,76171329691790631067287748),(1132,563007134804353069),(1133,572010484829143110),(1134,1126021967331868829),(1135,8560320698775009263749),(1136,468430989786751023),(1137,572019281391902782),(1138,130300651741276),(1139,69827377856604),(1140,62128917299292),(1141,76473634987712128990462130),(1142,53332018872349),(1143,262149),(1144,572025878663045180),(1145,16980476077),(1146,117661570228358),(1147,16711598134),(1148,16711860310),(1149,62128917282848),(1150,572010484829044791),(1151,1148555905367113890),(1152,572019281593229374),(1153,819747497467109446),(1154,103364830945329),(1155,30240126844950),(1156,32040297616812779986280454),(1157,16711843924),(1158,6778749013),(1159,68726255525973),(1160,9187541525778134745284),(1161,999903581418209422),(1162,17047691390),(1163,9408961004756541432034),(1164,50583239565348),(1165,508963388580823108),(1166,62128917282833),(1167,16711975012),(1168,16711581748),(1169,92365487046688),(1170,11275083857),(1171,66528037576771),(1172,563012082338537504),(1173,68726725247061),(1174,37783101313563761207640132),(1175,68725651431484),(1176,508962288934977606),(1177,140202431103133),(1178,73753035317191154129543332),(1179,16913473660),(1180,9261373541367915528358),(1181,1103486374928408733),(1182,11275468809),(1183,11275468832),(1184,314470321470415540720478142508),(1185,69825297104947),(1186,436895898602676292),(1187,436900846605959197),(1188,4612235519711716900941),(1189,47834259308599),(1190,57180980633668),(1191,68725987008597),(1192,572025879736918108),(1193,783720904035377307),(1194,47833453879334),(1195,9003056068993060806820),(1196,9408979023552962871470),(1197,105014568083478),(1198,6715317457704702353462),(1199,1013431976379195575),(1200,103364630315148),(1201,4169450606598088532013),(1202,9076798001593164415059),(1203,1031444175731146949),(1204,62870636653085369849487502),(1205,68725651243059),(1206,68725651243061),(1207,1026913082406740077),(1208,68723033915421),(1209,68723168157725),(1210,819724409735921716),(1211,1144031964371361887),(1212,563017031214342189),(1213,311992929939422362203222278210),(1214,563003285440167968),(1215,8302007728900203405472),(1216,486445941139071012),(1217,68725315903517),(1218,495453140528291910),(1219,4058752127208035762198),(1220,508963937195270152),(1221,7674633757517434462344),(1222,572024230469492830),(1223,68725181661213),(1224,1121523316177813670),(1225,5839167510),(1226,74357239914028594649227462),(1227,9076811514592278274246),(1228,274855635860932423614562992156),(1229,1148555360443572414),(1230,9003042556540749717573),(1231,9261305965378909757502),(1232,508963939007627272),(1233,144297005587169337887797071298041693143044),(1234,8781695141208258961583),(1235,4686026999605779816518),(1236,1013430327178879136),(1237,563017031214735420),(1238,8781474434586324025489),(1239,9076843046387409543207),(1240,56631157776406),(1241,1035944471051493460),(1242,56630687973398),(1243,125355600846953),(1244,508963937061052424),(1245,8781690634858913120422),(1246,9335065929974206136480),(1247,1067447680156934276),(1248,495453140528324646),(1249,549700692145365843807141281937),(1250,495453140528439334),(1251,4686017992406793510960),(1252,53332018757661),(1253,5132053801287243386682336797769808),(1254,6494006103054195196039),(1255,139100905914530),(1256,9076870068535266418886),(1257,9335101965918990434517),(1258,9408947485154249990166),(1259,9261364533069014925476),(1260,1148557009710989502),(1261,9408947485157673500834),(1262,102266460979345),(1263,1787965339640979460),(1264,66527634972742),(1265,4169459613798752714829),(1266,9408884439714182652111),(1267,62129588469808),(1268,139102919516317),(1269,968371786755506323),(1270,1116994974048518160),(1271,59929558425677),(1272,6174761045),(1273,73752887693691821793837204),(1274,4161200147),(1275,53332421550148),(1276,572010485097168925),(1277,1148557008100319422),(1278,50583239434245),(1279,4501460462632102674469),(1280,47833453936695),(1281,74962477623119650682880150),(1282,8191210140627239051399),(1283,17114833111),(1284,14228578388),(1285,74961370777932934717407352),(1286,8412526004925090144308),(1287,572019281996062790),(1288,34155991781788153232621605),(1289,62870636594536924620849285),(1290,69822679752751),(1291,1144034165945630846),(1292,1067415241476603984),(1293,140200350449821),(1294,779215654804922503),(1295,508960089911697440),(1296,62129588469840),(1297,140204713099486),(1298,4685981960860727042128),(1299,4612194982366664212548),(1300,572025879736918076),(1301,32038784983802034472189980),(1302,17614096554156082120650568836170743836),(1303,4649056922774018572332),(1304,1013430327178821792),(1305,65289853518024662282641556),(1306,68916630976868551216070813),(1307,981897982156111924),(1308,68725651243067),(1309,436899746557763616),(1310,1117010915222388856),(1311,69827176046639),(1312,69825296998447),(1313,109408386940936),(1314,140204712902839),(1315,2150158270771006118236879765995536),(1316,30239858483222),(1317,549493036112388155),(1318,68725651152941),(1319,468430992672219143),(1320,9408979014756333183182),(1321,468430992672809039),(1322,1135029716073300092),(1323,486445941273698372),(1324,980486898419940586668159139869),(1325,7305658333200229924999),(1326,14227767350),(1327,8523702366),(1328,9408307908583805730871),(1329,3837377684776262672452),(1330,1098996520874180756),(1331,572024229395554336),(1332,37480611392548597035008028),(1333,4612172464368527114300),(1334,468427692862652424),(1335,108312969494662),(1336,57181114761233),(1337,8523395679382683172999),(1338,1026940575633997924),(1339,968391031027835037),(1340,9076766462650871070886),(1341,58830852235332),(1342,69826370846779),(1343,60480052568151),(1344,2271899778577775274351287710793772),(1345,2150187984959095415146879673450502),(1346,981902380337037398),(1347,9076798001594171441302),(1348,68725584339012),(1349,76473561164678446676459677),(1350,17114710238),(1351,1013428677307007121),(1352,999917878961684551),(1353,15033172022),(1354,122408425186410819356295234),(1355,119688342092277903713206338),(1356,1121518367436087446),(1357,4612194982366664065072),(1358,123159329734855),(1359,563003286044188704),(1360,53332622442513),(1361,609133602644441471966393925640),(1362,9297978721614351212598),(1363,959366236432547868),(1364,1148538315932745878),(1365,68726725247067),(1366,42041825443638678169279933591151755396),(1367,609136625549358428175966994566),(1368,9408965512754081022158),(1369,4612231016111485501508),(1370,572025879736934462),(1371,69823657410009289765077124),(1372,7674638264415596716172),(1373,6493974569610130817159),(1374,139654017458350),(1375,468427692862636064),(1376,73752334156244027620753565),(1377,8818579617206003564698),(1378,130307430326404),(1379,98531291680774055686422596),(1380,161085299392611),(1381,468430991464718404),(1382,463901001544548359),(1383,17614360195764928077450771906454241284),(1384,468430992672694351),(1385,109414628261968),(1386,10847149425139122552871),(1387,7674638256168252850309),(1388,131407076188294),(1389,131407277514886),(1390,6510329873),(1391,1044961018638082117),(1392,7010550965915685666961),(1393,62129319985231),(1394,139100905865244),(1395,11275280489),(1396,100616589467780),(1397,9076770979996407218326),(1398,609138438975003871658447847592),(1399,140204712829085),(1400,572019281391935567),(1401,262471701406067351385574752260),(1402,10810269458237556883522),(1403,1148557009912316094),(1404,62129386848273),(1405,6778691666),(1406,62129386864657),(1407,7969961830873688367239),(1408,486445941139349572),(1409,508966138433806372),(1410,6376087637),(1411,69827377520690),(1412,696387),(1413,15436415081),(1414,75566940623003906559590578),(1415,1139529467276435661),(1416,1098997070630109317),(1417,1121515068766961797),(1418,1062977070777794597),(1419,6509797398),(1420,53332488618013),(1421,549493036112338997),(1422,508967238012108817),(1423,1148539962515521686),(1424,67103352950442793689596052),(1425,12684009522),(1426,6308945987),(1427,1013431976446263441),(1428,9187514498681872752846),(1429,8301967182757513920662),(1430,5839020054),(1431,1148548761964372158),(1432,8523368657784919343254),(1433,16980476061),(1434,139104999874717),(1435,140203706294462),(1436,110621398472192531379150926),(1437,1139548160517644476),(1438,1148557008569884834),(1439,7859069666459330330756),(1440,9076811512942943682583),(1441,262161),(1442,140204511797470),(1443,1736771),(1444,136904701681880),(1445,8191250689517230932103),(1446,572025879736934494),(1447,1148541614736162970),(1448,123709957996701),(1449,9408965512753543602327),(1450,9076798002144061571207),(1451,1121518367436087431),(1452,9076838537839242788999),(1453,9076770979996205637767),(1454,123709958062237),(1455,62128917299217),(1456,74357129229057803783684231),(1457,10469425180),(1458,1148557008301646014),(1459,1130525566757953671),(1460,140202833739936),(1461,1098997070629601427),(1462,8301958157414907936913),(1463,9003051565391419875492),(1464,140201759989950),(1465,810733704968315012),(1466,83016819294246),(1467,9076798003793396162710),(1468,1139503072822354004),(1469,139103723774005),(1470,14698553488),(1471,67),(1472,423386197419933718),(1473,311992929939435873002104389698),(1474,15053034108739421585474),(1475,139654017433777),(1476,47834460635158),(1477,73752924587181618950193358),(1478,524943402074188374230585884756),(1479,2576128490155799620174094440783916),(1480,9335097462319832473769),(1481,4612235519711314026566),(1482,3837359668177857462295),(1483,15436030057),(1484,51682885484599),(1485,563000534513369133),(1486,16040902799),(1487,391858251249369095),(1488,122601385639958),(1489,55528894382085),(1490,9335097462319832539309),(1491,1148557008704086178),(1492,490949539357368390),(1493,631406847849362325410199158806),(1494,73753035317191154599231637),(1495,631423777755100336306609701014),(1496,1004372544080191591),(1497,572025879535558743),(1498,1324114369768120326),(1499,1946296328),(1500,549493036716564530),(1501,4990064567963310287404147288637574),(1502,136349106503689),(1503,1076422440597127248),(1504,73753035317191154398240964),(1505,15906668685),(1506,1130537661184376980),(1507,123709555335328),(1508,140204713033911),(1509,563003285440004149),(1510,98229908794118235862171714),(1511,73753182904656193365115084),(1512,139101979844796),(1513,5839044627),(1514,6912925715),(1515,139103590523068),(1516,33539064520742),(1517,495453140528414807),(1520,77078245471472032650027186),(1521,6644531285),(1522,59380540940373),(1523,1148555359034237111),(1524,62129185644621),(1525,13503584176538181550119),(1526,15301812329),(1527,1148555359436914863),(1528,180229),(1530,563003286044188752),(1531,309519165997522238921358417926),(1532,9408852905719624155286),(1533,53332421533776),(1534,508963937866604583),(1535,1139534415213011140),(1536,140204511772897),(1537,20605326119329653072614739004164243522),(1538,14757823148216879308818),(1539,1040455223477985427),(1540,69826371084375),(1541,572017629976780822),(1542,2576128491667288936085707345477676),(1543,544991085618315332),(1544,4027015221),(1545,1013429776952729733),(1546,116557896908809),(1547,116556353577044),(1548,147019596890410258641206522568857549652012),(1549,30830043577577798159613956),(1550,387345855864545312),(1551,2150098842696874529921138170052612),(1552,4685981960860726591535),(1553,136347495702609),(1554,32038674285319895036256262),(1555,508967238012510256),(1556,262470492037476332790507159556),(1557,572013781216305199),(1559,2150173130585465956269840052797468),(1560,549710667369995814319500083332),(1561,130304879992992),(1562,21104029996757394931255398484823957557),(1563,4686022496006420889679),(1564,8560329705974398263431),(1565,119687567288493311217205314),(1566,68725181423645),(1567,32039855016569794759639046),(1569,47832917008437),(1570,508967238012370989),(1571,4685981958661636546582),(1572,114905944981512),(1573,9076870068535266394247),(1574,51682885427238),(1575,123315119627687931564097602),(1576,51683154124870),(1577,68723436609589),(1578,9076901588234025877654),(1579,309519165997544756919495245870),(1580,1139536064547561681),(1581,1148555360645005502),(1582,4685972946511357853718),(1583,4464621033075656491025),(1584,16643981366),(1586,8707908163813708046500),(1587,68726725238869),(1588,1652879341253935148),(1589,279808000370424893023302664236),(1590,69825297096763),(1591,69827377856572),(1592,6778708053),(1593,508967238281003105),(1594,508963389252026455),(1595,14362796118),(1596,21104030009139818081447655068085469228),(1597,9334836216703174738065),(1598,572019281593335895),(1599,279807395833728110513388732462),(1600,126457663250575),(1601,139104059039794),(1602,468418896635412488),(1603,1787965339640979465),(1604,1139536065151566037),(1605,1139514621787815964),(1606,14362001462),(1607,11073413173),(1608,119688268305299409180672066),(1609,563003286044237904),(1610,3691249683),(1611,68723436593188),(1612,1139515171141845149),(1613,572024229798355023),(1614,55531041947701),(1615,1013428127954239648),(1616,21103644603738431038246131261432184836),(1617,69825901322327),(1618,117660428451893),(1619,9334710100518767632471),(1620,68726725271643),(1621,1842020080779714564),(1622,17614238568165740802326436309092384812),(1623,68726724976693),(1624,2150158270771006118243477641109550),(1625,74357719601440902302277839),(1626,9408979013656820613174),(1627,382843355815747613),(1628,9335097462319832662180),(1629,140204511576247),(1630,5132024103121443089840328007811204),(1631,17614218290707897049534109230584750124),(1632,139102583586937),(1633,1148540514217672758),(1634,1035947774888738918),(1635,10805444636),(1636,10804756496),(1637,98967388340276),(1638,391858251249393671),(1639,10805313564),(1640,309522188201282710365987504156),(1641,119860593524904),(1642,47834259185671),(1643,418865005472260125),(1644,539804123523457941504101761078),(1645,1040457421158785193),(1646,76472860093849494552281234),(1647,6494042131851214160008),(1648,12282396724),(1649,123156644495414),(1650,5839167543),(1651,97926828761958442332684358),(1652,9334520931189321662525),(1653,17046683702),(1654,100066363441206),(1655,17047150718),(1658,9371648620262064889941),(1659,3910993502292410744876),(1660,17614339990118186069326309215617474566),(1661,32039855016571994386874374),(1662,468425493705179204),(1663,572024230469156911),(1664,10884056434532395089986),(1665,9150598490336890331256),(1666,1117016417612955768),(1667,1067476821644779680),(1668,9408979022453317312672),(1669,1139536611484385437),(1670,4686022496006420889647),(1671,1148557008704282786),(1672,68725986992210),(1673,4169432591651031146543),(1674,1148475086497046583),(1675,2292169807571370293487072987627524),(1676,623995532835148849703758168196),(1677,57179973926929),(1678,180231),(1679,2251609936497372893390938084573223),(1682,797199263700156496),(1683,631424986976103888759909777558),(1684,1819509227992162308),(1685,382838957232398341),(1686,91812912316438),(1687,797199263834374224),(1688,2535563671855448907461402672087084),(1689,454917993894920229),(1690,311992928758700120052307689494),(1691,2555846079644826301157929310846998),(1692,1318934),(1693,140202833805469),(1694,986376289861664908),(1695,38085074311361462079471638),(1696,468412848717209605),(1697,2515281263158676100723159224303644),(1698,837764099563724943),(1699,837766848812695697),(1700,720662261975318589),(1701,1315106070464995332),(1702,17614380569793883138886758806808092704),(1703,37480611392548597034950684),(1704,37480611401557445557133340),(1705,846764701413171340),(1706,76775977064535081310601313),(1707,8191129076934129172630),(1708,77078356178969069063225506),(1709,1148557009710866622),(1711,846773498512949408),(1712,6641530481409327251508),(1713,136354743648361),(1714,16711483446),(1716,76775866388575340004229286),(1717,125355265302633),(1719,53331481591837),(1720,621519652904165554189638140072),(1721,1148557009710727263),(1722,89620667441185),(1723,8080484637438855118900),(1724,5132024103121443089840328007811207),(1725,140204713124028),(1726,1013428127954239645),(1727,69826370822199),(1729,4169459613796068098093),(1730,311994441502579288907440308268),(1731,1148554809681158351),(1732,1013431975841890449),(1733,9150598484838996746360),(1734,116562259910788),(1735,1126021967331868859),(1736,1035926878462746676),(1737,100063679160374),(1738,98964167532596),(1739,1076430136238858262),(1740,3557064723),(1741,1139544861445939404),(1742,9076870067985174806697),(1743,1148557009576845474),(1745,51683154124822),(1746,67793203930858071529951519323565178946),(1748,7859159740101682143365),(1749,8191286718314249896081),(1750,9335083949870810767524),(1751,53198971783196262018416773),(1752,69825095983126),(1753,508963937866588197),(1754,7674566190327542120583),(1755,8560329707623531487365),(1756,14905446626656480772125),(1757,2150098844510337046311130433110020),(1758,1382800028217741459219400744079670565042405405),(1759,1076480171736342663),(1760,2292174757820628414903070497103876),(1761,9335079440773625299148),(1762,11327897831160070422053914632159843276525064683548),(1763,917558),(1765,53332152868893),(1766,123314344702294604793872450),(1767,75566940623001157109457074),(1768,75566940622994009411387555),(1770,41543364945224170678500901443360702644),(1771,57181114777617),(1772,1130537661385842884),(1774,1946337297),(1775,2068969204282230954725107117899780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2508504,get4 s2508504 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2508504 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11340b58267083d 0x16241098c570d36 0x224c431898d068a 0x9b2133c5690c0a) (w 0x1a7c123884b0832 0x1b4c67f8ab502d6 0x12442258b8f0daa 0x15a41c4860504ce)) (q (w 0xec00f82ce84cf 0x3fc082840307fe 0xc34187842c8077 0x113614486da8833) (w 0x2f763148cd10c45 0x2f7e3dc83e10f6d 0x15ca083c49d020d 0x278a5f9c6a10e02))) (q (q (w 0x122c0fe43cd879a 0x30b629e84fa93c7 0x3106304860718ad 0x1fe2631cc6b0b49) (w 0x1482668c3e1004a 0x28da678c16f02e6 0x1ed2679c4b10956 0x1c323dac79f004a)) (q (w 0x5bc4dd4d218b06 0x150c36d49bb82e6 0x5bc6aa89908a87 0x17ac4ac4d2383aa) (w 0xfbc2f082f092b3 0xd5c56f87689aab 0x5b41e7855d0b4a 0x357629f86da95bf)))) (q (q (q (w 0x359e1f3844b0839 0x355267ec38519f9 0x221c2494d558c1e 0x35b630a8dd0910f) (w 0x31960b9816d18c9 0x2b2a6c0c3130815 0x17cc6aa4acb95a2 0xdee1fa837a95a3)) (q (w 0x17cc1dd83bf175d 0xce428843bf8286 0xf941ff4baf832a 0xf8c3a488a29aab) (w 0x36863b6875f0b66 0x11ac29186b5056d 0x7a46d088ed07fe 0x1d7c31b825b051a))) (q (q (w 0xd2a35ac2410eda 0x24bc1ff4da1875e 0x288e2418a22925f 0x15fc0b9816d12ad) (w 0x321c082495789ee 0xdec5564c8781fe 0x2c00a85250682 0xdee0b9816f0022)) (q (w 0x13f2556c27f0db5 0x2c5564a199432 0x108a6d3c011002a 0x369c3854dc98662) (w 0x4400580151ba3 0x1db43af84949ba7 0x1ce05e8072892b 0x1dcc6edc2890ea9))))) (q (q (q (q (w 0x2f435c87729bc3 0x440058015194e 0x1ae620a817302de 0x1dac35c8a270ee9) (w 0x16cc37a8335063e 0x107c4328423092a 0x2c00a84e30a6e 0x361c47a44958022)) (q (w 0x5bc0088d231322 0x5b40e789568d73 0x1dac6ae886582e6 0x1bd42f2861d1362) (w 0x2c6ed87ed0362 0x12543b48011002a 0x12546538774892b 0x2c00a8ddb0fda))) (q (q (w 0x1ae403944958022 0x5465387730512 0x1ce20a80110016 0x12566e980e50929) (w 0x82c51782d70cbd 0x5f4137826d0d02 0x14ec4d0806701fa 0x1a240be46b983d2)) (q (w 0xe1401183210d8e 0x18dc44f81e90d72 0x374c12084e30eda 0x1d641628ac08d73) (w 0x23146ba84c30d72 0x5b40b886f50bca 0x4400a800b079e 0xcbc46684fc8d73)))) (q (q (q (w 0x26ec4abc575119b 0x16043b585f706f6 0x220c3bb89cb0b06 0x1dd439885df059a) (w 0x1ae4261846b08da 0x1c1c1e7817302da 0x4400a800b092a 0x26ec3b546b98a76)) (q (w 0x1ddc4e585830b02 0x1ad446749bb9106 0xe94292870d0a12 0x4400580150b02) (w 0x1ad6197817302de 0x289e34b86a50459 0x2b062d2855f1665 0x16ec2f1873b0d6a))) (q (q (w 0xcbc39882cd1376 0x24c4234846d0eea 0x130c24a87070aba 0x2c00a86b90de6) (w 0xf3c6e9853b0022 0x26ee04d822c8d6b 0xe943528d2386b6 0x82465788a30d2e)) (q (w 0x15842d585a511b2 0x1dd439d846f08be 0x1db43af85e10bd2 0x2c00a86f3079e) (w 0x8245134de38022 0x158415485ab0b4a 0x272c2c58a689bcb 0x1dd45688777068a)))))) (q (q (q (q (q (w 0x227c15281791bca 0x28d24e5c76d0c6e 0x52c4e58759058a 0xfbc6f18d75029e) (w 0x51c26186b50dea 0x14ec35c86f3118a 0x12543838dd3079e 0x378400880150016)) (q (w 0x180c2378260892b 0x17c438186530d3a 0x39c3b5859305d6 0x120c6e9876d0ebe) (w 0x12541d485811952 0x14dc2d585a50412 0x39e31c8561079e 0xd9c03486ad0459))) (q (q (w 0x1d7c25e846f1546 0x25ea2c9c4830eda 0x164c13085ad0ada 0x39c38383ef0be6) (w 0x4400580150c72 0x2364654876d0ebe 0x169410484950752 0x15841e785370b56)) (q (w 0xfbc2fb859281cf 0x239c2c187070ed6 0x5407387770916 0x236465480110016) (w 0x169410484950752 0x15841e785370b56 0x4400580150de6 0x2a9c13140e78eea)))) (q (q (q (w 0x11bc4518caf0eb2 0x189431182a508e6 0x1d7c0b6801102e2 0x159c4bd45938eda) (w 0x164a35ac76d0ebe 0xf3c35a862512c6 0x180c4328527092a 0x2c38383ef05e2)) (q (w 0x39c2f28011002a 0x259c50c45938eea 0x5cc0b6839b0752 0x307c13646b98bca) (w 0x19c03080fd13ea 0x28bc27e831306ba 0x1324313855f0ad2 0x5b42c9845f1952))) (q (q (w 0x18e43b6875f02e6 0x18546e986b90c06 0x1c1c2f983ef05e2 0x149c00880150016) (w 0x1dd407385e510ca 0x7022c9c3cf092a 0x9bc13882410492 0x19c030814b01fa)) (q (w 0x157c27e831306ba 0x117c65484c90c4e 0x18e43af817302da 0x17cc1f782f10c06) (w 0x8242d241c18bca 0x2ff40e086b50b56 0x374c1e786b90b26 0x21942938775092a))))) (q (q (q (q (w 0xfbc17886150c72 0x5400587070be6 0x70607385e50022 0x2342c9c96709f9) (w 0x50c31187130abe 0x540a384bd029e 0x5cc0b680110016 0x21b435ac5e50906)) (q (w 0x179417886030c2a 0x165c2af85928d73 0x16043b585938b4a 0xf7c1f88653136a) (w 0x3ec07286b90b9e 0x5cc0b68011002a 0x149c2418265079e 0x105407385e510ca))) (q (q (w 0x374c0e0849505d6 0xdb46b646b98eea 0x16042c949b586e6 0x164e2f2817302da) (w 0x3ec2d780930d69 0xcd46a6894b1aea 0x5435c85f10e1a 0xf3c3b680110016)) (q (w 0x149c3ba83f904ca 0x105407385e510ca 0x12540e082eb1ba6 0xbc41b981f681f7) (w 0xfbc0ed85ef1652 0xb6462b88748383 0x7043f6889d05ae 0x2c00a870d0b06)))) (q (q (q (w 0x1ddc3ba875f0022 0x15fc46685248383 0x7dc1b9836d0b42 0xfbc0e085f705e2) (w 0x121c245848d0e0e 0x219429380fb0eee 0x540e780e70bca 0x5bc0b680110016)) (q (w 0xf3c0ed81d502e6 0x39e24a84831ba6 0xdec14f8d5d19e1 0x36b42f081d50bee) (w 0x1c1c073817302da 0x2c24a87770916 0x1a5a07dc011002a 0x18dc60586a5051a))) (q (q (w 0x152407e822d0612 0x23ec48e8c6506ba 0xe242b5855f070e 0x223c601887511c2) (w 0xf3c3b6875f0bfa 0x138c073861d1ba6 0x14c424a848d090e 0x5407d870d0b06)) (q (w 0x3ee3bb80110016 0x3ec3b985430b45 0x543bb848b0e0e 0x3ee24a80110016) (w 0x1cc3b982eb12b1 0x7545688765004a 0x168c144854680e7 0x21d46bf8c7e8383))))))) (q (q (q (q (q (q (w 0x160c0e087ed1a26 0xf3c3af870d09b6 0x1c1c24684871ba6 0x1bcc29b87770916) (w 0x1254073807301f6 0x706008800b002a 0x21d416b82d918fd 0xf40b441cf8c86)) (q (w 0xd6c1848693119e 0xdf4197854b152a 0x18fc1bd85250a3a 0x17f40e785810b16) (w 0x1db43af817302de 0x12342438dd3079e 0x140407d86f30a6e 0x7042fb82f10c06))) (q (q (w 0x1ddc245870707de 0x54005849500e6 0x378407385e10022 0x5448686f280e7) (w 0x1cc3b180110016 0x1b54033824e81cf 0xd7407384bd08d2 0x14dc18d89f7129a)) (q (w 0x4400580150de6 0x374c1e7876d0ebe 0x39e0398763092a 0x3ee292895706f5) (w 0x16042c1876b0bee 0x376c3f6853b1806 0x1c1c4418777091a 0x1dd416683e10bbe)))) (q (q (q (w 0x11a4236846b0e62 0x4400580150896 0x1d7c0b9816f02da 0x1cc3b18495079e) (w 0x3ea0e0c0e709c6 0x177c0b9816f02da 0x1c342c1849681f7 0x1a742c086e701f6)) (q (w 0xf3c3b6875f1806 0x1c1c07384e3092a 0x1dd400880150016 0x73e18a840281f7) (w 0x14ec0e081b101f6 0x1dda07dc0730ec6 0x1dda0edc48d1446 0x3ea178c487140e))) (q (q (w 0x1c1c3ba82f103b6 0x2c03987630362 0x3ee24a8011002a 0x160c2d289ef1805) (w 0x17cc3868777091a 0x1dd417880fb0bee 0x39c27184950ebe 0x6c438383cf0382)) (q (w 0x14ec00880150016 0x315a07dc0730ec6 0x123447382d705b2 0x1c343bb8ab5090e) (w 0x2c00a85f70be6 0x14720edc75f0022 0x190c3b585811aba 0x15a42b38b8f156a))))) (q (q (q (q (w 0x2c00a88e70c0a 0x1d7c0b9816f0022 0x21e439d42f18eda 0xc542b388668613) (w 0x1d7c178897a892f 0xbc624b81b10eda 0x194c56d84470859 0xbac27e85bd0b82)) (q (w 0x2b7c3bb83130abe 0xe8c246894d0b4a 0x12e40b9816d0752 0x39c24a8483079e) (w 0x1d8c29d81b10e0e 0x5400587ed00e6 0x2c1417845438022 0x1c1c07d81db0a86))) (q (q (w 0x2c00a87ed0362 0x1d8c24a8dd30022 0x376c0e080e700e6 0x39e22f8aaa80e7) (w 0x2e8a07dc27b0e15 0x23220e0c17b1302 0x2b1446341db8942 0x34c26b81270c66)) (q (w 0x1b6a13dc7df18b2 0x5400582f1850a 0x21946b544958022 0x14ec3f645438a4e) (w 0x4400a800b1bb6 0x16ec43f8cf08ad7 0x149c29785430ed6 0x1fb40ea817302de)))) (q (q (q (w 0x4400a800b1bb6 0x7543e986da8b47 0x4400a800b0e16 0x1ad413f85488d6b) (w 0x157c63282670e16 0x26ac31386250ed2 0x1ddc302876d0ebe 0x329c0d886f50eea)) (q (w 0x540058ddb0fda 0x5dc38546b58022 0x4424a873b1b4e 0x270235cc00b002a) (w 0x2d344a48c0d0416 0x1ae43e9c583156a 0x168c35a82af0552 0x1db43af87770c0a))) (q (q (w 0x329c3ba84950e76 0x540058ddb0fda 0x29846e845a38022 0x376c3f6852f066a) (w 0x168c00580150022 0x17944da85928d6b 0x164e2d285610ed2 0x150a35cc15d16d1)) (q (w 0x1f822a1cd6b0bca 0x1f860b9816f075e 0x23d429285810b25 0x17c435c83c10fc2) (w 0x5bc2a186b50ed6 0x1054039876702e6 0x376c3f68ca70eea 0x168c00880150016)))))) (q (q (q (q (q (w 0x150c0d887628a87 0x2c0088ddb0fda 0x16cc57d4543802a 0x376c3f6831b1566) (w 0x164e00880150016 0x14fc43285bd03d5 0x1dd42c987690db6 0x5400585430e0e)) (q (w 0x164e03987670022 0x223c11e83d30e25 0xbfc2c0822b0516 0x18dc15282eb0c9e) (w 0x1cc3b384a104ca 0x1c1c24a873b0e1a 0x2c6ed87ed0a86 0x58c6e88011002a))) (q (q (w 0x1dd42c98c3d0e62 0x1cec2a18707140e 0x440398767092a 0x164e3b180150016) (w 0x164c2d1c4391119 0x5400585430e0e 0x164e03987670022 0x98435acc371869)) (q (w 0x1cec3b6875f0ac2 0x54005856b092a 0x164c3bb86050022 0x1d7c31086b48fc3) (w 0x15ac24a873b0eda 0x181400880150016 0x40235ac5930eee 0x13fc070826f007a)))) (q (q (q (w 0xffc20183e50046 0x18dc44f87e10d6a 0x18144bc82410ebe 0x164c24a873b0eee) (w 0x1ad600880150016 0x225c4b385c511b9 0xd5c389832f07ae 0x1794204831315f2)) (q (w 0xfbc21c84a30ad6 0x150c3838d7d0782 0x1d9c00880150016 0x37944d5471380e6) (w 0x1494197835b00d2 0x16942c1876b0bee 0x5bc38986f30ac2 0x18144bc876d02e6))) (q (q (w 0x1bd46be8abd0782 0x1d9c4b987310d6a 0x125439d877700e6 0x2c2a187070ad6) (w 0x164c0ea8011002a 0x9ee21c827a82e7 0x1d8c31b831b19d1 0x2c39d84e304f6)) (q (w 0x21e213dc0150022 0xdec69046b581c2 0xf0455e85c50b4a 0x157c2ba84d30c62) (w 0x75431b82a50c66 0x9ec3b485df0946 0x1c1c2b585930eee 0x54005873b0a86))))) (q (q (q (q (w 0x1cc3b384950022 0x1d9c0ae81730eea 0x3524312407380e6 0x9da0b9c55f0ea6) (w 0x7562fd80f705c6 0x5bc0b880730e16 0x5400585430e0e 0x3dc4e1400b8022)) (q (w 0x644292870c8023 0x302c13885810b06 0x10dc06d80f70e16 0x2c187830d0622) (w 0x1ce2fb870c802b 0x310445184630c4d 0x159c311416f8ad2 0x9ee23a849682e3))) (q (q (w 0xa5c0f38ae31145 0x26342d2820b0b5a 0x14ec2c18559111e 0x2e1448e822c852f) (w 0x79c34b86a10d4a 0x1bbc1e78c270b4a 0x1c3429785830602 0xb5c1bdc48d0fda)) (q (w 0x17dc2fd870b05b2 0x1a411644958bde 0xe8c352835b092f 0xe240f38cbf0d2e) (w 0xb6416b85a5111e 0x150e225852f0b06 0x15ae1e583c5110d 0x221a2a1c44b0a86)))) (q (q (q (w 0xf2c1e28593960a 0x1c1e20a83010dde 0x2c145f18ae30925 0x223c0f3869f0dda) (w 0x1bd42a187070b4a 0x1bbc24a870f0872 0xddc1b884150602 0xb6416b800b06d6)) (q (w 0x160c2f787ed0a5e 0x17ec38585f70e1a 0x4041a7850a892b 0x1bd21a7c40317c6) (w 0xdec2a1834f0812 0xc3c18583010dde 0xb6416b85bb082a 0x160c2f787ed0a5e))) (q (q (w 0x17ec38585f70e1a 0xc3424a842f01b6 0x350a1bdc4830016 0xd3c31b80ff0242) (w 0x2ffc14286f50e76 0xddc18086ef0e1e 0x1bdc1b583710616 0xa5c1c484c2892b)) (q (w 0x2b8c24a83cf0b4a 0x1b6c2d685af0c16 0x15645a6898d04d2 0x1c34297858306f6) (w 0x17bc2fb870b0fda 0x2c18086ef0bf6 0x24742468b84852f 0x1a84352822d15ba)))))))) (q (q (q (q (q (q (q (w 0x309c2d281e70d2e 0x1c1e2c1837b879e 0x16bc3058ae30929 0x150c5a6898d0b5a) (w 0x1bd406d86db069e 0x1c3c2518897086e 0xc0437785830e0e 0xdc420a830f061a)) (q (w 0xa5c005836b06ee 0x14921a7c2d905ae 0xa940c882ff170e 0x1cec120863704de) (w 0xdc41868311050a 0x36c36d86390016 0x1c3c251815d086e 0xddc1b8830f061a))) (q (q (w 0xa5c16a800b06d6 0x150e2518436892b 0x148428d82210b41 0x1c4e0ce86da8443) (w 0xa5c11081b50351 0x2c18683710c72 0x1b6a0dac7130622 0x6d60da8713833e)) (q (w 0xc04377837b0929 0x14942d082030b02 0x88429382d7036a 0xc341b88639052e) (w 0x2ab438583110016 0x2ab41a7870a836b 0x6d60da870d0a5e 0xdc40da844d0f9d)))) (q (q (q (w 0x6d6005836b06ee 0xaea14bc79b14e9 0x176445b434f8116 0x160437b86030a4a) (w 0x191c43186450e1a 0xc3c18683111152 0xdee2f781b50016 0x10dc06d82870611)) (q (w 0xa04385837b0906 0x2c187830d0bde 0x10e42044309836a 0x14bc110870c86f7) (w 0xdc418683110a4e 0x18e429780730016 0x1c3a039c3090fda 0xc0437784390e0e))) (q (q (w 0x10bc2d68d1314fa 0x190c2d8826d01b6 0x120c18685fb0e16 0xdac03985831152) (w 0x1c34005837706e2 0x10ba184c1b50bee 0x7a46564495888e 0x1bd44fa8cfa8e63)) (q (w 0x142c0ca83a30612 0x16b42d7860b119e 0xbc445486430e76 0x17dc385870d0b06) (w 0x1cc0da86ef0bf6 0x9b406d854280e7 0x1c4c29243098482 0x227455a85810e1a))))) (q (q (q (q (w 0xc2438580190dee 0x2c187830d0622 0xbc439d8073036a 0x1cc0da80148613) (w 0x96c39882588a87 0x250c30683ff0b16 0x120c322886b0c8e 0x1cec18086ef0a86)) (q (w 0x1c3c458890105e2 0xddc1b583710612 0x1c2a184c1b50016 0x14940c888cf04e6) (w 0x180c38685810bae 0x191445486470e76 0x218c37b85e105e2 0xc3c18683110906))) (q (q (w 0x6d403983090dea 0x6d403980150016 0x1ce25a8b44802b 0x6d600a84b50df1) (w 0x10dc139c0db01fd 0x90469f88788613 0x3dc38582f10e76 0x6d421b80db0dde)) (q (w 0x17cc005830f061a 0x95a00ac0150df2 0x6d64bc82af02f2 0x1022125c24b17c1) (w 0x1bd4187830b088a 0xdc400a8a850362 0x1fb4005837706d6 0xac44b64257889a)))) (q (q (q (w 0x1c2c68a817685e3 0xa5a2a1c6db04fe 0x9744d5862502ea 0x1c3e2c18bda852f) (w 0x5dc398c27f0e15 0xdc400a8a850db6 0x1f4c005837706d6 0x18144bc82970552)) (q (w 0x1bbc18885430df2 0x1bdc29d830b0602 0xdc400a8a85194e 0x1fb4005837706d6) (w 0x7ec07d4297889a 0x11343f6853b066a 0xdac1b88015150a 0x228a2a1c00b06ee))) (q (q (w 0x119c15582b31a1a 0x104455382ab88f6 0x1bcc13085611356 0xeb42a1870d19b6) (w 0xc2c18086ef0c0a 0x14ec0d886f5061e 0x545428ca70dee 0x2c1bb836b06e2)) (q (w 0x1cc22a1c44d0fda 0x1044553812110da 0x1bd418782611356 0x2a1465386f70362) (w 0xddc1b58371002a 0x336c379844d0fda 0x5a2398c00b0616 0x9bc10583311a02)))))) (q (q (q (q (q (w 0x3944398cd51296 0x181c125856d0e16 0x16c430185ad0b5e 0x1c3466d86f30e62) (w 0xc2c18086ef0622 0x329c37b853b061e 0xdac1b88015150a 0x11343f6800b06ee)) (q (w 0x92e36d85430df2 0x92c07d84b903b1 0x1b6c14b873b0a86 0xdc400a8a850a76) (w 0x1fb4005837706d6 0x333207dc257089a 0x5a41e583c51b9a 0x1c3429285810b4a))) (q (q (w 0xc3418086ef0622 0x15842f4873b0b76 0x6c437a85e50de6 0x1fb465386f70a76) (w 0xdc400a8a85089a 0x644005837706d6 0x2f543348ace83b3 0x1a8434781d9066a)) (q (w 0x310c137820b0d36 0xc0437780e50482 0x1bcc2b08caf036a 0x3ec2f4873b0bca) (w 0x1bdc29d81b10dea 0xdc400a8a85194e 0x1fb4005837706d6 0x32a43bf41d9889a)))) (q (q (q (w 0x19a418b87c318d6 0xcd452b8a7f09b6 0x1072125c561195e 0x152a12bc3e71952) (w 0x1c34389852104fe 0x6d40ec870b0496 0x17a42f2873b0de6 0xc0418880fb0b76)) (q (w 0x14ec0d886f5061a 0x545428ca70dee 0x2c1bb836b06e2 0x26aa00ac44d0fda) (w 0x8245ee40fb8562 0x187c2d285ab149a 0x92e24c8b5483b3 0x373a14bc5af0841))) (q (q (w 0x2f0446b43018c2a 0x1ea42c488928623 0x315c159862486d7 0xaac4d543718d42) (w 0x158430288e7186e 0xe7401f8a828557 0x11741e789311342 0x285a226c31b08d2)) (q (w 0x1f7a2a1c3d707b2 0x1322209c43f0826 0x28a2b6c3c908de 0x57c1dac0ad076a) (w 0x1bbe69a88788c3f 0x17dc28d83bd0859 0x30e2e880c28de7 0x1bd62fb83411329))))) (q (q (q (q (w 0x1bde1f784991641 0x2c6237cc5bb1129 0x384081470d879e 0x227c370471380c2) (w 0x1e5467787cb02ea 0x1cc616a88788dc3 0x9b23a9c2b104b9 0xf1423f475f9a6a)) (q (w 0x1d9e24c8b7688ff 0x1da62ed84df1859 0x116a3b6c4ad12cd 0x1d9c24c80b90b8a) (w 0x97237bc3ef0dee 0xc323bac1e503c6 0x30c23bbc0310176 0x1bdc069477f8946))) (q (q (w 0x10e42068b1116e6 0x132237bc3f50bca 0x108a3e1c46b01b2 0x1f4e0728c4d135e) (w 0x1f7e1ec83d7146d 0x10623f0c5891a61 0x106655b80f501de 0x1342432c00701a5)) (q (w 0x78c58148678946 0x26b20f1c565138e 0x24843d6487f8346 0x22de0878140912b) (w 0x218a466c10f146d 0x11640fb49578916 0x2e2a0fbc2a10bae 0x115c2eb42a18bca)))) (q (q (q (w 0x103405b80bb0862 0x137c2fb85e507de 0x454061845a8177 0xfbc2038967095a) (w 0x16840eb818c8187 0x33cc2928aff0bae 0x2d6c5aa834708ae 0x115e1b685f707de)) (q (w 0x103c0188b6f0ef1 0x2ec22b873b0652 0x115e26f85e507de 0x13d422cc53f0ef1) (w 0xfbc22b8b8a92b3 0x116437944578bca 0x137c1f784570682 0xef425a85a088af))) (q (q (w 0x109c290851b033a 0xef629f84df0bee 0x9441be8275146d 0x1474361804f19ce) (w 0x19c03085810caa 0xfe43cc835b10ea 0x1eac1e784e31b2a 0x2dbc0bf832f015e)) (q (w 0xd0406184f50abe 0x3bc1f785f7086e 0x1cec21c87a1077a 0x137c22b8c391b6e) (w 0x2be3bc853f0bca 0x30e07b85fb086d 0x9d603380610cb5 0xef607b8155027d))))))) (q (q (q (q (q (q (w 0x194a22bc32f1a35 0x18c08246f39586 0x10ec1f7842c80c7 0x54c0a049818bde) (w 0x26b65278acc932b 0x11b422d810f0e69 0x26be26384c90906 0x26d625684b3146d)) (q (w 0x356a4e5c0ef0e75 0x35624fbc5f3167a 0x281c3d84a178be6 0x288e2c5869e9433) (w 0x19124a2c3151289 0xe941ab45918b22 0x28d624683c30c82 0x130a008c1530021))) (q (q (w 0x224a52bc48d0786 0x22fc14686231332 0x284a4ccc60510c6 0x14fc61c4a1380da) (w 0x28d41674a7589be 0x2a9e6ca889494ff 0x21a41c98cf313f5 0x1d643eb887d14ca)) (q (w 0x34c2f088950f6a 0x36f46e247d795de 0x26342438aab891a 0xf3c30e87a70f32) (w 0x182c55588c4955b 0x2bc3d287e9155a 0xfe43d3879909c6 0x1ed41e784c90c3a)))) (q (q (q (w 0x228a555c7ab112a 0x78c68983cd1afe 0x1e920f1c58309b6 0x3d43cb81e314e6) (w 0x120c243848d04fe 0x1e6455587a3118a 0x1ed41f787ab0f4e 0x1f5c3d84a73912a)) (q (w 0x1f5e003800f14e6 0xecc326822911fd 0xe4403b83db10d2 0x29ce0af80ab0146) (w 0x29cc028804d086d 0x1cd438b823d00d6 0x132424184731686 0xfbc3d783cf118a))) (q (q (w 0x12e42f987590fae 0x17f422387ab154e 0x2812026c8950972 0x1c5c25a80f505d6) (w 0x2cc23ebc147029e 0x1ac3bc4a73868e 0xe3406981531b6a 0x10242068717072a)) (q (w 0x120c4da85bb15ba 0x3c07a842f0866 0x4ba555c3ef000e 0x1c5c0a9807905d2) (w 0x10bc24189b515ba 0x1de2556c73501ea 0x22b66c888ad14ea 0x4bc3d782a511e1))))) (q (q (q (q (w 0x1c00780d7155a 0x358403c81530236 0x1c5c1ef83ef0f3a 0x10bc4da848315ba) (w 0x15643d540d781ea 0x2b7438b821b0322 0x10bc53984830f4a 0x22b43bc80d701ea)) (q (w 0x35fc5fe870681af 0xf3c13f87970a22 0x1e9c3cc87ab0fd2 0xd1c3d2832f115a) (w 0x1284268421b8ef2 0x114e06684528ab3 0x2d5c54c80b70619 0x3d4539430d9302))) (q (q (w 0x23c607a89ca915b 0x1eaa089c11313d5 0xcbc1ab8981879e 0xc9447884331397) (w 0x1e8420583130b76 0x26d46ca83ef081a 0x27ae49087ad0946 0xc4c20689cb0c55)) (q (w 0x27ac3d08d9507de 0x26624e5c9210f5a 0x347a54cc4c50296 0x22741368271048e) (w 0x2ab654c8487171e 0x1c5a4e5c9cb0815 0xd5c03483c1164e 0x18ac189832f06b2)))) (q (q (q (w 0xfbc4e5840d0816 0x27ac49087ad1b2a 0x15c426d884a9397 0x1b643d285831282) (w 0x1bfc06e85f7113a 0x2ab421886d1171e 0x7bc2418487152a 0x1e9c3cc88e71532)) (q (w 0x1b661f783f9082a 0x1cd4229821b01ad 0x24843d689cb08e6 0x35c36c88be81af) (w 0x84c63682da81af 0x1af430286451126 0x86c22946d98da6 0x120c54c84730e6a))) (q (q (w 0x1e5c2fd84310866 0x272c1f787a701ae 0x24843d687a106fa 0x1cd4539845281af) (w 0x299c64d814b0f4a 0x272c1f7860501ae 0x12c6da40d78f42 0x272c2298aab02a6)) (q (w 0x120c46287aa8437 0x34c0a5800f1862 0x29c438b821b0e6a 0x2c44189838d072a) (w 0x35c3d785e10812 0x36541f787590f42 0xda44e589210f5a 0x34c007877e81af)))))) (q (q (q (q (q (w 0x46c1b487590066 0xcc37c84088067 0xce1f780d71396 0x35c5ff838d1af9) (w 0x221a069c0330e6a 0x2d341308ae30896 0x10543d387990f56 0x1e9426d84b906fa)) (q (w 0x1ebc30287a314e6 0xda406b82a101a6 0x1cd4229836d07de 0x114a019c9cb0066) (w 0xaac3d540d381ea 0x36543d3879901af 0x33743d787350f46 0xfbc1b482a101a6))) (q (q (w 0x272c01980b706da 0x1cd205bc9210f5a 0x1e8407f814b01a6 0x272c01980db016e) (w 0xd0c46e8a368067 0x26d407a842f16ce 0xcc4e583ef08a6 0x34e0078864816f)) (q (w 0x19c10dc9df0da9 0x1e6451b839b1ade 0x116a219c14b0f4e 0x10cc1dbc409076e) (w 0x16ec2e285fb0f2e 0xfbc3ac842f0862 0x36c08289f90066 0x34c39a814b01fe)))) (q (q (q (w 0xcc4da89cb016e 0x126424f8a36816f 0x1c5c3ef8c9e8867 0x1be607f81470292) (w 0x1a438b815b12fd 0x51c1a4829c8dff 0x10bc1dd86ff020a 0x28dc08d86f901b6)) (q (w 0x2dc3d084331396 0x35c3d7429d8066 0xa7437b87a31b86 0xfbc3d387990236) (w 0x1e8449087ad1b2a 0x10ba06bc033016e 0xa761ab832f01ea 0x10241898d7d0782))) (q (q (w 0x1cd42298b550b76 0x2dc3d0843301ae 0x1eb46ca89cb0066 0x4f2019c3ef1242) (w 0x21c50e805912a6 0x50a02cc15301ea 0x1c6c15d808b05ce 0x1d6421b85bb14ca)) (q (w 0x114c0a983ef0066 0x35e09880a2816f 0x23c403a8129047a 0x1642298153016e) (w 0x29c438b80598eb2 0xd5c197835d00b6 0x365421c87a10ef2 0x4c6019843b0f5a))))) (q (q (q (q (w 0x3fc6b78abf0435 0x4c439a814b13f2 0x19c19780c30f2e 0x1e9c3cc835d06ae) (w 0x10ec3d68d9507de 0x4c601984390f42 0x2a5c03389df1995 0x35bc08284c70ef2)) (q (w 0x1e9c3cc814b01fe 0x86e01984390f42 0x23405283af00b1 0x54c02d8d3d146e) (w 0x86c39a80690e2e 0x1cec1a18058814b 0x16c046813d0216 0x1c5c03a88f102a6))) (q (q (w 0x16f422d434980d2 0xd2451b810f14ca 0x4c418983ef014a 0x4f2052c21b0e6a) (w 0x3d40438343119a 0x54c052845300b2 0x1cd402d80690e2e 0x36bc39d40a58436)) (q (w 0x42c43d8a1d00ee 0x28dc046813d0286 0x10dc11e85c511ba 0x53c06d832f0e2e) (w 0x414080835b028e 0x36541f78759014a 0x10e43d0843b0f5a 0x1de410d87350066)))) (q (q (q (w 0xcc21c87a11302 0x4c60a78870814b 0x50c09f808d1199 0x1dc164812e8437) (w 0x52c39a821b10f6 0x296210dc759028e 0xe9462b4349952e 0xd14449835b0f56)) (q (w 0x1e5c25e84c108be 0x4430288bf0c4a 0xaec16487af0406 0x51c09782a5059a) (w 0x1e43ac87990206 0x10ce13a81048023 0x1e843d38799152e 0x2941be80330872))) (q (q (w 0x1bdc13a8a588def 0x52c08287a70f32 0x1bde01984390f42 0x1bdc07f80dd1995) (w 0x10e43d0814b0ef2 0x26ac3d546f78066 0x29942f087af0c0a 0x42c152873b064a)) (q (w 0x1e40a98129025e 0xd1c3d186f988a6 0xcc21d87ad015e 0x1bfe05286f70e6a) (w 0x4f40868d470ef1 0x14402581530146 0x1d6421486ff0696 0x1cd403c83690066))))))))) (q (q (q (q (q (q (q (q (w 0x300a214c0a50dee 0xf3c55a890103c6 0x1e9c3cc87ab0fd2 0xb540f1c8b10f4a) (w 0xdf407a80870286 0x1643bc46ff82a6 0x2dc06d801100b6 0x30c3cb86ff08a6)) (q (w 0x10e43d08d9507de 0x1cd4019843b0f5a 0x4621480a50dee 0x1e8c21b80f50df1) (w 0x10a400880af0bee 0x1eb41f786f70e6a 0x4605280330876 0x1c5c02cc14f1685))) (q (q (w 0xcc21c87a10022 0x29604380a88023 0xcc21c89810f41 0x277415d88bc816f) (w 0x4e417f4235846a 0x4e63ac8235025a 0x2d343d180af0f49 0xba43d786051356)) (q (w 0x1e43d58139054a 0x131c0a3814b0e6a 0x2b7438b89b5016e 0x1eb43d080110906) (w 0x46019843b0872 0x1cec051806d0ef1 0x4a415d810b0116 0xce2298759025e)))) (q (q (q (w 0x443d884390ab1 0x1d6411a8032816f 0x1e8400887b10fae 0x86a019c147016e) (w 0xcc03c807511e2 0x1e843eb8453096a 0x443d88147016e 0x53c38b814b0e6a)) (q (w 0xce0a380b70f42 0x1eac434875713f5 0x1ebc2f088830596 0x443d8875908e6) (w 0x115a05bc7350066 0x2ac209cc7170782 0x59409c421b8c2a 0x128444b84d1099a))) (q (q (w 0x443d885f30872 0x28da09cc8951b2a 0x24c462897b0736 0xb2e3d887a70f32) (w 0xca62f2832914c9 0x1eac00884150595 0xb2e09c87a10066 0x14c026c04d0ef1)) (q (w 0x132214c0110f62 0x2d54214843700ae 0x443d885f307de 0x23641d48a46809b) (w 0x16ac2d280690412 0xf3c2b088c506b6 0x36543d387990f56 0x1e8c09c87a10066))))) (q (q (q (q (w 0xcbc1a58895015e 0xb2c026830906d2 0x1ebc01985f307de 0x1e8400887b115de) (w 0x11bc22f84b50272 0x1e8405b8aef0f5e 0x13600887b10272 0x193414c822511a1)) (q (w 0xc343ad40578c1e 0x2be1f7843b1626 0x1b5205bc0f516c1 0x8942d0413984ea) (w 0x137c29f8b908597 0xbc1ca832a8613 0x1e8c2b08a0c861b 0xc6c2b08b008853))) (q (q (w 0x115e00e889e88a7 0xb7c09d4559820a 0x40209dc15313ba 0x16dc12d46f7927a) (w 0x89413b46f98802 0x8962fc81a3134a 0x1dc213bc0150df5 0xfd4475400b8016)) (q (w 0x1ccc23c86228df7 0xc0400946ff8f26 0x32c13b43018b2e 0xc3427e40c5818a) (w 0x1d5e4b384f48e37 0x1d6e3c989710e65 0x1e023b8cae70f21 0x1e7a3bfc7830362)))) (q (q (q (w 0x212e3ce87ad0362 0x205a3abc5e50ead 0x1da2432c80507c2 0x137c4b387570af2) (w 0x118c0cd45798a7a 0xa3444d419b87c6 0x16bc311862710e3 0x2e64626841f0416)) (q (w 0xa143c0488381ca 0x226e0b282ec912b 0x2c322bdc57b11e5 0x17cc0ed48bd8bca) (w 0x9b45da826e83b7 0x239c1c18ba8919b 0x84c44948eb99fa 0x4340a048f390c6))) (q (q (w 0x257e251895e9303 0x44a0b6c16d0eed 0x18545f3411384a2 0xa8e16f82a28eef) (w 0x29e2125c3f50495 0x12dc1df42df8bf6 0x7e61eb81f8877f 0x10624dac54f17e5)) (q (w 0x14c438744198bee 0xb8e17183bc8e1f 0xbba1dec54f10e1 0x54c4e142ef8016) (w 0x8d60af82348a9f 0x311a3f2cb250fc9 0x54c5c648718a62 0x7d62f281f49387)))))) (q (q (q (q (q (w 0xaaa016c0cf0059 0x14dc6d242ab8a6a 0x1b6652f86d88a6b 0x215a0ecca2103b1) (w 0x256c28e49cb8a76 0x9da4adc5f10c9e 0x43c08589eb801a 0xd9c247859093f7)) (q (w 0x234a506cc4f0e12 0x234e1578c6f03da 0x315c1b8847d11cd 0x1a6437183670c0a) (w 0x31bc1598c2e86e3 0x112c313447d91ce 0xf242ab46078c0e 0x18464a86648793))) (q (q (w 0x9b22abc10500ce 0x4b2371c28f051a 0x21ec15d8a1d80ee 0x12845aa4a4785ce) (w 0x31c5b54a598be6 0x29ce1ec8cc494bf 0x29e61f080250ff9 0x58426b89a903f1)) (q (w 0x2a662fd87be9353 0x134a539c3d714e5 0x203c0b08aab8946 0x203c4f48a7307c2) (w 0x10e44d44aad87c2 0x2cd24d4caad0ffa 0x10fc26b8a730c22 0x26a44078025107e)))) (q (q (q (w 0x26a60b08aad0ffa 0x10fc5e3819709a1 0xf843fe8a79107e 0x49c2784197901e) (w 0x2c3c0cb8c590826 0x1ff453c883f087e 0xcb20cbc80f07c2 0x49c46384f117a2)) (q (w 0x10fc0cb84d7019a 0xf843fe8a79107e 0x1ff441f8413101e 0x49e40783e114f2) (w 0x65e21e815710cd 0x128c0934413824e 0x342c41644f196ba 0x326457c82e70636))) (q (q (w 0x20f45cb88c10456 0x1c943b58b330abe 0x1ff4209883f1352 0x55c09384f10872) (w 0x104e1d18800824f 0x13c61d0839f1125 0x28b2392c2c11675 0x188c37181ef0ace)) (q (w 0x2de43c9476b8c4e 0x82c10985109003 0x26a624e84d0905b 0x2482516c95f0f91) (w 0x6c442d4a73850e 0x9fc3c94aad926e 0xda40038d189567 0x2ade26f8221155e))))) (q (q (q (q (w 0x1bce30a810f0de5 0x2b0e30a84af0c99 0xffc1f183e5187d 0xe241674acd8806) (w 0x2b4618d840315f6 0x13ae2b784eb18dd 0x131445f811d1331 0x1156245845f08aa)) (q (w 0x1eaa2b7c48b11e5 0xce026803311f6 0x1a7413a8c8506b5 0x1361f687030e0a) (w 0x100c2368b330e69 0x30a21f6c55f0636 0xcc4536425784ae 0x2666192840a8e0b))) (q (q (w 0x194a536c38f09f1 0x319a2cfc59f11fe 0x15c638083670ae2 0x181447383bd0c4d) (w 0xf3c2398b18877b 0x130c1c186228e03 0x8d4051438388de 0x60c2a44adb8eb2)) (q (w 0x66a56fc4f509fa 0xb641de88a3023a 0x224c43184c30742 0x1e9c2628383068a) (w 0x11ac47381ef0f32 0x33843cb860510c2 0x1e9c4f78b8e823b 0x11ac47381ef0f32)))) (q (q (q (w 0x33843cb860510c2 0x47608e848d090e 0x137c28d8ad309e9 0x66e2c087e90bee) (w 0x300c32185af1289 0x1e6427185df0336 0x1ebc45880110f3a 0x1e721d0c7ab079e)) (q (w 0x10456649ef87fe 0x27bc2db826b04da 0x4452b879d0f4e 0x27be67087970f42) (w 0xc5435289bb1341 0x79c63f89b50d2e 0x121c31f8c2710ea 0x295c1e784c90986))) (q (q (w 0x1eb43cc87a70f56 0x1e5c16c82d71242 0x36543d0811d19c2 0x1eb4008879d13de) (w 0x121c62b411d9242 0x11341f687ae9377 0x1eac3d38799082a 0x1e8408e846b154e)) (q (w 0x14041f6c0110f3a 0x113649087a30a8a 0x21d416c81e71369 0x1fa40f1888f1afe) (w 0x138c29f87a513df 0x11ac5538469089a 0x1e5c3bc811d0f3a 0x24843d6801119c2))))))) (q (q (q (q (q (q (w 0x11363d087ab079e 0x33843cb850113dd 0x1eac1e789210f5a 0x66c0f38c2693df) (w 0x1eac1e7855f136a 0xb5c3d785df09c6 0x2b4e670879705b2 0x146c2ba8341146d)) (q (w 0x2b4c43a85810336 0x177c3d583cf13d2 0x1e9426f85f70f5e 0x24843d684e313de) (w 0x5b40a3812a8337 0x1bec4d7811116de 0xb04309831307ea 0x6740278357146e))) (q (q (w 0x146c28e832f0682 0xe8460185750b02 0x137c184819b1202 0x27bc3d285f714ea) (w 0x1e643ac84e30bbe 0x2a9c3d7845d08d2 0x1e74235846d0e6a 0xf3c0088779023a)) (q (w 0x13e22687a10f56 0x78c48085011505 0x24843d687990f4e 0x4463d58ce10f2e) (w 0xb5c16c870707d9 0x24c44d0803f0222 0xf3c02787a304fa 0x11a422e8aa70f56)))) (q (q (q (w 0x1054008879d023a 0x33843cb87990f4e 0x258c637404f8f42 0xeb41c18c57171e) (w 0x218c22a82d705b2 0x1e9c3d58d95079e 0x1e5c302848b0f32 0x1ebc49087ad19c2)) (q (w 0x1e84027879f0f6a 0x3722027c9210f5a 0x33843cb848901ca 0x8b42d441118f42) (w 0xb7444181c30982 0x14bc284814f0296 0x1a4c35e8bb501fe 0xe0c34c86d30d46))) (q (q (w 0x82c02285af07ce 0x2e045cc8423083e 0x44402787990f4e 0x33843cb87a101ca) (w 0x1eb420a87b50f5e 0x12f443640459242 0x1146708797023b 0x14bc466412b8f42)) (q (w 0x18a435d81d9086a 0x9bc1058c4105ba 0x16bc3048873173e 0x13240a5876b0b62) (w 0x44402787990f4e 0x1ebc670879701ca 0x24843d684150f6a 0x4ac3d08045090a))))) (q (q (q (q (w 0x1163d587a1079e 0x2862088c6570e75 0x4ae022879f009e 0x284c088c8f10221) (w 0x1c5c39a82eb047a 0x53c0a587d70782 0x2a7c25a84c3028e 0x1e7409587af08d6)) (q (w 0x1ec43bc87a10066 0x5b6022879f009e 0x1e7409589290f5d 0x1143cf87a10066) (w 0x18a46ca81d88337 0x4ac3d7846b0c46 0x1143cf80330f3a 0x12fc0a589210f5a))) (q (q (w 0x7663d0816d0336 0x120c02281110f3d 0x254c096411182da 0x2b6c04582bb0402) (w 0x444036818300ea 0x7642af85610f46 0x52c3eb873505d6 0x1c5c11e819b028e)) (q (w 0x1ec43bc8759123a 0x4ac3d7846b009e 0x1143cf80330f3a 0x2592019c7ab0f42) (w 0x1164988afb065e 0x692027c1ff137d 0x1e5c49087ad1b22 0xd72088c7a519c2)))) (q (q (q (w 0x574269412b80ce 0x66e4ef810082db 0x2b340d2c0e11a39 0x78e446803283b3) (w 0x1e5c0728d3916d1 0x1ec4019879f19c2 0xd9c34a88cc83ff 0xf9c32785811292)) (q (w 0x107c16a83370662 0x1e9c5cc842310ee 0x3943d589d50f32 0x32fa160cce10f2e) (w 0x16640ef894903c2 0x193432786170b02 0x1e643d3875905aa 0xcc25c8ce10f2e))) (q (q (w 0x31a20f0c5f10f56 0x16942d58beb03ca 0x2ff41238c570c4a 0x1e9c0f0827104da) (w 0x3944ea83c10f32 0x44428085f10582 0x132c67087970f56 0x78c0198d9503fe)) (q (w 0x24843d687b50f5e 0x377a0f0c7b10f3e 0x29242db883100ce 0x1ea42108bd306b6) (w 0xa2a138c0e50662 0x300417f86170ce2 0xc4c4ac430985d6 0x1e8c57c85e509be)))))) (q (q (q (q (q (w 0x1f7c130855f0e2e 0x784224844b1952 0x17c44ea82c104e2 0xf0426581110a02) (w 0x78c6ca80e503fe 0x1ed40d887af0f3a 0x24843d687990f3e 0x1eac0198ce10f2e)) (q (w 0x5fc4ed41118f62 0xcc250875909f2 0x7863d881110be6 0xfd45a78b531551) (w 0xd5c51b832f0c2a 0x157c0f08313071a 0x27942c085990b4a 0x1de426f853f12b6))) (q (q (w 0x1eac3d885f30942 0x1eb46ca8ce10f2e 0xf0401981111242 0x134421c879d0852) (w 0x36543d884a11a72 0x1eb43d580330222 0x1a408041e19242 0x1f7c1eb821a83c7)) (q (w 0x12840f081e30e2e 0x1ec408885f30066 0x78e1b9821a83c3 0x12840f08d3909a5) (w 0x7863d880330222 0x1ebc3d88a070221 0xbac3d841e183c2 0x1f7c028809683ff)))) (q (q (q (w 0x55c58f84d30286 0x173c30a84370772 0x12840ff864d0c9e 0x1ec408885f30066) (w 0xca04bc1e101b6 0xa9418441ff82ae 0x24843ac8479125e 0x76c3ce87350be6)) (q (w 0xcc04b87b101b6 0x25e67081e10222 0x44404b8a070f5d 0x57401940978f62) (w 0x79c2b94097812e 0xf142c485a50b52 0x11944ef8c3f0dfa 0x10041ff8385063a))) (q (q (w 0x44606e80e115f6 0x1fa432182690a19 0x16cc21b85f70f4a 0x128c08885af07be) (w 0x1eac01987990f4e 0x25c3da80110f3a 0x1ebc6ca8ce10f2e 0x44606d89210f5a)) (q (w 0x1a4c33282491199 0x119423b86d306ce 0x7862c18589159a 0x16a410dc1e7144d) (w 0x262c1e082718b4a 0xb5416c82ff139e 0x8f40f08c0b1afe 0x19c03081470ef2))))) (q (q (q (q (w 0x40407f871700b6 0x1e9c3ac81111bba 0x443ce87ab0f32 0x33843cb80970f6a) (w 0x24843d687af1b2a 0x1de42fb8d9c8223 0xf042d285810fd2 0x16fc2af84a309a6)) (q (w 0x1cd40ff82e91666 0x1ebc3da8d950222 0x24843d680970066 0x14fc21441118f56) (w 0x27443d141e18f56 0x1eac3bc845303c2 0x1e742fb85810222 0x78655380970022))) (q (q (w 0x7fe2c0845901a9 0x644160cc5d1899 0x7843cf80e503fe 0x7fe04b8ce10f2e) (w 0x252a160c0e50581 0x16cc2d584ef069a 0x28ac27588d903d2 0x158451480e50dc6)) (q (w 0x25c3d387990556 0x1eb467087970f56 0x4440ff87a31242 0x1e7c3d580970b16) (w 0x24843d68d9503c2 0x7fe22987aa83c3 0x14fc110839b0b25 0x7fc3d184df0ef2)))) (q (q (q (w 0xfe40d8884b0bee 0x18e425c87990f4e 0x224c01986051292 0x44404b87ab154e) (w 0x7fe49087ad03c2 0x3024248856908f9 0x1e74008879f181a 0xb6444981ff0557)) (q (w 0x2a9c44e894905ae 0x1e5c3cc87a703c2 0x1eac01984b919c2 0x78604b81110c0a) (w 0x12e43cc87a70555 0x18144a481ff8066 0x224c44e82d905ae 0x25c3f487ab1b22))) (q (q (w 0x24843d68ce10f2e 0x40404d80fe8557 0x9a434b86a5045a 0x30dc3d485110ad2) (w 0x6c458288870826 0xb5c16c88930556 0x1fa46c8889d1292 0x1e643d381e10f4a)) (q (w 0xcc25c8ce10f2e 0x181449087ad0f56 0x1e7a088c0970222 0x1e5c088832f1402) (w 0x1e9c2c941e199c2 0x162401984b90f32 0x23ac20a88630f56 0xcbc04b80110f3a)))))))) (q (q (q (q (q (w 0x27c20f0c1e10222 0x1e9c2b48c571a62 0x25c2c4858b0f32 0x5442ab42ab8f56) (w 0x19fc0f288c105d3 0x239c1b388a308f2 0x1e9c1558c6f18ce 0x16242c584b90f32)) (q (w 0xcc3d58ce10f2e 0x25c49087ad11d6 0x1e7a155c111065e 0x1e741b8801118a2) (w 0x1e643d388eb0556 0x44419780330972 0x1eac04b85890b16 0x1e5c0f0863f05ae))) (q (q (w 0x1eb46ca809719c2 0x7fc44941e19242 0x224a0ffc0970f56 0xb5c16c81ff160a) (w 0x2a9c3028949113a 0x1eac04b8ce10f2e 0x1a9424b42ab83c2 0x1ea41ad85690d2e)) (q (w 0xaac44384f1186e 0xb6444981ff0362 0x78444e894905ae 0x1e5c3cc87a70c0a) (w 0x25c01984b919c2 0xcbc3d589210f5a 0x22ca0f0caa70222 0x2dbc3ef81831aee)))) (q (q (q (w 0x9f43bc87170bbe 0xd6c1ab80690626 0x128c0ae84d30782 0x1e740888347065e) (w 0x25c55387b50022 0x1ebc01989210f5a 0xb3c200401183c2 0x16945fe821a83c3)) (q (w 0x2642888d7f111e 0x1eac67087970f4e 0x25c3f487a5065e 0x24843d680111b22) (w 0x346a04cc1110782 0xcbc04c87170782 0x1eb40088d910222 0x120c0b640999242))) (q (q (w 0x26428585ad131a 0x443d287e91b22 0x1eac04b8111065e 0x4649087ad0066) (w 0x42019c3bb1901 0xb1c0084097850a 0x4461c2842a8133 0x19320ffc6370021)) (q (w 0x337a10dc5f10c2a 0x4ea13ec2bb046a 0x2b8415d40a18142 0x228a092c153024a) (w 0x33fc54042ab8222 0x218c32183a91146 0xc2617382ba858f 0xd364358af1171d))))) (w 0x277411d887b1301 0xeee4d3898c8743 0xfb640c8aad100d 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,25994340335139282386731012),(5,163),(6,119860593524869),(8,1474612),(9,119860593524871),(10,80273342496881),(11,119860593524883),(12,16980385975),(18,139102516093015),(21,846764701413228677),(22,604183655802143359661023428765),(25,15436669071),(27,1499188),(29,3911124121526622322720),(34,609133602644171260937963741264),(35,963870385950048393),(36,9076843046387410083975),(38,171520924371703915136817448353763143565330),(39,130302598029444),(43,9408979023553902657698),(44,794641),(47,508963937195270151),(49,2147622917),(56,139102583947432),(57,140204511797463),(64,9335034403677772824780),(65,139103724535895),(71,1139538264443338925),(73,140202431127709),(75,1384500),(76,16980090932),(80,6530877071554545590413),(82,7674638256168252833927),(83,62870636630557474967060496),(87,1121518367436087458),(91,9076798001593970188423),(93,69823915677937673894011027),(94,1139536064345866327),(96,100067639189659),(97,999917328870719671),(98,99516339626118),(100,1148557007495028789),(104,7859209291242790887558),(105,98966516703367),(106,1071984270166769830),(107,53198639719288235845845128),(108,68725181653069),(115,68726725288027),(118,117110270566547),(125,4612235519711112503325),(131,1139534415480692820),(136,68727664648261),(137,118210050556051),(142,436901396899094583),(143,959370085461631123),(145,1035947775090065607),(146,57430950030624209373372557),(147,1139537164662710374),(149,57179973910533),(152,6509740049),(156,32039854985043497655091209),(157,6530877071554545590414),(162,1121527164602982497),(166,77078356012262757340348496),(179,32040223829836485148057604),(180,1324114368627269638),(181,218259904036963),(182,15101313232),(183,170159961016954809447304348015367813546030),(184,563017031214661709),(185,76171071113074838309150842),(187,56080931938357),(190,1315106069726666756),(197,810742502202318980),(198,837769598330101906),(199,1026919682362613892),(203,136904298913949),(204,14351972260597132320786),(205,1787965339640856580),(210,450567),(212,819750800968704134),(213,131404995559591),(216,8120885333),(218,563012082606710829),(219,604186074354943536044875022504),(224,486445941139087365),(229,1806001728584532012),(231,6174711885),(233,68725987065885),(234,118209782366374),(236,477432143741042743),(237,1148541614467752086),(238,572019281995743291),(239,102266259734690),(240,32039670517602760693694468),(241,1148553160346550491),(245,140204511600855),(248,604186074354943536044875063464),(250,4787215711311954991283090314657960),(251,628949711360505988119847649435),(252,76472860107361394892087380),(253,4685941425714160517175),(254,572019281996005463),(255,12080087095),(262,30239925592079),(264,574473998380395573308752715798),(269,1148544913472446654),(270,67707446749699107198189704),(272,76775866388575340004491462),(273,67102983767830900373586054),(274,70126220964835477874401430),(282,797226205023707276),(293,9076811514592278274183),(294,118209647976595),(295,1787965339641053188),(297,139654017630414),(299,170159130188563171226741929090170740588548),(303,549700692219197857197966205078),(304,563017031214735452),(307,21104030014093391959391525982865735735),(312,279807698249713506401535770640),(313,1237024),(314,218257487446025),(315,9798992004),(317,68727060734029),(318,57127722442533372173582472),(321,986391683225854100),(331,67625804152854),(332,9335178535357113548962),(334,67103352950399905621999684),(335,139654017376430),(336,8449590689239293116622),(337,139100771729555),(341,20771662150581448055358514477337526316),(342,38085074311364760614322205),(348,103915996954786),(349,103915527094429),(351,1139510223205400738),(352,572018181410316326),(353,8301953676907440742550),(355,1416267481563093019559529686223381894827294764),(357,139654017433791),(359,32039670540121858879045636),(367,968378385771675814),(369,999917327058444442),(372,123623290812564141617938448),(374,8302007728900203085969),(375,1148539962314195094),(376,68725651185693),(384,42374132442593672772134381995492262023),(385,1010193228048634083570570797104),(386,8781582528674029494438),(388,105016045355165),(389,887298196832829572),(390,14228693133),(391,950348591616016516),(392,76171329691790631067328708),(396,74357719601440902302318798),(400,11953940565911115702276),(404,1031442526463230085),(405,116561924366468),(406,125358017388676),(414,495453140528324615),(415,12027736550504854511622),(418,69825297080375),(420,980486898419940576772554489885),(421,126457663250566),(422,21103786607842453527155179008228253740),(423,851269400552153231),(425,8560329651540653170743),(435,15053020595190753755202),(437,4686036006805034360880),(439,1031443076219117701),(440,1416267480067650652310865052586768851905495086),(442,4685932413567103328260),(443,986377388634980484),(444,139646433435753),(445,9003024536098215444676),(449,563017030140936269),(453,237585),(462,508966138500735047),(464,67101913865685123478986894),(467,38387453479846891496267846),(469,16980590773),(470,69826572378191),(472,62568921720526574835605640),(474,7637744768020833730696),(475,340322912878047118435229522254512094617734),(477,4685981958661636603974),(478,38388006873148707509223452),(479,9408807865323961450646),(483,9003056068993060839629),(484,53332018831392),(486,4169459613798752854093),(488,468427692258238472),(490,1067478469704138912),(496,16979255381),(500,6308945939),(502,138552828133500),(505,76473007681314534593249460),(510,7268863929742976516229),(517,118761551593620),(521,69827377619015),(524,8523395679932774629508),(530,1026920776303419446),(535,999917878962077846),(537,218257487560722),(544,8523404687681584226503),(553,563012082808430677),(555,30240126607365),(574,172884213774033588250157791994859550687277),(575,2515298597341762042045660530229276),(576,2515281262251981731506388558430236),(586,74961665957369359715844246),(594,9408956494009484279928),(618,123709756735703),(622,213861857525859),(624,15436906723),(629,4686036001857030864941),(630,73753035317191155404906702),(632,69827377635407),(633,508960089374457885),(636,1062977070777794724),(639,30225580658762184805892100),(647,85770027999260),(651,1823994135116398598),(652,9408839394919399743638),(655,7564052382712339865754),(657,123314344747336099095494722),(661,77078356012292993037557815),(666,8275537589216073184806884866637890),(673,9371959419221404950654),(678,554003234286264358),(679,67102135271651103778979985),(683,224854557515808),(684,30240126795781),(685,4169432579004298559535),(686,563012082607071317),(693,279806488954918483400961171522),(694,68725986926624),(695,572025878663061551),(696,67793163363561775000773786327532978220),(700,41376907172466382389112919395623305348),(701,16980222125),(702,1139545411805610156),(703,138554371571884),(712,110621398517234025747955790),(713,262472306053440099686055247938),(714,9335097462319832735908),(718,17046528094),(719,5172623584951930275257692554887330),(720,139654017433774),(721,140202833797333),(740,16711942240),(771,68725852823612),(781,68010120926460533521105029),(783,7637744766371566289032),(789,1103503968993730758),(791,1139548160517759164),(793,16980476092),(795,4026982453),(797,1000293939306824141793743487026),(804,941318850158116972),(807,140203706269886),(808,1135032458745126981),(810,1751936540138848260),(811,8191210140627708854419),(812,1769950938648330244),(813,1787965337157812228),(814,12684025909),(815,1751958533056086060),(816,3285263),(817,1823994134176776196),(818,1842008532686258180),(819,486445941139333188),(820,57181383213061),(821,3186967),(822,3252503),(823,307042076661112988414421516332),(824,102266461036706),(826,3318043),(827,3350811),(830,3318049),(831,3350817),(833,3219749),(834,3252517),(836,3350821),(837,3186983),(839,3252519),(840,140204713124076),(842,3350823),(843,1769972931565568044),(845,1783483730447679532),(846,14499618272979467206722),(847,1819512527466643500),(848,1842030525603495980),(852,3285297),(854,3350833),(857,563009883046584356),(858,34088551882759),(860,17114603728),(863,3350847),(864,468429893093924934),(866,3252549),(868,3187015),(870,3252551),(872,14794766178158820032578),(873,14942340130748496445506),(874,14610298737421724516418),(875,14647120165776485146642),(876,2576175533086661015109635825705014),(877,92368775725188),(878,224307217989731),(879,216060880781411),(880,17047003262),(881,33539064520726),(882,68725651497020),(886,3318111),(887,311992928684886121060193632278),(889,631423777459952433325743014045),(890,8523409190731657134287),(891,11275468822),(892,46733808017444),(893,76473634987712128990503090),(895,9297915703657107390549),(896,68727060832285),(898,468427693399597064),(901,819735405523927094),(902,62128917282845),(903,572019281996038231),(905,3691249671),(909,73753182891143744275644557),(914,76473782525628771802038429),(915,2150170653798360943369593620054020),(920,105007051874326),(924,1491011),(932,468430992672546863),(937,68723033800733),(939,71335183677961896652873934),(941,1134999475543515186),(943,38085074302354262623354902),(944,105015575674934),(947,9076811514592278274198),(948,1121523316177797284),(949,1393962651480716968004247238120805484133056534),(950,8449613206687674122437),(951,6174711813),(952,16644374633),(954,3557171245),(955,140202833830071),(959,117661972627577),(966,4169432579004164341805),(973,9003042556542897651821),(980,508963938873499696),(985,1130522268155822230),(993,563003285440143392),(999,1117012568181407864),(1001,74357498236005660521848887),(1004,1135032458007085123),(1005,1139548161054638284),(1008,172884213875458018691234231915361341915180),(1009,69825968529475),(1010,1787980734951243780),(1014,1116972980930379896),(1016,1144039658134085701),(1018,76471494886121419626586166),(1024,756672915240050772),(1033,68725584339004),(1041,1315106070867517444),(1046,468430990793498671),(1053,1765480327390117934),(1059,7181500513),(1063,9335178535360132456498),(1065,76473561164686140237529182),(1072,563017030140862524),(1073,69827377741886),(1074,1139547059529613432),(1075,123709555400864),(1076,140200551743650),(1078,5838921760),(1079,876598),(1080,572019281995948054),(1081,67624126308374),(1082,544997684701659216),(1083,51682885394454),(1084,34088551882774),(1085,12819202210),(1086,140204713017557),(1087,8781690611216795689105),(1088,9408839395470833500310),(1090,136350247354464),(1091,262472306053458114634320543810),(1092,17114833077),(1093,1121531562716569813),(1094,17114603736),(1096,12818825270),(1097,69827377872990),(1098,14228562004),(1099,9076811516241478590662),(1100,140202833264782),(1101,1013428677844263057),(1102,69827377872958),(1103,3691421732),(1104,4686017992406457778224),(1105,262470492037476332793191841836),(1106,139102516584605),(1107,9335151482972084224162),(1108,572019281996005438),(1109,1139529467276443796),(1110,1040450275608510599),(1111,227806962269875444903082770436),(1112,69825498669118),(1113,1139534415481462938),(1114,46733808074805),(1115,8191340761509778399374),(1116,572025878662783005),(1117,53198639728292136364343429),(1118,75566940564456010818404530),(1119,69827377725500),(1120,544997684566949905),(1121,562979093835186205),(1122,62128917299232),(1123,1139529467276329148),(1124,9076811516241478590614),(1125,2271904730338006202848682145497134),(1126,10847144912743133528070),(1127,34088551882790),(1128,1148557009711120606),(1129,572025875844210733),(1130,68725986992196),(1131,76171329691790631067287748),(1133,572010484829143110),(1134,1126021967331868829),(1135,8560320698775009263749),(1136,468430989786751023),(1137,572019281391902782),(1138,130300651741276),(1139,69827377856604),(1140,62128917299292),(1141,572025879132741702),(1142,53332018872349),(1143,262149),(1145,69827377741871),(1146,117661570228358),(1147,16711598134),(1148,16711860310),(1149,62128917282848),(1150,572010484829044791),(1151,1148555905367113890),(1153,819747497467109446),(1154,103364830945329),(1155,30240126844950),(1156,32040297616812779986280454),(1157,16711843924),(1158,6778749013),(1159,68726255525973),(1160,9187541525778134745284),(1161,999903581418209422),(1162,17047691390),(1163,9408961004756541432034),(1164,50583239565348),(1165,508963388580823108),(1166,62128917282833),(1167,16711975012),(1169,92365487046688),(1170,11275083857),(1171,66528037576771),(1172,563012082338537504),(1173,68726725247061),(1174,37783101313563761207640132),(1176,508962288934977606),(1177,140202431103133),(1178,73753035317191154129543332),(1179,16913473660),(1180,9261373541367915528358),(1181,1103486374928408733),(1182,11275468809),(1183,11275468832),(1184,314470321470415540720478142508),(1185,69825297104947),(1186,53332018872397),(1187,436900846605959197),(1188,4612235519711716900941),(1189,47834259308599),(1190,57180980633668),(1191,68725987008597),(1192,572025879736918108),(1194,47833453879334),(1195,572025878663061566),(1198,6715317457704702353462),(1199,123709488275639),(1200,103364630315148),(1203,1031444175731146949),(1204,62870636653085369849487502),(1205,68725651243059),(1206,68725651243061),(1207,1026913082406740077),(1208,68723033915421),(1209,68723168157725),(1210,819724409735921716),(1211,1144031964371361887),(1212,563017031214342189),(1213,311992929939422362203222278210),(1214,563003285440167968),(1215,8302007728900203405472),(1216,8191210155471317213326),(1217,68725315903517),(1218,495453140528291910),(1219,4058752127208035762198),(1220,508963937195270152),(1222,572024230469492830),(1223,68725181661213),(1224,1121523316177813670),(1225,5839167510),(1226,8191210138978240045198),(1227,9076811514592278274246),(1228,972894631258914949),(1229,1148555360443572414),(1230,9003042556540749717573),(1231,9261305965378909757502),(1232,508963939007627272),(1233,144297005587169337887797071298041693143044),(1234,8781695141208258961583),(1236,123709756735648),(1237,563017031214735420),(1238,3837386691972967055367),(1240,56631157776406),(1241,1035944471051493460),(1242,37480722248663321169739820),(1243,125355600846953),(1244,508963937061052424),(1245,21104030014093391627327606410210394158),(1246,9335065929974206136480),(1248,495453140528324646),(1249,64080005122493576140341332),(1250,495453140528439334),(1251,4686017992406793510960),(1252,53332018757661),(1253,138546787590249),(1254,6494006103054195196039),(1255,139100905914530),(1257,9335101965918990434517),(1259,9261364533069014925476),(1260,1148557009710989502),(1262,102266460979345),(1263,1787965339640979460),(1264,66527634972742),(1265,572019281996030039),(1266,9408884439714182652111),(1267,62129588469808),(1268,139102919516317),(1269,981897982155833478),(1270,1116994974048518160),(1272,6174761045),(1273,73752887693691821793837204),(1274,4161200147),(1275,9408979014206107541666),(1276,572010485097168925),(1277,927853683961716870),(1278,50583239434245),(1279,4501460462632102674469),(1280,47833453936695),(1281,74962477623119650682880150),(1282,8191210140627239051399),(1283,17114833111),(1284,14228578388),(1285,74961370777932934717407352),(1286,8275537588913694137928542201675842),(1287,572019281996062790),(1288,34155991781788153232621605),(1290,69822679752751),(1291,77078356178959722744570018),(1293,140200350449821),(1294,6936754982421794078865),(1295,508960089911697440),(1296,62129588469840),(1297,122106193763040056773656620),(1298,4685981960860727042128),(1299,3910970979345934680080),(1300,572025879736918076),(1301,32038784983802034472189980),(1302,9298172441277567565878),(1303,4649056922774018572332),(1304,1013430327178821792),(1305,65289853518024662282641556),(1306,4686022491057880162372),(1308,68725651243067),(1309,436899746557763616),(1310,1117010915222388856),(1311,69827176046639),(1312,69825296998447),(1313,109408386940936),(1314,140204712902839),(1315,7047385907268150313105),(1316,30239858483222),(1317,549493036112388155),(1318,68725651152941),(1319,468430992672219143),(1320,9408979014756333183182),(1321,468430992672809039),(1322,1135029716073300092),(1323,69825498677327),(1324,9408852906269715611783),(1325,7305658333200229924999),(1326,14227767350),(1327,1098997070629675155),(1328,9408307908583805730871),(1329,3837377684776262672452),(1330,1098996520874180756),(1331,572024229395554336),(1332,37480611392548597035008028),(1333,4612172464368527114300),(1334,8560320689428623818916),(1335,108312969494662),(1336,57181114761233),(1337,2039860),(1339,968391031027835037),(1340,1139537157682937943),(1341,58830852235332),(1342,69826370846779),(1343,172883715272965398241291953656438368288772),(1344,2271899778577775274351287710793772),(1346,981902380337037398),(1347,9076798001594171441302),(1348,68725584339012),(1349,76473561164678446676459677),(1350,17114710238),(1351,1013428677307007121),(1352,999917878961684551),(1353,15033172022),(1354,122408425186410819356295234),(1355,119688342092277903713206338),(1356,1112515566226948150),(1357,4612194982366664065072),(1358,123159329734855),(1360,53332622442513),(1361,609133602644441471966393925640),(1362,9297978721614351212598),(1365,123709488234656),(1366,138546787311701),(1367,609136625549358428175966994566),(1368,9408965512754081022158),(1369,16912932988),(1370,572025879736934462),(1371,345768760463617651092488225789672057913512),(1372,7674638264415596716172),(1373,6493974569610130817159),(1374,139654017458350),(1375,468427692862636064),(1376,9334759628568320082000),(1377,140204243116222),(1378,130307430326404),(1379,98531291680774055686422596),(1380,161085299392611),(1381,468430992672677956),(1382,477432143741042694),(1383,17614360195764928077450771906454241284),(1384,32947139749152568278827012),(1386,10847149425139122552871),(1387,7674638256168252850309),(1388,131407076188294),(1390,6510329873),(1391,614092012668444265344075858053),(1393,62129319985231),(1394,139100905865244),(1395,11275280489),(1396,100616589467780),(1397,9076770979996407218326),(1398,609138438975003871658447847592),(1399,140204712829085),(1400,572019281391935567),(1401,262471701406067351385574752260),(1402,10810269458237556883522),(1403,1148557009912316094),(1404,62129386848273),(1405,6778691666),(1406,62129386864657),(1408,486445941139349572),(1410,6376087637),(1411,69827377520690),(1412,696387),(1413,15436415081),(1416,1098997070630109317),(1417,1121515068766961797),(1418,1062977070777794597),(1419,6509797398),(1421,549493036112338997),(1422,508967238012108817),(1425,12684009522),(1427,1013431976446263441),(1429,8301967182757513920662),(1430,5839020054),(1431,1148548761964372158),(1433,16980476061),(1434,139104999874717),(1435,140203706294462),(1436,110621398472192531379150926),(1437,1139548160517644476),(1438,1148557008569884834),(1439,7859069666459330330756),(1440,9076811512942943682583),(1441,262161),(1442,140204511797470),(1443,1736771),(1444,136904701681880),(1445,8191250689517230932103),(1446,572025879736934494),(1448,123709957996701),(1450,9076798002144061571207),(1452,9076838537839242788999),(1454,123709958062237),(1455,62128917299217),(1457,10469425180),(1458,1148557008301646014),(1459,1130525566757953671),(1462,8301958157414907936913),(1464,140201759989950),(1465,810733704968315012),(1466,83016819294246),(1467,9076798003793396162710),(1469,139103723774005),(1470,14698553488),(1471,67),(1472,423386197419933718),(1473,311992929939435873002104389698),(1474,15053034108739421585474),(1476,47834460635158),(1479,2576128490155799620174094440783916),(1481,4612235519711314026566),(1482,3837359668177857462295),(1483,15436030057),(1485,563000534513369133),(1486,16040902799),(1488,122601385639958),(1489,55528894382085),(1490,9335097462319832539309),(1491,1148557008704086178),(1493,631406847849362325410199158806),(1494,73753035317191154599231637),(1495,495453140528062471),(1496,1004372544080191591),(1497,572025879535558743),(1498,1324114369768120326),(1499,1946296328),(1500,549493036716564530),(1501,4990064567963310287404147288637574),(1502,136349106503689),(1503,1076422440597127248),(1505,15906668685),(1506,1130537661184376980),(1507,123709555335328),(1508,140204713033911),(1509,563003285440004149),(1510,98229908794118235862171714),(1511,73753182904656193365115084),(1512,139101979844796),(1513,5839044627),(1514,6912925715),(1515,139103590523068),(1516,33539064520742),(1517,495453140528414807),(1519,1139528367697477686),(1521,6644531285),(1522,59380540940373),(1524,62129185644621),(1526,15301812329),(1527,1148555359436914863),(1528,180229),(1530,563003286044188752),(1531,309519165997522238921358417926),(1532,9408852905719624155286),(1533,53332421533776),(1534,508963937866604583),(1535,1139534415213011140),(1537,20605326119329653072614739004164243522),(1538,14757823148216879308818),(1539,1040455223477985427),(1540,69826371084375),(1542,2576128491667288936085707345477676),(1543,544991085618315332),(1544,4027015221),(1545,1013429776952729733),(1546,116557896908809),(1547,116556353577044),(1548,147019596890410258641206522568857549652012),(1549,30830043577577798159613956),(1550,387345855864545312),(1552,4685981960860726591535),(1553,136347495702609),(1554,32038674285319895036256262),(1555,508967238012510256),(1557,572013781216305199),(1559,2150173130585465956269840052797468),(1560,549710667369995814319500083332),(1561,130304879992992),(1562,21104029996757394931255398484823957557),(1563,4686022496006420889679),(1565,119687567288493311217205314),(1566,68725181423645),(1567,32039855016569794759639046),(1568,37783470270965980770877486),(1569,47832917008437),(1570,508967238012370989),(1571,4685981958661636546582),(1572,114905944981512),(1573,9076870068535266394247),(1574,51682885427238),(1577,68723436609589),(1578,9076901588234025877654),(1579,309519165997544756919495245870),(1580,1139536064547561681),(1581,1148555360645005502),(1583,4464621033075656491025),(1584,16643981366),(1585,18777536198221792417160497933645725740),(1587,68726725238869),(1589,279808000370424893023302664236),(1590,69825297096763),(1591,69827377856572),(1592,6778708053),(1593,508967238281003105),(1594,508963389252026455),(1595,14362796118),(1596,21104030009139818081447655068085469228),(1597,9334836216703174738065),(1598,572019281593335895),(1599,279807395833728110513388732462),(1601,139104059039794),(1603,218257487749152),(1604,1139536065151566037),(1605,1139514621787815964),(1606,14362001462),(1607,11073413173),(1608,119688268305299409180672066),(1609,563003286044237904),(1610,3691249683),(1611,68723436593188),(1612,1139515171141845149),(1613,572024229798355023),(1614,55531041947701),(1615,1013428127954239648),(1616,21103644603738431038246131261432184836),(1617,69825901322327),(1618,117660428451893),(1620,68726725271643),(1621,1842020080779714564),(1623,68726724976693),(1624,2150158270771006118243477641109550),(1625,74357719601440902302277839),(1626,9408979013656820613174),(1627,382843355815747613),(1628,9335097462319832662180),(1629,140204511576247),(1630,5132024103121443089840328007811204),(1631,17614218290707897049534109230584750124),(1632,139102583586937),(1633,1148540514217672758),(1635,10805444636),(1636,10804756496),(1639,10805313564),(1640,1139533859148005463),(1641,119860593524904),(1643,418865005472260125),(1644,539804123523457941504101761078),(1645,1040457421158785193),(1647,6494042131851214160008),(1649,123156644495414),(1650,5839167543),(1651,97926828761958442332684358),(1653,17046683702),(1654,100066363441206),(1658,9371648620262064889941),(1659,3910993502292410744876),(1660,17614339990118186069326309215617474566),(1662,57180846399558),(1663,572024230469156911),(1664,10884056434532395089986),(1665,9150598490336890331256),(1666,1117016417612955768),(1667,1067476821644779680),(1668,9408979022453317312672),(1669,1139536611484385437),(1671,1148557008704282786),(1672,68725986992210),(1674,1148475086497046583),(1675,2292169807571370293487072987627524),(1676,623995532835148849703758168196),(1681,752698978908615518205776330785),(1682,797199263700156496),(1683,631424986976103888759909777558),(1684,1819509227992162308),(1685,382838957232398341),(1686,91812912316438),(1687,797199263834374224),(1688,2535563671855448907461402672087084),(1689,454917993894920229),(1691,2555846079644826301157929310846998),(1693,140202833805469),(1694,986376289861664908),(1696,468412848717209605),(1698,837764099563724943),(1701,1315106070464995332),(1703,37480611392548597034950684),(1704,37480611401557445557133340),(1705,846764701413171340),(1706,6174711827),(1707,8191129076934129172630),(1711,846773498512949408),(1713,136354743648361),(1714,16711483446),(1715,51133398310982),(1716,76775866388575340004229286),(1719,53331481591837),(1720,621519652904165554189638140072),(1721,1148557009710727263),(1724,5132024103121443089840328007811207),(1725,140204713124028),(1726,1013428127954239645),(1727,69826370822199),(1728,118761551200325),(1729,4169459613796068098093),(1730,311994441502579288907440308268),(1731,1148554809681158351),(1732,1013431975841890449),(1733,9150598484838996746360),(1734,116562259910788),(1735,1126021967331868859),(1737,100063679160374),(1739,1076430136238858262),(1740,3557064723),(1741,1139544861445939404),(1743,1148557009576845474),(1744,126457864577158),(1745,51683154124822),(1748,7859159740101682143365),(1749,8191286718314249896081),(1752,69825095983126),(1753,508963937866588197),(1756,14905446626656480772125),(1757,2150098844510337046311130433110020),(1759,1076480171736342663),(1760,2292174757820628414903070497103876),(1763,917558),(1764,51682885623830),(1765,53332152868893),(1770,41543364945224170678500901443360702644),(1771,57181114777617),(1772,1130537661385842884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2508504 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9da0f1c4ab03c5 0x1e02214c0cd018e 0x10ae3c28783129e 0x2e3a21ac49d11b9) (w 0x181446988630706 0x64c4708214889b 0x115616c820d0b1e 0x85222cc55913bd)) (q (w 0xf844014215942a 0x314c16e4465804a 0xcec1c186d30d7a 0x107c21185af07ce) (w 0x39413781931886 0xaa451c42dd8482 0x13be1ef8d10892f 0x9b4371820b1a9d))) (q (q (w 0x24e4329457384de 0xdfc07087268b7f 0x4141f283e3003e 0x27244a380ff0992) (w 0xdfe0a5846d11da 0x25c4158847312d5 0x1a662db89708c13 0x3c607c80f104ed)) (q (w 0x202207cc2b118dd 0x2c5235ec81b0362 0x1ff237ec55f0626 0x228a383c80f0362) (w 0x17945324717995e 0x31bc0f6825c8e4f 0x11cc39e4735855e 0x29e4407473b88d6)))) (q (q (q (w 0x1de6668880a8eb3 0x15fa3cbc46f18f1 0x176c3b484f70646 0x1da60c5853d09be) (w 0x50a3ccc18d0df5 0xda42d0479d80aa 0x6dc01a81cd0656 0xf6a195c5db1222)) (q (w 0xa0447b479f8766 0xc9e193800c8f43 0x5224dc49b0435 0x70200acda9023e) (w 0x109420041c18a6e 0x1ef421286670f47 0xe461c8879e8ccf 0x1cfa385c8ad0e15))) (q (q (w 0x268a3d2c73d07c2 0xeb457947058e0a 0xf844a78aac8f4f 0x1eb606d88cc8f57) (w 0x35e2004c0090f31 0xa7c2d08aaf06d2 0xa9464e429f89be 0x1ebe2428da28f33)) (q (w 0x10223d8c5611259 0x1ed62ee83ef0876 0x42405a82750e09 0x122461d83670cee) (w 0xc5c2d784c30296 0x1ec465780e704c2 0xf3c2b085370382 0x90407282650e72))))) (q (q (q (q (w 0x17b43e940e78f42 0x372457943178f42 0x320e0c5610382 0xcdc211400d9332) (w 0x12d420c40e981d2 0x1c164bc87168cef 0x11bc5d9858b0b12 0x1ce41e784c308be)) (q (w 0x122c30287a104ca 0xa6c57b47178ac2 0xa6e2ec84ab0df6 0x1e1a3d8c53708a5) (w 0x24142d547d39692 0x1f7e2d08aec8faf 0x135a3f4c597165d 0xdb42bc483198b2))) (q (q (w 0x166c14f43018602 0x1e8413285ed1b0e 0x3604535429f8a7a 0x7cc0f845798ac2) (w 0x17b45dd891683e3 0x1e020f9c7a104ca 0x112c240484b8636 0x25bc314486b898e)) (q (w 0x5c00989ea9107 0x4a403a83dc8027 0x1b5200bc00713f6 0x221a447ca9711c6) (w 0x184404048d98c16 0x165c25888d08103 0x238e2428c9291bb 0x32f2478c58918ad)))) (q (q (q (w 0x20c47c40098012 0x18c247bca7304aa 0x2400949018cba 0x73434887de8013) (w 0xa240048575036e 0x9543d082650bda 0x23dc21d85d914e6 0x4a004c53d09be)) (q (w 0x2bb42ba85a10536 0x1e8413285ed036e 0x137c2ec8a7304aa 0xa240eb81d10a7a) (w 0xa7a004c8f70012 0x10f4220851b0512 0x10ec29e84df0bda 0x23dc0048a7304aa))) (q (q (w 0x23dc21d890a8013 0x1c540a78104836f 0x116444741d7927a 0x11a4132873901fe) (w 0x169214dc90d08ba 0x1b5434d85890aca 0xb5c16c88ef049e 0x2434234845d0536)) (q (w 0x14dc1e782650e72 0xb646a78c9c849f 0x3f41ae429b85ae 0xf3c4e4829b04da) (w 0x90429b825b049e 0x1e2c3c787871096 0x240db824f8512 0x29cc30e88f70876)))))) (q (q (q (q (q (w 0x23dc21e85c90f42 0x2450389148013 0x2b14641400991ee 0x1e8412087b51622) (w 0x17640048a7309c6 0x20c144878307de 0x6de4858a7304aa 0x7e60b281f909ad)) (q (w 0x6dc00482890fa5 0xa6e0048b48836f 0x18743d0824f14e5 0x245414d81b707f2) (w 0x6dc5d38d7a836f 0x57443341b78016 0xa2447b8785049f 0xc2a004c1b70012))) (q (q (w 0x1024588845b0172 0x29cc4b987a0836f 0x2c4a14dc009126e 0x24da14fc3ef0876) (w 0x7c417f430b8012 0x11064ef887883e3 0x31c3994565971e 0x177420688ad04ee)) (q (w 0xa2414f83ef0876 0x1e0442588d4853f 0xa2414f830b0f0e 0x4140348cc88b93) (w 0x7c447f4691828e 0x166403982eb0576 0x137c2ed8a7304aa 0x13da0f8c1550a7a)))) (q (q (q (w 0x176c53982550656 0x2454472853d09be 0x1cca195c46b028a 0x17240a2828903e2) (w 0xa2419541f18016 0x172414f830b03e2 0x7c614d829f1216 0xa243c281970e65)) (q (w 0x65e47c829b03e2 0x65a0f8c2d919fd 0x222a14dc7a110da 0xc0214fc53d0bda) (w 0x176c4c88d690772 0x1da40e8818d039a 0x29cc12a8009000e 0x105429e8bbb001e))) (q (q (w 0x9942f684df032e 0x4ec05540078f42 0x12404384ed00a6 0x1ccc3c08715000e) (w 0x245414481f31b0e 0x137c29e814506a6 0x2c20a85ed0bb6 0x253c0a584b9028e)) (q (w 0xa6c0a781970f42 0xa7c3c24007923e 0x1e8467282890f02 0x1e003891f032e) (w 0x1e02007c3c10b49 0x65c2f68c711116 0x39a024c289000e 0x1243c28317097a))))) (q (q (q (q (w 0x65c53982890f16 0x702024c0070536 0x39c241805388de 0x1c5c4718915168a) (w 0x3941328739079e 0x65c14d8a730f42 0x1e2c02485cd000e 0x222c42584e881cf)) (q (w 0x15842f680e70f0a 0x12426c80070a6e 0xf6437b40498512 0x26a426b8bc70026) (w 0x51c3d085ff01ca 0x1242a081970536 0x122c02984c281cf 0xbfa029c3cf11c6))) (q (q (w 0x51c31282a51a4a 0x5162b083cf0a6e 0x180c2d78ba11689 0x5143d0819701ca) (w 0xa6c029891505d6 0x1c3c580e70f0a 0x1ce4539819701ca 0x1242a087a104ca)) (q (w 0x1e3a003c009126e 0x2032003c0070512 0xe0463540098946 0x265a024c5a70b56) (w 0x7f43c140538bde 0x1032073c4830946 0x51630885e1076e 0x65e38a893d07a1)))) (q (q (q (w 0x7061fa84ad1b1d 0x746319857d0c61 0x420f9c58318e5 0x2e243c0429b858a) (w 0xa7e3c1833501ca 0xc062dc83eb0cb5 0x134425480e70f29 0xa043bd829f087e)) (q (w 0x1e3c0038789082a 0x10f426840e782ba 0x57407387830946 0xa7e1b68d9a81cf) (w 0x121c55a8b8f1ac9 0x15a42b38b4d091a 0x1df429883cf144a 0x1e1400387890f16))) (q (q (w 0x16a2185c78f01ce 0x8ac6134317947e 0x1e14166815505fe 0x1e243c7853101ce) (w 0x1c34399432b800e 0x190c16a87930656 0x1e242c180e70f0a 0xc2c195c78f000e)) (q (w 0xd4c2d783fe86a7 0x278c3c1843b0f02 0x1c3c480e70f0a 0x2b0439943538f1e) (w 0x1e4c2c1835308da 0x1e041e785310616 0x1e144f187830876 0x1e3c003878901ce))))))) (q (q (q (q (q (q (w 0x11b457286328617 0x192c2c0814c86a7 0x1d5430780bd167a 0x2c2c18587950bd6) (w 0xf3c21d8783000e 0x5363c780e70f0a 0xede2b0856719cd 0x421f5c4831519)) (q (w 0x316c30182870e0a 0x130c22f846f05d6 0x16042c3858507d6 0xc2c3ca878b0b4a) (w 0x2c2c0a68793079e 0x1e3c07387850f02 0xfae3be80070f12 0x17fc25b85cd0ead))) (q (q (w 0xbac561864f18b6 0x157c18587950bd6 0x1e4c1f585610f0e 0x13b63c78781029a) (w 0x1e0c19a82811205 0x1c3c087890876 0x17fc1648d708877 0x120c50d8b45050e)) (q (w 0x1604613822b0876 0x157c2b0878709da 0x1e4c380873307d6 0x1e042ee8b0b029a) (w 0x39c3c2878f000e 0x10aa0a6c30b0f2a 0x1e4c20a83f901ce 0x1e4a1f5c14d07c2)))) (q (q (q (w 0x281c3ca443b940e 0x13b61f587830616 0x14f633186871a95 0x1ce039861713b9) (w 0x51c0a782ff0e2a 0x2f2c17582a51252 0xa1c00884ed0f26 0x1e540a683eb0f06)) (q (w 0x1e143c787550616 0x1cc50d414d81ce 0xc2e235862280e7 0xc2c2b38a951699) (w 0x1e543028c2b0d3e 0x1e2c3be842b00e6 0xfe400387890eaa 0xaa415782a50e2a))) (q (q (w 0x39c3c2878f1796 0x53c3998a731aca 0x24a407387850296 0x1ce3c780e70f0a) (w 0xc2e07389230f09 0x188415782a918c5 0x117c00387890efa 0x149c31b83cf08de)) (q (w 0x1e3c07387850616 0xa043bd85eb0c02 0x1e042ee82870022 0x13f2185c14d00e6) (w 0x10241b785d30316 0x2a41c7838d0a8e 0xbfc16482bb0116 0x2aa0c5c079046a))))) (q (q (q (q (w 0x2bc0a183a1008e 0x334c25b808d16e2 0x1c3aa8a5f0316 0xa1c2f586010502) (w 0x24c175814d0bba 0x52c0a787330e2a 0x39c3c2830b028e 0x2ba023c0730f02)) (q (w 0x1d544f187831762 0x18143c780070f12 0x39c3c280470f2a 0x10ec023c0730f02) (w 0x1804003854680e7 0x1e4c2ec814d0bde 0x259c3da418b808e 0xa1c25980ae850f))) (q (q (w 0x1764300875513a6 0x180c19540af8bde 0x16942af83530c5a 0xf3c2ec86010a4e) (w 0x160c05787810bde 0x1cc3ca80070f12 0x11c3c9818b0f1e 0x1ce0738785029a)) (q (w 0x1dec073852b0f09 0x1cc03887830502 0x1e52023c0470f26 0x1c3c4804713c6) (w 0x1e0c07387850f1e 0x1c043c7404780e6 0x1e2c3be837e80e7 0x1e0c0398800815f)))) (q (q (q (w 0x2be05780470f22 0x1e5405780730875 0x2bbc503807080e7 0x12d4077865680e3) (w 0x39e0aa80af85d6 0x1e1c3298561177d 0xc9453283290b7a 0x17cc2358781019a)) (q (w 0xca41528882829b 0x7fa0c5c0cd1b52 0xa2a0ffc2a5058a 0x3160aa812f018a) (w 0x1b6c03e826503fe 0x1e54039873301ce 0x1445014281808e 0x12d40aa80f50286))) (q (q (w 0x12e4023828105d6 0x1e5403985f30e66 0x10b453284468503 0x2a7432985bd0b9e) (w 0x2a401380290766 0x23403a83a10c3e 0x11c3aa81310e2a 0x36c25885f30972)) (q (w 0xefc07a80af0db6 0x1ccc66982eb02aa 0xa1c1fa8932850f 0x1e5403987330502) (w 0xa1e3b5878e8503 0x1e2c3be886d097a 0x21e443984850912 0xc2e39980710f26)))))) (q (q (q (q (q (w 0x82c1378241050d 0x189c31181ef145e 0x156a137c78b0efa 0x293451742879492) (w 0x9bc62086290b56 0xf3c072830b050e 0x1e2c3be878f15ce 0x11c3c880710f26)) (q (w 0x122403987330f2a 0x9be1408783090a 0x9be13789250985 0x1c52162c2c50515) (w 0xcc4680430b95ba 0x31d42118877119a 0x1df4074878f01ca 0x117c14087830f16))) (q (q (w 0x1c43c9826f08de 0x4743ca80730e66 0x1c6140878304de 0x50c04380630e29) (w 0x18e00d86db15d2 0x3b40318cab01fd 0x1df4244836702aa 0x112c25e82e50f16)) (q (w 0x1e04239873308de 0x120c522879308d6 0x53436d40638ef6 0x1e3c5738cd300a2) (w 0x24c06183bf0286 0x1e4417280f7015e 0xfbc2398733008e 0x29143c9846b0f02)))) (q (q (q (w 0x1e4c239873302aa 0x18c3c18051948a 0x18e3bd84830976 0x11c3c88a071981) (w 0x3cc050823480e7 0x2860aa80151436 0xaec17d859910fd 0x1d5463a87890142)) (q (w 0x11cc399878f0ef6 0x1cc3c9846b0f02 0x18e031830b00c6 0x1e0c25a892500a1) (w 0x2202028c77b00c6 0x62c3c0844709de 0x247438a80870db6 0x3dc07381430f1e))) (q (q (w 0x12e40238155096a 0x18e028877b05ca 0x18e03180730f25 0x1cc3c98609006d) (w 0x1dec031873300e7 0x1ce039877a80c7 0x1e44057c1b10f05 0x52079c063008e)) (q (w 0x36aa0a6c079139a 0xd3c050418b896e 0x1e411a81550152 0x2ba450240a18eaa) (w 0x111420580cd0db6 0x130c24180a1071a 0x11c17284b9079e 0x103a050c0ed02aa))))) (q (q (q (q (w 0xa432985bd0b9e 0x2b5c05184450f3e 0xe8457480cd00ea 0x334c25b808d0316) (w 0x1e3c48e87150142 0x3cc3c081550126 0x14403180730e66 0x1c43bd85f505ca)) (q (w 0x1e5402387550972 0x22c30d8ae88053 0xbfc16482bb0a9e 0x1ddc0b1875513ba) (w 0xb944cd86170952 0x1e542fa80290f0a 0xbfc0fa844280a3 0x158411580c30f0e))) (q (q (w 0xd6c2d285a9065e 0xe341c78771127a 0xf045b88cd31a76 0x193c2c0805109a6) (w 0x266c25485cd0b9e 0x17d413c82e50eee 0x643c981630f2a 0x14602380290f0a)) (q (w 0x2b9c69782c505fd 0xbac327858102c6 0x14401487850952 0x14602387910f2a) (w 0x12a402883c109a5 0x1e54014878502c6 0x1e14254879480a3 0xa43c284d30052)))) (q (q (q (w 0x24f40a48aa280c7 0x173c66983d90e2a 0xbac0f58b711586 0x1e0c25085f315ce) (w 0x1e1402387910362 0x14439987950052 0x1e22038c0630782 0x9e42cc877b1a2a)) (q (w 0x1ce3ca87550572 0x32ec0ba896713ad 0x4414587530eee 0xbfc3c385e500e6) (w 0x1694115855f0ac2 0x2dc432785810b52 0xf0402887330f2a 0x200457380630996))) (q (q (w 0x11c3c884390f06 0x1c43c080290f0a 0x1e12028c79505d6 0x1e540288029111a) (w 0xa6014878502ba 0x1e3a028c5bd1789 0x28ec01d40298052 0x1e2c39989c908da)) (q (w 0x18e07786da8077 0x139c35889190569 0x7bc0888a810da2 0x2ad43c440718806) (w 0xdc2039c78f0052 0x35fc4a4849105b2 0x18146048893113a 0x16cc699825a8143)))))))) (q (q (q (q (q (q (q (w 0x31fc60c40ed8b6a 0x1e1400888b102f2 0x1e2c3be801904f2 0x3ce01485890b16) (w 0x112c27483851145 0x1e4c4a8856109d6 0x162c3c5877d01e6 0x3ce014863f0b12)) (q (w 0x62e13c82590021 0x16a20fac5b104b1 0x1e2211ac58b1482 0x17342c085831896) (w 0x5459d88530b8a 0x52c38a8733059a 0x51c2f0802916be 0x139c07985a484df))) (q (q (w 0x307412d82a709ca 0x9d41ab8ce7048a 0x30c5518011065e 0x321c3bd85fb04f2) (w 0x52c2798a970d8a 0x2b9c1fc878b0efa 0x120c0238791079e 0x18e44bb83ef0916)) (q (w 0x18ec60140f38052 0x14ec2418481008a 0x29dc12d80108503 0xd5c673831309ca) (w 0x1e041f780c3065e 0xa04302846b0b72 0x120c29d83cf0992 0x2a54243848d0236)))) (q (q (q (w 0x2c405980db0d8a 0x277c3bd85fb04ea 0x1e2c54b810500ce 0x18e44bb80ff0efa) (w 0x2b5c03740b18f1e 0xec3c0406f8156 0x52c1dd80f3091a 0x3684037403b8e66)) (q (w 0x8ac0a180550066 0x120c0cb8c270066 0xb5401d83bb02aa 0xcbc28585ad0c86) (w 0xa43c4878f0b06 0x2e401886da8077 0x1e427e812f025a 0xb342ef8cd30aea))) (q (q (w 0x11ac399879313d2 0x56446284c30296 0x12f4058406f879e 0xb3c47683ff0e66) (w 0x1e1c26f806f091a 0xc4c18a831d00c2 0xf3c1ab835b1262 0x1e2c0d88783032e)) (q (w 0x1be02387910052 0x1e3a05cc2cf15f5 0x1e0c1a0834700de 0x1e44197803b0362) (w 0x2f34261406f808e 0x239c3c783cf076e 0xcbc3c5877d11d6 0x52140c06f0052))))) (q (q (q (q (w 0x52c15ac733059a 0xd1c3c7815911f6 0xa043c988010f06 0x1e44197803b032e) (w 0xa060378781008e 0x3ce0a580f3098d 0x1e3c1e78159056a 0x1e4c4008783068e)) (q (w 0x1e44197803b032e 0xad60378781008e 0xbdc13e80f70249 0xd1c53b80150516) (w 0x25dc3d342b982be 0x16c03382b90f06 0xf3c1ab835b0626 0x18e43aa878b0efa))) (q (q (w 0x33f40378781032e 0x11c01d8029065e 0xad4239873308be 0x13c45ca42b98502) (w 0x2ecc2b784231196 0x1e2c3be878312ee 0x1c0c2c842c58c72 0xb961e184bb0d3a)) (q (w 0xc2e6d4811f0db5 0xc2403a80630249 0x57c3aa830b04fa 0xd1c172835b00b6) (w 0x117c39982b9058a 0x33f415a860508e6 0x65c03787810502 0x1df4014803b0a02)))) (q (q (q (w 0x27ca01dc32f0f16 0x299419483251a7a 0x2cfa031c15300ea 0x6c44004197819a) (w 0x1e2400387908503 0xd445e98256856b 0x4212bc06700c2 0x2f5409c40cf819e)) (q (w 0xb162598cd28573 0x9d2172c45f0989 0x16f44eb430b97aa 0x14d41548a228657) (w 0xd3e30289791356 0x162c247894906cd 0x5f464b869f11e6 0x32ac3318687069e))) (q (q (w 0x18144bc80e301be 0x19ec3a9815081bf 0xd6434e83d30046 0x123c20d89490b52) (w 0xeb4479858b147e 0x3032071c0670c0a 0xb6c431841b11d6 0x30421a7c1cb0d76)) (q (w 0x38c1a783538552 0x25e406f8067020a 0x39430283ad0a76 0x3943bd82790022) (w 0x1e44014878b0efa 0x2f4c65040df808e 0xc5a071c8eb0846 0x25c408442798b16)))))) (q (q (q (q (q (w 0x123c20b8245016a 0x1a7c3f2865b0cea 0xd4413c83530d36 0x184302897901c6) (w 0x38e29d83ad165a 0xc5e42680250ffd 0x20c30e82850501 0xcd429981fa8107)) (q (w 0x7b60f689c683f7 0x8ec4b48137148d 0x2254008423b90f6 0x4441e5835c850b) (w 0x63612a818c869f 0x42131c2630021 0x178c00840cb8196 0xeee2f480108743))) (q (q (w 0x421f5c5e70021 0x61400841818302 0x6260c48010830b 0x63a145c2550515) (w 0xb44008418f84aa 0x30612a80c085a3 0x42126c24d0021 0x2224008440f94ee)) (q (w 0xeae1d58010882f 0x42215c8a50021 0x336c00840d181a2 0x12c65d280108877) (w 0x4225bc2551ba9 0x9541f942bf857e 0x46016801087e7 0x34a016c25516e5)))) (q (q (q (w 0x7437c40d384aa 0x1c3fe401f803e 0x5d44614255900a 0x132e27a84f907d6) (w 0x2065e380810c61 0x202272c6d31a51 0xe8404c8443137a 0x134424e8a848103)) (q (w 0x13ae2fe8443178e 0x17f427584431379 0x2f7c2fe80810cba 0x21d2040c15d0032) (w 0x30d431084f10b12 0x2ad4070890889d7 0x181443c88cf19fe 0x27445088cc89db))) (q (q (w 0x4040a8805d0136 0x13ac201405d81fe 0x1a3c02e89df0046 0xb6432f869b0cf2) (w 0x204425c881509da 0xaa41208c3d0fa2 0x2041f68637055e 0x1763fb87b9113e)) (q (w 0x1bbc06d84a905dd 0x1af417582ff046e 0x18dc15282af00ba 0x2041f688110482) (w 0x221a02ec7b902ba 0x190c43180818752 0x17404b409d8c0a 0x34ac12e405d8f06))))) (q (q (q (q (w 0x319c61b870485df 0x31dc02e44eb8c0a 0x13b604688ba80bb 0x32a41468a3f1961) (w 0x22746378c370b4e 0x13be30289491126 0x142e12a83e1101d 0xa8621c83ef0541)) (q (w 0x108a295c5f3150d 0x1ff2108cb810422 0x1fda29ac2550106 0x20e12a87fd0106) (w 0x113c36b86e90925 0x350212ac5b90c8a 0x227c0f48acf0046 0x90413287390c6e))) (q (q (w 0x113e306858f0aa2 0x8bc2018381013d 0x74010808502a2 0x19fc6dc85590046) (w 0x1bb432c86a90cc2 0x7a437386eb0de2 0x96c1f188870926 0x16e412a86450c6e)) (q (w 0x140c2848505089e 0x1ce44678c43032a 0x160c2a8824104ca 0x2062010c58f0b1a) (w 0x2164038829145a 0x1f2204fc3e11559 0x643bd41959566 0x364c58e422f8f0a)))) (q (q (q (w 0xbfc11e87c50e32 0x643ae8ced139e 0x8be0ca822f19c6 0x8fc2e885c3109d) (w 0x81c109822e84ab 0x8be16a820305b2 0x4e21c0c0db0201 0xd5c23183e5078a)) (q (w 0x4e6201840106b2 0xfe4235805d1015 0x130c13c89ba889f 0x22fc15488e714ae) (w 0x140e30283cf0a76 0x83e1078213119d 0x1892282c8f9102d 0x18dc12c87c90b62))) (q (q (w 0x1cdc15887c88a83 0x12f42ac85648a9f 0x99439c848d152e 0x1596434864a8ab7) (w 0x161419d89850839 0x99c3c7441d8912 0x181431380370ef6 0x1df43c5802918de)) (q (w 0xc62133c3f91002 0x15f64db85f909be 0x2c9a2c3c89b0e29 0xc4c14e458f8782) (w 0x16ec2e28409036e 0x9043ad41b787de 0x2d540688197028a 0xf6400981b7112e))))))) (q (q (q (q (q (q (w 0x1bdc0a38c9f0782 0x10e41f7875501fe 0x3464af877b0946 0x2be41ab858f0e29) (w 0xcbc2dd84090626 0x34406d842f1192 0x1e3c21c83ef0946 0x28cc39940d195ce)) (q (w 0x1c5415282b102ca 0xc4c3c38af90af2 0x102c3c983bb0bca 0xfbc06888ab081a) (w 0x3463c78ae70872 0x52421782c30e65 0x1c5437b893f01b6 0x1cc16a815d05da))) (q (q (w 0x10e437a849f06d2 0x161a039c0d107de 0x1e4c5ff831315f2 0x2b9c3c780d100e6) (w 0xc4c57c40738872 0xf2c12b810281a3 0x19f446085ab02a2 0x1a4c0f285690566)) (q (w 0x162c16081691212 0x1b8c0fd83ad0142 0x1df43c5878f01ca 0x1dec14084b907f2) (w 0x28601480730f06 0x12445c781ef08f9 0x3a44758a01091e 0x1dec57380a1066e)))) (q (q (q (w 0x12e41fc877d0f16 0xa403987830502 0x1e3c07181008143 0xa045f880290f16) (w 0x38c06f878e81c7 0x1e0c14084b9006e 0xb6a050c0a100e6 0xf9c35f841f01ca)) (q (w 0xdc2071c8cb141a 0x224c07180df1b46 0x1e2c3be82810052 0x1e3a074c3350662) (w 0xe24074860706e2 0x28463786050c4e 0xfe425c82810052 0x1e0c198878b0efa))) (q (q (w 0x62c3bd40e980e6 0x28416b8103852a 0xd4408041458052 0x23cc20d853b04f2) (w 0x1e0c14080290c0a 0x514074878f00e6 0x30bc34c826681d3 0x37c1d68a290842)) (q (w 0x12e41fc877d0f16 0x189c6b38c6f0712 0xa0401486050142 0x3a43c780730f06) (w 0x99c1a9869e81bf 0x1e3c51485690b16 0x190c30384910da6 0x189c1c480df10c6))))) (q (q (q (q (w 0xa430280a118de 0x1e2c03987830502 0x325c01b40738efa 0x3134011877b05b6) (w 0x9d435b8bb51342 0x1b5434e8af30d1e 0x1e2c29d8c7d08be 0x218c1f4856f0efa)) (q (w 0x1e1424586050706 0x189a050c28100e6 0x117c07183bd0552 0xcd419b80a11196) (w 0x15bc5d9877d0f16 0x74c302838310c6 0x1e1414084130916 0x1b6412c40a180e6))) (q (q (w 0x1e24293857c81bf 0xe6c1e18c9b172a 0x16dc1f3803701be 0x23f446d84230ef6) (w 0x122c2c083830142 0x10543be8bb30c0a 0x28603987850502 0xa206fc18504c5)) (q (w 0x2c444940a18142 0x30a071c46f0426 0x156c29c877b0076 0x38c43182c70906) (w 0x299c23783670d42 0x1e2c22f877d0c0a 0xfbc63786270e6a 0x22e439980a10f06)))) (q (q (q (w 0xa403987850c0a 0x38c058886281d3 0x38c05884c481c7 0x299c3be878b1146) (w 0xabc03987850c0a 0x38e24382e48163 0x3a4071856d0161 0x1e1401488b90e66)) (q (w 0x140c3c740b180e6 0x1e143be802908de 0x83c32140e380e6 0x188461b88a281d3) (w 0x140c1e7827908be 0x1e143be878b0f1e 0x2b9c157860500e6 0xb12071c02901c6))) (q (q (w 0x23c43c74145895a 0x12f444988630426 0x38c637862708be 0x1e1401486050162) (w 0x2c61a9877d00e6 0x1dec5c789f50865 0x295c01b8a9703de 0x27e46b788e70c4e)) (q (w 0x1e2c239814b03a6 0x38e01486050efa 0x50c2e580df10f5 0x3d41a18091086e) (w 0xe544b386db028a 0x4bc2078011005e 0xa6c0aa824d0506 0x1d540718733019e)))))) (q (q (q (q (q (w 0x1e0c1f780730f0a 0x4605883bb0142 0xbe0088aef0f25 0x1c54166815f1b51) (w 0x10444db831314e2 0x17841f780cd0652 0x443c980730f0a 0x1e4a048c0a10f06)) (q (w 0x1c92058c0110856 0x21ec17385c50aee 0x5541f78143086e 0x9540ea828a819f) (w 0x33c0a2814d0aea 0x17f43aa80870276 0x1e1429d803b059a 0x554008879300e6))) (q (q (w 0x33e050878301ea 0x8043c4855f1449 0x10dc43d85f700ee 0x1d5409d81550286) (w 0x9bc1c780a881bf 0x120c0a288c500f2 0x4ec0c7854b01be 0x3d40eb8087019e)) (q (w 0xec0aa811f0db6 0x17f43aa83cf0a76 0x1e0c039878507de 0x1e4c16680910142) (w 0x2c401787950022 0xf3c07940118f1e 0x1e1400887330f1e 0x11c3c8401180e6)))) (q (q (q (w 0x1dea008c011005f 0x641d586310cba 0x24629781f280e7 0x18d416688ed0e65) (w 0x1cc3c280910abe 0x1e444c686030b5e 0x177c0088781008e 0xa43c78b4d0f26)) (q (w 0x2862ba8cd28123 0x2a64518d310dc9 0x2a2058c6390051 0x27c447840a99822) (w 0x13ac0548c6d0c42 0x9ec39a858b0b12 0x643c940a99126 0x1df43c580370152))) (q (q (w 0xa2c054c0110f02 0x33e0488789000e 0x19142af83c10fad 0x1cc301863309a6) (w 0x16ac0f28d3081bf 0x18840ec40e391ce 0xf4c33f82e881e7 0x319c071847906ce)) (q (w 0xb642c480f311ce 0x1e4c431889304f6 0x1df43c5815d01be 0x1e0425183450972) (w 0x38e15280110efe 0x19143c9860300e5 0x1cc3c940f390c6 0x37a09dc6030c0a))))) (q (q (q (q (w 0x5bc63740df8132 0x37c3c9827b0293 0xb6409d86410b12 0xfac0ae80e301e6) (w 0x1dec1a284a3019e 0x1e2c05887950152 0x1e3c3b8877f0efa 0x1c3c880110f02)) (q (w 0x1eca054c0910f12 0x1e431a812d026a 0x33e2ef81450aea 0x3d4062c0750189) (w 0x33c217841901ee 0x1ccc2358793059a 0x51c0a584c30e2a 0x23141e78b5f0076))) (q (q (w 0x1dfc0548785088e 0x1e443aa878f0ee2 0x1e040488789000e 0xf3c5fa403b8022) (w 0x16dc5ba81428123 0x228c3e18945028e 0xb9c10f877b17b2 0x1df43c58203134a)) (q (w 0x239c302886103de 0x443c0802908d6 0xaa403840a98322 0x1e2c01b8c3d0a06) (w 0x218423588e70efa 0x1c3c880290c0a 0x2bb2038c0110f02 0x1c426f851d0152)))) (q (q (q (w 0x22740e78b8e8153 0x1c43bd80a90b02 0x1234473886103de 0x11ac0148605090e) (w 0x120c3be878b0f26 0x443c085f70076 0x157c1be8bce80e3 0x1dc41e788751806)) (q (w 0xa4243848d0f1e 0x1e4401d84e30efa 0x2a62ef861d0022 0x1062067c3cf10e9) (w 0x160405440df888e 0x2a6038800709be 0x13d427b803501bd 0x137c2ef84830eaa))) (q (q (w 0x1c25c80710076 0x9ac3bd40df8022 0x8fc0ef863f134a 0x1bec30881c1019e) (w 0x15dc2ba8cd30f1e 0x64401480df0abe 0x2a428d851d0682 0xec3aa80710bbe)) (q (w 0x1c3c885f709be 0x334c308807280e3 0x319c04040a98aea 0x2a43c988eb09de) (w 0x105401d877d0f16 0x1e3c3b8855f0f0a 0xa400380110f02 0x13bc2c584ea8103))))))))) (q (q (q (q (q (q (q (q (w 0xf142d240a991d6 0xcbc038808081bf 0x17dc26f851b0682 0xf4c02d80a68103) (w 0x1e3c3b8835706b2 0x1c0d48217043e 0x146c197851d1896 0x29c37c8036814f)) (q (w 0xc340ba80351b1a 0x20427a84f70626 0x17dc26f80110f02 0x2063598918806b) (w 0x2a404086fd0271 0x1dc413d80b10f2a 0x1c3be878b0f1e 0xcbc040c0110f02))) (q (q (w 0x1e4c2fb84df0a36 0xd601a83eb0bbe 0xf8c04083a30925 0x1a5c0b586e71636) (w 0x35fc46982d90d36 0xec271878b0ef6 0xfac0388501082a 0xd42c0889d0c0a)) (q (w 0x443c085df0f26 0x30c0d582de8103 0x120c44e82d50102 0x170401a85810076) (w 0xa42ef87930b86 0xc4c0ba86f88103 0x1692053c4f509ee 0x2c14053855f0ad6)))) (q (q (q (w 0x443c0877d0f16 0x105401d878f0ee2 0x1604038800709be 0x282058c081006a) (w 0xafc31986110b36 0x1d54258809900e6 0xd4038878509be 0x2ada050c0b10102)) (q (w 0x29ba071c5f70682 0x50c27a84f701de 0x13bc1a382270abe 0x1e3c3b88ab70b42) (w 0x17dc26f877d0f16 0x1e4c2c0889d05aa 0x4431c80e3000e 0x1e1401d848302ba))) (q (q (w 0xdc040803500e2 0xd601480a10162 0x7542ea806f0185 0x1252037c0110f02) (w 0x443c2806f0a2a 0x1be29380070906 0x221c27e855f186d 0x61c2008b050626)) (q (w 0xc3c12f85c107be 0x14540d381a3086e 0x120c3be87550f16 0x1e042fb84df082a) (w 0x12e4293878f0022 0x1b6c193879a80e3 0xcbc1a383410152 0x175412d80c302ea))))) (q (q (q (q (w 0x1c40ea823f0b86 0x1e2c171810b021e 0x9ec26f84830efa 0x58c30285270f1e) (w 0x643c98c3d0e66 0x1bc0088781006e 0xa401a803b01ee 0x184460986f6806f)) (q (w 0x120c0ae807309a6 0x312037c5df0076 0x4c4399871503fe 0x1e2c037878506fe) (w 0x1c00887810efa 0x1daa037c0370ef6 0x12341bf846b0a06 0x1c6a038c605090e))) (q (q (w 0x7fc065812f02e6 0x100a040c18907d6 0x1ccc37f8479133a 0x1e041f581890102) (w 0x2422040c7930022 0x234c16c82d7034a 0x5740408879120e 0x1e4c30280710f0a)) (q (w 0x3bc07a86db00de 0x140401d877d0f16 0x443c0878f09be 0x1dec00387910052) (w 0x272037c0db006e 0x15a463388e708d6 0x10543be878b1456 0x1e043028cff04f6)))) (q (q (q (w 0x52408d82470022 0xea401b877b048e 0x181467f803b113a 0x1e043c7802904f6) (w 0x1c63c5877d0022 0x16dc038898f0e65 0x1a72038c0110f02 0x5a434686df1772)) (q (w 0x286135826d0082 0xea4050824100e1 0x9ec302889d19fe 0xec271877d0f16) (w 0x443c0878f0a02 0x1c601b877b0052 0xec0088b050f01 0x10040d28c3e8153))) (q (q (w 0x92432183a90152 0xec3c585b10b6e 0x1dec01480110f02 0x33e456640b1806e) (w 0x30e1e7848d17fa 0x267c2ba834119a5 0x30c3c280730c66 0xec3be878b0df6)) (q (w 0x1e3c2fb84df0a02 0x1c43c980990bbe 0x9ac13680410322 0xdc3bd80290162) (w 0x443c080350a4e 0x2c42e883aa8163 0x233a058c0710f26 0xdf405040c38186)))))) (q (q (q (q (q (w 0x33fc1a083a919a6 0x4ec308899f0c86 0x644061878500e6 0x90443c88cf0082) (w 0x1c43c985df0162 0xec271877d0f16 0xd4293878f0a02 0x1dec01480110f02)) (q (w 0x17c1164041806e 0x10dc62b832f06d6 0x17e2b483df07c6 0x7dc1fb8081061d) (w 0xe402f85b9047e 0x443c084df0eaa 0x1bc241813f0c72 0x18f40ae828b07d6))) (q (q (w 0x1a5c35285f705aa 0x13bc2b4869b02d6 0x18fc293877d000e 0xd43c787930076) (w 0x10416b82d90f16 0x138c01480370ef6 0x2a245c740398a02 0x9242dc405f929a)) (q (w 0x17c18e865b07ca 0x15a434d816b0072 0x1e2c3c9827b09de 0x1e3c28084e30efa) (w 0x443c080350a4e 0xb6401d863d0c7e 0xdc3bd804105ae 0x86445340398052)))) (q (q (q (w 0xfac01c809905fe 0x1d540ae81430516 0xb5403780070906 0xe601b80410076) (w 0xc5402fc6cb158d 0x315c0f38c030d2e 0x121c24680cf184e 0xb5c01c8785079e)) (q (w 0x1dec020863f05b2 0x149c3c78029006e 0x1c2808791006a 0x443c0877d0f16) (w 0xd620a803b09c6 0x315c6018469039d 0x12340238791019e 0x1e043be83cf090e))) (q (q (w 0x1e242c185310022 0x16940f38696806f 0x124c1e586e70b52 0x10543be878b110e) (w 0xdc58285830a62 0xd43c484e30076 0x2d201bc0110f02 0x19cc26582690212)) (q (w 0x1a6c4da8c250cb6 0xf4321855f0396 0x16cc26c85a503ce 0xc4c18e85b50b5a) (w 0xf143d4851106b6 0xd841d1894d14a6 0x1e2c2a4803706be 0x138c00887810efa))))) (q (q (q (q (w 0x1e242c185310076 0x92c1a54037806a 0xe62f7843d00a6 0x1e2201bc047006d) (w 0xa34081404183ba 0x1532020c04105ae 0xf3c023c27917fa 0x14e3c485830a62)) (q (w 0x221a023c583008d 0x11c1cf83cb0152 0x14c420a877d0f16 0x10401b80530f12) (w 0xd63c7803b006a 0xde51f82050a99 0x1e0405780350051 0x260c39940358022))) (q (q (w 0xee0088781013e 0xe2017c035005d 0x2bd201ac00706e6 0x8c0be83e3062a) (w 0xe648c83ff0806 0x1e1c4db85290569 0x17a020c78f005e 0xf3c23f40538d3a)) (q (w 0x1e044258b0080bf 0xbc3c385370022 0x1584599879280df 0xbc3c3806f0abe) (w 0x1c607684e880df 0x1e3a039c6210805 0xee01d806f80de 0x1e1438a81651555)))) (q (q (q (w 0x1e0c1e083cf07a6 0x2bc201dc78f0076 0x2bec23b82cf129a 0x1e043c5890d00ce) (w 0x1e3c03787330022 0xec1ab835d007e 0x10401787870052 0x4401787871096)) (q (w 0xfe41f0805c8023 0xbe11880108053 0xd6a01dc15d178d 0xf046818531177a) (w 0xcd468284d310aa 0xda440b8b7b107e 0xec21f843906e6 0x129c6c4404182ba))) (q (q (w 0x9439f838b0e3e 0x57401d84390082 0x160c29281268083 0x190c55e83af0322) (w 0xb5417384d3119e 0xa2c3388c99094e 0x943b288151036 0xec21c8265087e)) (q (w 0x17342e28aef02ba 0x10459a86130c06 0x20fc438885480df 0x205c42e80e516f6) (w 0x10e40208aef00de 0x4201dc03b087e 0xec43280418512 0x342c1738b2a80df))))))) (q (q (q (q (q (q (w 0x2edc06d874d0103 0x1dcc3958bbd0202 0x22146c484b9110a 0xe2c3a640998972) (w 0x127c02080988143 0x10441a406f80de 0x14dc57c406f80de 0x26611e88550e56)) (q (w 0xa62054caf90e55 0x36c21b85cf0b82 0x273c17f82d510f2 0x2642fb84b9110a) (w 0xc6c00887730682 0xec4328805093e 0xb9c18240af80de 0x264057859b033a))) (q (q (w 0xec40280110636 0x3bc08c409980de 0x273c04a8b2b0282 0xdcc17f8c99057a) (w 0xf543194095893e 0x138c1b4809505f6 0x1dcc25c888510ca 0x134a057c06f0076)) (q (w 0x15140df805b1892 0xc6c12d817509c6 0xbe404c883f0a5a 0x90413581910022) (w 0x12e444280af05aa 0x219424f806f100a 0x36ea037c0410076 0x1ffc39e82591746)))) (q (q (q (w 0x200c4d986488133 0x26459984d30abe 0x574132873901ba 0x136c4d68501094e) (w 0xec503880908aa 0x266120806f0a72 0x200c4d98c5f0e39 0xb5404a822b047a)) (q (w 0x281c404809910f2 0x574037803b0ec6 0x298435e40998a02 0x26402e81fb066a) (w 0x26603785390076 0x200c60a89890e39 0x114424940af847a 0x1ba410786430c8e))) (q (q (w 0x27d435a89df1836 0x25416a88cf10f2 0x99439c8669015e 0x14e43b1839b0972) (w 0x202429a815d00de 0x20c3fe85f711ba 0x1962057c03b0132 0x1ad419f86cb1746)) (q (w 0x904132873913ea 0x1484309862e8163 0x6bc33882fb07aa 0x5741b48095037a) (w 0x2ba061c3410bee 0x14d406182d50162 0xe6c04c87fd0106 0x4401d84e30ec6))))) (q (q (q (q (w 0x129c0ae8d888133 0x36c040873c815f 0x305438e8101176e 0x1fec0ae8763015e) (w 0x25201dc03b0132 0x15dc309887b0ce2 0xa9431986310516 0x17f4120826504b2)) (q (w 0x177c01d806f0052 0x2e2040c15d0016 0x5ec4868a7b14c6 0x306a04ac31b01da) (w 0x2be42c58021063a 0x1c8c43a88cf13ea 0xf041eb855f05aa 0x134c319883307aa))) (q (q (w 0xa940d280951072 0x99439c8259113e 0x127c1b482410972 0xe6c0408a0702ba) (w 0x2fb4037803b0052 0x134a010c06f0102 0x88417e84d7084e 0xf1c2ba8d9f0c66)) (q (w 0x17dc26f85df0016 0x22cc06086fa8077 0x1bc01d801280df 0x2e5c2ef84df0bee) (w 0x149c010826517da 0x20401480828103 0x9440a40818a66 0x13541f98bec8133)))) (q (q (q (w 0x14ec04080990872 0xec3e740818042 0x20fc2fb84df00de 0x149c13288550a62) (w 0xee2ef80210102 0x26600382891615 0x215401d85371069 0x20fa01dc0810132)) (q (w 0x215440b853116f6 0xee040803b0132 0x2f42040c0a10e55 0x10e426a80130cba) (w 0x357a04cc02117fe 0xa2c54286710af6 0x2c8c31881070c26 0x17f4012809902ba))) (q (q (w 0x2c010824104ca 0x357a04cc5e107f2 0x205c05e8671110a 0x15d430988c7087e) (w 0x12e4319863117a2 0x15ec04c85e10016 0x2154623883e8163 0xfcc41840bd96f6)) (q (w 0xbf405e843f0187 0x26401d802101ca 0x30a05ec0b106da 0x3422061c43f05fa) (w 0x217443e857505fa 0x2c406185e1017a 0x264282802106da 0x193c1e08bbe8163)))))) (q (q (q (q (q (w 0x134a05ec4a509a6 0x7f4241808b07ba 0x2f4129885d0452 0x64442a82fd05ee) (w 0x19c441f833512aa 0x14145bd803b0022 0xaf4316855f0132 0x4c3088631139e)) (q (w 0x2c2f080210162 0xfcc64440998082 0x8404c843909aa 0xbf45eb85468133) (w 0x17642f782890c02 0x12e4442843d000e 0x4c01a88848163 0xd601084b90162))) (q (q (w 0x2402058c43d049d 0x8400986110bbe 0x12c0368376817b 0x4cc09b84370146) (w 0x27741fa8bc307aa 0x30e08a800b022e 0x4406187990c65 0x2f441a87db0b76)) (q (w 0x4c1ee88b30c22 0x2014251803509a6 0x2f601080b10132 0xe3c3958b330141) (w 0x2c426980bd07b2 0xa2a01ac0350946 0x57426983dd0186 0x74431885770b76)))) (q (q (q (w 0x126445986110c66 0x17f401082650026 0xd601a8637054a 0x15d41c7800902d9) (w 0xa9420a80350c66 0x341c31940098c6e 0x16ec06183dc806b 0x22cc14f863309a6)) (q (w 0x57425180350026 0xa9400484e30022 0x2192004c0210c6e 0xa428240218512) (w 0x82014c00907c2 0x44530880903f6 0xa43fb8083066a 0x2601d80990012))) (q (q (w 0x24010c0970021 0xa61d98cb28013 0x25201ac5750025 0x26b418d889f1596) (w 0x4b201dc24109b6 0xb6407440839786 0x18e0668062812b 0x13c42c68491074d)) (q (w 0x2660bf8010812f 0x23ac54a40a18402 0x2f60cf80108163 0x1952061c46b1255) (w 0x2332062c0dd01c2 0x3144838101007a 0xf66a586810d16 0x1eda065caa50f6d))))) (q (q (q (q (w 0x6c43dc40e192ba 0x90401e40e38f6e 0x19c4ef834881d3 0x3b608280ff1ade) (w 0x3ce00480190f71 0x42081c1a10021 0x26cc61341078302 0x42084c8091006)) (q (w 0x19c40084115833a 0x46613f8010822f 0x29f2093c9731051 0x8bc67f4133851a) (w 0xf3c2b08a24826b 0x159c51241378a62 0x14c429d883e8273 0x1ee40128bde8277))) (q (q (w 0x10b428986528283 0x1f2c448832b09f2 0x140c1ef83130906 0x5d41ff84030986) (w 0x8449589190abe 0x1ce42fb855d0f7a 0x1edc0d887b9079e 0x4020a2c61d0196)) (q (w 0x1b545668275149e 0x2c1457183e5062a 0x14ec5f183ff0806 0x1f0439c84c30293) (w 0xe04218414d879e 0xffc56683df00c2 0x130c3e5848314ae 0x1ee42fb87c1140e)))) (q (q (q (w 0x5143e487b70362 0x1edc1e7814d0f7e 0x7bc1218a68828b 0x9e40ba825d04b6) (w 0x177c31a86030656 0x322c3e08313084a 0x19c53f414d8abe 0x10044d085af00c2)) (q (w 0xa4c525416d8a76 0x1b54451816b1822 0x16242c1858b0eea 0xfec0a680cf0b56) (w 0x281c3e5816d0636 0x1ee41e787c10e72 0x1174234846b0362 0x420a6c53b08da))) (q (q (w 0x2b1c18984250876 0x160c36a87bf0d9a 0x1f0439c80cf0b12 0x11a429d81b1079e) (w 0x1c2c2a4416f88ba 0xcac27a81810312 0x173c2e68313084a 0x5ba0b9c3a10c6a)) (q (w 0x6c43dc81730abe 0x25d4126816d0f8e 0x11a4065814d05a2 0x111c0a280e108d6) (w 0x6c43dc84b90f82 0x2f92065c7b70f8e 0x27c18b40e195a2 0x53612882a2828b)))))))) (q (q (q (q (q (w 0x78a0b6c7590a15 0x334006416f8be6 0x56e0ad8a8e801b 0x36120b9c60f142d) (w 0x54c00a417b8aa2 0x4961848124802b 0xda0bfc4d503f1 0x162c47840378412)) (q (w 0x61625786f28303 0x25a0c3c15904f9 0xc1c1a640978676 0x62e11b80108313) (w 0x420c7c2390021 0x14fc0084197847a 0x67e1198010833b 0x42036c06d0021))) (q (q (w 0x6ec008406b80d6 0x60e0c180108343 0x420d1c1b30021 0x6e400841a7835a) (w 0x1362a8804c8023 0x6a61f5810709f5 0xc6c5f280731939 0x6ae02087ec80e7)) (q (w 0x12020d6c5e509f9 0x7412d41af870a 0xccc07041b38202 0x15cc0908d5481c3) (w 0x694062865501fe 0x6e60458994836f 0x1324263848d0a45 0x12ec13c88a28377)))) (q (q (q (w 0x6f6302846f091a 0x1c40785311029 0xfbc1bd4007902e 0x1c29d8814837f) (w 0x1e19185e5037e 0x227c0e0c1191b25 0x137c27d81a902ea 0xc8c299853b107a)) (q (w 0x1f1a0d4c5e50a4e 0x41c0ba8119113e 0x149c26f810789f6 0x6a421f83230bca) (w 0x73c09d8854839f 0x15920d4c43f0352 0x1c3c5ed885d0b02 0x17342e388170ee6))) (q (q (w 0x2ef44c441cf89b2 0x2640e741d18e56 0xdb41b4875709f2 0x17940df883f0352) (w 0x10fc1cb88550646 0x1fc03d808083a7 0x17940df81a9039e 0x1ee21f88550646)) (q (w 0x20fc03d81a10359 0x74c21f83970646 0x21c40728c6080f7 0xcd40e8407f907e) (w 0x1ec1cc4081907e 0x340c040407b8646 0x205c0d4836d00f6 0x215419185e5037e))))) (q (q (q (q (w 0x1fc42e407b887e 0x215403d838f0d72 0xc8c2f281bf102e 0x161406f407b887e) (w 0x1b1c1e28ce680ff 0x18413a86650daa 0x67c55c408180ce 0x17940ce810681bf)) (q (w 0x1ec26f843f0646 0x252c283890680f7 0x355a083c5b301ca 0x940b641a18946) (w 0x1a5a0b6c41516f6 0x10c08041a986a6 0x166415d403f807e 0x137c0c188de8087))) (q (q (w 0x2c4401641ad833a 0x73e011889e805b 0x32bc0e9c6971075 0x32fa0eac561036a) (w 0x1ac55d41d79726 0x7760c7807703b3 0x13fa0f1ca070ef1 0xd443e41e7863a)) (q (w 0xd64fb81730956 0x18c41c982bd096d 0x183c20b87db10fa 0x643db41ef8bc2) (w 0x62c0ef41f38012 0x193c17f86170b32 0x26449a41f98c9a 0x185c009859903be)))) (q (w 0x193410d864f0b7a 0x4a0ffc4df0016 0x1d12101c7e90936 0x802102c84112e6) (w 0x84e04c8077031e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,25994340335139282386731012),(3,8449622212786879537238),(4,16980385847),(5,163),(6,8043753310768690602117),(7,941314451910262888),(8,1351817),(9,14631420108),(10,7859159738451609305201),(11,63173975052245038164770949),(12,16980385975),(15,46732801024005),(16,52),(18,139102516093015),(20,9076843046387410673871),(21,846764701413228677),(22,604180029024783581220265173045),(23,1450159),(25,15436669071),(26,9408979014206107590818),(27,572014334193311791),(28,262473514868574742424249081900),(29,3837386693624247803957),(30,30831298046255601398726660),(31,581639),(32,249),(33,9408915964909090783389),(34,609133602644171260937963741264),(35,4685981958661636489263),(36,18777536198221792527885992874081648684),(38,20937612838342158098752097203698122770),(39,130302598029444),(40,138003005079700),(41,17614380567315887108058750832987373634),(43,9408979023553902657698),(44,794641),(46,1013427578130604118),(47,307043285808307049324398264348),(49,73752408055824055629127813),(53,9731907719),(54,9731907717),(55,5132058769976014962597928430387253),(56,3984965149813551693877),(57,563006585048834101),(61,8449622214986440482936),(63,508966138500931663),(64,153825244228826549612322434793800556757001),(65,8744783615018199654554),(66,9297717512285738139702),(71,1139538264443338925),(72,563012082338611285),(73,140202431127709),(74,572024226576769071),(75,572025879065714767),(76,15369347237),(78,2576175536713659888931101622157374),(79,8322211925),(80,8707894630471481794700),(82,7674638256168252833927),(83,73753182904656193364074549),(84,9150233644884560773188),(87,15101190289),(88,8214690364031748049416943219294274),(91,9076798001593970188423),(92,32040260844939416839438340),(93,69823915677937673894011027),(94,15503646887),(96,100067571884085),(97,68726725288021),(98,1751936542622015492),(100,1148557007495028789),(101,9150539923744082370614),(103,544997684701659233),(104,108309479489553),(105,85771907293237),(106,1071984270166769830),(107,53198639719288235845845128),(108,68725181653069),(111,936844940499099788),(112,32040334703977153670725636),(113,963886880704634934),(115,140202162233491),(116,3763586187287060717572),(118,38387305919393554151768093),(120,118209782145156),(121,139103322161238),(124,572025879400980509),(125,4612235519711112503325),(129,15503515783),(131,463925193283657781),(132,76775276002623161105023024),(136,68727664648261),(137,118210050556051),(138,15503581351),(139,12483698850),(140,183),(142,436901396899094583),(143,959370085461631123),(145,1035947775090065607),(146,6973598929323574829197),(147,9298167872246394560541),(149,57179973910533),(152,6509740049),(153,69826370838587),(154,38387970114800438842490927),(155,4686036006804967432289),(156,38388006967746843095203917),(157,136354877808745),(160,1139528365683712054),(162,68177841971287),(164,299615645572639806420794646594),(166,16980074643),(173,123709555335313),(179,32040223829836485148057604),(180,1324114368627269638),(181,218259904036963),(182,1139477233024032821),(183,140203169374423),(184,563017031214661709),(185,9408979014206577369250),(187,56080931938357),(189,38085258954455229361668140),(190,1315106069726666756),(191,9335065929974876872788),(192,314474553079813667132507963450),(193,15369281669),(194,77078097834465198557364381),(195,6973598929323239243912),(196,2576145826152643252826559937437740),(197,1450157),(198,837769598262722613),(199,11879686289),(202,16912449590),(203,1450129),(204,14351972260597132320786),(205,1787965339640856580),(206,15638257893),(207,11879702673),(208,68010010227982793272672406),(209,1368201),(210,450567),(211,1368229),(212,14499703850166802300972),(213,80273342496888),(214,127008962683013),(215,2515281262251981731506388088668188),(216,8120885333),(217,29140413759493),(218,563012082606710829),(219,64636226576301367564492584460723986436),(220,8191210148874046095505),(221,1010197459362789708318875598880),(222,1416267480067650672120021707233110163949305900),(223,1099002018566676676),(224,8121032758),(229,1806001728584532012),(231,37936842579973),(232,9150233644884560773190),(233,4649056922773817245740),(234,311998673001220384184714305582),(235,93547249999298835622253109557636209435323921796096044),(236,792721505079361671),(237,1148541614467752086),(238,779210707002597511),(239,102266259734690),(240,32039670517602760693694468),(241,1148557008233767008),(243,247613700076690809788850913286),(245,140204511600855),(246,38387859393793699971702821),(247,631425893670459594733103235254),(248,572024230469099567),(249,139103322144852),(250,8254881845),(251,628949711360505988119847649435),(252,631423777496845905530109313184),(253,572023680042459191),(254,572019281996005463),(255,631423777533779947516933554366),(257,1148544913673650366),(258,9298194926832661749813),(262,30239925592079),(263,61026586763311),(264,70126220505419381507285014),(265,8707894630471280337041),(266,38387453335714109019439118),(270,67707446749699107198189704),(272,76775866388575340004491462),(273,67102983767830900373586054),(274,70126220964835477874401430),(279,4686031507602916499503),(282,4685981958661032509487),(285,7674705811263181791377),(304,563017031214735452),(312,279807698249713506401535770640),(313,1237024),(314,218257487446025),(315,9798992004),(316,4686022496006152257583),(317,68727060734029),(322,14227767348),(323,34155991687203214269472790),(331,67625804152854),(336,8449622215536330580174),(341,20771662150581448055358514477337526316),(342,38085074311364760614322205),(348,262474421489161484301217841161),(349,103915527094429),(357,139654017433791),(359,32039670540121858879045636),(366,20937876497287303204485386083500482613),(375,46733271146501),(376,68725651185693),(384,982961267046061886760135213060),(385,1010193228048634083570570797104),(388,105016045355165),(389,1787985682753929225),(392,76171329691790631067328708),(396,74357719601440902302318798),(400,11953940565911115702276),(403,1031444175261311109),(404,1031442526463230085),(406,125358017388676),(414,495453140528324615),(415,12027736550504854511622),(418,69825297080375),(421,126457663250566),(423,4612235519711314026504),(425,8389091381),(435,15053020595190753755202),(437,4686036006805034360880),(439,1031443076219117701),(442,4685932413567103328260),(444,139646433435753),(447,3911146639523953696797),(453,237585),(456,131406673617037),(462,508966138500735047),(470,69826572378191),(472,62568921720526574835605640),(474,7637744768020833730696),(475,802222928558244485494326558790),(479,9408807865323961450646),(483,9003056068993060839629),(484,53332018831392),(486,4169459613798752854093),(488,468427692258238472),(502,138552828133500),(510,7268863929742976516229),(521,69827377619015),(524,8523395679932774629508),(526,4169432591650964299855),(530,1026920776303419446),(532,117108525670534),(535,999917878962077846),(538,1126023616599310493),(544,14647012066189342318596),(550,21104029996758604189170456233704349749),(551,7895769480027804713045),(553,563012082808430677),(554,4685941425712012869679),(555,30240126607365),(556,14647012062340917231639),(562,139096342003799),(587,68725651234869),(622,213861857525859),(624,15436906723),(626,2150183033198643116707902099070980),(630,62568405139633267327172741),(631,314474553079809162984198832194),(633,508960089374457885),(636,1062977070777794724),(647,85770027999260),(651,1823994135116398598),(652,9408839394919399743638),(655,7564052382712339865754),(657,123314344747336099095494722),(661,9408839394920943370390),(670,30225580708310576799989764),(672,1135007168903741493),(673,9371959419221404950654),(679,9297978754047796494389),(683,224854557515808),(684,30240126795781),(694,68725986926624),(696,67793163363561775000773786327532978220),(697,307041168527744598310457147414),(703,138554371571884),(713,262472306053440099686055247938),(714,9335097462319832735908),(718,17046528094),(719,5172623584951930275257692554887330),(720,139654017433774),(721,140202833797333),(735,631423777755140872551546732710),(772,68725986730013),(783,7637744766371566289032),(789,1103503968993730758),(793,16980476092),(795,4026982453),(807,140203706269886),(808,1135032458745126981),(812,1769950938648330244),(813,1787965337157812228),(814,12684025909),(815,1751958533056086060),(817,1823994134176776196),(819,8412535012124344885302),(821,3186967),(822,3252503),(823,307042076661112988414421516332),(827,9408879927867479441540),(830,3318049),(831,3350817),(833,3219749),(834,3252517),(836,3350821),(840,1318940),(842,3350823),(843,1769972931565568044),(845,1783483730447679532),(847,1819512527466643500),(848,1842030525603495980),(852,3285297),(854,3350833),(858,34088551882759),(862,1144031967324389497),(864,468429893093924934),(866,3252549),(868,3187015),(870,3252551),(872,14794766178158820032578),(873,14942340130748496445506),(874,14610298737421724516418),(878,224307217989731),(880,17047003262),(881,33539064520726),(890,8523409190731657134287),(898,170161456479584663999728471862468642512942),(899,1035945576267456614),(903,572019281996038231),(905,3691249671),(915,1031442526463623316),(920,105007051874326),(922,69827377405997),(924,1491011),(925,954848891298914397),(932,468430992672546863),(937,68723033800733),(940,1139537163924217958),(943,38085074302354262623354902),(944,105015575674934),(947,9076811514592278274198),(950,8449613206687674122437),(951,6174711813),(954,3557171245),(956,1139533865389334624),(966,4169432579004164341805),(971,2576175538225075449395465035399212),(974,8191250689517230866567),(977,1026920776303525942),(978,1139528367697264668),(980,508963938873499696),(981,6510272597),(982,10847365614963733708806),(983,53332421566486),(984,68727060865109),(999,1117012568181407864),(1004,1135032458007085123),(1008,172884213875458018691234231915361341915180),(1009,69825968529475),(1012,1148544913673674942),(1014,1116972980930379896),(1016,1144039658134085701),(1018,76471494886121419626586166),(1033,68725584339004),(1041,1315106070867517444),(1046,468430990793498671),(1059,7181500513),(1073,69827377741886),(1074,1139547059529613432),(1076,140200551743650),(1077,168797668231353641805062934865283362586652),(1079,876598),(1084,34088551882774),(1085,12819202210),(1086,140204713017557),(1090,136350247354464),(1091,262472306053458114634320543810),(1096,12818825270),(1097,69827377872990),(1099,9076811516241478590662),(1100,140202833264782),(1102,69827377872958),(1103,3691421732),(1105,262470492037476332793191841836),(1108,572019281996005438),(1110,1040450275608510599),(1111,227806962269875444903082770436),(1112,69825498669118),(1114,46733808074805),(1115,8191340761509778399374),(1118,75566940564456010818404530),(1119,69827377725500),(1122,62128917299232),(1124,9076811516241478590614),(1126,10847144912743133528070),(1127,34088551882790),(1128,1148557009711120606),(1129,572025875844210733),(1131,76171329691790631067287748),(1132,2576170584953502769928000296812610),(1136,468430989786751023),(1140,62128917299292),(1141,572025879132741702),(1145,69827377741871),(1146,117661570228358),(1149,62128917282848),(1151,1148555905367113890),(1155,30240126844950),(1156,32040297616812779986280454),(1158,6778749013),(1159,68726255525973),(1161,999903581418209422),(1165,508963388580823108),(1166,62128917282833),(1171,66528037576771),(1181,1103486374928408733),(1184,314470321470415540720478142508),(1185,69825297104947),(1187,436900846605959197),(1188,4612235519711716900941),(1189,47834259308599),(1190,57180980633668),(1191,68725987008597),(1192,572025879736918108),(1195,572025878663061566),(1199,123709488275639),(1200,103364630315148),(1203,1031444175731146949),(1206,68725651243061),(1208,68723033915421),(1209,68723168157725),(1212,563017031214342189),(1213,311992929939422362203222278210),(1214,563003285440167968),(1215,8302007728900203405472),(1216,8191210155471317213326),(1219,4058752127208035762198),(1222,572024230469492830),(1225,5839167510),(1228,972894631258914949),(1232,508963939007627272),(1240,56631157776406),(1241,1035944471051493460),(1242,37480722248663321169739820),(1244,508963937061052424),(1248,495453140528324646),(1249,64080005122493576140341332),(1250,495453140528439334),(1253,138546787590249),(1260,1148557009710989502),(1263,1787965339640979460),(1264,66527634972742),(1265,572019281996030039),(1266,9408884439714182652111),(1267,62129588469808),(1268,139102919516317),(1270,1116994974048518160),(1274,4161200147),(1275,9408979014206107541666),(1278,50583239434245),(1279,4501460462632102674469),(1280,47833453936695),(1283,17114833111),(1284,14228578388),(1285,74961370777932934717407352),(1287,572019281996062790),(1288,34155991781788153232621605),(1290,69822679752751),(1293,140200350449821),(1294,6936754982421794078865),(1295,508960089911697440),(1296,62129588469840),(1298,4685981960860727042128),(1299,3910970979345934680080),(1300,572025879736918076),(1303,4649056922774018572332),(1304,1013430327178821792),(1306,4686022491057880162372),(1310,1117010915222388856),(1311,69827176046639),(1313,109408386940936),(1314,140204712902839),(1320,9408979014756333183182),(1322,1135029716073300092),(1324,9408852906269715611783),(1325,7305658333200229924999),(1326,14227767350),(1327,1098997070629675155),(1328,9408307908583805730871),(1330,1098996520874180756),(1332,37480611392548597035008028),(1334,8560320689428623818916),(1336,57181114761233),(1348,68725584339012),(1349,76473561164678446676459677),(1352,999917878961684551),(1353,15033172022),(1354,122408425186410819356295234),(1355,119688342092277903713206338),(1356,1112515566226948150),(1357,4612194982366664065072),(1358,123159329734855),(1360,53332622442513),(1368,9408965512754081022158),(1370,572025879736934462),(1375,468427692862636064),(1379,98531291680774055686422596),(1380,161085299392611),(1382,477432143741042694),(1386,10847149425139122552871),(1388,131407076188294),(1390,6510329873),(1391,614092012668444265344075858053),(1393,62129319985231),(1397,9076770979996407218326),(1399,140204712829085),(1404,62129386848273),(1406,62129386864657),(1411,69827377520690),(1412,696387),(1416,1098997070630109317),(1419,6509797398),(1425,12684009522),(1430,5839020054),(1433,16980476061),(1434,139104999874717),(1435,140203706294462),(1436,110621398472192531379150926),(1440,9076811512942943682583),(1441,262161),(1443,1736771),(1445,8191250689517230932103),(1446,572025879736934494),(1448,123709957996701),(1450,9076798002144061571207),(1452,9076838537839242788999),(1454,123709958062237),(1455,62128917299217),(1457,10469425180),(1458,1148557008301646014),(1459,1130525566757953671),(1462,8301958157414907936913),(1464,140201759989950),(1467,9076798003793396162710),(1469,139103723774005),(1470,14698553488),(1471,67),(1473,311992929939435873002104389698),(1474,15053034108739421585474),(1479,2576128490155799620174094440783916),(1483,15436030057),(1485,563000534513369133),(1486,16040902799),(1489,55528894382085),(1491,1148557008704086178),(1493,631406847849362325410199158806),(1494,73753035317191154599231637),(1495,495453140528062471),(1503,1076422440597127248),(1505,15906668685),(1508,140204713033911),(1509,563003285440004149),(1514,6912925715),(1516,33539064520742),(1521,6644531285),(1524,62129185644621),(1526,15301812329),(1527,1148555359436914863),(1528,180229),(1531,309519165997522238921358417926),(1532,9408852905719624155286),(1533,53332421533776),(1534,508963937866604583),(1535,1139534415213011140),(1537,20605326119329653072614739004164243522),(1538,14757823148216879308818),(1539,1040455223477985427),(1543,544991085618315332),(1544,4027015221),(1547,116556353577044),(1550,387345855864545312),(1552,4685981960860726591535),(1553,136347495702609),(1554,32038674285319895036256262),(1555,508967238012510256),(1557,572013781216305199),(1559,2150173130585465956269840052797468),(1560,549710667369995814319500083332),(1561,130304879992992),(1565,119687567288493311217205314),(1566,68725181423645),(1569,47832917008437),(1570,508967238012370989),(1571,4685981958661636546582),(1578,9076901588234025877654),(1579,309519165997544756919495245870),(1584,16643981366),(1585,18777536198221792417160497933645725740),(1587,68726725238869),(1589,279808000370424893023302664236),(1591,69827377856572),(1594,508963389252026455),(1597,9334836216703174738065),(1606,14362001462),(1607,11073413173),(1608,119688268305299409180672066),(1610,3691249683),(1615,1013428127954239648),(1617,69825901322327),(1618,117660428451893),(1623,68726724976693),(1626,9408979013656820613174),(1627,382843355815747613),(1628,9335097462319832662180),(1633,1148540514217672758),(1635,10805444636),(1639,10805313564),(1643,418865005472260125),(1644,539804123523457941504101761078),(1647,6494042131851214160008),(1653,17046683702),(1654,100066363441206),(1658,9371648620262064889941),(1659,3910993502292410744876),(1662,57180846399558),(1665,9150598490336890331256),(1666,1117016417612955768),(1669,1139536611484385437),(1671,1148557008704282786),(1674,1148475086497046583),(1675,2292169807571370293487072987627524),(1676,623995532835148849703758168196),(1681,752698978908615518205776330785),(1683,631424986976103888759909777558),(1686,91812912316438),(1688,2535563671855448907461402672087084),(1691,2555846079644826301157929310846998),(1698,837764099563724943),(1701,1315106070464995332),(1703,37480611392548597034950684),(1704,37480611401557445557133340),(1705,846764701413171340),(1706,6174711827),(1713,136354743648361),(1716,76775866388575340004229286),(1719,53331481591837),(1721,1148557009710727263),(1726,1013428127954239645),(1727,69826370822199),(1729,4169459613796068098093),(1733,9150598484838996746360),(1737,100063679160374),(1739,1076430136238858262),(1740,3557064723),(1748,7859159740101682143365),(1752,69825095983126),(1753,508963937866588197),(1756,14905446626656480772125),(1759,1076480171736342663),(1760,2292174757820628414903070497103876),(1763,917558),(1765,53332152868893),(1771,57181114777617),(1772,1130537661385842884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2508504 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17f43dd80cb0f89 0xbcc07b85188197 0x7943c640f7896a 0xf8c02f835c842f) (w 0x227c2018401003a 0x761328739039e 0x17e6a581b70d01 0x173c5b38ad90859)) (q (w 0x6de2f9864d0c9e 0x120c06d8a9107a1 0x86656e813100d2 0x16d44bc8ae309c9) (w 0x204c12c825d0b62 0x86e13d8b0905de 0x2b8c03f862117c5 0x1e4044801280ff))) (q (q (w 0x4a044c0a50156 0x224052c3d907ae 0x173c0198bf88157 0x17cc2508d270286) (w 0x2b346338048843f 0x1ce40d2807f17ee 0x464065404984ca 0x2460a480908197)) (q (w 0x2b3402488e11a61 0xbac25a81b68093 0x1f22118c5fd088e 0x18e44488b6501ee) (w 0x2d44635800e8467 0x1fc01c84630c42 0x1cdc13d821b055e 0x1cc5848c3d0f8a)))) (q (q (q (w 0x21bc25080f706a6 0x3c08c87be801f 0x3e0108b970466 0x904132873900bd) (w 0x100a02fc89f0c6e 0x73c00e807399ae 0x213401d805f0ab2 0x2442b88410042)) (q (w 0xbfc30b81168437 0x1944dc41178c9a 0x8ce175811680cb 0x25cc31b82a50d22) (w 0x3c10d8021046f 0x2e5c00584a10be6 0x115c4d0400f8462 0x1884631421b839e))) (q (q (w 0x45a11cc45f08de 0x1cf40b182eb1646 0x3dc3db824112e6 0x201c25087630be6) (w 0x84007823103e6 0x20442278090801f 0x86c01d805f0123 0x203c408811901c6)) (q (w 0x2e5c0d8880b102a 0x297201dc00f1612 0x3de19a853314c2 0x3c01d87fd0fee) (w 0x1740d880f68077 0x3e007803b0e0e 0x246c1ad81110571 0xee19a83cf083a))))) (q (q (q (q (w 0x3fa007c00f0041 0x3de132873908b2 0x172088c5770425 0xabc0b3405d8362) (w 0x45e31b889f06a6 0xed4100838f07b5 0x19da100c077015a 0xf3c68b42138036)) (q (w 0x8c613287390436 0xcbc1ef8a550859 0x20dc3288c0f0802 0x281c42b423d879e) (w 0x8f4271805e848f 0x14ec10d8847140e 0x32c00785f10c72 0x8f612385fd088e))) (q (q (w 0x243c12d89fd01d1 0x99439c82410a02 0x8f4065800f08d6 0x111c10980e8847b) (w 0x20940f188290f62 0x32c1328739047a 0x3c280800b0bfa 0x15840e7803c83c7)) (q (w 0x90423580c30806 0x2d7c0cb871e807b 0x1e944ec84831436 0x4643dc837f05d6) (w 0x20543e88811174e 0x2c04f83ed1016 0x27e0f1800f0be2 0x99439c803d1029)))) (q (q (q (w 0x202a061c94f007b 0x27c06580c302ee 0x27e007850103c6 0x18cc212855f00e1) (w 0x2e9c0b98cb50fea 0x7fa038c4a10c72 0x137c0ce89e505d6 0x364c22987bd0187)) (q (w 0x2c3e280710f92 0x17408c84a10be2 0x112038c00f013e 0x19641e2868d0f5a) (w 0x2e8c1f28be9059e 0x90432888370802 0x1cc2ac4045909a 0x138c02f8023003a))) (q (q (w 0x21344e581a5008a 0x8dc00ec89f10ae 0x128439c80710012 0x2c08c85010be2) (w 0x116007809f00ba 0x15a02ec9e90025 0x3d452d40578942 0x1c61a3810300d6)) (q (w 0x8b2022c0450041 0x2a6c0da85a50412 0x1aac56383210ac2 0x1b5436986c50d9a) (w 0x30ec4624073879e 0x8040ef409f8ada 0x270c0968031021a 0x1b4051808b0576)))))) (q (q (q (q (q (w 0x57c038867700ea 0x111c10c871d032e 0x1cf4007800b0bfa 0x1fe450388070c12) (w 0x114401853b008a 0x5ce0bb87f68147 0x140408c87b70146 0x2822051c045001e)) (q (w 0x7cc05141b5808a 0x10c0fc41e3808a 0x12840b182eb166e 0x28c00785f10016) (w 0x6d43db89730e7a 0x10e02281e3100e 0x28e3f4819d03fd 0x6d43db804302e5))) (q (q (w 0x3e022800f0a02 0xbd4045819f0451 0xa12021c599022a 0x28ba007c045001e) (w 0x125c34d4045842e 0x5ce5848d550cb6 0x6d61ce8c2f0c45 0x1cc20cdc19b0d35)) (q (w 0x17cc0db843101b6 0x9da0f1c00f07de 0x202035c06b00da 0x1e40ec40818ac2) (w 0x18c009827703ff 0x18dc1a9823880c7 0xbc175859e8413 0x8720c5c00b0316)))) (q (q (q (w 0x12c034872d02b2 0xcbc019834b06b6 0x12e5cb8829079e 0x1ac13b8075030d) (w 0x1cb407780f5002a 0x36c58b81310e9e 0xfbc414804b086e 0x17cc0c58a51001e)) (q (w 0x57c10e404b8016 0xcc17589128317 0x1cda109c34b00aa 0x1c4211bc7bb0c12) (w 0x8dc4b987411bae 0x84c175814302b2 0xcbc019834b00aa 0x33640c34055972e))) (q (q (w 0x3d4049801500d6 0x1eec098871901de 0x84e005800f01b6 0x33419280511561) (w 0x3d404982770026 0x12c02a843701de 0x8e62f9800f07de 0x64c11ec1d5022d)) (q (w 0x81443c89070e8e 0x2fc411c823712e6 0x12c02a843701b6 0x294400783ef0c72) (w 0x1e741a5404b8be6 0x61c6d440558066 0x9dc394807d00da 0x10dc06d80f50262))))) (q (q (q (q (w 0x24c07380550026 0x18243a582eb02aa 0x2944025882510ae 0x2c00783ef0be6) (w 0x10dc05f818c8097 0x138417083b90bae 0x27dc2f089d911a2 0x2c1f785f30c1e)) (q (w 0x65c03584ec817f 0x36c098872d031b 0x55407383bf04ee 0x2e0c47d419385d6) (w 0x1d3c0a584f3118a 0x20a442680b70326 0xfbc2f98639082a 0x12c05f839b0e72))) (q (q (w 0x63438c4193801e 0xefc13b80db0262 0x224405b815501ce 0x17cc31c87bb046e) (w 0x23ea11cc00f07de 0x16ac07e87750412 0x1b0c19783b706b6 0x17cc06d80c5086e)) (q (w 0xf3c00783ef07f2 0xa1c11e42478436 0x86c1e7863910f2 0xefc0aa8204847b) (w 0x211c11e80db048e 0x3c05f8739172e 0xca440e420585d6 0x21e4483820b03aa)))) (q (q (q (w 0xefc13b80db019a 0x20843a08ccf01ce 0x25cc17580b7040a 0x17cc31c81930472) (w 0x64e007804b07de 0x36c098818d0e51 0xbac05b83bf04ee 0x18243a5815501ce)) (q (w 0x17cc0c9882510ae 0x3c02580bf07de 0x6dc0f188908097 0x3c31c804b0872) (w 0x8c2025c0210232 0x2de4fa88cf0d6a 0x5205fc00b1a1d 0x1a438c80430576))) (q (q (w 0x10dc197834706b6 0xf3c11c82370426 0xfbc2f987c50f92 0x2c007804b017e) (w 0x259c64784fa831b 0x348c4624193833a 0x1a5c1d4839d0d4a 0x32bc2d2820f02f6)) (q (w 0x5ee1e785611536 0x241c16a81910b7d 0xd0421b80db10f2 0x3c1f785f30b2e) (w 0x81c02286368323 0x18e432985810b52 0x75617585f3036f 0x9dc066832500a1))))))) (q (q (q (q (q (q (w 0x81c3d4405181ce 0x18dc230897b055a 0x78e0a588fb118a 0x2d640f180510e9d) (w 0x75430a801306fa 0x18e420a83cf016e 0x211c05f83ef0be6 0x12c2808191001e)) (q (w 0xb541e781b683ab 0x2d6402841b7816e 0x3c1f785f303c7 0x81630a80130096) (w 0x5ec10281930e85 0x1734301861512f2 0x17cc31c81b70b7a 0x14040c8800f108e))) (q (q (w 0x7560ea86090096 0x1440978bef0575 0x4c13b80cd00fa 0x331c3a5809301ce) (w 0x75442b860916b2 0xfbc2f9818d0322 0x3c02580bf0e72 0x1f409740518016)) (q (w 0x4c13b82bb019a 0x2d6404980e717de 0x1d041f785f3199e 0x3c05f882912e6) (w 0x1f6005804b0322 0x1f430a81e30025 0x20a40c889730e82 0xfbc2f980510f76)))) (q (q (q (w 0x146007804b017e 0x185422d80c11179 0x17941f785f30326 0x27946c984df001e) (w 0x1445f6852709be 0x178402b40518096 0x20202bc00b0be6 0x15041228cfd08ce)) (q (w 0x153c4b8810112da 0x21bc3e48b5d0e6e 0x36c39c83f90f8a 0x17cc44b832f03b6) (w 0x3c028843900ae 0x10241c684cc80af 0xb5432682030b7a 0x10e42f9805710f2))) (q (q (w 0x76c06d804b07de 0x9da02bc00f00a2 0x1c0d680130176 0x296437a805717da) (w 0xfbc20a80510872 0xd62003c00f0096 0x21ac264404b84ea 0x8408c800680a3)) (q (w 0x15e4ef8906800f 0xca203ecc950a2d 0x13840f74081819a 0xfbc2f980bf006a) (w 0x259c39340358016 0x1e25a80068177 0x231201ac1190069 0x33d4404418d952a))))) (q (q (q (q (w 0x19419c80e08323 0x300c116831b141e 0x160c0238c27188a 0x11b429187450d5a) (w 0x2b52070c3cf0792 0x1a5450789c51afe 0x11c45c2866f1146 0x1cf401b80cf188a)) (q (w 0x38408487fd1366 0x23142648191091a 0x23ea070c847079e 0x1720c8c8590322) (w 0x11744bd885f0736 0x23ec4628a1f12fa 0x21643f98809079e 0x1764238007082a))) (q (q (w 0x9d405c817d1b31 0x1a2400f8061042e 0x6ec0828c1d152e 0x123449383cf143e) (w 0xd4c0de4193918a 0x27a4403860512f2 0x23ec462844b124e 0x8b20ddc4150326)) (q (w 0x31145c286ad0432 0x1ff44d98037019e 0x249c1e780070212 0x64c462848d11f6) (w 0x9cc2174037882a 0x6ec00980370682 0x17f422388c50906 0x42602e88470972)))) (q (q (q (w 0x1a1413a88231b31 0x7c2468a970172 0xd540f040b980c2 0x18405c84c70786) (w 0x7e0828c1d003e 0x42440187e70792 0x176423841500ba 0x17dc1a08b770025)) (q (w 0x120c22580e1085e 0x249c47d88c50e76 0x38607f80db000e 0xf244a380b91839) (w 0x38440187e70e96 0x211c02e81050322 0x1c20a85fd088e 0x137c047405d8972))) (q (q (w 0x22c0198a8b033a 0x54c10e85df0aea 0x2afc397822b0fe2 0x16c034842f0f52) (w 0x41406d897b10be 0x105440480ff12fa 0x1741be8369000e 0x211c25c85fd088e)) (q (w 0x112c2418927079e 0x2e600588c511f6 0x106410c801b00e5 0x64c246850100a2) (w 0x120c22580b9006e 0xf3c49388c511f6 0x46c02e837d082a 0x211c25c85fd088e)))))) (q (q (q (q (q (w 0x7c42c40378016 0x211c01b88030fce 0x1741be8007082a 0x2a5c07b80ca803f) (w 0x1741be8927118a 0x7c0c888470972 0x11b44574037800e 0x200c3f3874b06fe)) (q (w 0x19c0308847006e 0x7c20a80ff020a 0x227c6a78636803f 0xb641078646806f) (w 0x2e625c80ca80bb 0xd7418e831b00bd 0x1304235857301fa 0x17e44f86370482))) (q (q (w 0x3554201890d03cd 0x167402f40cb9612 0x6940f480cb097a 0x1c05c8637113e) (w 0xda05cc11b003e 0x4643db87ff0236 0x277c03088cc81c3 0xe9434681cf06b6)) (q (w 0x113434b869b146a 0x117c46988930f2e 0xd1402e80e10c0a 0x1f343ff84c1097a) (w 0x1edc12080071012 0x160c05b40e18232 0x6466bf82d70213 0x9c2084c63f0211)))) (q (q (q (w 0x64408485a9142a 0x1edc3ff84bf1006 0x1c404814f0232 0x130c1e788028213) (w 0x7c05c80e10212 0x7c0a58b628173 0x7a406540e18172 0x96c3a3805f034a)) (q (w 0x384120814b0c6e 0x1cf202fc0b9003e 0x7c05c805f0296 0x17e08c8d93003f) (w 0x16741a2809514d1 0x100425e846b0b5e 0x7a40e785590806 0x2e631b824104b6))) (q (q (w 0x99439c853301d1 0x46c1bc80b90a72 0x2e602f801f000e 0x272c18981751971) (w 0x11b461e8403113e 0x2e5c5f6850f09be 0x7c02f80b90a4e 0x29a200fc01f182e)) (q (w 0x19fc1b3405f8266 0x9646a8825a8173 0x12342ab85228197 0x3fc5d189de81c3) (w 0x2a8439541098482 0x6f6259876c8377 0x4420eac10b0355 0xc4100411185a6))))) (q (q (q (q (w 0x764085806b04ee 0x7340a98c7b025a 0x2c03b818f05a6 0x2ac03a81aa8063) (w 0x63e0358161076a 0x63c05680790025 0x2b603581611a06 0xfd43b385c50869)) (q (w 0x63e4af87c682c3 0x35a2016c02d0819 0x14c41ad41cd844a 0x7860cf8cde83b7) (w 0x18dc1a982af1145 0x1234243846f1856 0x55417382fe83c7 0xb34685802f03cf))) (q (q (w 0x12340d7402f8016 0x263426d84e9090e 0x2d6424181ba835f 0x21240d7883f00e2) (w 0x6be1f783f90fd6 0x53c39589ed03b1 0x25842148155035e 0x17142af811b1ac6)) (q (w 0x2f0c42a88350c06 0x184c59982cd0c3a 0x9da017c02f166a 0x18a0d7c4290652) (w 0x1ac018887b0762 0x47c4f485e1032e 0x18e0058155059a 0x10a413b83fd14c9)))) (q (q (q (w 0xbe01788268377 0x3b20f7c0230641 0x31840a587eb1092 0x104413802f0e9a) (w 0xbc01a885c805f 0x384263402f8082 0x21541e787eb1092 0x160c0658646806b)) (q (w 0x38416c88a881c3 0x3861208849107e 0x62c3e780110b29 0x45404582290b36) (w 0x674088887b032e 0x2eb2008c00b09be 0x4463d8d69034e 0x3842fb819d09be))) (q (q (w 0xd425e814f0e56 0x177c31c88550c3a 0x2014236874d13d2 0x2c0208827005e) (w 0x18d2008c04118c2 0x184c086893b0106 0x12f40848a96806b 0x20d423487eb1092)) (q (w 0x11745c786468107 0x16c0ed40e188d2 0x3841cd83330316 0x354a02dc1970b06) (w 0x62c3e7806b00f2 0x20fc08a82290b36 0x5e40ef808b00b6 0xc443d825b006a)))))))) (q (q (q (q (q (q (q (w 0x20d416687eb1092 0x21541e781550482 0x65c413846d0e9a 0x131c0a7800b0e56) (w 0x1d344f48083079e 0x3184413885508da 0x1040178011100a 0x44503885c8023)) (q (w 0xc2409f40118082 0x28f4017c10b023e 0x2d640aa81ad035e 0xd600583ef0bee) (w 0x20d42b081f10e09 0x117c0f1883f006a 0x11bc24688550c0a 0x11ac40288490fd6))) (q (q (w 0x318424184730e9a 0x12b421480ba80b7 0xd601a80710966 0x201401a8b4d107d) (w 0x1cac239874d08d6 0x28a201ac85516be 0x1c400a8083854a 0x2ec09b883e8177)) (q (w 0x2d7c3958035106a 0x11cc3a6846b100a 0xd642d805b10aa 0x2c0aa80ef005d) (w 0x209c0088034805f 0x6b413b40358082 0x16e1f785f716b2 0x36a403a806d030d)))) (q (q (q (w 0x4a205dc00b02aa 0x31c085811f024a 0x2872070c00b02aa 0x2d62084c2c902be) (w 0x358c0e841118bee 0x105405d897b0746 0x20442a87eb1092 0x1cac0a784c6824b)) (q (w 0x21541e780bb024a 0x1d3401a845f08de 0x216c235880508e6 0x49602088270022) (w 0x28f413b8b4b0a55 0x12d417580e702aa 0x4a60f7825a81cf 0xd442e812501cd))) (q (q (w 0x11ac40284730e9a 0x104413801110b6 0x2400c87c68023 0x30c4442897e806b) (w 0x103401680d3085e 0x10e41f784b91622 0x216c3a68479100a 0xb60058011006a)) (q (w 0xb42f280fb1069 0x1d3423c88050c0a 0xb6008803510b6 0x34e24c849f0541) (w 0x215400884a30059 0x282c21a8122805b 0xc8c5aa8b670bee 0x20420681bf0852))))) (q (q (q (q (w 0x20621c83ef0bca 0x158461785890b49 0x1bd4006841881f7 0x1124225898d107e) (w 0x36005843907de 0x2c4400b897f0c55 0x10e426783ef019a 0x282c0b08122819b)) (q (w 0xdf40668419147a 0x212425c800d01f6 0xfe408d86050fd6 0x58c21c84cf0782) (w 0x2c42a803510b6 0x133c04088351ac6 0x36251843902c6 0x18da066c65d0055))) (q (q (w 0x3ee2c185a50c42 0x48e01a885b10aa 0x324429089df1a59 0x17dc120839b0682) (w 0xabc3f085a4824b 0x157c31281f10552 0x334087832709f2 0x20fc26f819d024a)) (q (w 0x212400d81830246 0x216c42a86050fd6 0x344028163006a 0xcc21b40cd90ba) (w 0x10d408785c5027a 0x315468c403387ea 0x137c2fb83690682 0x68408482228247)))) (q (q (q (w 0x8841a381ab0216 0x137c0ce81238246 0x28f407d883f0bee 0x215401a885b019a) (w 0x2c42e800d02c6 0x4fc00d81d4819b 0x3fc03880db13be 0x19fc5a68151107e)) (q (w 0x32441b388870476 0xf041e983c50e56 0x212425c8415019a 0x58c08d88550fd6) (w 0x34402847508c6 0x2c01a885b10ba 0xc9c53640cd98c2 0x4b207dcb7d07ba))) (q (q (w 0x1d4036810f030e 0x60c0b180fb1a06 0x21240928b510016 0x34402885b0fd6) (w 0x4ec26f852710ba 0x6c0668855006a 0x3ec51e812281f7 0x17dc26f81190f8e)) (q (w 0x58c42a80350276 0xb40668527001a 0x336005801110ba 0x20d407dc7b11009) (w 0x33401a885b10aa 0x4442e802d001a 0x4aa006c0110946 0x168c402402d863a)))))) (q (q (q (q (q (w 0xd442d874d08f2 0xe3c56f40cd8022 0x17345b883dd064e 0x5bc0f582eb0b7a) (w 0x48c51e821e8247 0x30c0b78d0305d6 0x30e2f981630942 0x30c41a8d6308a5)) (q (w 0x2d442688439100a 0x3425080cd02c6 0x2154008803510b6 0x10e404084ce801b) (w 0x36020800c8023 0x852040c91d0e55 0x30e16c820d17fa 0x52c066c00d11f5))) (q (q (w 0x48e413874d10aa 0x202066c0cd10a9 0x47c0dd80f500c6 0xb3442a800d02aa) (w 0x187a040c8270bc2 0x50c51e807500da 0x1d60cb8155011a 0x4b451e802701ad)) (q (w 0x15403c842f025e 0x65c0aa80750f9e 0x9c24184c2804f 0x53c395803110f6) (w 0xb3400689e90992 0x2c4138855079e 0x1560918081088e 0x1b40c5810d1a89)))) (q (q (q (w 0x55420c80750056 0xc4005887b032e 0x111c47d814f0e56 0x130c2418055059a) (w 0x48c0408855079e 0x2ad2015c00d104e 0x15a4243848d171e 0x308c09c8a25169a)) (q (w 0x4ec42a87eb1092 0x9da018c83f10aa 0x1c405d8a3d01c2 0x2154006891d0e56) (w 0x35a40d1820080ab 0x20d40ce84df0132 0x21ec31c885512a2 0x1cac0cb82ff03ce))) (q (q (w 0x2f2c15288fb029e 0xc42fb8055100a 0x216c091800d02aa 0x2c41388550056) (w 0x1cac05d80e68063 0x9a02ac0cd029e 0x12d41758185088e 0x3340a3814f0e56)) (q (w 0x1544028bcb054a 0x209c015885b0246 0x9e018885d0be6 0xbac02182bb03f1) (w 0x51c0a7872b096a 0x21742f98027019a 0x2c41381230062 0xabc34d402798c2))))) (q (q (q (q (w 0x18dc0c7402b8552 0x9c01a885b0562 0x30f43a640318e9a 0x2014013803510b6) (w 0x34c00840318062 0x444a888348023 0x216c0068855004e 0xc40138163006a)) (q (w 0x21742508b5c8023 0xc401384390022 0x54433e86868023 0x9040d980ff1a96) (w 0x3743b7853c80ab 0x1560d2805500db 0x154034806d0201 0x216c4a881a50972))) (q (q (w 0x343f58027006a 0x215442e8c61100a 0x4600880310236 0x12844b682a50465) (w 0x216c00680110be6 0x9c0188163006a 0x2c0ef400d8016 0x9e005887a8023)) (q (w 0xaea018c00b11fd 0x2c20c40558016 0x1c6005886880db 0x315a005c00b03f1) (w 0x10400640758552 0x1e63d187b6801b 0x4540458d970451 0x1cac0cb82ff00aa)))) (q (q (q (w 0x218c16a8b5f02aa 0x278c41f848b01ca 0x318442a800d102e 0x2dec42d84730e9a) (w 0x217442a89e3107e 0x311a040c00d102e 0x205c072883f0276 0x1e7447a408d801a)) (q (w 0x88416585a1044e 0x47a04cc0290632 0x4543a687ed00aa 0xebc06a89710206) (w 0x6b401a885b0766 0x10d44b340cd833a 0x134c04c80cd0b8a 0x3360ce84df001a))) (q (q (w 0x332060c0c103ed 0x1ec46b8d05080a 0xd426f819d0bca 0x9c0dc801080f7) (w 0x10d408781090c32 0x34146c587cf07ba 0xb5404182fe819b 0x123c1ba408390c6)) (q (w 0x2a41c2831f185e 0x2124006881712e6 0xeb404685010fd6 0x332054c00d102e) (w 0x134c05283d907e2 0x216c05780830906 0x2a40cb8855006a 0x23403d88351ac6))))))) (q (q (q (q (q (q (w 0x1d34120844307f2 0x209c01a885b12e6 0x3442a885d0102 0x36fc1d780d480f7) (w 0xc441e38b7d07ba 0x120c108408389be 0x9dc0728083099e 0x20e1b785e514be)) (q (w 0xfc421a85c50131 0x65c056849d1462 0x67413b81030106 0xdbc0468a5f09be) (w 0x216c4b9874d0bca 0x215442e8827006a 0x2012041c00d102e 0x205c07280831326))) (q (q (w 0x42c5b64083801a 0x23605687cf018e 0x10d419685bd0811 0x56c046836d07e2) (w 0xfe405481970176 0xd442d89730e9a 0x358c41a8855104e 0x1ec041883501f6)) (q (w 0xd442d8855110a 0x1ee42e8081104e 0x1d4c12281ef0095 0x11ec36a86c512e2) (w 0x1ee03d8c608097 0xd441f89e3104d 0x216c006881716f6 0xb6a040c85d10aa)))) (q (q (q (w 0x23cc431863706a6 0x402041c6d10d76 0x394108408d8836 0x205c0ce81190f8e) (w 0x1ec313409990ba 0x29642e80810c0a 0xabc2488b8f1885 0x4643e380990153)) (q (w 0x217440b88490fd6 0x20441a800d107e 0x215403d8261014a 0x5c4040885d0c0a) (w 0x2174302885500f6 0x3946d840998102 0x218c4798cf6814b 0x29463040ad891e))) (q (q (w 0x3440b809910ba 0x315c1e58a248133 0x12442478c2b0152 0x4ec45f8c610552) (w 0x205c42487eb03fa 0x1ec04c8501001a 0x1ee42a885d0102 0x372c3e38bbf1791)) (q (w 0x1d3440b887d0abe 0xf3c006886515de 0x2dec09d8035104e 0x1ec42a881710b6) (w 0x166402a4035801a 0x17c40b1800b0c9e 0x18dc3e3400b85d6 0x3941208d368103))))) (q (q (q (q (w 0x2124052c2af0133 0x1f1c03d8639102e 0x46401a8081001a 0xd60528636801b) (w 0x16ac2c5809b144d 0x1ee0bc84e70b4a 0x8a2006c0410019 0x67c0f080890722)) (q (w 0x54c03889810022 0x1060a981dd010e 0x123438280750c6d 0xf3c2988139090e) (w 0x1c65a686051856 0x1d640487ab1055 0x224444c8b9d166d 0xb640b340818f96))) (q (q (w 0x22605b821b0322 0x5640a1808b0021 0x16c39480ef029a 0xc4c0de802714e2) (w 0x67426f84fb011e 0x211c044883d102a 0x3b2045c1750bca 0xbc3a5809b8296)) (q (w 0x137c27d81bd00b6 0x14ec5cb8845102a 0x5d40f4808b0a4e 0x99439c824104b6) (w 0x96a017c00d0bca 0x22e1e782170112 0xbc42689cb10ae 0x16aa052c00d0482)))) (q (q (q (w 0x13dc022855f040e 0xf3c05b819d09be 0x216442188510dc2 0x2ce2054c00d06f2) (w 0x73c2dc8a35180a 0x2240b587090002 0x1a6c0e586a1022e 0x2544698177108e)) (q (w 0x226120825b0c0a 0x147c2bf82d51865 0x30427b84fb119e 0x331c48483ef0bee) (w 0x143c422881509be 0x224293853b172e 0x9940d2825b02ea 0x5dc2f283f90482))) (q (q (w 0x181404a88d312e6 0x29401782a9001a 0xa942f280a902ee 0x20e4417808a805f) (w 0x9040178bed1066 0x23c008402f801a 0x13c54e812701be 0x38421b81130e82)) (q (w 0x1c84077840702b2 0x6f457c805b00da 0x13dc27d83930626 0x202c0ba83ef0bee) (w 0x14ec120817704b6 0x137c0d6819d104a 0x207400685e5103e 0x1ce404d4011805e)))))) (q (q (q (q (q (w 0x5a45ec402f84ca 0x196415b868d038e 0x15cc06280dd0d5e 0x13e0f482650e72) (w 0xac02bc90900ad 0x13c30282a9012a 0x96c5d181e9005e 0x99439c8241034a)) (q (w 0x340088539108e 0x83c1038c268113 0x21641e780b7008a 0x4429c88470112) (w 0x15c34d4045801a 0x221a02bc2650e72 0x11443d48c210ac6 0x15c09a805d142a))) (q (q (w 0x1ce4120804f054e 0x13e0f4800d04ca 0x1814154809500ad 0x96c5d181e9009e) (w 0x14e41208177034a 0x20ac410804f801a 0x460088045104a 0x30a022cd6f0319)) (q (w 0x18da02ec241041e 0x17406540118022 0xf3c05b803d06fe 0x205440887f70a76) (w 0x99439c824102ee 0x206a01ec00d003e 0x3400f803d00ea 0xf8c0c4403d8022)))) (q (q (q (w 0x1b420083cb0906 0x3a400d81cf005a 0x96c027880b03d2 0x208429d81b10c6e) (w 0x20943fc882b103e 0x99439c8241007a 0x342fe8011088e 0x9c41c58a688023)) (q (w 0xf3c0c88583042e 0x1154132873900e2 0xf600682410a66 0x218c44e85090161) (w 0x65c17f82d5119e 0x353c07b814f0e52 0x99439c869b0d3e 0x331c31b82a508aa))) (q (q (w 0x96c2998847005e 0x1ca202ec00d0482 0x215c06d806300b2 0x205402e82a90dc6) (w 0xf4017874b03f6 0x3429988470c6e 0x70c4698036807b 0xbc1208455007a)) (q (w 0xf60068533108e 0x64412d80911a9d 0xf400f88150fee 0x11540fd8637005e) (w 0x211c13287390482 0x309a017c00d0a66 0x34299820f11c2 0x18c02c872e807b))))) (q (q (q (q (w 0x7c6dc885f0ea2 0x277c40d86630056 0x26435a89f501b6 0x18dc10b8a2f0ebe) (w 0x21641e7821b007a 0x99439c8241005e 0xbe0068533108e 0x2e8c26d860b0601)) (q (w 0xf2c2d389b51146 0xe2c138822d078a 0x2ebc1328739006e 0x115432f86a30d36) (w 0x160c6bf82410a66 0x5240944037801a 0x25242b0862115f2 0x18145a684ef02a2))) (q (q (w 0x1ce407b803712e6 0x1a6c362863704ca 0x160c6bf869f0cfa 0x34120853308aa) (w 0x1660f28d82806f 0x20842c18637006e 0x14cc01788251056 0x3aa008c00d0022)) (q (w 0x122c080835b007e 0x964122894304ea 0x19b400683cf124e 0x1761168302805f) (w 0xbe34d8cf7005d 0x139c098822d0b55 0x1a941e78ac7000a 0x652031c6590d96)))) (q (q (q (w 0x662038c00d02da 0x1a0426e85b917f6 0x3044017407582fa 0xbc0fa8278805f) (w 0x36cc12e4089879e 0x112044c3cf0112 0x249c34f8a690296 0xcfc3648680808b)) (q (w 0x1440338cfd02fa 0xf3c493810511f6 0x19c01189a08117 0x53c02e8ac68047) (w 0x1a1404586c90d4e 0x5f400186810d12 0x323400f83f900ea 0x8c2c4858b079e))) (q (q (w 0x1b3a001c00d04b6 0x16ac19f822d0d5a 0x2d0c02885630d82 0xf3c00689270326) (w 0x27fa00fc5890b16 0x17608089a10166 0x1b341168a11158d 0x2fa436986d50d56)) (q (w 0x53c02e80fd016a 0xf3c4938063003e 0x96c01185890b16 0xfc1ad401f801a) (w 0x7c001403f80c2 0xa9c14782911162 0x1c4022860d051a 0xf3c01f8089042e))))))))) (q (q (q (q (q (q (q (w 0x2b1a001c58b001a 0x1b3445889570556 0x1814154802b19ee 0x249c2c585890006) (w 0x341e78089042e 0x1a043648ac68007 0x7e337817d070e 0x7c1e684e700a5)) (q (w 0x12342d8825b0046 0x11411a8279090e 0xf3c10b892700e2 0x7e0068133019e) (w 0x181444e827919ed 0x85c0018133003e 0x446e383cf0112 0x3400881c1108e))) (q (q (w 0xc0088cea8007 0x3114023802e8007 0x3429983cf0b06 0x11467b8ab4803f) (w 0x11c622801f0266 0x3429983cf0b06 0x3429988471b8e 0xe008800319d6)) (q (w 0xe00180111525 0x2312008ccb71169 0x1c3ac85f11ae6 0x3429d80b705aa) (w 0x52c577873e803f 0x1c0128141003e 0x5dc40c401f801a 0x34003801f0f92)))) (q (q (q (w 0x370200fc00f0232 0x249c58b810500ce 0x7c0014023801a 0x16f46ec401f801a) (w 0x17c44a681b70626 0x18e440787b912f6 0x211c4938007001e 0x2314241856d0a76)) (q (w 0xae00688fb08be 0xbe47d811d1189 0x116098841b1bad 0x5403581030081) (w 0x10c02a8041823e 0x55404980450e32 0xac01782370f7e 0x7c29d8445001e))) (q (q (w 0x120c00180070bfa 0x282015c00d118a 0x188c03b880d0abe 0x2e6c301803102f6) (w 0x18e424184bd036e 0x90440785f10a76 0x1540a7871f032e 0x3400386090e7e)) (q (w 0x21c1cd818a805f 0x47c00a807300d6 0xbc474846f08be 0x86c021819700aa) (w 0x203c3dc873f0e3e 0x249c00783f9000e 0x34304853b108e 0x102017c14f028e))))) (q (q (q (q (w 0x7fc66140318126 0x10c02a8031002a 0x8dc3df8719032e 0x3c31c802f006a) (w 0xc00f853b108e 0xac0a78147001a 0x5dc6e3401f8232 0x1c00f802b902a)) (q (w 0x206200fc00d0006 0x3400387b90192 0x8c67e8050805f 0x249c2998335083a) (w 0x8e00688fb079e 0x8c40c8a45005d 0x3c1fc88c50906 0x14cc4238003000e))) (q (q (w 0x32a011c00d003e 0x1f24500882d0482 0x14cc0178025066a 0x8c0a58119001a) (w 0x14cc4238003001e 0x215a011c00d003e 0x3c0118815004a 0x8e0068003000e)) (q (w 0x2e6c34d81d30881 0x822017c241092e 0x86c017889f1b66 0xf3c08c87b9007a) (w 0x14cc42388150fa2 0x3f414b402f801a 0x1214185803b013e 0x249c1e78c7506b6)))) (q (q (q (w 0xc619a800d0a66 0x261c3a484890099 0x310c16e81070f5e 0x1f9c08c87c501ca) (w 0xbc19a8bd50062 0xc00386390046 0x3400f8533108e 0x40758bf0803f)) (q (w 0x202c0bb8a928003 0x7c001800d000e 0xf9c4bc81d68047 0x252c4d8829715c6) (w 0x14ec0728c43020e 0x2a4c017c335001a 0x1c40587791052 0x3441288210faa))) (q (q (w 0xcd45d589b08063 0xc0188022806b 0x9cc4644003803e 0x21042fb801f8946) (w 0x17dc54c40238012 0x10e41398aea8063 0xc4c5ff81948077 0xc401d832f06ae)) (q (w 0x8e006853b0046 0x243968165193d 0x640bf87188077 0x3fa01ec43907f2) (w 0xf4c01d80311682 0xfbc21c80230782 0xb5c03d889e8047 0xcbc607826d06b6)))))) (q (q (q (q (q (w 0x232444b883701b6 0x17dc60384a300b6 0x904004885f1082 0x10621c800d0a76) (w 0x10e5ff80d10079 0x1161fc84b9010a 0x1041e083d30075 0xc006853b008a)) (q (w 0x18da011c0030046 0x2442f80e9009e 0x9a01dc4b90ab2 0xbfc31980790aee) (w 0x307400282a507ca 0x414033806101fe 0x6438c8165032e 0x65400181f31686))) (q (q (w 0x9e01180030076 0x201c2fb84a30039 0x3400180091082 0xf1c0148012803b) (w 0x177c26f819d00de 0x157c59987368053 0x6421286670022 0x4c24f84d28077)) (q (w 0xa4053806f0aea 0xec2ef84df033a 0x14ec0f980190f7e 0x6540188147001a) (w 0x8c0138003003a 0x99402187cc8027 0x4c39c8b090fde 0x4e006853b0006)))) (q (q (q (w 0x4c00ec0f31031 0x2442640138006 0x4e001801310de 0x15a011c2b11839) (w 0x1c4c2ac809506a6 0x133a013c60512f2 0x9e444983c10906 0x7a014c6050b16)) (q (w 0x5a00fc0270062 0x35f403684291332 0x1d4437a84a3115a 0x333c00f80179086) (w 0xfbc21c84b90046 0x1940a8401f96fe 0x1a7c02b867d039e 0x25cc29d8353034a))) (q (q (w 0x34302809511a6 0x12e44b980170077 0x5e0a383ef0872 0x224c51f87a9110d) (w 0x119c04e818119ee 0x3e417883530ace 0xcbc44b40418c0a 0x218c0a8848315fa)) (q (w 0x12e434f8cf70cfa 0x10401483530a76 0x3429d860512f2 0x7c00b8031028e) (w 0x5c67584390972 0x3c40e64017803e 0x6b426f819d047e 0x1f642fd80bd160e))))) (q (q (q (q (w 0x5c39c87dd0fe6 0x5e30e800d0a76 0x5c40d80271919 0x206c01d8c8c803f) (w 0x5e25c8017003e 0xf940be8ac90b71 0x19c00282451b32 0x1ec407f810500c2)) (q (w 0x9c52e860512f2 0x2d1c0098003002e 0x160018013002e 0x41403380e919d5) (w 0x2d1c00288090f62 0x160018013002e 0xfc2098d3102e5 0xf4c57e802d04f2))) (q (q (w 0xd4c30289790a76 0x164c449401f801a 0x6a451f858b06d6 0x9ec00f81510cf6) (w 0x3430289790a76 0xec29d804114ba 0x343028979168e 0xc25c8005002e)) (q (w 0xf1405c401f8026 0x1940168a8902a2 0x4643e580e9039e 0x202413d8c3d0f62) (w 0x14ec25c8005003e 0xc0098017168e 0xd4c0cd4005801a 0x1bac354822c802f)))) (q (q (q (w 0x279c44983d30926 0xd942a888511442 0x141b181c50392 0x14ec00184b90026) (w 0x17c60e4005801a 0x236445440138b06 0x8bc09a83c50796 0x201a00fc53b008e)) (q (w 0xd44288402783e6 0x36e403e8271184a 0x2d0c2c18013054e 0x414030853b183a) (w 0x7c60e8059001a 0x160c006853b0972 0x1dd40f6825c8027 0xa014c059001a))) (q (q (w 0x3429d87e30026 0xf40424013800a 0x972016c4b907f2 0x9c2018cc1102ce) (w 0x4840998039078a 0x4418e831b0062 0xe2c01b802d004e 0x12e400f85830a76)) (q (w 0x33dc3214011801a 0x17c12c85b10486 0x7c0088583006e 0x14ec014800d0972) (w 0xc00e8583001a 0x14006853b0fc6 0x643e540118026 0xc008885f0012))))))) (q (q (q (q (q (w 0x11c1a8882c8023 0xd4c082803719ee 0x18144bc8ab50a76 0x40be4013801a) (w 0x19ec33c86830cd6 0x16d419c815104b6 0x11c3a4882d07a6 0x2ad401b8cf70082)) (q (w 0x13bc2b0860512f2 0xd4c29d80130b06 0x3429d87e3001a 0x20243d8817c8003) (w 0x227c0628d7d0d02 0xabc0198ceb0a86 0x3074397806701b6 0x128c5a1810501fe))) (q (q (w 0x8c3a881571036 0x140425c80010fe6 0x10bc1e08a428027 0x7625184391afa) (w 0x74404807f0091 0xabc3af80db01fa 0x25cc31b81a50ea2 0xd4c3f9853b0482)) (q (w 0x206c0098ceb001a 0xc25c80110002 0x160c0144001800a 0xd4413481008023) (w 0x28844f086430a1a 0x15442a9886f10a2 0x14ec00280010aaa 0x2fc40c4001801a)))) (q (q (q (w 0x1cfa002c00d000e 0x3400389730016 0x340038c8d0952 0xc006800f000a) (w 0x12a400540058002 0x1c002880e8017 0xbfa002c00d0002 0x1a438f8197194a)) (q (w 0x2e7444c80db0202 0x1c0ae82eb166e 0x40018501001a 0x5dc0ca4001800a) (w 0x16006800102da 0x4e00481fb10bd 0x105435e802510bd 0x4d40998c24803f))) (q (q (w 0xcf42da85ad04b2 0x160c38780111382 0x5140028013003e 0x429d80030972) (w 0x9d40464011801a 0x30bc36a80830096 0x28a412c8567048a 0x14ec0d888bf18de)) (q (w 0x6d2009c00d075a 0x2bf413c834f18ae 0x3429d83d300d2 0x1d8445b401f8c0a) (w 0x7640558077093a 0x65c00a806b010e 0x33b439b811f0e32 0xac400f81190972))))) (q (q (q (q (w 0x1cd40568013054a 0xd4c0d884b9075a 0x5dc6758b7f001a 0x4c50480e28027) (w 0x340bb81b1082a 0xba009c17710de 0xcd44f080e5165a 0x20b467b4015801a)) (q (w 0x33ac1a98ab50e6a 0x3429d833513c2 0x4425c8013002a 0x652008c0010006) (w 0x3400780251a2a 0x4008853b000a 0xbac0514005801a 0x1efc3de85f10952))) (q (q (w 0x4642a785410ac2 0x5dc002800f004a 0xc008800d0002 0x46400587be801f) (w 0x5dc0088003001e 0x36c01a400b8002 0x3429d82eb0102 0x2c00a85010c72)) (q (w 0x4425c8001000a 0x1f12000c1190006 0x215c002c0090032 0x371a004c0010006) (w 0x44413b400b92e6 0xb5409f83df0216 0x1b7446780db0b72 0x128c00d8bf11746)))) (q (q (q (w 0x25402b86a11212 0x20f44228241034a 0xd4c006800710b2 0x2c3a581630c0a) (w 0x1c42c8dc711a6 0x40018009001a 0x15c2004c0010056 0xd74401833301b2)) (q (w 0x73c5d1801d06b2 0x1a4080801701b6 0x1a8407b867d02a2 0x11543a5869b0d3e) (w 0x1f9c25c824112e6 0x1cd41a98533108a 0x1c42c800510ae 0xc40a8dc7001a))) (q (w 0x2272001c0090002 0x1cd44a088a3105a 0x14cc04b8ca311d6 0x160068353066a) (w 0x342998d151b8d 0x119442b800510b2 0x442287e70006 0x10800d0012)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  intro h10 h12 h20 h28 h32 h36 h44 h58 h59 h64 h79 h92 h96 h100 h110 h120 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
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
  have good : Claims4 f s2508504 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4119,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1128,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R Z3099 u128 128)⟩,⟨(R Z297 u69 69),(R u96 (R u92 Z1427 92) 96),Z2354,Z3488⟩,⟨(R (R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44) u140 140),Z1659,Z2594,Z3817⟩,⟨Z924,(R u37 Z1907 37),Z2806,(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4135,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1168 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3178⟩,⟨Z382,(R u85 Z1493 85),Z2414,Z3525⟩,⟨Z687,Z1737,Z2644,Z3909⟩,⟨Z972,(R u37 Z1961 37),(R Z2855 u120 120),Z4041⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4152,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1239 57),(R (R Z2271 u76 76) u100 100),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z449 65),Z1536,Z2450,Z3613⟩,⟨(R u79 Z774 79),Z1808,Z2682,Z3952⟩,⟨(R u21 Z1044 21),Z2011,(R u121 Z2933 121),Z4059⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u92 Z1328 92),Z2333,Z3324⟩,⟨(R u12 Z520 12),(R u96 Z1583 96),Z2537,Z3703⟩,⟨Z818,(R u37 Z1879 37),Z2764,Z3992⟩,⟨Z1076,(R u57 Z2067 57),(R u121 Z2978 121),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4123,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1133 21),(R Z2164 u110 110),(R u57 Z3112 57)⟩,⟨Z333,(R u96 (R u92 Z1438 92) 96),Z2387,Z3496⟩,⟨(R (R Z642 u5 5) u15 15),(R u37 (R u1 Z1678 1) 37),Z2613,Z3825⟩,⟨Z929,(R u37 Z1913 37),Z2814,(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4139,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1180,Z2205,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z403,Z1507,(R u79 Z2418 79),Z3548⟩,⟨(R Z719 u110 110),Z1758,Z2648,(R Z3914 u120 120)⟩,⟨Z983,(R u37 Z1972 37),(R (R Z2884 u64 64) u184 184),Z4045⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4156,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1251 57),Z2276,(R Z3258 u128 128)⟩,⟨Z495,(R u96 Z1540 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3642⟩,⟨(R u12 Z788 12),(R Z1813 u100 100),(R (R Z2698 u100 100) u120 120),Z3956⟩,⟨(R u21 Z1052 21),(R u36 Z2022 36),(R u121 Z2937 121),Z4063⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1358,Z2340,Z3386⟩,⟨Z532,(R u96 Z1588 96),(R (R Z2562 u58 58) u178 178),Z3753⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1889 101),Z2768,Z4002⟩,⟨(R u21 Z1081 21),(R u57 Z2080 57),(R u121 Z2982 121),(R Z4096 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4127,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1143 21),(R Z2168 u110 110),(R u121 Z3137 121)⟩,⟨(R u79 Z344 79),(R u21 Z1455 21),Z2399,Z3503⟩,⟨Z654,(R u101 (R u65 Z1704 65) 101),(R (R Z2619 u59 59) u179 179),Z3896⟩,⟨Z936,(R u101 Z1935 101),Z2829,(R Z4031 u20 20)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4143,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u96 Z1213 96),Z2219,(R (R Z3207 u110 110) u128 128)⟩,⟨(R u1 Z420 1),Z1519,Z2425,Z3602⟩,⟨(R u79 Z761 79),(R u36 Z1770 36),(R u36 Z2653 36),Z3942⟩,⟨Z1022,(R u101 Z1986 101),(R u57 Z2925 57),Z4049⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4160,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1280 121),(R u37 Z2290 37),(R Z3262 u128 128)⟩,⟨Z505,Z1545,(R (R Z2484 u110 110) u128 128),Z3661⟩,⟨(R (R Z801 u15 15) u32 32),(R u36 Z1825 36),(R u37 (R u21 Z2716 21) 37),Z3960⟩,⟨(R u85 Z1062 85),(R u36 Z2029 36),(R u121 Z2941 121),Z4083⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2344,Z3443⟩,⟨Z554,(R u79 Z1596 79),Z2579,Z3757⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1894 101),Z2776,(R Z4010 u120 120)⟩,⟨(R u85 Z1103 85),(R u121 Z2096 121),(R u121 Z3036 121),Z4100⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4131,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1158 85),Z2183,(R u121 Z3150 121)⟩,⟨Z353,(R u85 Z1475 85),Z2409,Z3519⟩,⟨(R Z669 u69 69),(R u36 Z1725 36),Z2639,Z3902⟩,⟨(R Z959 u20 20),(R Z1957 u110 110),Z2850,Z4036⟩⟩,⟨⟨⟨Z88,Z4147,Z88,Z88⟩,Z1220,Z2250,Z3211⟩,⟨(R u65 Z437 65),(R u96 Z1527 96),Z2435,Z3609⟩,⟨(R u79 Z766 79),(R u36 Z1775 36),(R u36 Z2661 36),Z3947⟩,⟨(R u92 Z1029 92),(R u101 Z1996 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4055⟩⟩,⟨⟨⟨Z139,(R Z4164 u120 120),Z139,Z139⟩,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3319⟩,⟨(R Z511 u76 76),Z1571,Z2488,Z3668⟩,⟨(R u96 (R u79 Z811 79) 96),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u101 (R u85 Z2742 85) 101),Z3984⟩,⟨(R u85 Z1068 85),Z2052,(R u121 Z2973 121),Z4087⟩⟩,⟨⟨Z288,(R u96 (R u92 Z1421 92) 96),Z2348,Z3469⟩,⟨Z558,(R u96 (R u92 Z1637 92) 96),Z2590,Z3773⟩,⟨Z901,(R u101 Z1901 101),Z2798,(R Z4017 u20 20)⟩,⟨(R u85 Z1109 85),Z2117,(R u121 Z3040 121),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4120 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1129,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3105⟩,⟨(R Z298 u69 69),(R u92 Z1429 92),Z2382,Z3489⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u37 (R u1 Z1666 1) 37),Z2601,Z3820⟩,⟨Z925,(R u37 Z1908 37),Z2811,(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4136,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1169 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z400,Z1496,(R u79 Z2415 79),Z3545⟩,⟨(R (R Z692 u10 10) u142 142),Z1755,Z2645,Z3910⟩,⟨Z980,(R u37 Z1969 37),(R Z2856 u120 120),Z4042⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4153,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1242 57),(R (R Z2273 u76 76) u100 100),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z455,(R u96 Z1537 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3632⟩,⟨(R u79 Z775 79),Z1809,Z2688,Z3953⟩,⟨(R u21 Z1046 21),(R u36 Z2016 36),(R u121 Z2934 121),Z4060⟩⟩,⟨⟨(R u12 Z152 12),Z1339,Z2335,Z3325⟩,⟨(R u12 Z521 12),(R u96 (R u79 Z1585 79) 96),Z2541,Z3742⟩,⟨(R u96 Z819 96),(R u37 Z1880 37),Z2765,Z3996⟩,⟨(R u21 Z1077 21),(R u57 Z2070 57),(R u121 Z2979 121),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4124,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1140 21),(R Z2165 u110 110),(R u57 Z3117 57)⟩,⟨(R u79 Z334 79),(R u92 (R Z1444 u76 76) 92),Z2388,Z3498⟩,⟨(R u79 Z645 79),(R u101 (R u65 Z1692 65) 101),(R (R Z2615 u59 59) u179 179),Z3854⟩,⟨Z930,(R Z1931 u166 166),Z2815,(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4140,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1182,Z2211,Z3193⟩,⟨Z404,Z1510,Z2420,Z3550⟩,⟨(R Z720 u110 110),(R Z1760 u100 100),Z2649,Z3915⟩,⟨Z985,(R u37 Z1974 37),(R (R Z2885 u64 64) u184 184),(R Z4046 u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4157,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1265 121),(R u37 Z2278 37),(R Z3259 u128 128)⟩,⟨Z502,(R u96 Z1541 96),Z2466,Z3644⟩,⟨(R u12 Z790 12),(R Z1814 u100 100),(R (R Z2699 u100 100) u120 120),(R Z3957 u120 120)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u36 Z2023 36),(R u121 Z2938 121),Z4064⟩⟩,⟨⟨Z173,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2341,Z3422⟩,⟨(R Z538 u15 15),(R u96 (R u79 Z1589 79) 96),(R (R Z2563 u58 58) u178 178),Z3754⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1890 101),Z2769,Z4004⟩,⟨(R u21 Z1082 21),(R u57 Z2083 57),(R u121 Z3026 121),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4128,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1144 21),(R Z2169 u110 110),(R u121 Z3138 121)⟩,⟨Z345,(R u21 Z1456 21),(R Z2404 u15 15),Z3505⟩,⟨(R u79 Z656 79),Z1712,Z2626,Z3899⟩,⟨Z954,(R u101 Z1937 101),Z2830,(R Z4032 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4144 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1214,Z2220,(R (R Z3208 u110 110) u128 128)⟩,⟨(R u1 Z421 1),Z1520,(R u79 Z2426 79),Z3603⟩,⟨(R u79 Z762 79),(R u36 Z1771 36),(R u36 Z2655 36),(R Z3943 u20 20)⟩,⟨(R u92 Z1023 92),(R u101 Z1987 101),(R u57 Z2926 57),Z4051⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4161,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1282,(R u37 Z2291 37),Z3263⟩,⟨(R Z506 u76 76),Z1546,(R (R Z2485 u110 110) u128 128),Z3663⟩,⟨(R u79 Z805 79),(R u36 Z1828 36),(R u37 (R u21 Z2719 21) 37),(R Z3981 u20 20)⟩,⟨(R u85 Z1064 85),(R u36 Z2030 36),(R u121 Z2942 121),Z4084⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R u92 Z1369 92),Z2345,Z3446⟩,⟨(R u79 Z555 79),(R u79 Z1598 79),Z2586,Z3765⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1895 101),Z2778,Z4012⟩,⟨(R u85 Z1106 85),(R u121 Z2100 121),(R u121 Z3037 121),Z4101⟩⟩⟩,⟨⟨⟨⟨Z35,Z4132,Z35,Z35⟩,(R u85 Z1159 85),Z2188,Z3155⟩,⟨Z370,(R u85 Z1484 85),Z2411,Z3521⟩,⟨Z671,(R u36 Z1726 36),Z2641,Z3905⟩,⟨Z968,Z1958,Z2851,Z4037⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4149,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u96 Z1222 96),Z2252,Z3225⟩,⟨(R u65 Z440 65),(R u96 Z1529 96),Z2437,Z3610⟩,⟨(R u79 Z771 79),Z1782,(R u36 Z2664 36),Z3948⟩,⟨(R u92 Z1030 92),(R u101 Z1997 101),(R u121 Z2930 121),Z4056⟩⟩,⟨⟨⟨Z141,Z4165,Z141,Z141⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R Z2325 u110 110),Z3321⟩,⟨Z512,(R (R Z1574 u15 15) u32 32),(R u57 Z2490 57),Z3670⟩,⟨(R u79 Z812 79),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u101 (R u85 Z2745 85) 101),Z3985⟩,⟨(R u85 Z1069 85),(R (R Z2058 u100 100) u120 120),(R u121 Z2974 121),Z4088⟩⟩,⟨⟨Z289,(R u92 Z1422 92),Z2349,Z3470⟩,⟨(R Z562 u76 76),(R u96 (R u92 Z1643 92) 96),Z2591,Z3774⟩,⟨Z903,(R u101 (R Z1904 u69 69) 101),Z2799,(R Z4018 u20 20)⟩,⟨(R u85 Z1110 85),Z2122,(R u121 Z3041 121),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4121,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1130 21),Z2145,(R u57 Z3106 57)⟩,⟨(R (R Z326 u5 5) u15 15),(R u96 (R u92 Z1431 92) 96),Z2383,Z3491⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),Z2607,Z3821⟩,⟨Z927,(R u37 Z1910 37),Z2812,(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4137 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1170 85),Z2198,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z401,Z1500,Z2416,Z3546⟩,⟨Z705,Z1756,Z2646,Z3911⟩,⟨Z981,(R u37 Z1970 37),(R (R Z2880 u64 64) u184 184),Z4043⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4154 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1245 57),(R (R Z2274 u76 76) u100 100),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z491,(R u96 Z1538 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3635⟩,⟨(R u79 Z776 79),Z1810,(R (R Z2694 u100 100) u120 120),Z3954⟩,⟨(R u21 Z1048 21),(R u36 Z2017 36),(R u121 Z2935 121),(R Z4061 u120 120)⟩⟩,⟨⟨(R u36 Z154 36),Z1341,Z2336,Z3327⟩,⟨(R u12 Z522 12),(R u96 Z1586 96),Z2551,Z3746⟩,⟨(R u96 Z823 96),(R u37 Z1885 37),Z2766,Z3998⟩,⟨(R u21 Z1078 21),(R u57 Z2074 57),(R u121 Z2980 121),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4125,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1141 21),(R Z2166 u110 110),(R u57 Z3118 57)⟩,⟨(R u79 Z335 79),(R u21 Z1449 21),Z2390,Z3500⟩,⟨(R u79 Z647 79),(R u101 (R u65 Z1698 65) 101),(R (R Z2616 u59 59) u179 179),Z3866⟩,⟨Z932,(R u101 Z1932 101),Z2823,(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4141,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1203 u20 20) u32 32),Z2217,(R (R Z3205 u110 110) u128 128)⟩,⟨Z405,Z1517,(R u79 Z2421 79),Z3551⟩,⟨(R Z721 u110 110),(R Z1761 u100 100),(R u36 Z2650 36),Z3916⟩,⟨(R u92 Z1017 92),(R Z1983 u167 167),(R u57 Z2923 57),Z4047⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4158,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u121 Z1271 121),(R u37 Z2281 37),(R Z3260 u128 128)⟩,⟨Z503,(R u96 Z1542 96),(R (R Z2482 u110 110) u128 128),Z3645⟩,⟨Z792,(R u36 Z1819 36),Z2700,Z3958⟩,⟨(R u85 Z1060 85),Z2025,(R u121 Z2939 121),Z4081⟩⟩,⟨⟨Z179,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2342,Z3425⟩,⟨(R u79 Z550 79),(R u79 Z1591 79),(R (R Z2565 u58 58) u178 178),Z3755⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1891 101),Z2770,Z4007⟩,⟨(R u21 Z1083 21),Z2086,(R u121 Z3027 121),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4129 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1154 u151 151),Z2170,(R u121 Z3143 121)⟩,⟨(R u79 Z346 79),(R u21 Z1458 21),(R Z2406 u15 15),Z3506⟩,⟨(R u79 Z657 79),(R u36 Z1723 36),Z2630,(R Z3900 u20 20)⟩,⟨Z956,(R u101 Z1938 101),Z2832,(R Z4033 u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4145,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 Z1216 96),Z2221,(R Z3209 u110 110)⟩,⟨(R (R Z429 u10 10) u137 137),(R Z1521 u32 32),(R u79 Z2427 79),Z3604⟩,⟨(R u79 Z763 79),(R u36 Z1773 36),Z2658,Z3944⟩,⟨(R u92 Z1024 92),(R u101 Z1988 101),(R u57 Z2927 57),Z4052⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4162 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1288,(R Z2299 u173 173),Z3317⟩,⟨(R Z508 u76 76),Z1553,(R Z2486 u128 128),Z3665⟩,⟨(R u96 (R u79 Z806 79) 96),(R u36 Z1831 36),(R u37 (R u21 Z2720 21) 37),(R Z3982 u20 20)⟩,⟨(R u85 Z1065 85),Z2031,(R u121 Z2944 121),Z4085⟩⟩,⟨⟨Z284,(R u92 Z1372 92),Z2346,Z3447⟩,⟨(R u79 Z556 79),(R u79 Z1599 79),Z2588,Z3767⟩,⟨Z883,(R u101 Z1896 101),Z2796,Z4014⟩,⟨(R u85 Z1107 85),(R u121 Z2102 121),(R u121 Z3038 121),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4133,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1166 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3158⟩,⟨Z371,(R u85 Z1487 85),(R u79 Z2412 79),Z3522⟩,⟨Z674,(R u36 Z1727 36),Z2642,Z3907⟩,⟨Z969,(R u37 Z1959 37),Z2852,Z4039⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4150 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u96 Z1225 96),Z2255,Z3227⟩,⟨(R u65 Z443 65),(R u96 Z1530 96),Z2439,Z3611⟩,⟨(R u79 Z772 79),Z1785,Z2675,Z3950⟩,⟨(R u92 Z1033 92),(R u101 Z1998 101),(R u121 Z2931 121),Z4057⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4166,(R u12 Z146 12),(R u12 Z146 12)⟩,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2330,Z3322⟩,⟨(R u12 Z515 12),(R (R Z1577 u15 15) u32 32),Z2511,Z3697⟩,⟨(R u96 (R u79 Z813 79) 96),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u101 (R u85 Z2746 85) 101),Z3986⟩,⟨(R u85 Z1073 85),(R (R Z2060 u100 100) u120 120),(R u121 Z2975 121),Z4089⟩⟩,⟨⟨Z291,(R u92 Z1424 92),Z2351,Z3473⟩,⟨(R u12 Z570 12),(R u96 (R u92 Z1644 92) 96),Z2592,Z3813⟩,⟨(R Z906 u20 20),Z1905,(R Z2802 u120 120),(R Z4020 u20 20)⟩,⟨(R u85 Z1111 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3052,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4122,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1131 21),Z2158,(R u57 Z3111 57)⟩,⟨(R u79 Z331 79),(R u96 (R u92 Z1433 92) 96),Z2385,Z3495⟩,⟨Z618,(R u37 (R u1 Z1677 1) 37),Z2610,Z3823⟩,⟨Z928,(R u37 Z1911 37),Z2813,(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4138,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1171 85),Z2201,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z402,Z1506,(R u79 Z2417 79),Z3547⟩,⟨Z709,Z1757,Z2647,Z3913⟩,⟨Z982,(R u37 Z1971 37),(R (R Z2881 u64 64) u184 184),Z4044⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4155 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 Z1248 57),(R (R Z2275 u76 76) u100 100),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z492,(R u96 Z1539 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3641⟩,⟨Z777,Z1811,(R (R Z2696 u100 100) u120 120),Z3955⟩,⟨(R u21 Z1050 21),Z2019,(R u121 Z2936 121),Z4062⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1353,Z2339,Z3328⟩,⟨Z528,(R u96 (R u79 Z1587 79) 96),Z2560,Z3752⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R Z1888 u5 5) 37),Z2767,Z4000⟩,⟨(R u21 Z1080 21),(R u57 Z2076 57),(R u121 Z2981 121),(R Z4095 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4126,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1142 21),Z2167,(R u121 Z3132 121)⟩,⟨(R u79 Z343 79),(R u21 Z1452 21),Z2394,Z3501⟩,⟨(R u79 Z648 79),(R u101 (R u65 Z1703 65) 101),(R (R Z2618 u59 59) u179 179),Z3868⟩,⟨Z933,(R u101 Z1934 101),Z2824,(R (R Z4030 u20 20) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4142,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1204 u20 20) u32 32),Z2218,(R Z3206 u128 128)⟩,⟨Z406,Z1518,(R u79 Z2424 79),Z3598⟩,⟨(R Z723 u110 110),Z1765,Z2652,Z3917⟩,⟨(R u92 Z1020 92),(R u101 Z1985 101),(R u57 Z2924 57),Z4048⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4159,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1277 121),(R u37 Z2287 37),(R Z3261 u128 128)⟩,⟨Z504,Z1544,(R Z2483 u110 110),Z3651⟩,⟨(R u12 Z795 12),(R u36 Z1822 36),(R u37 (R u21 Z2710 21) 37),Z3959⟩,⟨(R u85 Z1061 85),(R u36 Z2028 36),(R u121 Z2940 121),Z4082⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2343,Z3427⟩,⟨(R u79 Z551 79),(R u79 Z1595 79),(R (R Z2567 u58 58) u178 178),Z3756⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1892 101),Z2771,Z4008⟩,⟨(R u21 Z1085 21),(R u121 Z2093 121),(R u121 Z3028 121),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4130,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1156 85),Z2181,(R u121 Z3144 121)⟩,⟨(R Z349 u69 69),(R u21 Z1462 21),(R Z2408 u15 15),Z3517⟩,⟨(R u79 Z660 79),(R u36 Z1724 36),Z2636,Z3901⟩,⟨(R Z957 u20 20),(R u101 Z1941 101),Z2849,Z4034⟩⟩,⟨⟨⟨Z87,Z4146,Z87,Z87⟩,(R u96 Z1219 96),Z2222,(R (R Z3210 u110 110) u128 128)⟩,⟨(R u65 Z434 65),(R Z1524 u32 32),(R u79 Z2428 79),Z3608⟩,⟨(R u79 Z764 79),(R u36 Z1774 36),(R u36 Z2659 36),Z3945⟩,⟨(R u92 Z1026 92),(R u101 Z1995 101),(R u57 Z2928 57),Z4054⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4163 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2316 101),Z3318⟩,⟨(R Z509 u76 76),Z1566,(R (R Z2487 u110 110) u128 128),Z3666⟩,⟨(R u79 Z807 79),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u101 (R u85 Z2736 85) 101),Z3983⟩,⟨(R u85 Z1066 85),Z2046,(R u121 Z2945 121),Z4086⟩⟩,⟨⟨Z287,Z1393,Z2347,Z3449⟩,⟨(R u79 Z557 79),(R u96 (R u92 Z1633 92) 96),Z2589,Z3769⟩,⟨Z900,(R u101 Z1898 101),Z2797,Z4016⟩,⟨(R u85 Z1108 85),(R u121 Z2106 121),(R u121 Z3039 121),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4134,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1167 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3167⟩,⟨(R Z376 u136 136),(R u85 Z1490 85),Z2413,Z3524⟩,⟨Z685,(R u36 Z1728 36),Z2643,Z3908⟩,⟨Z971,(R u37 Z1960 37),(R Z2853 u120 120),Z4040⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4151,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1235,Z2261,Z3231⟩,⟨(R u65 Z446 65),Z1533,Z2444,Z3612⟩,⟨(R u79 Z773 79),Z1791,Z2677,Z3951⟩,⟨Z1038,(R u101 Z2000 101),(R u121 Z2932 121),Z4058⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4167,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u92 Z1316 92),Z2332,Z3323⟩,⟨(R u12 Z516 12),(R u96 (R u79 Z1582 79) 96),(R u121 Z2516 121),Z3701⟩,⟨(R u96 Z817 96),(R u37 Z1873 37),Z2753,Z3991⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2064,(R u121 Z2977 121),Z4090⟩⟩,⟨⟨Z293,(R u96 (R u92 Z1425 92) 96),Z2353,Z3475⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44) u140 140),(R (R u96 Z1656 96) u128 128),Z2593,Z3816⟩,⟨Z922,(R u37 Z1906 37),(R Z2803 u120 120),(R Z4021 u20 20)⟩,⟨(R u85 Z1112 85),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u92 Z3098 92),Z4118⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
