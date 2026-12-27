import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s2671181 : Store4 := (node (node (node (node (node (lf 57349) (lf 1098981675319574692) (lf 17181688028) (lf 3211625)) (node (lf 13892968591) (lf 17114325167) (lf 13503584176538449985582) (lf 12080144436)) (node (lf 103364428988556) (lf 12175328519692063703106) (lf 8523833435) (lf 16912449643)) (node (lf 4094042157) (lf 9076798002144061571270) (lf 3178773) (lf 4094042157))) (node (node (lf 2483200005) (lf 3959840795) (lf 468429893160960036) (lf 126453501706256)) (node (lf 1220629) (lf 140750441906352) (lf 1007715) (lf 126456722931776)) (node (lf 811043) (lf 15906480269) (lf 68727664902204) (lf 811043)) (node (lf 4228259887) (lf 16711884953) (lf 3162411) (lf 4228259887))) (node (node (lf 4765048839) (lf 12953559227) (lf 1108016365720846502) (lf 15771828248)) (node (lf 12147957909) (lf 14295867589) (lf 2056419) (lf 16643981379)) (node (lf 810742502202318980) (lf 16040714383) (lf 69826371108926) (lf 810742502202318980)) (node (lf 1450033) (lf 1810651) (lf 3350935) (lf 1450033))) (node (node (lf 10268778629) (lf 69823350956091) (lf 13429788191944845590604) (lf 16912449571)) (node (lf 17593863929864) (lf 15503909063) (lf 2040055) (lf 14362173526)) (node (lf 792726454291169416) (lf 46734747664404) (lf 2105593) (lf 792726454291169416)) (node (lf 3557187603) (lf 1576312102422495310) (lf 3342667) (lf 3557187603)))) (node (node (node (lf 548871) (lf 1098981675319459988) (lf 6913040483) (lf 3211631)) (node (lf 79724123619464) (lf 35738356260897) (lf 17114718415) (lf 125356405981236)) (node (lf 990895282450497676) (lf 1794255) (lf 17114833147) (lf 138555109113976)) (node (lf 7315365933) (lf 1108007568621101254) (lf 3293463) (lf 7315365933))) (node (node (lf 13221568645) (lf 16845889723) (lf 1099004218327990436) (lf 139647641436176)) (node (lf 29138736029701) (lf 680003) (lf 811059) (lf 138551351017536)) (node (lf 55528894275589) (lf 6376005711) (lf 9445872513900345131196) (lf 55528894275589)) (node (lf 4228243471) (lf 6376087635) (lf 3326251) (lf 4228243471))) (node (node (lf 13356032135) (lf 16980091067) (lf 197919140266084) (lf 1376291)) (node (lf 14295408773) (lf 14295801989) (lf 1859763) (lf 17046683715)) (node (lf 11745435815) (lf 5704933395) (lf 9445881521099197104318) (lf 11745435815)) (node (lf 97318524493969) (lf 16980353237) (lf 3293509) (lf 97318524493969))) (node (node (lf 11342651529) (lf 12953575611) (lf 15906676941) (lf 1376323)) (node (lf 118757524668552) (lf 14564253893) (lf 16577781975) (lf 139652339056726)) (node (lf 483373) (lf 8117540287063797563540) (lf 3195139) (lf 483373)) (node (lf 12550840499) (lf 1827035) (lf 3342685) (lf 12550840499)))) (node (node (node (lf 1597573) (lf 16510238886) (lf 57731139264581) (lf 3252619)) (node (lf 1204243) (lf 35738289143840) (lf 140203773452463) (lf 136351522422836)) (node (lf 14899724442) (lf 1679437) (lf 17114816699) (lf 14899724442)) (node (lf 15906250925) (lf 136903762043093) (lf 3260709) (lf 15906250925))) (node (node (lf 13221798021) (lf 68723839311931) (lf 61029942616135) (lf 105563317338136)) (node (lf 10182836929063844724740) (lf 1728707) (lf 2056437) (lf 14362001475)) (node (lf 95119098552453) (lf 5302181903) (lf 9445872510601273245884) (lf 95119098552453)) (node (lf 12819243183) (lf 9224371956933029675162) (lf 3227955) (lf 12819243183))) (node (node (lf 13745036271621) (lf 12953559213) (lf 1007723) (lf 1597475)) (node (lf 1252013892092182534) (lf 1630279) (lf 16712114389) (lf 126458065109076)) (node (lf 11745419399) (lf 14295916691) (lf 17249067261) (lf 11745419399)) (node (lf 106114751766697) (lf 2072797) (lf 3227975) (lf 106114751766697))) (node (node (lf 13758505101) (lf 17114341567) (lf 15906480301) (lf 15302197348)) (node (lf 1269907) (lf 14497136836) (lf 140754200477940) (lf 138553766936676)) (node (lf 876603) (lf 9003002018649834291348) (lf 3293443) (lf 876603)) (node (lf 33538661834789) (lf 17114587343) (lf 3293535) (lf 33538661834789)))) (node (node (node (lf 1089541) (lf 4228358203) (lf 57731139018789) (lf 11275468816)) (node (lf 5570224147) (lf 1153027620231151792) (lf 140753462198448) (lf 13087801408)) (node (lf 35736342700049) (lf 14832738501) (lf 68727732019261) (lf 35736342700049)) (node (lf 12684992653) (lf 14564368537) (lf 3227943) (lf 12684992653))) (node (node (lf 4764803079) (lf 68723839311917) (lf 468430992672604198) (lf 117657945423896)) (node (lf 12147925139) (lf 46734412128261) (lf 2056439) (lf 15435874371)) (node (lf 125905424130181) (lf 4058707078566841466894) (lf 69826438225983) (lf 125905424130181)) (node (lf 16040452263) (lf 1567303803656110156) (lf 3309885) (lf 16040452263))) (node (node (lf 10268778631) (lf 139100905971885) (lf 2056427) (lf 15435874339)) (node (lf 13745439023113) (lf 12027736546106338197510) (lf 16443547861) (lf 138552693194836)) (node (lf 97318121824421) (lf 1744981) (lf 17249050873) (lf 97318121824421)) (node (lf 12953460905) (lf 16980353229) (lf 3195211) (lf 12953460905))) (node (node (lf 9731956871) (lf 1564859) (lf 69826438291535) (lf 16644374648)) (node (lf 14698373275) (lf 647245) (lf 2056315) (lf 138553901154406)) (node (lf 1925307) (lf 51682885648406) (lf 3178761) (lf 1925307)) (node (lf 29140413874196) (lf 17114587355) (lf 3195235) (lf 29140413874196))))) (node (node (node (node (lf 155653) (lf 1098981675319574676) (lf 17181688024) (lf 3178861)) (node (lf 927837190414786694) (lf 2089151) (lf 17114718439) (lf 13087703092)) (node (lf 120956615032972) (lf 1695949) (lf 8523833403) (lf 16913358972)) (node (lf 7315267629) (lf 999917878962176198) (lf 3211543) (lf 7315267629))) (node (node (lf 4630683653) (lf 12819341499) (lf 1099008066820260036) (lf 15771762704)) (node (lf 29138736029715) (lf 1597507) (lf 1007699) (lf 12885778496)) (node (lf 1351717) (lf 1062970472097415308) (lf 68727664771132) (lf 1351717)) (node (lf 7449485359) (lf 1794139) (lf 3195179) (lf 7449485359))) (node (node (lf 11208302727) (lf 139101174472891) (lf 1108012517094375590) (lf 136349643374616)) (node (lf 99516071190661) (lf 15369609413) (lf 2056403) (lf 16644595832)) (node (lf 1026915284316102788) (lf 1728595) (lf 9445881521099734106334) (lf 1026915284316102788)) (node (lf 35737416605713) (lf 14832853205) (lf 3178821) (lf 35737416605713))) (node (node (lf 11342520453) (lf 69823350956079) (lf 13429720636300764741676) (lf 17046683683)) (node (lf 10268868744) (lf 14430036103) (lf 17114783975) (lf 15772336214)) (node (lf 92919873962120) (lf 50583239688212) (lf 2105537) (lf 92919873962120)) (node (lf 3959840787) (lf 1576329145188302926) (lf 3178845) (lf 3959840787)))) (node (node (node (lf 548883) (lf 12752142502) (lf 106993846205060452603936802) (lf 3244399)) (node (lf 96766755192972) (lf 35738356162593) (lf 17114718383) (lf 126455917625396)) (node (lf 120958896734348) (lf 1925327) (lf 16980599003) (lf 139654620758136)) (node (lf 3984766962290204639244) (lf 1108007568553951430) (lf 3244315) (lf 3984766962290204639244))) (node (node (lf 11074117765) (lf 9224227824150620029082) (lf 9003074083391570215076) (lf 10200834072)) (node (lf 46730922074117) (lf 811075) (lf 679987) (lf 139650862661696)) (node (lf 10773132750418740527108) (lf 7449747535) (lf 9445872513900345000124) (lf 10773132750418740527108)) (node (lf 7449600047) (lf 8255168603) (lf 3326257) (lf 7449600047))) (node (node (lf 891803995215036551) (lf 106115557138605) (lf 893035) (lf 12080021539)) (node (lf 14295670933) (lf 15369543813) (lf 1728691) (lf 17047249022)) (node (lf 127005338443943) (lf 6107619411) (lf 9445881518900173848766) (lf 127005338443943)) (node (lf 11879702697) (lf 1810645) (lf 3342661) (lf 11879702697))) (node (node (lf 1207006484530044932) (lf 140200686117051) (lf 15906676909) (lf 1597608)) (node (lf 14496768136) (lf 13356277897) (lf 2023655) (lf 126459138850916)) (node (lf 876589) (lf 9003002018649834406036) (lf 3227907) (lf 876589)) (node (lf 1532083) (lf 14967038159) (lf 3211615) (lf 1532083)))) (node (node (node (lf 1597575) (lf 16510337190) (lf 59930162520133) (lf 3187075)) (node (lf 1543675923) (lf 35738289045536) (lf 9372022478413690945710) (lf 138550545711156)) (node (lf 122058542629006) (lf 6241755205) (lf 16846119099) (lf 122058542629006)) (node (lf 12684992677) (lf 1777879) (lf 3309861) (lf 12684992677))) (node (node (lf 1105927) (lf 68723570860085) (lf 61029808365639) (lf 10201096216)) (node (lf 10268876947) (lf 1859779) (lf 2007267) (lf 14362894422)) (node (lf 125905692598437) (lf 7449862223) (lf 2089087) (lf 125905692598437)) (node (lf 16040468655) (lf 1810525) (lf 3277107) (lf 16040468655))) (node (node (lf 1188959098322862084) (lf 139101174472877) (lf 1941739) (lf 14227767331)) (node (lf 1252047976952643590) (lf 56630687948871) (lf 16980549861) (lf 14227955796)) (node (lf 15503581351) (lf 14698602707) (lf 2105599) (lf 15503581351)) (node (lf 11879686313) (lf 139103053717709) (lf 3293511) (lf 11879686313))) (node (node (lf 11610988677) (lf 12953575599) (lf 139104127590573) (lf 15436415078)) (node (lf 1532059) (lf 13289160840) (lf 136905708437720) (lf 139653278580836)) (node (lf 10994736881380318609442) (lf 1761367) (lf 3318163) (lf 10994736881380318609442)) (node (lf 33538661834773) (lf 1827023) (lf 3318163) (lf 33538661834773)))) (node (node (node (lf 2483101701) (lf 4094124083) (lf 59930162274341) (lf 98965710602256)) (node (lf 10403094675) (lf 140750441922748) (lf 15973843120) (lf 116561118134336)) (node (lf 303139) (lf 15906480325) (lf 68727731888189) (lf 303139)) (node (lf 15906349229) (lf 16711885013) (lf 3260711) (lf 15906349229))) (node (node (lf 4764852231) (lf 68723570810925) (lf 495453140528185382) (lf 125354526933016)) (node (lf 14295408787) (lf 55531042021381) (lf 2023651) (lf 15436636262)) (node (lf 99517413499013) (lf 14966972615) (lf 69827176546398) (lf 99517413499013)) (node (lf 12819226767) (lf 1567320846287716428) (lf 3211583) (lf 12819226767))) (node (node (lf 11342520455) (lf 16980091061) (lf 1941613) (lf 876579)) (node (lf 17593863946260) (lf 14430101703) (lf 16443547829) (lf 139652204838996)) (node (lf 97318121824393) (lf 51132995510293) (lf 2105597) (lf 97318121824393)) (node (lf 11879653521) (lf 1826911) (lf 3244363) (lf 11879653521))) (node (node (lf 11745239183) (lf 17114325179) (lf 69826438291503) (lf 16912810108)) (node (lf 12550627475) (lf 745549) (lf 8523849851) (lf 139653412798566)) (node (lf 128655344124076) (lf 47834259308566) (lf 3326217) (lf 128655344124076)) (node (lf 32988905898004) (lf 140752388325592) (lf 3228003) (lf 32988905898004))))) (node (node (node (node (lf 286725) (lf 1098977826827436180) (lf 17181671640) (lf 3309933)) (node (lf 1771031555610981269512) (lf 17114325167) (lf 16040911055) (lf 116560312827956)) (node (lf 120958896783508) (lf 1679555) (lf 8255135803) (lf 17046683755)) (node (lf 4094009381) (lf 1108007568621101266) (lf 3227927) (lf 4094009381))) (node (node (lf 4630814725) (lf 12685107355) (lf 1099008066820260004) (lf 136349106503696)) (node (lf 46730922074131) (lf 565315) (lf 1007667) (lf 15772155968)) (node (lf 29140078338053) (lf 1695823) (lf 68726725247036) (lf 29140078338053)) (node (lf 4228243495) (lf 6376104027) (lf 3244331) (lf 4228243495))) (node (node (lf 13355786375) (lf 12685107381) (lf 1108016365720617126) (lf 138548666662936)) (node (lf 117108257235077) (lf 13758931077) (lf 2056371) (lf 16912449603)) (node (lf 1368103) (lf 5839167571) (lf 9445881521099734106302) (lf 1368103)) (node (lf 1369121227842879504) (lf 16980353243) (lf 3227973) (lf 1369121227842879504))) (node (node (lf 92919001391241) (lf 1432179870104240174) (lf 13429788191944845393964) (lf 12080971828)) (node (lf 118757524668552) (lf 15503777927) (lf 17114783959) (lf 136353804124246)) (node (lf 96768366002312) (lf 117112149942421) (lf 3162371) (lf 96768366002312)) (node (lf 11289668610479358230546) (lf 14967070935) (lf 3277149) (lf 11289668610479358230546)))) (node (node (node (lf 9518817198302440767492) (lf 135252682358950) (lf 15504023779) (lf 3285391)) (node (lf 96766755192968) (lf 35738221944865) (lf 16040714415) (lf 12080472116)) (node (lf 12751945870) (lf 1794243) (lf 16980598971) (lf 139654889193596)) (node (lf 11879686309) (lf 14564384981) (lf 3178789) (lf 11879686309))) (node (node (lf 13221601413) (lf 1548349) (lf 1099008066820014244) (lf 11275534360)) (node (lf 46732801155093) (lf 1614019) (lf 67076786634802) (lf 14227767363)) (node (lf 10773348923200854310916) (lf 6375989319) (lf 9445872513899808129212) (lf 10773348923200854310916)) (node (lf 4058562945784431820814) (lf 4501428942933745877018) (lf 3162419) (lf 4058562945784431820814))) (node (node (lf 1122313) (lf 12953559221) (lf 909419) (lf 12885426211)) (node (lf 47830433718291) (lf 125908377182341) (lf 9224480056518695862450) (lf 117661971955796)) (node (lf 11342766215) (lf 14430150867) (lf 9408965512754617893054) (lf 11342766215)) (node (lf 12953460911) (lf 16980353229) (lf 3162439) (lf 12953460911))) (node (node (lf 9731940485) (lf 12953575599) (lf 16980484301) (lf 14228455508)) (node (lf 118757524668552) (lf 14564253833) (lf 2023639) (lf 15301697636)) (node (lf 483375) (lf 9002984002601856041108) (lf 3252619) (lf 483375)) (node (lf 1466515) (lf 17114587351) (lf 3244383) (lf 1466515)))) (node (node (node (lf 1597587) (lf 135252682358950) (lf 55531981545509) (lf 3219847)) (node (lf 3422724115) (lf 35738154827808) (lf 16040960177) (lf 139650057355316)) (node (lf 14899724430) (lf 7315497029) (lf 2072701) (lf 14899724430)) (node (lf 11611185293) (lf 14564384921) (lf 3326245) (lf 11611185293))) (node (node (lf 1543577607) (lf 35738221977645) (lf 495453140528414790) (lf 13087473688)) (node (lf 99516071190675) (lf 1613893) (lf 2007251) (lf 15301640259)) (node (lf 99517145063557) (lf 6375989263) (lf 69827243663455) (lf 99517145063557)) (node (lf 12819226791) (lf 68725718605909) (lf 3309875) (lf 12819226791))) (node (node (lf 9731907719) (lf 16980123837) (lf 1958123) (lf 14362001443)) (node (lf 1253401) (lf 56630687883271) (lf 16980549845) (lf 15772319828)) (node (lf 15503515783) (lf 14430134419) (lf 17249067201) (lf 15503515783)) (node (lf 12953460909) (lf 14832804045) (lf 3342663) (lf 12953460909))) (node (node (lf 13758734477) (lf 140200686117039) (lf 9298226494919463764140) (lf 1376363)) (node (lf 1794203) (lf 14497136776) (lf 140754200477912) (lf 15435915366)) (node (lf 1532077) (lf 52232641372183) (lf 3326211) (lf 1532077)) (node (lf 32988906012708) (lf 2089183) (lf 3342687) (lf 32988906012708)))) (node (node (node (lf 4630585349) (lf 8254890043) (lf 486445941139456068) (lf 116557896908816)) (node (lf 14161191059) (lf 1153027620231151792) (lf 17181819056) (lf 117660629778496)) (node (lf 319523) (lf 13758931085) (lf 68726792364093) (lf 319523)) (node (lf 1433647) (lf 2040025) (lf 3309863) (lf 1433647))) (node (node (lf 2617434119) (lf 11658900734477227950124) (lf 495452590436827174) (lf 126454038577176)) (node (lf 117110136283283) (lf 11953868503918561476612) (lf 2023635) (lf 876611)) (node (lf 125906229502117) (lf 13893165199) (lf 69827176546366) (lf 125906229502117)) (node (lf 16040583343) (lf 14832853205) (lf 3244351) (lf 16040583343))) (node (node (lf 9731907717) (lf 16980091053) (lf 68726792429645) (lf 1925155)) (node (lf 13745371906056) (lf 15503843527) (lf 16443416757) (lf 125358687682646)) (node (lf 792726454291169416) (lf 50583239802948) (lf 17249050817) (lf 792726454291169416)) (node (lf 1466419) (lf 69825364451415) (lf 3260747) (lf 1466419))) (node (node (lf 13892722831) (lf 17114325179) (lf 13503584176538450182222) (lf 17047027838)) (node (lf 10403094669) (lf 745551) (lf 8389615707) (lf 16643981419)) (node (lf 1417261) (lf 51682885550102) (lf 3178765) (lf 1417261)) (node (lf 103915996881045) (lf 14899970264) (lf 3309923) (lf 103915996881045))))) (node (node (node (node (lf 286727) (lf 9002857884217955877012) (lf 1859683) (lf 3342701)) (node (lf 2951623176328392572936) (lf 1581121) (lf 16040911023) (lf 117659824472116)) (node (lf 120958896783500) (lf 1695939) (lf 114248139091603012690067514) (lf 17047576702)) (node (lf 7315234853) (lf 1108004270019068102) (lf 3277079) (lf 7315234853))) (node (node (lf 10000343173) (lf 12819325083) (lf 1062975421309026468) (lf 138548129792016)) (node (lf 46732801122323) (lf 581699) (lf 811091) (lf 136352327729216)) (node (lf 55528894341157) (lf 5436465223) (lf 9445872513900345131228) (lf 55528894341157)) (node (lf 7449468967) (lf 8255152219) (lf 3309867) (lf 7449468967))) (node (node (lf 11208351879) (lf 139100906021045) (lf 66527500755045) (lf 139648178307096)) (node (lf 12147925125) (lf 15369674949) (lf 1859795) (lf 16913031292)) (node (lf 1324083581831888902) (lf 6107603027) (lf 9445881521099733975230) (lf 1324083581831888902)) (node (lf 106114751783081) (lf 14832804045) (lf 3260741) (lf 106114751783081))) (node (node (lf 11342585993) (lf 12953575611) (lf 16980484325) (lf 12886278208)) (node (lf 14496768148) (lf 8486466157489704943750) (lf 2089207) (lf 138552827412566)) (node (lf 96768365985928) (lf 9003002018649834406084) (lf 3187075) (lf 96768365985928)) (node (lf 1482931) (lf 17114587355) (lf 3293533) (lf 1482931)))) (node (node (node (lf 1106053) (lf 16510337202) (lf 1876069) (lf 3342703)) (node (lf 96766755176584) (lf 35738289143856) (lf 140203773452495) (lf 15772057652)) (node (lf 14899429518) (lf 1053962173398220994) (lf 17114816731) (lf 14899429518)) (node (lf 12685025453) (lf 14564384981) (lf 3227941) (lf 12685025453))) (node (node (lf 11074183301) (lf 35738222026805) (lf 1892455) (lf 98966247473176)) (node (lf 46732801122309) (lf 1630403) (lf 2023669) (lf 14228676692)) (node (lf 99517413531813) (lf 7449731143) (lf 9335178535360133824700) (lf 99517413531813)) (node (lf 11879702695) (lf 14967087323) (lf 3195187) (lf 11879702695))) (node (node (lf 13745036271623) (lf 139101174472885) (lf 876643) (lf 548899)) (node (lf 47830433718279) (lf 8412670172895966150788) (lf 16980582645) (lf 125358553464916)) (node (lf 15503532199) (lf 14698586323) (lf 17249067261) (lf 15503532199)) (node (lf 11879702673) (lf 1810637) (lf 3211591) (lf 11879702673))) (node (node (lf 11611021453) (lf 1581247) (lf 16980484269) (lf 14362673238)) (node (lf 155035032051730) (lf 14564237449) (lf 2039929) (lf 15772450916)) (node (lf 876591) (lf 9003002017000365523092) (lf 3260675) (lf 876591)) (node (lf 1482805) (lf 1827031) (lf 3277151) (lf 1482805)))) (node (node (node (lf 106662426886276) (lf 1531963) (lf 59930430971973) (lf 3342715)) (node (lf 3422740499) (lf 106115624304816) (lf 17181819116) (lf 12885450816)) (node (lf 122058542629006) (lf 7315628109) (lf 68727732019293) (lf 122058542629006)) (node (lf 15906218149) (lf 1777877) (lf 3211559) (lf 15906218149))) (node (node (lf 2617319431) (lf 68723839311925) (lf 495453140528414758) (lf 116558433779736)) (node (lf 117108257235091) (lf 55531042086981) (lf 2007219) (lf 15302418532)) (node (lf 125906229469349) (lf 7449731087) (lf 69827243663423) (lf 125906229469349)) (node (lf 11745419407) (lf 68725718556749) (lf 3326259) (lf 11745419407))) (node (node (lf 92919001325703) (lf 12685058221) (lf 1925347) (lf 15301640227)) (node (lf 18143619768341) (lf 12027664488512300269574) (lf 16980549813) (lf 136353669906516)) (node (lf 1035923583082487942) (lf 14698569875) (lf 17249067201) (lf 1035923583082487942)) (node (lf 11879686289) (lf 16980353237) (lf 3162443) (lf 11879686289))) (node (node (lf 918828891648401540) (lf 17114341567) (lf 1957999) (lf 1925288)) (node (lf 14698111123) (lf 14497120392) (lf 140754200461528) (lf 15772467302)) (node (lf 1925295) (lf 51682885648454) (lf 3350935) (lf 1925295)) (node (lf 32988906012692) (lf 14967070935) (lf 3162467) (lf 32988906012692)))) (node (node (node (lf 4630618117) (lf 4228341811) (lf 486445941139456036) (lf 125353990062096)) (node (lf 945853788618653843) (lf 140750441922736) (lf 17181802672) (lf 125357211287616)) (node (lf 417827) (lf 15906611405) (lf 68727664902236) (lf 417827)) (node (lf 3288719399) (lf 1777817) (lf 3326247) (lf 3288719399))) (node (node (lf 4764917767) (lf 106115557187765) (lf 1108016365720846534) (lf 10201423896)) (node (lf 10268876933) (lf 11953940561512599404548) (lf 2023603) (lf 1597547)) (node (lf 125906229436549) (lf 16040845519) (lf 69827176415294) (lf 125906229436549)) (node (lf 16040452239) (lf 16980353243) (lf 3326271) (lf 16040452239))) (node (node (lf 92919001325701) (lf 1564735) (lf 68726792429613) (lf 16643981347)) (node (lf 17593863946248) (lf 13893165191) (lf 16712130775) (lf 126458199326806)) (node (lf 96768366002340) (lf 50583239802900) (lf 17249050817) (lf 96768366002340)) (node (lf 3959857203) (lf 69825364418639) (lf 3293515) (lf 3959857203))) (node (node (lf 11745222791) (lf 1564847) (lf 13503516619794991923246) (lf 105565196386356)) (node (lf 12684796045) (lf 745539) (lf 8389615675) (lf 16644923512)) (node (lf 3288703013) (lf 119311441748167) (lf 3244301) (lf 3288703013)) (node (lf 846776247694688404) (lf 140752388325592) (lf 3178857) (lf 846776247694688404))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84a283c4510a0d 0x822105c20b097e 0x95c0ffc1ff096e 0x83a09dc0c70276) (w 0x4d40ff420983ce 0x13ec29f4213818e 0x1c461a283788e1f 0x1c4e28f84a306b9)) (q (w 0x9ae135827502f5 0x9d629884b10a59 0x80a296c0ad03ed 0xc640844531849a) (w 0x6e410a4109863a 0x5ec1408545063b 0x1c5613a824904ba 0x109e21384b30859))) (q (q (w 0x15942b3858d0259 0x6fc041442d801a 0x12fc2648440837f 0xfcc1f4830e8e2f) (w 0xdc425a83688e33 0xdc6261836a86d3 0xe1238dc34506bd 0x12f41c444e589ca)) (q (w 0xfac16d83838706 0x1c7625782028713 0x5ea2cdc60d0b35 0x10d2134c26904e6) (w 0x12bc27a42738812 0x18542ec44f589ee 0x1c7e141820a89ef 0xa0c1074721829e)))) (q (q (q (w 0xb841c3472389ce 0x1c9e27d853a8e4b 0x1ca61bb84a30a75 0xd82395c2c106cd) (w 0x13ec29e472d868a 0x1cc628485288e5f 0x5ea399c1e70e45 0x1cd609781370dde)) (q (w 0x34239bc2e30705 0x7440bd45838b06 0x1ce6160836883a3 0x9d239dc1d90541) (w 0x15cc2c4473d88ce 0x16260cb817a8ae7 0xc042d385f30bbd 0x534108473f82e6))) (q (q (w 0xcc419b87288e83 0x1ca612f820e866f 0x16a2127c24f0a55 0x83a2d4c1730aee) (w 0x534105474389ce 0x14aa3a3c26f0e8b 0x5ea3a4c25b09ae 0x18442c2474b8a1a)) (q (w 0x1d3626a836a8b0b 0x79c101474f87ae 0x1d4e0c6817a8ea3 0x9d2361c6c3002d) (w 0x27a3aac3d908da 0x1d5e05d81ed01e2 0x11123acc1ed002d 0x1d760a7875b89d6))))) (q (q (q (q (w 0x82a3afc25b0405 0x9ec0bd47618292 0x12f4265821084f7 0x1d9627382108ec7) (w 0x5ca3b3c4ab06c1 0xfd420145a78b4e 0x1dae1e887488ed3 0x13ac17287590421)) (q (w 0xc641874759829e 0x100c202833b075e 0xcee25b85268633 0x76414f43af8e2a) (w 0x11bc0e9849e8e2b 0x1dbe14181148edb 0x1d7e0f384d70ebd 0x1ce23b8c1d902c9))) (q (q (w 0x2fc076473987aa 0xc0427b86088ee7 0x18442b544f788fe 0x1dde00685a50eeb) (w 0x1de6123825902f5 0xc0400687750bb5 0x1dee30885da8eeb 0xec23bec4a1083d)) (q (w 0x2223bfc0f5078a 0x9740bd478180e2 0x15dc2ba42498492 0xd74253841c8aeb) (w 0xd7415a84228aef 0x1e160f5817a8f07 0x148a3c3c4fb0a3d 0x64424b478989f6)))) (q (q (q (w 0x125c23a878b893a 0x1e3e288817a8f1b 0xa8414f825104d1 0x9a4120829a8f23) (w 0x15ac006479382f6 0x6bc14e456b8ada 0x3cc088456d836a 0x1e5e11b85228f2b)) (q (w 0x147a3ccc5a90c1d 0x1e14107479b862a 0x79c100479d82a6 0x1e860a5817a8f3f) (w 0x1e7a3bbc77702e5 0x12940fb47a3827a 0x16962d281728f4b 0x5ea2edc5db0601))) (q (q (w 0x9140bd423f847e 0x1e9e352824584ae 0x128e1ae84a30a45 0x80a3d4c0f50761) (w 0x64c10147ab805e 0x1ebe05681f88f5b 0x10923d8c0f30455 0xad41b047b388e6)) (q (w 0x1ede252853e8f6b 0x15962b385650019 0x1e3a2b3c26f052d 0x47c3d7478f88b2) (w 0x53c33347b98236 0x1ef607a830e8f77 0x1e623dfc5090a89 0x14fc0d5847f04c2)))))) (q (q (q (q (q (w 0xe6c27947998a76 0x1f06141854c8737 0x1f0e0fb84a50a45 0x1d5a166c2cd06d1) (w 0x9f42a6475786a2 0x1f1e1a683848f8b 0x20a3e2c5110f89 0x92c11f4083836e)) (q (w 0x44419e87bc847f 0x1ef61578719022a 0x45a3e4c3ef07f9 0xe6a07dc27901f6) (w 0xe44279411789a2 0x634100439189a2 0xe6e0c88529098a 0x1e7a268c07b0119))) (q (q (w 0xd541c344f38f56 0x9440bd47ab89da 0xfd42a342418482 0x1f3620484368f97) (w 0x5d40f481430401 0x1f4602482108f9f 0x1f4e23c847b0e7d 0x1d8c10781b502ad)) (q (w 0x7343c947d58996 0x10123c9c79103aa 0x1a3c38c47d7879a 0x75413447198d06) (w 0x100a3ecc29b0542 0xfac20147db87de 0x1dce03087728fbb 0x8323efc1af053d)))) (q (q (q (w 0xf4429547e182a6 0x139c138820c8fc7 0xe361c687c68fcb 0x14a23e3c477087d) (w 0x6c43a947e788ce 0xa7c0d985448ea7 0x15d4006426b84d6 0x1fa60e6823e8aeb)) (q (w 0x1f7e13687df0419 0xa8414f826d047d 0x1fb603d81148fd7 0x84213dc28104f5) (w 0x6d60f38209036a 0x812140c4eb0411 0xfb427247ad8f5a 0x82c0db811489cb))) (q (q (w 0x102421c47ef84fe 0x1fce134829e8fe3 0x5ea3fac3c906d5 0x1f1a3fbc2530486) (w 0x9bc10547c785a2 0x1fee1ce84f48ff3 0x1e3a3fec2e505e9 0x1ffe2a585470916)) (q (w 0xafc180877b0b89 0x1fac3f487d88b8b 0x92c0ea82a08ef7 0x149c260842a8fd3) (w 0x152425c854a8857 0xac0ca81428a93 0x6fe1a081be8287 0x124a041c0470105))))) (q (q (q (q (w 0xabc173449388aa 0xb3e15682ce85cf 0x11d21c4c3930711 0x137c1c8447588a6) (w 0x137e2b087fa8723 0x1192230c44b08c1 0x112c23144658896 0x152e25f871c88c7)) (q (w 0x7920a3c11d028d 0xa9415f41e5823e 0xb5e15382d6857f 0x4aa16cc2a705b1) (w 0x1134240412b8236 0xaf615282bc8903 0x11fa23ec44d08f9 0x113c205447f889a))) (q (q (w 0x4b608d812c8817 0x10aa38ec4d30f65 0x9641cd442b89a6 0xc6615683188737) (w 0x1f523cec4eb0f39 0xabc3ac47b3897a 0xcde1ef83368eb3 0xeba3e9c44d0fa5)) (q (w 0x46c21643af8a12 0x15c62b8800c885b 0x322b4c5690019 0x16840b9400d8ade) (w 0x5ce2d181728adf 0x7922d0c5b103c9 0x16bc0f245a38b66 0x16c62da81e48b5f)))) (q (q (q (w 0x7922d6c5ad03c9 0x175c18041e58b6e 0x16d62ec83008b67 0xc022dbc5dd0601) (w 0x178418045d78bbe 0x17662fd840a8603 0x102a2eec5f90815 0x17dc20545df8bfa)) (q (w 0x141e30b85068817 0x15ba2e6c6130b99 0x184c2d6456f8c26 0x16ce30985b28b5b) (w 0x15a2205c6130815 0x18540b945698c2a 0x16be30a85ae82e7 0x17722dac6150b69))) (q (q (w 0x18442c745dd8c2a 0x166630885988b1f 0x16822e8c6110ba1 0x18442ec45a18c22) (w 0x164630685908bb3 0x322e3c60d0b8d 0x18342db400d8c1a 0x17262f985c88b6f)) (q (w 0x179a2e9c5f30ba5 0x17cc2f845e18be6 0x15c62f985708bcf 0x16fa2ebc5f30bad) (w 0x17042ca45bf8b82 0x167e2e0859e8b2b 0x16aa2bdc5c10af5 0x17040f245ab8b82))))))) (q (q (q (q (q (q (w 0xc1e183801683cb 0x5a158c2b1002d 0x194400b42ad855a 0x17c635f80168b83) (w 0x5a151c2a3002d 0xacc00b42af855e 0xc1618280168567 0x5a186c30d002d)) (q (w 0x1adc00b45f38cd6 0x17e635780168bef 0x5a2fdc699002d 0x1b2c00b45fd8d8e) (w 0x184635980168c1b 0x5a309c6bb002d 0x1a0c00b46158c6a 0x5600a830e802f))) (q (q (w 0xc3a008c011061d 0x4842ef40138026 0x102e090840a861f 0x17622eec1210bb9) (w 0x135c1cd45d98242 0x177e3ce820a8737 0x1dda1d7c4e7075d 0x1b0a30bc1e103be)) (q (w 0x1bfc0088013002a 0x53c27584428c6b 0x19ae13d87428ca3 0x1c5a341c3f107f5) (w 0x53c22046998906 0x1034359c4830d5f 0x9b414f46b789ce 0x7a4017820084db)))) (q (q (q (w 0x50c08546bb8f9e 0x1082363c1ff0d7f 0x28425381ff0246 0x7da365c36306ba) (w 0x6443a547438ece 0x151a0c8c2750a56 0x1aec101474b8a12 0xd4c3bf46bb83d2)) (q (w 0x161a3b3c50b07ee 0x12b23bfc0d3001a 0xf4c395479d8826 0x4c00a85fa87a7) (w 0x4c30647cf8022 0x23a3eac7070022 0xd7a02ec06d00ba 0x9dc14e47eb8766))) (q (q (w 0x48420f86568ff7 0x148438048018236 0x147a401c44b08a2 0x13fc291480588a2) (w 0x6840d1853c900f 0xaa4152835c8343 0x202e0f382069013 0x112c2d9860308c9)) (q (w 0x15543fd480d8306 0x1d2e141874a8ff7 0x1692407c44f083d 0x204e10f88118b42) (w 0x9c414c824b0ffd 0x16ac180424b8aaa 0x16ae22588048533 0x15da402c1810a49))))) (q (q (q (q (w 0x201a2bbc45d056e 0xfc21c48078462 0x68c0cf87cc902b 0x2066204841e902f) (w 0x205240dc3330869 0x120c24e4815807a 0x207e204841c903b 0x14ea406c3171019)) (q (w 0x14fa410c451089a 0x1aaa411c2610a06 0x1072412c54f0aba 0x102440a4827862e) (w 0x203e225880e9053 0x1df422f81810a41 0x60c402418188be 0xd341c787248efb))) (q (q (w 0x1afe35f880a900b 0x1f3a405c25f0a7d 0x9343a847cf8d4a 0x20b6281853c9057) (w 0x135c12c846f0e61 0x20be00a82ae8e63 0x9dc3ff81d50539 0x183c23f48318aaa)) (q (w 0x1dde11c87769067 0x110241ac50d0f61 0x54c22048378906 0x7543ff4839890e) (w 0x155427382710496 0x4400986108497 0x151a371c6e3002a 0x14242a7873104f6)))) (q (q (q (w 0xd1e1a3835c8e63 0x5ea41dc50d0a5d 0x1434221843f0372 0x9d4295846f0982) (w 0x20f617082f48373 0x147a294c50d0a51 0x111241fc35d082e 0xb742224841890e)) (q (w 0x543ea4843890a 0x7340bd47078e0e 0x131c22147d583aa 0x8b425148458716) (w 0xb8c41744a38d96 0xb1417b46cb85b6 0xbd401482f0905f 0x211e16782f08053))) (q (q (w 0x149205ec0bd06d9 0x9f42a24849845a 0x75c0e7878f02f6 0x212e244878c84fb) (w 0x22e0e7807b0115 0x73e24582850a89 0x1272142c27f0fc1 0xa640e2427d84fa)) (q (w 0xa6640486ac838b 0x1f140e981cb02f5 0xb5a2a2c4830936 0x172430247c58082) (w 0x6240118463057e 0xadc38947e186be 0x70c14a471388ba 0x21360a4820c8387)))))) (q (q (q (q (q (w 0xd8a427c1870255 0x1482428c2bb0156 0x161c0684853846e 0x3041014855801a) (w 0x21661f9840290af 0x3ac05a80590be5 0x30c07640b581ce 0x139c3df40c380c2)) (q (w 0x216e2ad852681db 0x149a42ec3db06ed 0x1f54136485f88ce 0x1f663ec82430fee) (w 0x109a430c0f10be5 0x11a424f486388b6 0x219e00885f290cb 0x42a2aec55d0fb1))) (q (q (w 0xe1a039c073017e 0x9ac12043878ec6 0x4c433426b84a2 0x13ec41f47d9802a) (w 0x15942e182be907f 0x21a60df854c90cf 0x21a2435c4730a5d 0x10342124869898a)) (q (w 0x6f60de831c90db 0x13c218ec0b90be5 0x2b41af44f18ab2 0xcde19b83388ab3) (w 0xa6c2a481b30481 0x1e3a19cc79104ee 0x9ec2a48547037a 0x1e461e48274837b)))) (q (q (q (w 0x21be10580470229 0xc723d1c2570f45 0x1df414a431d818e 0xe4c201477d8472) (w 0xedc15c836290e3 0xd7a15cc5b50ad2 0xd821b1c3a50752 0xea615282a9015a)) (q (w 0xa8414d82270ea5 0x158c39d86688543 0x21ce1d48681049a 0xfea43ac4fb0959) (w 0xb241b448778726 0x156c20048798192 0x21f609f820690f7 0x123c43fc2dd087d))) (q (q (w 0x120c2a1448f89c6 0x138c2a2488189c6 0x12241f885488a8b 0x1da62a987689107) (w 0x5021b6c2c706d9 0x13a43924885832e 0xa8615081fe8e4b 0x4b2423c029108d)) (q (w 0x14240e748878b1e 0x19603280e2839f 0xdb2444c1db0939 0x13541e9436d89b2) (w 0x1ae422386b487a7 0x223602c80e49117 0x1cda42fc4d310bd 0xa6239bc3ef0726))))) (q (q (q (q (w 0x125a14cc3b30796 0xd441b5488f8366 0x14a623385289123 0x93a449c3f307f9) (w 0x134c3f3424f8abe 0x13a417084448fcf 0x22561e783fc888b 0xec205bc0b70545)) (q (w 0x8dc0fa42a38782 0x2de06280b6912f 0x73a062c071011d 0x48c21341cf8a9e) (w 0xd4c1fb83849133 0x226e12f821487ef 0x131c21488850845 0x1640754885896a))) (q (q (w 0x227e0a78668913b 0x852450c55b0e79 0x153c29348a389da 0x149e269850908ce) (w 0x8323e0c4e70f81 0x133c27848a58506 0x13c603480ea899f 0x19a4453c06905ed)) (q (w 0x53c10848a9873e 0x3ac02b80b69157 0x2de334839901ce 0xe660f384db0409) (w 0x22a407382ef01c5 0xa9415483610142 0x13c205bc0b70d5a 0x6540a044f1873e)))) (q (q (q (w 0xd5c07b809e832b 0x22a61cb86ac81ef 0x22b605b86330752 0x1b2234cc6990429) (w 0xf6c27c85350f82 0x86c40847c188ee 0x1af432788130522 0x166c0a346bd8016)) (q (w 0x2435e81690b46 0x22a2005c1a70016 0x2c06b86bd86c2 0x10d421c87c1095a) (w 0xaac15282a9054e 0x1af2005c0b70c66 0x1ad409b83990142 0xddc00584470cd2))) (q (q (w 0xa9415482a706f6 0x2e45686810d62 0x1a04154c1e70421 0x2c35c84eb115a) (w 0x2e00586b9113e 0x2a1ccc1370731 0x284298400b8726 0x21cc319453183ce)) (q (w 0x2c34b88a9016e 0xa418d82ce8017 0xc0c425402985e2 0x542fc46bd8aa6) (w 0x1f0636a80130022 0x20461e780710205 0x12620e3c1c703a1 0x9d412484870396)))))))) (q (q (q (q (q (q (q (w 0x1266275820c83a3 0x10fa425c34506f5 0x13a4402487389c6 0xc60188140900b) (w 0x10d421c81a7028d 0x227e20686508283 0x20ee0bd82491075 0x22a605380af0ae9)) (q (w 0x4400980150c29 0x21ac0bd48ad8c82 0x21ae13f82790ef2 0x5ea076c27b01d9) (w 0x185c0fb48af8446 0x22c611d85228c2f 0x7ec0f0802510a9 0x1caa42ac35b03ee))) (q (q (w 0x221c2d2472b878e 0x7d40c38524910f 0x13143ef48b38476 0x155c14d824104d6) (w 0x225a135c4e704e2 0x192245ac11b023e 0xe8405080e900d2 0x22de06385c08743)) (q (w 0x7fa142c4eb0509 0x2e445b48b9848a 0x22de0f38211029a 0x80445dc65d0489) (w 0x22f60f388b7095e 0x22fe10581b102bd 0x82a45ec8bd0292 0x230e0a488c184fe)))) (q (q (q (w 0x8ac0a6809b0b81 0x230c0bd82790416 0x22f401781fd025e 0x79c32e88b70972) (w 0x19841a28874805f 0x47c26e84d70ca6 0x230c45d41fd8242 0xbc0f381fd0406)) (q (w 0x22de09a88b883fb 0x79c0fe87230cc5 0x22ee27681b483fb 0x22ec017865d116d) (w 0x22e245bc1fd0caa 0x27c113817b025e 0x82445b85c106aa 0x195427687411176))) (q (q (w 0xbc0f3865d03fa 0x542e0402f8c92 0x1efa0fec0110026 0x12b22e0c48309c6) (w 0x1efe090811f068a 0x38a45bc4630a41 0xe4c1c248b980d2 0x22f61c983829177)) (q (w 0xaf20a5c14b1081 0x14210841f08ba 0x1c52002c1210236 0x15c071471584e2) (w 0xbc45a864a9083 0x45e2708116916b 0x23161a1839706d9 0x19741ea83c303f9))))) (q (q (q (q (w 0x7f41cb836883fb 0xad42e185b3064a 0x2004210845d000a 0x196c32788c50cae) (w 0x28409084ad0696 0x192c08d811f03f2 0x1dc20fec653005e 0x19240a7865105da)) (q (w 0x136432b84470cb2 0x193e1b783690966 0xbbc32884b306d5 0x19240a7877105d6) (w 0xb1c32b84470cb2 0xd0c0fe83cb0c9e 0x22d43268121095a 0x46c08f81f90142))) (q (q (w 0x45c32f802f0c96 0x8b43fd41178ca6 0x46c08f81d903ea 0x13ec331802f0c96) (w 0x45c32488b50c9a 0x7f60988166822f 0xa6a175c1eb0419 0x13ec13786630aaa)) (q (w 0x7d4326822d0f7e 0x192c08d811f116a 0x192a08bc117005e 0x1012326c02f0f72) (w 0x22e4324464f873e 0x7e2324c64d0c56 0xbc325811b023e 0x192632480a10cb7)))) (q (q (q (w 0x1ee40fc83a10c55 0xbc325811b023e 0x8b41eb852a8743 0x724268465d89aa) (w 0x134628084ac8393 0x13541a183970fe9 0x45c33086490ca6 0x13e42ad865c8687)) (q (w 0x194c0908343095a 0x28408b86610c92 0x196c08f811b03ea 0x45208bc02f0c96) (w 0xe5c202411b84fe 0x4860f587b0823f 0xd0e08b83910ca9 0xd0e1a183a10ca5))) (q (q (w 0xe5432d80a101cd 0x194a1c8c1170caa 0x192c1eb83a18f72 0x72c24f4649805e) (w 0x198e236849e8cbb 0xe541c783a10c55 0xbc32581170caa 0xb5c2e685c2871f)) (q (w 0x1f343f88005065e 0x45c003811d088e 0x1962002c3430cbe 0xdb432b8005100a) (w 0x1954329834d071e 0x196c05080ad022e 0xbc32583910c56 0x19243a640058cc2)))))) (q (q (q (q (q (w 0xd3432d80a1000a 0xe44315864d0ca6 0x161c781170caa 0xc3a003c0b70c65) (w 0xaac2ec402f8556 0x45e155840a816f 0x1a08ec2ab0bb9 0x153c2e042ab8752)) (q (w 0xd0e2a98682861f 0x1f321a6c4470fe1 0x111c414438f888e 0xe8627186b28723) (w 0x14a21d4c4db0f45 0x135c127440b89a6 0x14a62238818849f 0xe1a2e0c3b70e25))) (q (q (w 0xc2c35e438789da 0x173627387308617 0x6f20c0c17f0301 0xedc2bb41bd89ce) (w 0x19e403386248aef 0xc7402a86188bb3 0x187c22386208bbb 0x18ae09481f88c43)) (q (w 0x1002319c00510cd 0xf143a446498aa6 0x139c3a5464b8a16 0x11bc12c82748c9b) (w 0x194e1cb83fa84b3 0x101232ac7330e19 0x195e2b183970796 0x196602b814d02c5)))) (q (q (q (w 0xddc06682d30ee9 0xf8a32dc0050e22 0x1c1432fc5b50bd6 0xba41b546618d92) (w 0xc041da835c85d3 0x142ba86330d07 0xedc3cd835c8d67 0x148c01187768d7b)) (q (w 0x1c4e002835f06ba 0x142b285810161 0x16061e8852e8163 0x148a398c14f0fc9) (w 0x4640e147498472 0x6ec0cc88ae8387 0x4440878103020a 0x14041ee853a8207))) (q (q (w 0x6ee2ea82d88333 0x141ee83df0e7d 0x14b60ef852c8e97 0x1dba2a8c5510c99) (w 0x6fe271843f037e 0xdbe25984c706dd 0x1f4a3a6c0050f31 0x142b2476f800a)) (q (w 0x36002800c8acb 0x15d22b4c0050ad1 0x142b54575800a 0x15c600285708ad7) (w 0x16a22d3c0050b4d 0x142d245a9800a 0x15be002856e8b4b 0x1dfa0b9c00502e5))))) (q (q (q (q (w 0x1439f4771800a 0x1dd600288128e7f 0x215215cc0050571 0x1430b4777800a) (w 0x1dfe00288a88c2f 0x17ca002c005110d 0x2fc36147998026 0x15c42d347a38166)) (q (w 0x1ee62c6812c8f63 0x842267c4e1099d 0x103435744e18e2e 0x1efe249849a8d5f) (w 0x12e426281490421 0x5ea3e9c52f1076 0x131428682110292 0x15942bc47e58972))) (q (q (w 0x16640a3457980a6 0x11b424b45998b4a 0x1fd62ba83008fe3 0xe161aa84ed0709) (w 0xcea400c467093d 0x178c1dc433b898a 0x15a42c148058b66 0x2c604980b08b07)) (q (w 0x1e12409c1a308fd 0x19ae105866b0292 0x19023c2c4eb1155 0x206605080ad01ce) (w 0x19da357c4eb0d5d 0x174416c4829829e 0x2b406e483b8bb6 0x219e0ec867690ab)))) (q (q (q (w 0x115c27588290881 0x15d40dd482988aa 0x10940188422910f 0x1bbc39a84248063) (w 0x115c229817902ee 0x22a61cf80ea82f3 0x1a3a455c1db0c45 0x160442b8703046e)) (q (w 0x114c22c81190c82 0xa4c11684bf095e 0xa3c43386a50382 0x219c35281c11156) (w 0x160612f820a88b3 0xecc1ae445988b2 0x22ae0ee820c90af 0x1c0c1e8855b04e9))) (q (q (w 0xa3c457c22d046e 0x1a940e084530b02 0x79c10648b590ce 0x1bbc26d8178918b) (w 0x1a3c22c82a882f3 0x62420f4459916a 0x116433b4189830a 0x13f41da851e883f)) (q (w 0x139c14187ca88b3 0x12bc25f82008f97 0x10c0ad8156897f 0x114c0ac842482b7) (w 0x136422bc41f08ae 0xd3416882f4916b 0xb441cb82f4918f 0x19dc45a86ef069a))))))) (q (q (q (q (q (q (w 0x5dc20f815b028a 0x1bda45ac8290dee 0x107c0ad8145118e 0x1a3a463c1771052) (w 0x129c0bc83611032 0xb44024843902ae 0x231c17b82f5056a 0x5dc20f815b028a)) (q (w 0x22d436a88290dee 0x8dc394828e8093 0x12bc25b84d30e06 0x1bbc0bc84570d1e) (w 0x70402484470cee 0x219c35288290dee 0x114c45782948093 0x56e43386a50382))) (q (q (w 0x97c34784bf0411 0xa54149815b045a 0x190408c81590382 0x76c3118049073e) (w 0x19dc43386a5083e 0x1241ce86fe8093 0x56e02486ff09ea 0x56c02485610dfd)) (q (w 0x56e27d85208093 0xa7a0bbc12303f5 0x2a415e417984de 0x180a15ec7af03f2) (w 0xdd40a0439d8ade 0x126a20fc4090722 0x126024845308aa 0x372229c0ad03f5)))) (q (q (q (w 0xd3222ac0cd014a 0xf7c180445785aa 0x13d60568742894f 0x147a2b0c3930f91) (w 0x15d228fc4fd074a 0x7d2311c0cd019e 0xad439646418836 0x16dc2f283ba8cef)) (q (w 0x1a961cb83fc8d1f 0xe3236ac3130d1d 0x9842d3438d89da 0xe44425426184c6) (w 0x1bde1a286bc8ddf 0xc0237fc39f01cd 0x3241664703865e 0x1f262508436859b))) (q (q (w 0x6960d281ab086d 0x17da40cc32f0d65 0x2c22fbc0c70172 0x9e411540b1807e) (w 0x5ec00a80f10a26 0x1ec03e85f3048a 0x20a602481e700f2 0xdea433c3f50aa1)) (q (w 0xb541bd48af865a 0xd1a45ac6230aea 0x172c18082bf074a 0x11c0db8156918f) (w 0x55e3b28283022a 0x16c410f821b051d 0x156c12d87e2836f 0x12b428c85288fc7))))) (q (q (q (q (w 0x16e40db823d0256 0x15c410c81890b26 0x35c1c88293052a 0x8841d641898812) (w 0xadc413835c8443 0x5c42d184ac847b 0xafc341451988a2 0xb4c40d45b98b96)) (q (w 0x114418086838cb6 0x22d42b881b7095a 0xfd40ab481b868a 0xddc197872682af) (w 0xfcc3ec482787be 0x96c32584010eaa 0x1bba325c0490ab6 0x46402946ef85aa))) (q (q (w 0xc0406d857b00a7 0x206c1ef80cd08aa 0x19ec1da86ef0cb6 0x7bc0ab867d0c96) (w 0xd7c18982a50766 0x19d41a283610576 0x1156339840903ce 0x15ac28c86830bb5)) (q (w 0xb9a341c345001a 0xbcc046833d00f2 0xd8c2f483ba867b 0xa941bd83770c46) (w 0xd141af83610626 0x206e17e83ba8fb3 0x17a41dd82fd05b1 0x37406786230baa)))) (q (q (q (w 0x232616882f3009a 0x19f222ac42f08a9 0xd8c18085cd07be 0xdec1bb862307b6) (w 0xa9415a867b1192 0xd141af83610626 0x19222e6c0490cea 0x209c33e48cb87ea)) (q (w 0x37431183011196 0x154c33e48cd8cea 0xf6c180840107be 0xb441bd83770c46) (w 0xed4466804d05e6 0xa9415a83b30b9a 0xd141af83610626 0xaec22a85cd8cea))) (q (q (w 0x71222ac34506c2 0xdec06d82d30232 0x6043778683019a 0x205c325867b076a) (w 0xecc0f785cd0812 0xaec1af8313054a 0x115433a834506c2 0xc3e141830e838b)) (q (w 0x9841ef88131059 0x1466227851888ab 0x176c2d283b5100d 0xed427e85228b9b) (w 0x14042d884ac89fb 0x55c20f867d1046 0x15a42b886830b2e 0x8f42178669019e)))))) (q (q (q (q (q (w 0x19ea416c3450812 0x15440b4816d0b9a 0xf74256867d0b62 0xc042b585710756) (w 0xdec1ed82d305aa 0x22d411e882d0e22 0x19d433483450812 0x96c1e886be8b9b)) (q (w 0xf3c08546bf89ae 0x3d42f9806d0022 0x454088807d01e2 0x19f404283f50c32) (w 0x1ac13081550352 0x86411c82150b4e 0xa4c14a825f045a 0x21602484eb0cea))) (q (q (w 0x124241855304f9 0x55402e88608353 0x9f614187650222 0x21c33e861907ea) (w 0xc9c19783310e4e 0x19cc1a283770376 0x116c2a9849e8377 0xc041ee851f0cfa)) (q (w 0xc9e0e086750cd2 0x21c33e827d0c31 0xc9c194833507be 0x60403581bb07b6) (w 0x19ec2bb80850382 0x15ac2b8857f0d7e 0x35c06c80cf0c46 0x19cc33480a1081e)))) (q (q (q (w 0x2ac05281e70b9a 0x1482035c1ef038a 0xa24130808788be 0x101c21f84770e5e) (w 0x13ec2eb81b7095a 0x19a40d4867d07ba 0x60630c84eb0cea 0x27c03e83570029)) (q (w 0x17cc0788811021e 0x18640c081c100ba 0xcc01c80df0232 0x1afc33d8577110e) (w 0xdec1ed82d1065a 0x1734339806b0e22 0x28420781ef068a 0x71433480a50156))) (q (q (w 0x1f3a035c04903ce 0x27e200875507e6 0x60625282210b61 0x10020d4c21f0b61) (w 0x7161fa81bb8aae 0x8861e083cf0f9d 0x1f642f1832d0b65 0xd8418983630776)) (q (w 0x19ea13ec34506be 0xaec34183b5049e 0xd141af83610766 0x33c066866903de) (w 0x13ac33984090972 0x8f4298826f0412 0x12bc27586730812 0xd14388826f0412))))) (q (q (q (q (w 0x21ba127c06b0cce 0x934363831d04de 0xf6c0358667081e 0x93c1a2835f0766) (w 0x4042b182a0849f 0x103c12681ff0286 0x199c12780a10092 0x13fc45b406b80d6)) (q (w 0x79c3b241018c06 0x93e27f85208287 0xff20a1c1430d55 0xc4c31942a18016) (w 0xcc606780cd064f 0x177403c87810025 0xcd60248619063a 0x42c07880710f31))) (q (q (w 0xfa41f98335020a 0x22219ac0490c32 0x177403c810f01fa 0x46a07ec619063a) (w 0x3cc038817b1052 0x81c082810b027a 0x186419a80fd021f 0x6400e80e10232)) (q (w 0x19a433d825b0662 0x79c1d9867109b6 0x10cc23f411b8092 0xc0430481e5095a) (w 0x1c3c19781ab0572 0x46c27d83b50e4e 0x19a403581ef1046 0xd7c1b083130cea)))) (q (q (q (w 0x33c066834506ee 0x21f42f9411b8e22 0x54c078831d048a 0xfd40ab811102aa) (w 0x46c33e82830eca 0x79c035867109b6 0x74319411b8092 0x19a403586328573)) (q (w 0xd141af83610626 0x43a198c0cf019a 0x43e02481e709b6 0x43c122827f0fd9) (w 0x38408c861901fa 0x19c41988019003a 0xd7c1d9836100d6 0x12408d83db068a))) (q (q (w 0xcb400e85c481fb 0x382198c37b01ba 0x3f41984335803a 0x19a4035811b06c6) (w 0xd7c1b083130cea 0x3cc08640fd868a 0xc740d7804702f6 0x9bc2b3820b0752)) (q (w 0x12412684db0ea2 0x1c441b183308237 0xd141af83610626 0x3f408d866686af) (w 0x192a07ec06b0ce2 0x19f43c3867b07a2 0xc54443842f02ae 0x79c33482bf05f2))))))))) (q (q (q (q (q (q (q (q (w 0xd141bb85cb06b6 0x13fe325867a88ff 0x206439345318766 0x19d433483450a62) (w 0x70402e85f28a63 0x21407881bf00bb 0x554088867b081a 0x1d941fa886702ae)) (q (w 0x19c4298867d0506 0x15942be81e70ae2 0xd141bb82d10cd2 0x13fe1db84fe837f) (w 0x11fc1ae83b3037e 0x1da0dfc0a1068a 0x42c09f813d021e 0xf4403bc25b040e))) (q (q (w 0xc541f187870cf6 0x136c17c82fb0622 0x18cc087c3db03ce 0x17d4050867106b6) (w 0x174041447f8cd2 0x4540aa808501e2 0xa0c3b281570222 0xeec19283df0cfa)) (q (w 0x17a433a8669118e 0x19ea02ec3a507b6 0x17418883b700ee 0xf6c23f835d0766) (w 0x19c426d8345037e 0x15f40f385710142 0x188c33386690aca 0x33c06b80d90236)))) (q (q (q (w 0x2ac03586710cd2 0x162202ec0fd014a 0x108c214821702a6 0x13ac20681e50886) (w 0xeac08b8673095a 0x231c2e285c305aa 0x19a41a282bf0c66 0xcb416886710cea)) (q (w 0x136c0f78049056a 0x3ec2f940778ce2 0x65c09f817b1052 0x108c214861902a6) (w 0x13ac20681190886 0xcc01c867301be 0x17ac2fa8569116a 0xf6c26d8669021e))) (q (q (w 0xad4333837b05a2 0x19c403b80490622 0xd6c1a2837b0e22 0x29405580a100d6) (w 0x115203bc05d01fa 0x12b42d081b702d2 0x2dc1dd83e309f6 0x178c2f78609116a)) (q (w 0x16d42eb83010bb6 0x19d433485b30b6e 0xe94333837b065a 0x1dc1ae83b309fe) (w 0x294055806b03de 0xd1402e871101fa 0x136c07e80a11056 0x1a5202ec06b0ce2))))) (q (q (q (q (w 0x219c34a406b8e46 0x71434a40778d26 0xed4180832f0e4e 0x21634682a70766) (w 0x1c3c10c81ab04c9 0x1cfa06cc7890e4e 0xa9c3938821065e 0x3f62b885b081f7)) (q (w 0x43e41882510ffd 0xf7c27d86f70601 0x334319411b87ba 0x7ea0abc2a7019e) (w 0x1c0a093c235024e 0x98429f8541074e 0x77411b81f682d3 0x65e43387230cf6))) (q (q (w 0x49c311857102d1 0x33418980ad0576 0xc4c0ab4169819e 0x7ec14487b682af) (w 0x3840ab80250f5e 0x65c33e81690572 0xc4c33a86690cce 0x1994056835f06c2)) (q (w 0x33c066834506ee 0x1f520dfc05d0e22 0x12b414e81dd106a 0x19ec204855f04aa) (w 0xbf41d383b5110e 0x3341bb835f0cd2 0x1c440df826f019e 0x199405683610576)))) (q (q (q (w 0x85e024805d068a 0xc0419787270775 0xd7c1898675042e 0xaec31185e906ee) (w 0xd1433280ad06c2 0x85e334805d0e22 0x85c0e2c1c50cf9 0x1994056835f0766)) (q (w 0x85e02e81bf068a 0x12e40c8856d0429 0x134c2af852b053a 0x6ac07d42518092) (w 0x8ec0e287270e1e 0x8b4128867b076a 0x1ebc0fd81dd03be 0x85c3388157004a))) (q (q (w 0x1c441bb81bf04de 0xd7c1b083130766 0x1741a28665015a 0x36c01c805281f7) (w 0x15ec311837b01ba 0xf7c0cb867c80a7 0x19a415d80530602 0xd7c1b083130cea)) (q (w 0x199c07d8363068a 0x55e02e8665015a 0x940fd82370775 0xc042d986230bc6) (w 0xd5c0cb867d07be 0x19d4334866702ae 0xd141af83610626 0x199405680fb06c6)))))) (q (q (q (q (q (w 0x21d413e415780ba 0x15d416c81e10812 0x17441bd80dd0072 0xf7c18085db0c46) (w 0xaec1b1835f0626 0x65e1a280ad06c2 0x65c0ddc1bb0cf9 0xd7c1d986750cd2)) (q (w 0x1741a28665015a 0x6fe0ab80fb07b6 0x13ac2f980470429 0x12a40a0867301e2) (w 0x6401287af03ba 0x33c334859f0c46 0xc041ef81ba838b 0x9bc0888115038a))) (q (q (w 0x55c0df835706ea 0x19a407d83db06c6 0xd8418983b30cea 0xd1433280ad06be) (w 0x16fc132405d80ba 0x21a07dc1ab0602 0x10cc25640878472 0xbf41d3819905b2)) (q (w 0x6ee1f388ac82af 0x83a0dfc1550885 0x71625c84f91016 0x85e0248269041d) (w 0x946228844f0959 0x14fc19785010601 0xcbc34742558a82 0x115629f85410a02)))) (q (q (q (w 0x12a23fc39f05e1 0xcbc2eb404b80f2 0x12943db853b0352 0x86429f44ff9042) (w 0x103443942198a06 0x171c15f45038906 0x14c618983bb0bca 0x17142e182d3022d)) (q (w 0x14c428d84ad057e 0x139c10a41178626 0x9ee024827a8a63 0x159e1db83b50bb5) (w 0x12b22b6c2f91035 0x205c0c085a50a0a 0x15ac2ba88870602 0x60600685190ae2))) (q (q (w 0xc9e1af832706c1 0x8761d3821d0a0d 0xd741bb80230161 0x2c600383450e22) (w 0x156c11681770855 0x100a0bbc4671142 0xf4432743a7873e 0xae01581948807)) (q (w 0x18c20cac3dd094d 0x103441b43a7874e 0x9c42a3442b89c6 0x3441bd44a789ce) (w 0x341808587065a 0x2bc00383450efe 0x17242c9400d814e 0x13042114505857e))))) (q (q (q (q (w 0x15de20684228a0f 0xeba0bdc04902f5 0x12418c43af8092 0x9a602482688633) (w 0x9222bdc0490bbd 0x12412242498092 0x8fe024823e848b 0x1ef2120c0490481)) (q (w 0x1243c6457d8092 0x161e024877a8aff 0x1fca2c4c0490ea5 0x1243fb45bf8092) (w 0x173602487788b8f 0x642008c0490021 0x12400941918092 0x5602480148027))) (q (q (w 0x15120dcc0490371 0x1242ae45458092 0x177602487928abb 0x6f22efc0490d95) (w 0x12419c41bd8092 0x9ae024826a8673 0x3b22f1c04910d5 0x1240e340ed8092)) (q (w 0x74602481d0838f 0x1f4a081c0490205 0x1243d045e58092 0x17be024866a8bd7) (w 0x160a024c0490fc9 0x161a325c0070126 0x155c19c45878ac6 0x193e00880168673)))) (q (q (q (w 0x19ae3c381e50f39 0x191a28bc5170f39 0x542fe468390ce 0x5400986128bfb) (w 0x17431646bf8022 0xadc45a830080bb 0xd7c1ae8809014a 0x1a82363c34510a2)) (q (w 0x79c398424b8496 0x1f7c11f829a8d97 0x155c13b81e709ce 0x1c0e3188647047f) (w 0x197c196833304e5 0xd141ae8809056e 0x8fc3dd81428e63 0xa0c24c41438496))) (q (q (w 0x1cc40a1423f83ce 0x5b40a3414387b6 0xb542b880fd0b3a 0x16762048273086e) (w 0x5b40d3845701f9 0x22d4307859d0902 0x12b4428835f012a 0x5e20b6c409068a)) (q (w 0x7bc0b641a783b2 0x1b2c3dd823e88af 0xbfc1d584570496 0x50e1ed814305fa) (w 0x1c0c0a185870d55 0x14440e3414380ba 0x9bc2ab84a7053e 0x18c211fc3db00ba))))))) (q (q (q (q (q (q (w 0x191a125c67f0ab2 0x8fc14fc6950ab2 0x50e1a281430496 0x22e211fc3db0671) (w 0x154c1d343398142 0x50c11f80d507b6 0x7643f485be847f 0xce433e43a78ac6)) (q (w 0x50e0a1823f0e36 0x8fe00a80130c9d 0x9043fd84950845 0x152425784bb0916) (w 0xf6c2aa8277021e 0x19f4338835d056a 0x71a087c143068a 0x109a13bc2970f2a))) (q (q (w 0x5e222bc13308d6 0x43c0bcc1d90ac6 0x116c4248206821f 0xad421484270992) (w 0x4dc35480a106ba 0xd1412584db0cce 0x1c6c0a1810f0d3e 0x120614185ee8287)) (q (w 0x139c24ac27b0ffd 0x19443481148a93 0x139c42082830e46 0x43c19c866680cb) (w 0xbec1f141438286 0x50c38d42f985f2 0xf8e0e382968287 0x17ca14dc26f0535)))) (q (q (q (w 0x9b22aac011002a 0x1cec12185c7038e 0x9b6050875e8487 0x43c38d83450496) (w 0x28403241438286 0xf6c38d86ab0cce 0x22d2087c143021e 0xd14317868b014a)) (q (w 0x92e20d812c8287 0x7d22cec2370a49 0x1e5c31745bf894a 0x19c17945ef8c8a) (w 0x4400985fc8c1f 0x8bc11a85a68bfb 0x7fc0cd849e8c9f 0x154c0de812f03a6))) (q (q (w 0x1bea365c1e70c8e 0x172c15f87310e46 0xcb41bd86230f0a 0xd7401188090cbe) (w 0x1c0e0f3871b068a 0x7fc09785530379 0xc543798525045a 0xe643658703056e)) (q (w 0x1c6c05083db00ba 0x6f60f3834506ba 0x149645c87330cf9 0x6f638d80a1037a) (w 0x37c144828d0359 0x11f402080390076 0x33c30585a506f6 0x104c25680fd0b42))))) (q (q (q (q (w 0x8c403880902da 0x148c0f7834506ba 0xee38d80a50e92 0x1b2c01d87230de5) (w 0x8b410184db00ba 0x79c38d80a10a46 0xbf41d5851f0a4a 0x1c6c05083db037a)) (q (w 0x8dc320403b821e 0x17bc31784a50b3a 0xa0c0a78698835b 0xcb419982730d16) (w 0xadc0d680ad0cbe 0x43c38d835d1012 0xec14f84e700ba 0x22640fa41ad868a))) (q (q (w 0x167411b845b037b 0x17bc317863b094a 0xd14087835d056a 0x18ca146c1ad0076) (w 0x197c196837b019e 0x8c404828d014a 0x6b438d834506ba 0xbe62fa82f8851b)) (q (w 0x11f6168889f0286 0x11f41bd862305f1 0xc542ce862f0d12 0x8c40481ad051a) (w 0x43c38d834506ba 0x1a2a0d6c05d0076 0x20241ed816d0a8a 0xbf41a2829f00ba)))) (q (q (q (w 0x17bc056851f08b6 0x43c38d81ad0756 0x50c2dc416d8076 0x1a241a282d1113e) (w 0xdec31185b8851b 0x17bc056816d051a 0x6b417e82fb0756 0xd74011880900ba)) (q (w 0xec087871b068a 0x106c2df852282db 0x22e4332859d046e 0x148c25281bc835b) (w 0x19c42ce823708b6 0x5b40d682b50cca 0x2841a2835d0076 0x1a520dec10f0e36))) (q (q (w 0x28401d83db00ca 0x6f60b681bd0e36 0x22cc0fa85050259 0x8dc18a8523094a) (w 0x5b40d681bd0b3a 0x2841ae80230076 0xee08783450e36 0x1a417a410f8caa)) (q (w 0x194322416d873e 0x1a4c1af80a1015a 0xec33d870d021e 0xd7a01dc3db068a) (w 0x19601d834504da 0x18ea087c39f114d 0x15420d6c689015a 0xd7a01dc03b07b6)))))) (q (q (q (q (q (w 0xec33e829f0672 0xff201dc34500ca 0x15c4544065873e 0xa360ed8164837b) (w 0x197a14fc0c10dfd 0x1c5217cc3a5076e 0xe9432f43158aae 0x13e02780de8673)) (q (w 0x192219cc3390075 0x5ea1d5c3b307b6 0x58423ec1cb03a6 0xc5618a863082c3) (w 0x1ee21d5c3ab0075 0x14842b2841b030e 0x7dc0fd84a5004a 0x2b406780cd09ea))) (q (q (w 0x1416341864489eb 0x19ea135c26b0ccd 0x4dc3cf451f90ce 0x4bc10b452589b6) (w 0x5ea10bc1ff0a96 0xea42a2c27f04f2 0x9cc0a286f30416 0xccc3c286fb0876)) (q (w 0x5022a8c1e7065a 0x154433045578812 0xedc33e83a50d2a 0x1bea2cec3ab0076) (w 0x82c0a2814f0876 0xbe4196833304de 0xeac33e86c90076 0xce427a88ae85f3)))) (q (q (q (w 0xec1db86c9068a 0xeac17c86ab046e 0x13c432342f98b3a 0xbe61d5867d05f2) (w 0x284347831306c1 0xe941a2875f0aa2 0x1c34364867d0076 0x1bca19cc3ab05f2)) (q (w 0xecc13e82bb02ee 0xec36482f90e1a 0x2b41b082b50756 0x191c19c8695068a) (w 0x3cc1f1403b8756 0x19f4278803a82ef 0x2bc325403b8756 0xd14058835e84fb))) (q (q (w 0x11bc1d740b181aa 0x87425642f98a9e 0x7dc3158575082a 0x9f210ec36103f2) (w 0x40a19cc377007e 0x31c30a43ab81e2 0x128437b43af8172 0xb4c1c784370d66)) (q (w 0x5c34584770032 0x5140a6814f0a9a 0x7b41fa871f0506 0x1dc0358377098a) (w 0x139c38880cf019a 0xd1439986810c5e 0x5a035c05d0076 0x40c02f805701e2))))) (q (q (q (q (w 0x6f400b405781c6 0xfd402b80b3017e 0x2c41d9829f0cca 0x13d202bc03b00d6) (w 0x94193406b846e 0x2c60fc821d00ef 0xc9a081c0d504f9 0x78401285210836)) (q (w 0x7dc0fd8361094a 0x8dc08181bd868a 0xd84058835e8207 0x87605683148163) (w 0x7e428d84150959 0x9408b429f83ee 0xa9c0fb81f9053e 0xd7c1d988ca822f))) (q (q (w 0x15c02e821d068a 0x1ac13e81bc843b 0x6f601f82ab046e 0xfc13ec0ad04f9) (w 0xec388834506ee 0x6f4282429f80ae 0xd1401d871106ee 0x1c8a18ac057043a)) (q (w 0xd1415580b103ba 0xd141bb81bd007e 0xa7c18a8711019a 0x6f601d8057043a) (w 0x9aa10ec1ed0f09 0x40a135c1bd09e2 0x40e01f80d5000e 0x147a14fc0130aa9)))) (q (q (q (w 0x1c441a283770206 0x15c0de826b0076 0x10b202bc1bd09e2 0x1a52081c025046a) (w 0x10a20dec67d074e 0x1bcc25784bb02b2 0x90415d820f052e 0xed408b865b03ba)) (q (w 0x9bc1bb80cf0d92 0x2b41b08313056a 0x1bec0a483450ab2 0x6f438887f9029e) (w 0x15c33e803b0c8e 0x20942e3829a822f 0x1fe40a481170e1a 0x45e02b86ab0cfa))) (q (q (w 0x2fc05987470c19 0x15c355867d1172 0x1df40c040bf822e 0x128c0c482b70812) (w 0xe642b586f30ace 0x1b2405080d70156 0x1a540f387850df6 0x1ec04441178cfa)) (q (w 0x18a407f824500ce 0x1bcc08c83990a4a 0x196c00e82bb01c2 0xd841af8313076a) (w 0xb4c06680cf022e 0x1a540f387850df6 0x1c441a283770cfa 0x15c01d86c9017e)))))))) (q (q (q (q (q (q (q (w 0x14a422d85e480f7 0x8043798123025e 0x1e1437d825b0a4a 0xd7c1d984d703ce) (w 0x1a5403d870d04da 0x1ee02b867d068a 0xa3c0f884650a51 0x49c2d38817034a)) (q (w 0x188c19385710c0e 0x12a42ac83610626 0x1ac05680b103be 0x1b2438880cf019a) (w 0x2fc02b864700f6 0x18a2058c03b068a 0x7407081190c1e 0xd8416880b1056a))) (q (q (w 0xd141bb80ad0cfa 0x15c32380bf00f6 0xaec46440b18076 0x2c437d889f0de6) (w 0x1ac1b08313056a 0xb4403d80ad0ab2 0xd14323871106ee 0x15c364867d0076)) (q (w 0x79c3c2403b817e 0x1e14264865080d7 0xec278867c80f7 0x30c05a403b80ae) (w 0x199402bc05d073e 0x2d63af86a88163 0x85a05fc6510c25 0x2c405081e7049a)))) (q (q (q (w 0x3fe311811a8187 0x2ac45a806b0d41 0x1a5c318811b014a 0xec05883450186) (w 0x45e0bb81048187 0x5ea0bbc3a70161 0x41409780f3036a 0x22d20c0c1ff0a96)) (q (w 0x117c3a586a103c6 0x14840ce82850a2e 0xaec0c0822d0f4e 0x13ec1a283990d3e) (w 0x6060f383b3054a 0x5ec0cec12f097d 0x82c13f82790f4e 0x31c2fd814d0422))) (q (q (w 0x18c40f381810172 0xd7c152811b02ee 0x2c41a280c306c2 0x30e01d84fb0dee) (w 0x53c32884c90419 0x5243fc417789d6 0x9bc13b82410303 0xf6c05880c30cfe)) (q (w 0x6d646185cc8187 0x4420dec4d70ea2 0x15143a285fb0136 0x79c3cf84f3025e) (w 0x1aa426b81bd04b6 0x30c1ed80b10b0e 0x1a4c2af824283c7 0x2c40f1867f03e3))))) (q (q (q (q (w 0x10cc01740c38186 0x93c10f8517095a 0x78e27d853b0432 0x14ec19782a501f5) (w 0x175c0f1834506ee 0xddc29d82a5065e 0x1c6c1db83b506c2 0xec1a284fb0e1e)) (q (w 0x5243d3854a81f7 0x1c3c12f820b0412 0x5ea05ac0a1016a 0x17ec0a4809b0456) (w 0x151402487450416 0x79c3cf84f3025e 0x1d8204dc1bd09ae 0x8062e681bd8a8a))) (q (q (w 0x59204dc1b50135 0x26c35441b588fa 0xec2c380b501f6 0x36204dc0c30162) (w 0x15ac1bb85bd010a 0x1c4406786230dee 0x19fc340834509f6 0x19fc05280ab03e2)) (q (w 0x3ec0f840858c5e 0x30c04d867f010a 0x2c2042c0b10076 0x2272042c08509e2) (w 0xe7c446409b873e 0x17cc1e883aa8163 0xe7c05880e500c2 0x1514257884c80c3)))) (q (q (q (w 0x84c09d8205048a 0x14a058c1e7026a 0x2d61a2835b0576 0x135c3a887ad0401) (w 0x29405585748187 0x39605a833081b3 0xa9c08d83dd0e36 0x13ec37b834506f6)) (q (w 0x201c33540fb8076 0x294055835b0b8a 0x46c1ef83dd01f6 0x1bdc1a2837b054e) (w 0x4d601d84fb010a 0x104c25680950b61 0xd6c2e288070f0e 0x4ee2eb84fb0046))) (q (q (w 0x2fa0f8c0b10c29 0x2ac45a80b10566 0xa9c1a281f1014a 0x8442740bf85a2) (w 0x18f42048421083a 0x1fbc12240218c76 0xcc05f80f1020a 0xd741d9802101b2)) (q (w 0xf741ed83450276 0x165427d86f707be 0xec04282a70236 0x2fe02b806b0732) (w 0x9140f8854b0e81 0xb542ba87ef0122 0xa9c31d863d0576 0x4d4035839903ce)))))) (q (q (q (q (q (w 0xf6c02b80bf06c2 0xd141bd82a70236 0x30c32240bf8076 0x1d7c37c40c383ce) (w 0x22d40f8c06b026b 0x1bc2100c0a5068a 0x10240f842058ebe 0x2ac1008301047a)) (q (w 0xf741a280c3040a 0xe64153803b07be 0xc4c07283008403 0xf7c1ee83610e36) (w 0xd1401d837b054e 0x394100805681cb 0xd141bd80bf0186 0x8205fc057010a))) (q (q (w 0x1c08d813b0b2a 0x1bdc1ef83dd068a 0x8601d84fb010a 0x2ac07f82990541) (w 0xe6401d83db0042 0x8602b80bf00d6 0x18ec31e83910aad 0x7fc079873481cb)) (q (w 0xaec3f78245020a 0x46c2cf80e501fe 0x1c6c1b083b3054a 0xec1ed83450042) (w 0x2fc035839906ea 0x86c2d7402180ae 0x14e429a84ad0522 0x107c13984090b2e)))) (q (q (q (w 0xd1406b8205026a 0x1b5206bc0cd06ea 0x35c38d8361054a 0xe6403580210186) (w 0x15c0428345017e 0x8601d83df07ba 0x151410882450339 0x79c3a2814d0fde)) (q (w 0x3ec1b040bf875e 0x53414640d7868a 0xaec30f85f700ce 0x8b4431852081cb) (w 0x46407281370a4a 0x35c311801d01c2 0xad41ed84fb017e 0xf7438d83130602))) (q (q (w 0x2841b082a507be 0xc4c347803b068a 0xa941ef83dd0e36 0xec1a280a106c2) (w 0x8602b80850042 0x13ec37b83450275 0x35e45c8056817f 0x151410540e58042)) (q (w 0x1be42e6852481f7 0x304072413b8dd6 0x159c38940218042 0x1c3c06882630b0a) (w 0xfc153882309f6 0xec388834506ee 0x14dc0a387cc81a3 0x30406b40e584c6))))) (q (q (q (q (w 0xc0405586228183 0x13ec37b80d1076a 0x24c1ae8377054e 0xec388834506c2) (w 0xd141bb8727065e 0x203420e40d18076 0xb4c0c4840902ae 0x4d407e82050baa)) (q (w 0x30c03580ab01b2 0xfc15388230732 0x24c050835d06ee 0x15c388834506c2) (w 0x84068803b0182 0xd6c38940c3810a 0x25c27f40d78126 0xed441d8433095a))) (q (q (w 0x98c19780d70e36 0x13ec38787270dee 0xddc01f82a71046 0xec0428711068a) (w 0x102426886c681af 0xe640f8820505a6 0x28401f864b068a 0x39607283ac826b)) (q (w 0xddc011835b0269 0x3f401d8711068a 0x208c02b80930046 0xd141bb803f054e) (w 0x35c01d80850e22 0x1d8209ac0210186 0x1be409d84db0bc6 0x149209dc06b0dd6)))) (q (q (q (w 0xaec322863b04b6 0x180c230818a8313 0x10cc25685ad0eea 0xa2414585010332) (w 0x38422a868f04c6 0x7c09d82d30312 0xd1400e82bb004a 0xc4c1d982a71046)) (q (w 0xeea00fc1e7038a 0x3f42ea85e902ae 0xfc15388230aea 0x15a09dc34506ee) (w 0x3041a28377003e 0x4d438d83130276 0x214010871101ae 0x1f8a00fc0c30076))) (q (q (w 0x19140f381c509ae 0x304388801f019a 0x30c01d802101ae 0x12b40d4872e803f) (w 0x19443ad840708ee 0x50c1bd814f05a2 0x1bdc08d80ff0bae 0xf74340834509f6)) (q (w 0x18bc05580a507be 0x8443d86928043 0xd7405083b31172 0xf6c332834506c2) (w 0x1992010c01f0076 0x15f202bc01f09e2 0x76c2a2808f00e2 0x186c03382f308ae))))))) (q (q (q (q (q (q (w 0x7434480e10232 0x2fc38d8053016a 0xad434083450236 0xf7c01080570c5e) (w 0xec042866507ba 0x183c30d4021803e 0xf4443d40538232 0x8434983db016b)) (q (w 0x22e43324021803e 0x7c1a283610142 0xc4438c887a817f 0x221c0ab865b0183) (w 0x3f42ea85e90ada 0x2fc31780ab01b2 0x34404983b30d26 0x7c340836106ba))) (q (q (w 0xd141bb803f1046 0xec04280210e22 0x7402980e08127 0xddc15a82d10276) (w 0xd6c0668665068a 0x39418040538626 0x2fe2b48597110e 0x2fc16981770d15)) (q (w 0xb4415b825504be 0x15ac2c580ef01b2 0x14c1af803f0046 0x19941bb80d70d02) (w 0x18bc06683450126 0x208c388801f00ae 0x2fe01d80850042 0x172c05f80c1057d)))) (q (q (q (w 0xd7c01180d907a2 0x1a4c02b862f00a6 0xddc01f809301ae 0x2141a280210e22) (w 0x7e00f86810076 0x1a41b080a101c5 0x1ec31e4021868a 0x6d2029c2d105aa)) (q (w 0x1ec3c282ed03d6 0x61c0fa4057829e 0x1bbc40a84630952 0x14c1bd80570c7a) (w 0x1cba029c34507fa 0x204c147405784c2 0x14c29040858a7a 0x181427d83db046e))) (q (q (w 0xaac1ee83df0bae 0x14e01d801f015a 0x9bc08b87610481 0x2b400680530c62) (w 0xd141db83610142 0x8401d83dd003e 0x21ec322400d8766 0x7c1a28361015a)) (q (w 0x8400683b307b6 0x192006c34506ba 0x1741ae80538766 0x361ed8345001a) (w 0x1a84049c5630bb9 0xbc25681dd0f0a 0x15143ca817a805f 0x9bc1208276817f))))) (q (q (q (q (w 0x158c2ad86a88183 0x3460d0828e8187 0x1b5206bc5450221 0xec15283df07ba) (w 0x61c012824a81c7 0x39611b852103f6 0x3063f780c10c61 0xaf42548141005d)) (q (w 0xd5c000802506ea 0xf6c0608197057e 0x170c2cf85d7068a 0xf741ef86f70b66) (w 0x46c2ca835b01ca 0x3427884fb054a 0x18c2017c03b003e 0xbc2ac85ef0126))) (q (q (w 0x13ec28a84f103de 0xbe1a2801f0076 0x30601780e30019 0x3042ac80b50c89) (w 0xf6c00f8345005e 0x1cc0bd402f89e2 0x11c07980f10be6 0x90410581150222)) (q (w 0x39433387ef04de 0x1712023c3b306b6 0x7cc05784ad0826 0x11c3c4878706be) (w 0x13ec37b811b0b2a 0xf741ed801f068a 0x17400682a507be 0x182023c02f0076)))) (q (q (q (w 0x19ec071835f0142 0x34017805d008e 0x159a006c34507b6 0xd7405380af0ad6) (w 0x394132402f86c2 0x175c2c785bb03c6 0xd6c1da85670b6a 0xbc0d584fb0dee)) (q (w 0xddc01f8727065e 0x1ec2017c3450556 0x22c410c80a7015e 0x6ac017878906be) (w 0x1c441bb8727007e 0xd1427d870f0556 0xbe006801f0076 0x29c057803f0b05))) (q (q (w 0x1c441b08377015a 0x3400f83450556 0x119c2698506808f 0xa240fd406190be) (w 0xae419380e1004a 0xa941a28169019a 0x1ce01f831306b6 0x1d541f483f31159)) (q (w 0x1ddc2ad822d0802 0xecc22a80730c8a 0xec01f8313054a 0x1c441a28377003e) (w 0x6cc3f8403b801a 0x1f3c039c2490cc6 0x10041f483f3013e 0x177204fc6a90186)))))) (q (q (q (w 0x27e1d9809f0186 0x2d60b985bb04c9 0x11c017803b013d 0x1d6403d402f89e2) (w 0x3419c87108077 0xbc1a2835f0ab2 0x2cc2f9400d803e 0xe7c04d80e70ee6)) (q (w 0x4b2006c00d00ba 0x1bd200fc1f7030a 0x166c0a3843700d6 0x113c226816f0a32) (w 0x2c2017c68d0cea 0x11e04885f1018e 0xb54376889f0de9 0x4ac1bd880f05a2))) (q (w 0xbc2c88001019e 0x11c33a816b0a32 0x97c3a284f10c7e 0x113422883450a7a) (w 0xbe006868d0cea 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,32040223829836485148057604),(3,548888),(5,14563614787),(6,544993836008136789),(8,119860593524869),(9,119860593524871),(10,119860593524883),(11,810728206269186100),(15,88255274419400942188396548),(16,761192455504306244),(20,1067478470509625542),(21,98967322140813),(23,4686017987457581752372),(24,73753182891143742128226472),(29,15503532164),(36,139105066647721),(37,891803995416363143),(39,144128933447737351),(41,14899421277),(43,122106193817082702546346028),(48,1153060608197492932),(50,14899970201),(53,15503630505),(57,140754468577469),(59,2028451434957370807081445693210630),(65,113260906021007),(66,906210496653136089734894305340),(67,563017030409134125),(69,11745239180),(73,193),(90,3910998008641085620268),(91,218259904036963),(94,73752444949314404689027219),(95,14899593388),(98,112711754195080),(104,4686022469615054454831),(107,14899576986),(108,15089819494548301324294),(118,1153061709319880876),(123,120408469831827),(125,1409190),(126,19949416080169151068422148),(128,117270416639039205540323372),(129,2028411816040262799992341643018246),(132,923346238124015764),(135,13154721945),(142,216060880781411),(143,17181671637),(144,137451705696443),(147,454899300049461268),(150,1315106069726666756),(160,10847153946333888954374),(165,1108012515215138985),(173,69827377856572),(176,837762450564874376),(182,13288939673),(185,1769972931565568044),(188,1581225),(189,12483674284),(192,12953444521),(200,77380587606836832189685934),(202,123315119551120691188826178),(204,69826371084375),(208,69827176046639),(210,468430992672546863),(211,17181450409),(212,1819488887564034066),(214,8412526029114077519893),(219,14905261974123822055442),(220,633901773749102415626188144828),(221,9408843893572164059160),(222,11745460393),(223,1108012517094375559),(225,292766964148019217),(227,106115355779241),(228,96218610016392),(231,140204713099439),(232,9445872506202891190441),(242,1842004136921817106),(254,792728653515522181),(255,103366241058964),(260,16510337205),(261,1556646),(270,15503532179),(272,121509860868160),(287,981897982156111924),(288,12953559214),(290,12685058222),(292,16980091054),(296,7181320242),(300,1153060607593193645),(304,14905541226988472623148),(308,12953575596),(310,16980025365),(313,495453140528439366),(314,1153060608667254972),(317,17114325164),(318,382835106928304134),(320,15503704245),(335,119860593524904),(336,122060555624515),(337,1126021967331868826),(340,16510263462),(341,5704802357),(342,108311694327940),(343,109411205955716),(344,116008275722372),(345,124804368744580),(351,1459221259950268420),(358,1031445275444158597),(359,1026937276964839556),(363,1468220762757849094),(364,1468229558850871302),(371,1035945575865442438),(372,73752592523266994566897812),(373,135252682432678),(380,140204712886445),(384,15053020595190753755202),(386,112709740839044),(387,113809252466820),(389,140204645843151),(390,120406322233476),(391,17114833127),(396,140751985500357),(398,99517077823622),(403,247613700556306142509884555268),(410,310765968152494085),(411,38387453479846891496267846),(413,1153060608667254963),(414,8486466151990602899592),(417,140202498261199),(419,50583642480708),(422,544992186539229222),(427,262473514684107295087332081684),(433,52232909922324),(436,990910679573102740),(438,1031443076219551892),(439,1022438075987951764),(440,9261364524272049627284),(449,122060287959238),(450,122060287959187),(451,118761685827750),(452,1761487),(454,14899929301),(456,544992186538844167),(460,125906229469332),(461,1153060604975915181),(462,1643872141999194156),(464,140203236540585),(468,15369412781),(489,1139529467276443853),(507,135254628827351),(513,17181941913),(517,1153060608197230779),(531,129757741613220),(533,140203236565158),(546,130857387614374),(553,382838957232390169),(555,125907236135081),(556,68726725238869),(561,1639370194458083372),(570,1135037413527748780),(574,12483698857),(575,13289160857),(576,17114169513),(583,140203236540623),(585,1144045712428351662),(586,1153061708849987756),(588,127006345150630),(595,1153061709118423233),(607,135802303979684),(615,2072825),(623,249),(624,135255904018598),(626,140202229817554),(632,1384601),(635,274854729019115366590001463342),(638,68725584339004),(641,140203236565190),(658,125906699329705),(659,140204712960220),(662,382838957635182617),(664,140200484683942),(674,1564844),(676,140754602934444),(677,135802303979668),(683,10847153946334090280966),(686,2072769),(688,1802455),(690,1751936540138848260),(691,119688268305299409180672066),(692,1769950938648330244),(695,1751958533056086060),(696,1823994134176776196),(697,3318039),(699,1099008066954502340),(700,2435051291319650533380),(701,15503704236),(703,1153060059045724364),(704,1359935),(705,2435078316766309433348),(708,105015844151461),(716,3910970977696532979718),(721,1801471740275482642),(723,1819512527466643500),(724,1842030525603495980),(725,8389484636),(728,1819486138784964626),(729,14352044320389790793794),(730,14499618272979467206722),(731,14794766178158820032578),(736,68726255427661),(738,262473514794756239832709087236),(739,139101174472878),(740,3318085),(742,139100905971886),(744,3252551),(745,3318087),(747,14942340130748496445506),(748,136348636741648),(749,14610298737421724516418),(751,981902929958592644),(752,3318109),(755,3318111),(757,1040433780048076967),(761,92368775725188),(764,954843394345042004),(766,1135026966690889852),(776,963850593599782998),(779,2150098844208105591415719610859524),(784,8486529173794392449040),(785,15089828501747556081668),(793,30225949706249592599789572),(794,1117012568181407864),(806,140754603188446),(807,14905446628856040955950),(808,127008761233577),(809,140752388325589),(811,1745089),(812,92919739654279),(814,140753327481001),(827,108307734503444),(850,14899970261),(855,130857387729065),(859,140203236565161),(861,9003038032051945513128),(862,563017029335531597),(863,1035947774888738918),(865,1116972980930379896),(874,37480611536681379444596802),(881,981902380337037398),(891,563017029469773901),(899,1144034165945630846),(903,69827377741886),(904,51682885672982),(907,130857387319462),(908,122609238179892),(910,1139536614974136484),(912,17114652841),(913,2089138),(914,127008090284242),(915,69827377872990),(916,16510238783),(917,1098997070630109389),(918,47834460618772),(919,69827377872958),(923,1761415),(924,118761551667348),(926,1153060608197492924),(927,262470492037476332793191841836),(929,382843355748802580),(930,12752068743),(933,2576128491667288936085707345477676),(934,314473646127153998484904353836),(935,1139529467276443796),(938,140754468577468),(939,1745043),(941,130857387475110),(942,130857387475113),(945,1728678),(946,17114218662),(947,16980336855),(948,2089176),(949,140754468946101),(950,140754468315305),(951,314470321470415540720478142508),(952,3173137230899041058820),(959,15089819494550180372486),(961,73753182891143736221933650),(962,15503605929),(964,69827377725500),(965,17181819053),(967,140204578291884),(968,1153060608667197628),(973,563017029805252677),(977,1116976830227726456),(978,67623992074260),(980,1126021967399051474),(981,118761685827731),(983,382835108740366361),(985,126457998540934),(986,108307600261140),(987,69825297104947),(989,127006479278144),(991,9372008965414174720174),(992,981901280825409620),(993,563000534983155732),(994,1468220762757849127),(995,1108012517093662791),(996,554003234286264358),(997,17181958394),(999,981897982156210240),(1000,135253286338695),(1003,140754468667597),(1005,17181638871),(1006,140751985631439),(1008,269901155104287026273338302525),(1011,1153060609606852796),(1013,121501739794452),(1014,122058542801041),(1018,262470492037476332790507159556),(1022,127008089636999),(1024,140754468774064),(1025,16912310332),(1026,32039965719555534293139522),(1033,1648378493358686257),(1034,468430992672219143),(1038,140754603008176),(1039,486445941273698372),(1040,8523702366),(1043,572025877991931983),(1047,118761014231173),(1049,1837529677708247086),(1052,135255434215599),(1053,262474119257666047147430658054),(1054,127008090284168),(1055,38388006931716396070641746),(1057,135255434059942),(1058,9076838537839242690726),(1059,1026939476525023430),(1061,47834460635158),(1065,563017030878896181),(1066,382835107062530056),(1067,121501739794500),(1068,17181638863),(1069,1139548161054703836),(1070,122601385640006),(1074,140752857964720),(1075,2089213),(1078,1099008066954502308),(1080,17181688023),(1083,140752388325591),(1084,120960776315013),(1085,16980361436),(1087,1108016365720846543),(1088,1153061709118496990),(1089,140754602811582),(1090,8449559153044570308740),(1091,30830486412040401280090116),(1092,140753461649553),(1093,1035953266741813315),(1095,140753327497391),(1096,9003002018649833898131),(1097,14765719759),(1098,14899937485),(1099,562985691106394148),(1101,135251876954175),(1103,127008962560169),(1105,118210252128422),(1106,140204242780326),(1109,135252682260531),(1110,981897982155882520),(1117,135254830145746),(1118,14899929286),(1119,96218610188452),(1120,1433766),(1121,1433769),(1122,135252682383526),(1124,266801980768986484268033966718938998013956)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2671181,get4 s2671181 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2671181 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5140a784370de9 0x2294023c44f089a 0xbc38284e70cea 0xbe006868d03ce) (w 0x148411b80930d45 0x14f202ec4510896 0x114443387050b02 0x1c0433a8047089a)) (q (w 0x36006802f00ba 0xbe0a48137117d 0x1492023c2e705e5 0x4cc38e405d848a) (w 0x246243844080f7 0x21ea04dc3f30c69 0x11cc0bd409f87e6 0x7a4097817a8163))) (q (q (w 0x2ce122820303fe 0x30616983df06ed 0x30e23482c3084d 0x38e1df83cd047d) (w 0x214a068c26301a1 0x1d6a072c2370f4a 0x943a140e788ee 0x3be3e882ae804b)) (q (w 0x126a07fc39d08c5 0xc64087411783a6 0x116c429411b82da 0xb5416987f48257) (w 0x39e16880e6826b 0x4b209dc07d0119 0x4b60fb81f9046a 0x50e1b086d506bd)))) (q (q (q (w 0x2b40fb81030f5d 0x18d403987548207 0xf4404f840107d2 0x7ac048817a80e7) (w 0x13ac2a282150992 0x1d0c03b81fa828f 0x55e25a83b080ef 0x6e20b4c0670679)) (q (w 0x1c1a0b5c14b0492 0x216414f416f87b2 0x616242875a82ef 0x10a20c4c0670391) (w 0x126209fc2cb027e 0x71c0b2418b83d6 0x6762488440832f 0x1e0a0dac0a10f69))) (q (q (w 0x1cf43f383b30982 0xc9a0dcc4d308ce 0x18ca0e2c2ab03c2 0x19ca0e3c72d066a) (w 0x1fac03041c9888e 0x1861a2872d056a 0x53c0b281d301f5 0x1a400684470d42)) (q (w 0x119c23e849e81f7 0x199c07d869f0816 0x157426786a70c62 0x111c0a386a081f7) (w 0x133c2ae86a7001a 0x61616e818483c7 0x1a843dd876d03c5 0x1a9c0068667088e))))) (q (q (q (q (w 0x1a7a0f1c55d099e 0x3ec05681e300c2 0x51a07dc55d0cfe 0x5240b241e98eda) (w 0x1a407d82490396 0x3ee2ae86670c62 0x1a7c07d80ad00c1 0x1862ae867f03c6)) (q (w 0x138c0bd85eb0339 0x1f9c32e85cc81f7 0x199c09b84250982 0x15740f1869f08ce) (w 0x1862ad806109ae 0x67624184850e0d 0x13820f1c46f02f5 0x3e41d841f189d6))) (q (q (w 0x7ce242887e81f3 0x73c090c12102f5 0x3b20e7c5090506 0x3b6124825d0916) (w 0x7d628583c50a5d 0x2c2100c5450af5 0x151409040b18a1a 0x9d2090c52f08e6)) (q (w 0xf44124852b0162 0x8162ad84028163 0x200209fc4db027d 0x13ac41c420d8ab6) (w 0x85e27488448427 0x221a10cc0070b05 0xe7c08d421f854e 0x3b62a780ec8237)))) (q (q (q (w 0x1712058c4d30161 0xa9c41d422b854a 0x4d61538134847b 0x1d32090c4d30241) (w 0x92409042439042 0x92e1df83fa8243 0x14ac13a850d03c5 0x1ec0bd41e38492)) (q (w 0x48609084c10a1a 0x1ce267855b00e5 0x93610a825f0a81 0x93e25c84c50429) (w 0x2fa04dc3e90135 0xb3a12ac5450fda 0x134179402d805a 0x1aea132c0df04b7))) (q (q (w 0x1002123c4d7048e 0xb5421e426b8136 0x19c201ec219007a 0x6c410a41c98392) (w 0x13ac0a98487093a 0x142c0f987068363 0x215c29741f38972 0x2fa10cc46709a6)) (q (w 0x9d40d883db08de 0x232411681dd06ee 0x106415b81fb03f2 0x1cb41af82b50576) (w 0xf443168671015a 0x72421783450a2a 0x3433282ab0ab6 0x127a0eec20500e6)))))) (q (q (q (q (q (w 0x6c40bd846f0736 0x7240ee824703ce 0x6c6039800d0ab6 0x77625d84c9041d) (w 0xefc1e68489053d 0x119c33e8527092e 0xc2102c1b10ab6 0xc6206886d0326)) (q (w 0xcfc12f82250225 0x124c1a0828f02f6 0x125c0e0818f0366 0x119c2698031041a) (w 0xc611685330ab6 0xc42e6888f0419 0x119c2ad82050372 0xc603083450362))) (q (q (w 0x3c41b080a10211 0xc8c1628305056a 0x42623783d900ea 0xf1407a815703e9) (w 0x11bc08481f3033a 0xddc1ed8249028e 0x84c22082d105ca 0x13ac1a283a10ca2)) (q (w 0x51a084c031029e 0x5bc2974113829e 0x44c237825d03ea 0x53c0c2830f0062) (w 0x42426084b30062 0x55e23e849c8213 0x156c018876d0225 0x1bcc22386fa82df)))) (q (q (q (w 0xbe407681ce831f 0x139c13e835f0766 0xf6c1bc8377007e 0x3b61a2854f0c9a) (w 0x64e34484470d15 0x4240c980ed031d 0x652076c073001a 0x232442583770c46)) (q (w 0xd7c15a83130576 0xaac1a280ad0e5a 0x53c2ad81e88213 0x424278863c832b) (w 0xc428a84470dea 0x340b7819301da 0xf6c3db410980e6 0x40c03b82890802))) (q (q (w 0xecc06780cd038e 0x1cb41af83570626 0x1bb408d81ad0c76 0xaac01883450212) (w 0x3b4006816f0326 0x1862ad807300c2 0xd741d981bd0241 0xd1403d8423056a)) (q (w 0x1ce018846709a6 0x115c12482b50431 0x13040ee854504fe 0x184018834500e6) (w 0x1ce218837680c3 0x1de31d84470c79 0x156c12c80490ed5 0xd14136835f0766))))) (q (q (q (q (w 0x3ea018c03100c2 0x19b2024c4c903d6 0x33406d40618062 0x7ec094861680f7) (w 0x33c1bc40ed824e 0x40e130829081f7 0x42605d83510e9d 0x55417280550095)) (q (w 0x9a40a988aa8097 0x8b412985c703ee 0x11bc3c8411b89d6 0xa4419d87288243) (w 0xf24090822d0336 0xc433686670402 0x17ca090c55b09d6 0x1bc08580c90096))) (q (q (w 0xf24100875704ba 0x19b433381190c32 0x1f02090c1210062 0x93a0aac3bf079a) (w 0xa74295819102a6 0xf242af826f0236 0x484030866509aa 0x1c5c10a40618c5a)) (q (w 0x4861f484008237 0xabc328416f8f82 0x65403041918566 0x744236816e80c3) (w 0x216a0aac1550ab6 0x5be23683d30986 0x6561e4855b023d 0x77c0fb41b18c6e)))) (q (q (q (w 0x7ec0bf82948367 0x19c09d417f846a 0x6e61e486528277 0x84c26382e906dd) (w 0x13ac26a816b03c6 0x18603080a107ae 0x5ae3aa825d0401 0x6e41f983e9053e)) (q (w 0x27c0aa406180c2 0x1841e8866d0062 0xde2030c55b0062 0x2220aac3dd0696) (w 0x16a4419407980f2 0x6e622386ec8113 0xac20dec3e71101 0x208438241c78026))) (q (q (w 0xde401f823c839f 0xdd413241d186ee 0x440e341dd85a2 0x1a84223869e838f) (w 0xd2c039819883bf 0x65c133818a83c7 0xf2426a816e8317 0x114178416f872e)) (q (w 0xb541be404585ee 0x13ac4624197819e 0x132c39141e9829e 0x1b84382839309ca) (w 0x1a3442986a283e7 0x8062b1840083eb 0x113422887290a79 0xb4421e420589da))))))) (q (q (q (q (q (q (w 0x5140a7838b0dea 0x19d4102820b0996 0x14f412f84ed089e 0x73c1ed844d08a2) (w 0x51637081f30a66 0x7ce1f483bd07f9 0x81634280310d0d 0x129a109c1950cd9)) (q (w 0xfac1fd421987ce 0x8f61c987dc844b 0xdda123c3e50495 0x1d2a073c72701ce) (w 0x23a125c2390462 0x151410741d783ae 0xf6c393420f89da 0x12940958426849f))) (q (q (w 0x8dc0fd81f70246 0x96618187be84a7 0x58c32c805f0321 0x81202fc21d029e) (w 0xc5c4024163832a 0x876196873e840b 0x101212ec34906bd 0x1f1421a4265878e)) (q (w 0xef41ff4267886e 0xd2c1ee80fa84db 0x2b405183b90ae2 0x37207dc5e10152) (w 0x8b42924275806e 0x294055857084ef 0x120c288815684f3 0x15a20abc5531102)))) (q (q (q (w 0x15403c427d8146 0xd4426e80bc80ab 0x94c20c86f280f3 0x3439682b503f6) (w 0x2f611b80ad0e16 0xdaa142c2e105e1 0xf2c35242898786 0xa362a9881c8517)) (q (w 0x4214bc471093d 0x124a14cc5df05b6 0xa6e24f8497039a 0x90612084870939) (w 0xa9639387c706ed 0x58a159c4690aed 0x7ac10742b98ece 0x19940b181d308fa))) (q (q (w 0x8e011822a841f 0x1662107c20f0419 0xf642b040418082 0xaf60b187670532) (w 0x156c1c980e307f5 0x58c18183ef02c6 0x8941e4884681c7 0xaf410780e3047e)) (q (w 0x58c1c9855b0572 0x58e2b1826481c7 0x9f2107c3c30f51 0x144423e42258152) (w 0x432132c49d0a86 0x7ac07982150106 0x224c1f485fc8107 0x1b140ca86ac81e7))))) (q (q (q (q (w 0x13ac17281be821b 0x79c1118202837f 0x27626d809d0502 0x27426682290501) (w 0x136c0f3840d09d6 0x66c05c8206813b 0x54c0bd813d084a 0x27426d81e7081a)) (q (w 0x6fa04ec4eb0552 0x6442f9413d881a 0x103409f809d027a 0x1a440068686813b) (w 0xc4372413d8d0a 0xac19141538dae 0x18f40a780e68057 0xd141bb87270862))) (q (q (w 0x60c14740e7801a 0x1cbc199853e8323 0x64423186030b66 0x18fc155823709f6) (w 0x8dc0ad83b7076a 0x64611b84fb0a46 0x68c19983a509ed 0x200c147853f0a7a)) (q (w 0x13ec42983170a2a 0xa7a0cdc2370f12 0x1622101c3bd078e 0x1e14105816503d6) (w 0xbda0b2c05f00d2 0x53c0b242078582 0x1c3c0d5872682cb 0x82e1f7838c8357)))) (q (q (q (w 0x862111c3970e55 0xe4c14242198a1e 0x83e1a7820e8453 0x962044c44d0111) (w 0x111c37842598636 0x2b4349427d8df2 0x19dc12942818c8a 0x82142c0ad04a7)) (q (w 0x16d2010c10f056a 0x1bdc1d1828f87be 0xb7427d88ad01ce 0x17c44f86450c7e) (w 0x103c22486010062 0x30c0068007085e 0x55c24781ba8553 0x30c154805f0c8e))) (q (q (w 0x1bdc147405f881a 0x191c31f84fb01ce 0x55e00380310c8a 0x191c0ab83dd01cd) (w 0x39e01880210c8a 0x39c14681590855 0x34224860100be 0x44a02fc42f081e)) (q (w 0x7640af40e78266 0x1a5438680bd0d56 0x13bc01886b7029e 0x39e073805f013a) (w 0x1cbc12f88ab0959 0x51a089c34509f6 0x53c39682b508ae 0x1abc23b81130502)))))) (q (q (q (q (q (w 0x354073814f09d6 0x180408e809d00be 0x103c00680310892 0xac061405f885e) (w 0x17c33d402b88d2 0x16ac01140e78062 0x1122011c35d06be 0x7d2089c5b30bfe)) (q (w 0x2c089811d8896 0x8c1d9820107fa 0xa941ed83dd07be 0x13ac07384fb0dee) (w 0x103c0068345013a 0x802005c40d085e 0xf6c1ee80230766 0xb0c159409d868a))) (q (q (w 0x254115872c81cf 0x86c04241138006 0x44c2d181338352 0x175c05b8609095a) (w 0x55e2ed85b70b6a 0xd1a0d4c1cf03a1 0xed427e84590fc2 0x140a0ddc34505f6)) (q (w 0x540098011055e 0x123c33e41cf8e0e 0x2c02f840d039e 0x136c1e7802a839f) (w 0x17c0e782c301ce 0x154c28781bc8057 0x3de0f680f681cf 0x4820dec3e907f9)))) (q (q (q (w 0x39c33e41218782 0x2e02f800b0056 0xae1d983db00c9 0x109c15a88570801) (w 0x9ec235849f031a 0x139c28783e70a8e 0x13c433d405f8aa6 0x3dc18640658c8a)) (q (w 0x18bc180877f0066 0x1bdc0508399104e 0x191c31f84fb0e5a 0x13c400383a3068a) (w 0x17c03282b50596 0x2fa073c031068a 0x39c22b83e91186 0x8c1d981bc81cf))) (q (q (w 0x13ec1cf86f7104e 0x103c073867d0c5a 0x1941a2805f0746 0x4cc0f240658062) (w 0x1a8425682850226 0x175c04e80b70c12 0x6a418085db0b6a 0x1bec27d86f7104e)) (q (w 0x103c1a286f50d72 0x39e03283a30016 0x16cc3b7824b0201 0x200a07bc47b089a) (w 0x40633a868d04ee 0x15e2eb80f700ad 0x4dc1cc81b5084d 0x76c0c487be81ef))))) (q (q (q (q (w 0x1862099c0f70c36 0x116c099813784aa 0x5f411c81c302b6 0xc4142810100ae) (w 0x209c27d86f7081e 0x56a080c3db068a 0x149407b822d08b6 0xad422b80d681ef)) (q (w 0x3dc33f80ad06c2 0xa84080866701ea 0xc2400583db013a 0x8c1d9806501ce) (w 0xe8c27d86f7104e 0x1c9a06bc345081e 0x3406b807380e6 0x1a5206bc0e7068a))) (q (q (w 0x44405e85450752 0x5e41f480f50d56 0x35c33e806509de 0x124c235811680cb) (w 0x3d4088827f0a8a 0xc4032867b07d2 0xd1402f83090016 0xb0c22b849480bf)) (q (w 0x139c13284890bfa 0x56413d82ea80cb 0x30c432845708fa 0x1941f885fd0586) (w 0x78a032c55309ce 0xe6414040d787ba 0x3040a140e78142 0x1c3427880d701ce)))) (q (q (q (w 0x1c0402f834500ca 0x2c37c867b0d8a 0x4ea032c031001a 0x8e40e140c183b6) (w 0x634061829e81af 0x1e2c24f848903a6 0x1a52061c54908d6 0x46405e829504ee)) (q (w 0x7040ec86290d56 0x194277849d1112 0x2f402e869481cf 0x69c355405d89de) (w 0x1c1a08bc06500ba 0x39c0e5848d10ca 0x17c33e8647022e 0x39c1fa80c281cf))) (q (q (w 0xbc34a40c380be 0x191c35580bd00ba 0x30c2a985630cfa 0x186a017c06509de) (w 0x15c06082390386 0x2c14286810202 0x13ec37b88270a66 0x1cc07b840f0376)) (q (w 0x341a28065005e 0x3c418287ce80bb 0x44405f808100fe 0x115c00c8545022a) (w 0x2b439682b50456 0x209c02f805d0cfe 0x47420781bb0dee 0x1cc1ed84fb01ee)))))))) (q (q (q (q (q (q (q (w 0xbc006834500ca 0x212c254803c8033 0x29c0c382d5112e 0x214c29c877f015e) (w 0x18bc02b819104a6 0xa8418080190c62 0x8c1d9807307b6 0x103c0dd86f7104e)) (q (w 0xd1400680f7023a 0x66032802f09f6 0x18f435082850d15 0x2c1a280f70032) (w 0x55a00cc065005e 0x1bd431e86b9050a 0x13ec37b840f0376 0x4da01ec345104e))) (q (q (w 0x15c0be82390386 0x18b433a866907b6 0x64333803d00e6 0x1bdc413800b001a) (w 0x103c01781bb09f6 0x6a200cc065068a 0x209c00c809d00e6 0x14cc27d81bb0dee)) (q (w 0x103c1a2800d005e 0xecc1a1401980ca 0xad4161835d053e 0xb440b6847f0cfa) (w 0x17c1a2837700e6 0x3400c839f00ca 0xf6c0298018805f 0x13ec3b4867c807b)))) (q (q (q (w 0xb9c19280230d7a 0x43c23f82f700b2 0xbc01e835d056a 0x103c1a283730376) (w 0x641cf80650016 0x19cc0108018805f 0x722005c00b005e 0x66005800d02f2)) (q (w 0x1cb406e82b504b5 0x1882017c84b05a2 0x774179811900ce 0xff201ec2d10392) (w 0x964016405385de 0x154c0ed8189011e 0x72408c84010c42 0x87c0dc8300805b))) (q (q (w 0xb406f803901b2 0xecc1da83b700a6 0x29401e82b506ba 0xcb41ed802f0156) (w 0xd644258711054e 0x9f400c81df068a 0xb600680310016 0x188c07e82510601)) (q (w 0x5c442980cf019a 0x188c180844b08a2 0x18840ed8168807b 0xad400e80e10232) (w 0x7241b980ab0e5a 0x34005801903be 0x6ec20b834680a7 0x15e00683b508b2))))) (q (q (q (q (w 0x13ec0f38723031d 0x170435e835f035a 0x4ac24f4059876e 0x8240e984f90326) (w 0x139c1fa85490f96 0x209c0c785530506 0xb40298059007a 0x222c0e4834501aa)) (q (w 0x9f400c81df00ae 0x6600680310016 0xad41bb802b06b9 0x1dc0b6810f05a2) (w 0x2c0e483450032 0x117c1304019801a 0xae27d819b10a6 0x18c4015806b0c5d))) (q (q (w 0x7442eb83db0402 0x642178345104e 0x170402b863f000e 0xc4322800b0c76) (w 0x1c8432383b30042 0x191c41f80210032 0x84322863b0e42 0x2c00683450062)) (q (w 0x20fc01140218032 0xf6c1fe83b30047 0x13ec41386f70352 0x10bc1a2800d00ae) (w 0xb6299839f0032 0xc7c168885d07f5 0x154c2bf84970052 0x19ec016867d0906)))) (q (q (q (w 0xd64010862d073e 0x6400583450062 0xa6090819c8043 0x90408382270539) (w 0x11c4190831f02f6 0x127c24e84870052 0x20fa014c01903b2 0xf6c04e82010766)) (q (w 0x13ec41386f70352 0x340bc867b00ae 0x6421783450062 0x8c42d8402d8a66) (w 0x14e27d815b10a6 0x60c0c38453036d 0x44c029851d08c6 0x175c05b8603095a))) (q (q (w 0x1a7c37685670b66 0x209c27d86f70046 0x14e006834500ae 0x6dc04a8097005d) (w 0x1b407882ae80b3 0x101c0858105087e 0x16402584ad063a 0x8b414981190c32)) (q (w 0x1cbc04284771026 0x1994275808704c2 0x16d42eb86090056 0xa8402986750cce) (w 0x6a41ed80230766 0x15c27d88270dee 0x341a280310cf6 0x8400c842f0016)))))) (q (q (q (q (q (w 0x1942011c02d0a66 0x2ac01e884b05a2 0x12b420384110e5a 0x341a285c1104e) (w 0x204c397403d89f6 0x1824015826100b2 0x209c02b85b50bae 0x13ec04385c1068a)) (q (w 0x1cbc12f81e88057 0xf4015844d023a 0xae02b842f09f6 0x188c06c82bb0e59) (w 0x12cc059403d819e 0x19fc27586510296 0xbc16880a1015a 0x1a8c180803d1096))) (q (q (w 0xecc1ed82a10056 0x209c41f85c10352 0x10bc006834500ae 0xb429980210032) (w 0xe943db402b8046 0x5f41dd87af04c2 0x51c2b885e90d26 0x334067803d00d6)) (q (w 0xd7c15d8419056e 0x1c041a2872d005e 0xc4006814f0d8a 0x340358280801b) (w 0x64018802b0d52 0x8c016802101aa 0x1bc435a8052801b 0x2c018802d001a)))) (q (q (q (w 0x2e0108019085e 0x13043c781af0881 0xfd4440400d89c6 0x120c2a9828d001a) (w 0x158c014400d8032 0x7a434a80bd0d56 0x3433e870d0a8a 0x8400c803109de)) (q (w 0x4bc0af400d8016 0x5e435580bd0d2a 0x19f438681d3029e 0x8400c803109de) (w 0x1e2a005c00d0016 0x3400584830aa6 0xc4367400b8032 0x1d42388322801b))) (q (q (w 0x1a6c005869c8033 0x1c402a40238d4e 0xae05d88908053 0x1b7c01881950da1) (w 0xff2017c3ef005b 0xf9435f403d87a2 0xf6016803d07d6 0xbe01e802f1129)) (q (w 0xbe01783930059 0xf619583290e4d 0x9b2025c2130cf5 0x1f443d9405387d2) (w 0x15e1e5887880ab 0xa8a02cc8950531 0x18c0fe405d81ea 0x137c005870880bf))))) (q (q (q (q (w 0x1ae09c816680cb 0x1b628783f90a8d 0x194a039c14f0315 0x5440bd40758aa6) (w 0x1de2a282150106 0x1fe165806305ed 0x5a040c063105d 0x158c08f4083870a)) (q (w 0x19940a7811a810b 0x1c3c393825f08ee 0x354030869309d6 0x83c11f408f87be) (w 0x19fc13085d70622 0x14f40be83db02f2 0x12140bd87270332 0x7ac38b809108ee))) (q (q (w 0x1a0434684c50992 0x53c04784fb09d6 0x184349800b0d0a 0x24626f869101aa) (w 0x110423b889b0a79 0xa2a04ac14f09d6 0x1a24043824307b6 0x1a440058685011e)) (q (w 0x13ec217867f09be 0x21e06a80610d26 0x13ec043840d0129 0x24406a80610d26) (w 0x21e34a866502f2 0x85a047c2e10eb9 0x38c1708693049e 0x1a1c0a7808f08ee)))) (q (q (q (w 0x21e3328695010e 0x199404381650c5d 0x21c0f68764810f 0x13243b2408f829e) (w 0x246043814f037e 0x5c098806302c1 0x53c0ba808f0122 0x53c0248530811f)) (q (w 0x1994043808f04f6 0x137c00586908093 0x1cdc03f8082810f 0x21c34383ef0726) (w 0x137c34886650326 0x22ec09e407f8092 0x152041c4df06b2 0x5a02ac4cb09da))) (q (q (w 0x15439b82990102 0xd4c1aa804906fe 0x22f426f8359027a 0x4f427683ef0106) (w 0x15626f835900fe 0xa425b801900ed 0x5c38c82230582 0x1d5c43c828b1126)) (q (w 0x15434283970796 0x88c38c828a8033 0x1543428019095e 0xa61cb80568033) (w 0x1de00780630f65 0x1dc00b80430ec5 0x1a1400c83510092 0x3bc17a401780aa))))))) (q (q (q (q (q (q (w 0x5c1cb84cb097a 0x154342801906a2 0x6416482f68033 0x1543428397002e) (w 0x66031806a802f 0x162024c3f50515 0xc4c3cd40558726 0x360ca800c80b3)) (q (w 0x1ae37380650db1 0xbc202ec3e900b9 0xfb42a4407785be 0xe4c2b187da80ff) (w 0x20e0ea82968103 0x21e337800b0cd9 0x11a047c00b0cdd 0xc0c007806300e6))) (q (q (w 0x8431c400f858a 0x3c04340218c6e 0xf1c042400f8102 0xbda007c00f008f) (w 0x441de8369004e 0xe5c42c82c9072e 0x2c36d40278ac6 0x6423a40738dd2)) (q (w 0x15740ec849f00be 0x3c01380870ac6 0x75405f400f8102 0x148c116829d039a) (w 0x1f041f982010766 0x23c2b1812104de 0x1ac039817909f6 0x2c3e040198aba)))) (q (q (q (w 0x9c410c88830dc6 0xbc200cc5630032 0x4c00a82ad055e 0x158c42c4027872e) (w 0x9e00c8027072e 0x6401383bd0109 0xab41784019801e 0xfdc14c8013002a)) (q (w 0x6427683930712 0xc7c2024019801e 0x1fc1c983030536 0x228a013c5630106) (w 0x1eac26582ad0086 0xb843928229107a 0x158c0418269004e 0xe5c39c40278726))) (q (q (w 0x1b7c00586d08087 0x20c240849280bf 0x76401d8181093a 0x11c04383030ac6) (w 0x3e0078019004e 0x56c00cc18703f5 0x3436e40278476 0xee117852c801b)) (q (w 0xa22023c03301d9 0xb1c17b4073869e 0x14c0b1817680ff 0x20e19282d680a7) (w 0x8dc042c0cb002d 0x8dc3e140878cce 0x1c040ca86d28123 0x1c40458248812b))))) (q (q (q (q (w 0x27c09087c10eaa 0x5a038c3d10ab6 0x4bc00b408b84ae 0x2761048016812f) (w 0x5a04fc1ff002d 0x2e400b40a5818e 0x2ce0f38016814f 0x221205bc245002d)) (q (w 0x12fc00b40b983de 0x2fe2a58016817b 0x182060c13f002d 0x1e400b406183de) (w 0x1e60f7811c802f 0x6c1b084ab0f5d 0x940fd401d803a 0xc40324025815e))) (q (q (w 0xf1c1de87ce80cb 0x30e2528520815f 0x2e4158805b05ed 0x13641b382cd0056) (w 0x1dc009402b858e 0xae1e5802a80ef 0x71c03b80c1060d 0x1ce41b68073098e)) (q (w 0xac00b84d9010a 0xd3c0e34017858e 0xe5c00b402b86a2 0x12e032804a802f) (w 0x220a029c56300a5 0xf2c44940738aa6 0x21c023808480ef 0x10c33885f30142)))) (q (q (q (w 0x6ac3ab801700ae 0x19d414f889507b6 0x19bc02580770cd2 0x11e02986670416) (w 0x11e02383e90515 0x11c33e83f500e9 0x11e1cb80770406 0x21da025c22f0365)) (q (w 0x19e2029c55b07de 0x11c33684df011e 0x6840cf87c8808f 0x14e1e8805280af) (w 0x15841e080550705 0x2161c983ef00ef 0x1f5c3834047808e 0x21e1c98247047a))) (q (q (w 0xcda047c00f0dc9 0xf601e847907be 0x1ba205cc14f008d 0x11a018c6db0062) (w 0x5740234097812e 0x22619980888183 0x844063c14d008d 0x3563a280468197)) (q (w 0x43206cc36307c1 0x19404a40df80ca 0x1e62288078812b 0x15a071c44b01fd) (w 0x13ec06840578346 0xf6169803c81a3 0x11a00ec0ab0039 0x76c02340ab83a6)))))) (q (q (q (q (q (w 0x3be0e5804681cf 0x11a033c067008d 0x16c023406980d2 0x3c60a4804680b7) (w 0xbc2023c063008d 0x2e422140638726 0xabc156806281eb 0x3d627580f480c7)) (q (w 0x35e08c80d70205 0x184400584df0d85 0xe5c178406380c6 0x18c2fc82ad055e) (w 0x37400d81f880c7 0x12ac0e2401b8152 0xd8418982be81ef 0x3fe3ab806281fb))) (q (q (w 0xde1c8803710a9 0x40613c825d0ae1 0x40e05580ef02f5 0x1e8c17180c7070d) (w 0x3a6034839501d2 0x1912082c3ef0d99 0x18401641078362 0xfc06e406186e6)) (q (w 0x1a407540398072 0x8cc0d9403f873e 0x98c23d872e80d3 0x1c9c0d2821c81d7) (w 0x10243b7853d04e6 0x157434d410b89f6 0x4c0088062821b 0x1cc0368011802a)))) (q (q (q (w 0x1f400840138aa6 0x1b60558296802b 0x1522039c3b30ac1 0xa0c2a9801300da) (w 0x42009c4e707ea 0xf0402a406d8242 0xe4c03383fd05ea 0x120c05c81f080ab)) (q (w 0x1be03781d680fb 0x39c06280150119 0x2362ec8625002b 0x2ae1ea83c30021) (w 0x42062c0810d4d 0x244384405d80ba 0x2b4062807300a6 0x3a4321820b0dae))) (q (q (w 0x6ac05a40c589be 0xdc2073c3dd0e1e 0x24c35340e98962 0x1e241028520821f) (w 0xfa412a411189f6 0x45602885708227 0xf5c2ad816f04d5 0x45e062870902a6)) (q (w 0x8dc028857101ad 0x234037811280a3 0x134028806f8c4a 0x36c03d80cf01c2) (w 0x31437286fd0d82 0x1c2c08781170c86 0x1462ec806e809b 0x142037c02901fd))))) (q (q (q (q (w 0x43c321804d0232 0x70c130404d8026 0x26c14540518522 0x2b436b80a10086) (w 0x13601f8643009a 0x11e023805b00c5 0x13202dc1f30021 0x5c31d404d89be)) (q (w 0xbc402282e680f7 0xb601686f8808b 0x1a72038c0710c39 0xaac356408d8aba) (w 0x31608686d88137 0x16296800503f5 0x10621a8041086d 0x7da046c08d0dcd))) (q (q (w 0x4c38640c38186 0x43604086a081ff 0x2d439780890e1d 0x51a013c02700d2) (w 0x22613080b902fa 0x17a087c0130d55 0x17e02686fb0092 0x1c3c2f3847901b1)) (q (w 0x2d605a85a70e5e 0x6611d80190185 0x382017c02f0df1 0x11a061c0db006a) (w 0xfbc1c082f506aa 0x36617084e90726 0x93200ac0670029 0x85c264847707b6)))) (q (q (q (w 0x13a405c80f5088a 0x156c0b5406785c2 0x13ac2ad884300da 0xbc03386e70172) (w 0x156c0098086805f 0x4c374406781fe 0x1ff2017c02f00ce 0xe5c3ab806f008e)) (q (w 0xdcc016806b00cf 0x1c2016c02f00c2 0x193c028402f8232 0x18604a86e080a3) (w 0x1eba036c0130061 0x7e05680f7003e 0x1724080809901f9 0x7c2c685930aca))) (q (q (w 0xdc1a6401f815a 0xde02680ad0072 0x23400581950189 0xb5a043c04d00a6) (w 0x106020814108f2 0x4069801b0952 0x169c2e985730006 0x51402581730b2e)) (q (w 0x205413a84388003 0x7842b880038072 0x1634000812d0952 0x12c0a285a70ade) (w 0x1dc42bc80dc8003 0x12a40f081250006 0x8d408c81f703f6 0x102000c00102fe))))))))) (q (q (q (q (q (q (w 0x5cc2cb85a70ba6 0xf842e885ec8007 0x140421a832d04ce 0x98c29e85410942) (w 0x49c001401b88f6 0x420480370007 0xe5c03f40018076 0x10240258002806f)) (q (w 0xac04185568007 0x1d3c39c85970b9e 0x1b7400180a1044a 0x11c0318033006e) (w 0x1b341cb81090052 0x452001c08700c2 0x36c07080c3019a 0x15c4067804e806f))) (q (q (w 0x14401b80a90146 0xc0ca8071005e 0xba001c061010e 0x15c1318293032a) (w 0x2001c0870006 0x2c000c0ad0036 0x13402980610006 0x2c2001c02d010e)) (q (w 0xd400f401b81de 0x2b406d80e1003a 0x156c00d820c803b 0xc2238053001a) (w 0x1ab2001c02d009a 0x37c15586b10416 0x82c36d40038006 0x654036400d8026)))) (q (q (q (w 0x14c018400d801a 0xc00683590026 0xa2c10380f28007 0xe5c1e58757008e) (w 0x1aa2006c0030db2 0x15200dc04d001e 0x7408c862707de 0x1b1400d8001088e)) (q (w 0xd6403580650e02 0xc016800d009a 0x1b6a000c00301fe 0x43436f40038026) (w 0x6e047869c801b 0x134277800d01b2 0x76040869a801b 0x224c074802b00b9))) (q (q (w 0x7e1e583970086 0x88200ec20b0039 0x21c41fe85630712 0x11ec39383db0726) (w 0x64034801d016a 0xae02684ef0036 0x6c0158081021d 0x6a015c04d09de)) (q (w 0x3401580ad003a 0x36000804d09de 0x6141cb80af07f9 0x3c35087bb0046) (w 0x13bc01381ab07b6 0x1aaa00dc04d06e6 0x6c00786a100fa 0x24c34d401b809a))))) (q (q (q (q (w 0x7605080ad003e 0x6e00680010036 0x77c34b810b0d3d 0x8e2178017001e) (w 0x207a013c00f0d35 0x77c34f805908ba 0x9c00b800f0046 0x6403480e70016)) (q (w 0x7427d842f009a 0x3c02486aa803b 0x74026800b004e 0x36000800d0036) (w 0x6e35180810dc1 0x6c00586570da5 0x36026800d0d46 0x1141f382c10021))) (q (q (w 0xddc06782d88037 0xbf41ee834b02aa 0x8e050801e803b 0x1b440cd80fb0111) (w 0xa1c03c80230136 0x8dc3c4815b062e 0xee2013c04d0016 0x16a42ea85e9003a)) (q (w 0x2c013804b0032 0xc5c068828700f2 0x13411b878902b6 0x18c3fe805e803b) (w 0x7c06480bb008e 0xdcc0058003072e 0x4006801d009a 0x35c00a861c803b)))) (q (q (q (w 0x26c08880fb0746 0xf414380790046 0x8dc3c4815b062e 0x185a00ac04d0016) (w 0x9e17f83dd032e 0x1cfc09a80090281 0x4a42cb8447004e 0x5cc07184a903c2)) (q (w 0x12c00c81f703f6 0xf4075828700f2 0x8dc3c4815b062e 0xa004c015009a) (w 0x56026800b0046 0x40c1ed851301f1 0xb7c06083770022 0xbd4063836505a2))) (q (q (w 0x11c031820705ee 0x7c1cb80290176 0x7ec1d984ab0246 0xc00a809103ee) (w 0x2402682370016 0xe000800d003a 0x1b34082839300ed 0xc05680230013)) (q (w 0x11c103805a8023 0xf2c00f80bb1126 0x3440024015872e 0x3943a181fb0836) (w 0x8dc0128019028a 0x1400a8008800b 0x400680110006 0x1d418580aa800b)))))) (q (q (q (w 0x1cc0484009802e 0x4400280130dd2 0x6000800d0006 0xe00080850c71) (w 0xdcc02680670041 0x3b2002c0010006 0x1bc00f80330142 0x3c318823701a2)) (q (w 0xdcc010863f000e 0x134000800b020e 0x41b9802100f6 0xc2c00d4007809a) (w 0x5c00386470012 0x1340108397032a 0x4002800306e6 0xe0458001807e))) (q (q (w 0x27a002c0010139 0x405940078002 0x2e00080b68013 0x2fa006c0010179) (w 0x4053400f8002 0x4e00080a48023 0x18a000c001012d 0x2302008c0110026)) (q (w 0x3c002401381e2 0x2a002c0d50022 0x42002c0050026 0xc00680070196) (w 0x2400285450002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h64 h75 h78 h79 h81 h91 h92 h100 h112 h116 h120 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u112 (R u79 (R u78 Z807 78) 79) 112)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u104 := (R u120 (R u112 (R u100 Z2054 100) 112) 120)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2671181 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1336 u92 92),(R u112 (R (R Z2485 u80 80) u104 104) 112),Z3794⟩,⟨(R u79 Z346 79),(R u91 Z1597 91),(R Z2830 u56 56),Z4036⟩,⟨(R (R u78 Z718 78) u80 80),(R u37 (R Z1888 u5 5) 37),(R u57 Z3117 57),Z4158⟩,⟨(R u21 Z1078 21),Z2217,Z3412,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1464 21),(R (R Z2565 u58 58) u178 178),Z3911⟩,⟨Z459,(R (R Z1658 u80 80) u92 92),(R u57 Z2923 57),Z4072⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1941 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1131 21),(R u100 Z2269 100),Z3517,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u78 Z1529 78),(R Z2642 u116 116),Z3935⟩,⟨(R u78 Z497 78),(R u100 Z1749 100),(R u121 Z2939 121),Z4097⟩,⟨(R Z930 u81 81),(R u101 Z2000 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z930 u81 81)⟩,⟨Z1182,(R u112 (R u78 Z2359 78) 112),Z3613,Z1182⟩⟩,⟨⟨(R u100 Z182 100),Z1557,(R Z2774 u56 56),Z4013⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u100 Z1799 100),(R u121 (R u91 Z3029 91) 121),Z4127⟩,⟨(R Z1038 u116 116),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 (R u112 Z3307 112) 120),(R Z1038 u116 116)⟩,⟨(R u57 Z1245 57),(R (R Z2404 u15 15) u48 48),Z3670,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R Z1340 u92 92),(R u57 Z2490 57),Z3820⟩,⟨(R (R Z401 u80 80) u104 104),Z1609,(R u120 Z2840 120),Z4042⟩,⟨(R u78 Z722 78),(R u101 Z1895 101),(R u121 Z3132 121),Z4165⟩,⟨(R u21 Z1085 21),(R Z2221 u75 75),Z3428,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1488 85),(R Z2591 u116 116),Z3917⟩,⟨Z473,(R u37 (R u1 Z1677 1) 37),(R u57 Z2927 57),Z4077⟩,⟨Z903,(R u37 Z1960 37),Z3206,Z903⟩,⟨(R u21 Z1143 21),(R u37 Z2287 37),Z3525,(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u78 Z1536 78),(R (R (R Z2670 u20 20) u36 36) u56 56),(R Z3981 u20 20)⟩,⟨(R u78 Z503 78),(R u100 Z1753 100),(R u121 Z2943 121),Z4101⟩,⟨(R u91 Z967 91),(R u57 Z2074 57),Z3261,(R u91 Z967 91)⟩,⟨Z1214,(R u112 Z2367 112),Z3639,Z1214⟩⟩,⟨⟨(R u100 Z187 100),(R u79 Z1582 79),(R u120 Z2791 120),(R Z4020 u20 20)⟩,⟨(R (R Z615 u75 75) u92 92),(R u100 Z1846 100),(R u121 Z3039 121),Z4132⟩,⟨(R u21 Z1046 21),Z2165,Z3319,(R u21 Z1046 21)⟩,⟨(R u121 Z1268 121),(R u112 (R u79 Z2412 79) 112),Z3749,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R u91 (R Z1391 u75 75) 91) u92 92),Z2544,Z3854⟩,⟨Z406,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2850,Z4047⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),Z1905,(R u121 Z3144 121),(R (R u79 (R Z773 u75 75) 79) u80 80)⟩,⟨(R u85 Z1106 85),Z2252,Z3493,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1504,Z2600,Z3925⟩,⟨(R Z480 u14 14),(R u101 (R u65 Z1703 65) 101),(R u121 Z2931 121),Z4083⟩,⟨Z921,(R u37 Z1971 37),Z3210,Z921⟩,⟨(R u85 Z1157 85),Z2325,Z3557,(R u85 Z1157 85)⟩⟩,⟨⟨Z152,(R u78 Z1540 78),(R u37 (R u21 Z2720 21) 37),Z3990⟩,⟨(R (R Z533 u15 15) u27 27),Z1765,(R u121 Z2975 121),Z4117⟩,⟨(R u91 Z979 91),(R u121 Z2100 121),(R u112 Z3293 112),(R u91 Z979 91)⟩,⟨Z1219,(R u112 (R u78 Z2371 78) 112),Z3645,Z1219⟩⟩,⟨⟨(R u78 Z288 78),(R u91 Z1586 91),(R u120 Z2795 120),(R Z4026 u20 20)⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R Z3100 u92 92) u116 116),Z4146⟩,⟨(R u21 Z1057 21),Z2169,Z3325,(R u21 Z1057 21)⟩,⟨Z1293,(R u112 Z2416 112),Z3755,Z1293⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1449 21),Z2557,(R Z3900 u20 20)⟩,⟨(R u1 Z421 1),(R Z1654 u92 92),(R u120 (R Z2907 u116 116) 120),Z4066⟩,⟨Z794,(R u101 Z1936 101),Z3167,Z794⟩,⟨(R u85 Z1110 85),(R u112 Z2262 112),Z3501,(R u85 Z1110 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1515,(R (R Z2618 u59 59) u179 179),Z3930⟩,⟨(R u78 Z491 78),Z1730,(R u121 Z2935 121),Z4089⟩,⟨Z925,(R Z1983 u167 167),Z3231,Z925⟩,⟨(R u85 Z1168 85),(R (R Z2351 u14 14) u48 48),Z3603,(R u85 Z1168 85)⟩⟩,⟨⟨(R u100 Z176 100),Z1544,(R u101 (R u85 Z2746 85) 101),Z4003⟩,⟨Z567,(R Z1788 u36 36),(R u121 Z2980 121),Z4122⟩,⟨Z1016,Z2117,(R u120 Z3301 120),Z1016⟩,⟨(R u120 Z1226 120),(R u78 Z2375 78),Z3663,(R u120 Z1226 120)⟩⟩,⟨⟨(R u79 Z331 79),(R u91 (R u79 Z1591 79) 91),Z2823,(R Z4031 u20 20)⟩,⟨(R u78 Z654 78),(R u37 Z1873 37),Z3105,Z4152⟩,⟨(R u85 Z1073 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3351,(R u85 Z1073 85)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2424 79),Z3767,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1337 u92 92),(R u112 (R (R Z2486 u80 80) u104 104) 112),Z3810⟩,⟨(R Z349 u69 69),(R u91 (R u79 Z1598 79) 91),(R u120 Z2837 120),Z4037⟩,⟨(R (R u78 Z719 78) u80 80),(R u101 Z1889 101),(R u57 Z3118 57),Z4159⟩,⟨(R u21 Z1080 21),(R Z2218 u75 75),Z3424,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1475 85),(R Z2588 u116 116),Z3913⟩,⟨Z462,Z1659,(R u57 Z2924 57),Z4073⟩,⟨Z883,(R Z1957 u104 104),(R (R (R Z3181 u58 58) u64 64) u190 190),Z883⟩,⟨(R u21 Z1133 21),Z2276,Z3519,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1530,(R Z2644 u116 116),Z3937⟩,⟨Z499,(R u100 Z1750 100),(R u121 Z2940 121),Z4098⟩,⟨(R Z932 u81 81),Z2064,Z3258,(R Z932 u81 81)⟩,⟨Z1196,(R u78 Z2362 78),Z3632,Z1196⟩⟩,⟨⟨(R u100 Z183 100),Z1562,(R Z2776 u56 56),Z4015⟩,⟨(R (R (R Z612 u75 75) u80 80) u92 92),(R u100 Z1800 100),(R u121 Z3036 121),Z4128⟩,⟨(R (R Z1039 u92 92) u116 116),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 (R u112 Z3310 112) 120),(R (R Z1039 u92 92) u116 116)⟩,⟨(R u57 Z1254 57),(R (R Z2406 u15 15) u48 48),Z3742,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R (R u91 (R Z1388 u75 75) 91) u92 92),Z2511,Z3821⟩,⟨(R (R Z403 u80 80) u104 104),Z1614,(R u120 Z2841 120),Z4043⟩,⟨(R (R u78 Z723 78) u80 80),(R u101 Z1896 101),(R u121 Z3137 121),Z4166⟩,⟨(R Z1102 u150 150),(R Z2222 u75 75),Z3445,(R Z1102 u150 150)⟩⟩,⟨⟨(R u65 Z67 65),Z1496,Z2592,Z3920⟩,⟨Z474,(R u37 (R u1 Z1678 1) 37),(R u57 Z2928 57),Z4078⟩,⟨(R Z904 u20 20),(R u37 Z1961 37),Z3207,(R Z904 u20 20)⟩,⟨(R u21 Z1144 21),(R u37 Z2290 37),Z3551,(R u21 Z1144 21)⟩⟩,⟨⟨(R Z139 u75 75),Z1537,(R u37 (R u21 Z2710 21) 37),Z3983⟩,⟨(R u78 Z504 78),(R u100 Z1754 100),(R u121 Z2944 121),Z4102⟩,⟨Z969,(R u57 Z2076 57),Z3262,Z969⟩,⟨(R u120 Z1215 120),(R u112 (R u78 Z2368 78) 112),Z3641,(R u120 Z1215 120)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1583,(R u120 Z2792 120),(R Z4021 u20 20)⟩,⟨(R (R (R Z616 u75 75) u80 80) u92 92),(R u100 Z1848 100),(R u121 (R u91 Z3040 91) 121),Z4141⟩,⟨(R u21 Z1048 21),Z2166,Z3321,(R u21 Z1048 21)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u112 Z2413 112),Z3752,(R u121 (R u91 Z1274 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R u91 (R Z1392 u75 75) 91) u92 92),Z2547,Z3866⟩,⟨(R u1 Z408 1),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2858,Z4048⟩,⟨(R (R u79 Z774 79) u80 80),(R u37 Z1910 37),(R u121 Z3150 121),(R (R u79 Z774 79) u80 80)⟩,⟨(R u85 Z1107 85),(R u112 (R u100 Z2254 100) 112),Z3495,(R u85 Z1107 85)⟩⟩,⟨⟨Z88,Z1507,Z2606,Z3926⟩,⟨(R u78 Z486 78),(R u101 (R u65 Z1704 65) 101),(R u121 Z2932 121),Z4084⟩,⟨Z922,(R u37 Z1972 37),Z3211,Z922⟩,⟨(R u85 Z1159 85),Z2329,Z3559,(R u85 Z1159 85)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1541,(R u101 (R u85 Z2736 85) 101),Z3995⟩,⟨(R (R Z538 u15 15) u27 27),Z1782,(R u121 Z2977 121),Z4118⟩,⟨(R u91 Z980 91),(R u121 Z2102 121),(R u120 (R u112 Z3298 112) 120),(R u91 Z980 91)⟩,⟨(R u120 Z1221 120),Z2372,Z3649,(R u120 Z1221 120)⟩⟩,⟨⟨(R u78 Z290 78),(R u79 Z1587 79),Z2797,(R Z4027 u20 20)⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R Z3102 u92 92) u116 116),Z4147⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2170,Z3326,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1294,(R u112 (R u79 Z2417 79) 112),Z3756,Z1294⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1452 21),Z2560,Z3901⟩,⟨(R u65 Z437 65),(R (R Z1655 u80 80) u92 92),(R u120 (R (R Z2908 u104 104) u116 116) 120),Z4068⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1937 101),Z3168,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1111 85),(R u100 Z2263 100),Z3503,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z101 1),Z1518,(R (R Z2619 u59 59) u179 179),Z3932⟩,⟨(R u78 Z492 78),Z1732,(R u121 Z2936 121),Z4090⟩,⟨Z926,(R u101 Z1995 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z926⟩,⟨(R u85 Z1169 85),(R (R Z2353 u14 14) u48 48),Z3608,(R u85 Z1169 85)⟩⟩,⟨⟨(R u100 Z177 100),(R u78 Z1545 78),Z2753,Z4005⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u100 Z1796 100),(R u121 Z2981 121),Z4123⟩,⟨Z1021,Z2135,(R u120 (R u112 Z3304 112) 120),Z1021⟩,⟨(R u120 Z1227 120),Z2382,Z3665,(R u120 Z1227 120)⟩⟩,⟨⟨(R u79 Z334 79),(R u91 Z1592 91),Z2824,(R Z4032 u20 20)⟩,⟨(R u79 Z656 79),(R u37 Z1875 37),(R u57 Z3106 57),Z4153⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3359,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u112 (R Z2482 u104 104) 112),Z3769,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z1338 u92 92),(R u112 (R (R Z2487 u80 80) u104 104) 112),Z3816⟩,⟨(R Z374 u136 136),(R u79 Z1599 79),(R u120 Z2838 120),Z4039⟩,⟨(R (R u78 Z720 78) u80 80),(R u101 Z1890 101),(R u57 Z3124 57),Z4160⟩,⟨(R u21 Z1081 21),(R Z2219 u75 75),Z3425,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1481 85),(R Z2589 u116 116),Z3915⟩,⟨Z463,(R u37 (R u1 Z1666 1) 37),(R u57 Z2925 57),Z4074⟩,⟨Z900,Z1958,(R (R (R Z3184 u58 58) u64 64) u190 190),Z900⟩,⟨(R u21 Z1140 21),(R u37 Z2278 37),Z3521,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u78 Z1532 78),(R Z2645 u116 116),Z3938⟩,⟨Z500,(R u100 Z1751 100),(R u121 Z2941 121),Z4099⟩,⟨Z936,(R u57 Z2067 57),Z3259,Z936⟩,⟨(R (R Z1205 u20 20) u56 56),(R u78 Z2365 78),Z3635,(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨Z184,(R (R Z1574 u15 15) u27 27),(R Z2777 u56 56),(R Z4017 u20 20)⟩,⟨(R (R Z613 u75 75) u80 80),(R u100 Z1801 100),(R u121 Z3037 121),Z4130⟩,⟨(R (R Z1040 u92 92) u116 116),Z2152,Z3317,(R (R Z1040 u92 92) u116 116)⟩,⟨(R Z1256 u27 27),(R u112 Z2409 112),Z3746,(R Z1256 u27 27)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u91 Z1389 91) u92 92),(R u121 Z2516 121),Z3823⟩,⟨(R (R Z404 u80 80) u104 104),Z1620,(R u120 Z2842 120),Z4044⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R u101 Z1898 101),(R u121 Z3138 121),Z4167⟩,⟨(R u85 Z1103 85),(R u112 Z2250 112),Z3488,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z68 65),Z1500,(R Z2593 u116 116),(R Z3922 u20 20)⟩,⟨Z475,(R u101 (R u65 Z1692 65) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4081⟩,⟨(R Z906 u20 20),(R u37 Z1969 37),Z3208,(R Z906 u20 20)⟩,⟨(R Z1154 u151 151),(R Z2299 u173 173),Z3553,(R Z1154 u151 151)⟩⟩,⟨⟨Z141,(R u78 Z1538 78),(R u37 (R u21 Z2716 21) 37),Z3987⟩,⟨Z516,Z1758,(R u121 Z2945 121),Z4114⟩,⟨(R u91 Z970 91),(R u121 Z2093 121),Z3263,(R u91 Z970 91)⟩,⟨(R u120 Z1217 120),(R u112 Z2369 112),Z3642,(R u120 Z1217 120)⟩⟩,⟨⟨(R u78 Z284 78),(R u91 Z1584 91),(R u120 Z2793 120),(R Z4023 u20 20)⟩,⟨(R (R Z617 u80 80) u92 92),(R u100 Z1853 100),(R u121 (R u91 Z3041 91) 121),Z4142⟩,⟨(R u21 Z1050 21),Z2167,Z3322,(R u21 Z1050 21)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u112 Z2414 112),Z3753,(R u121 (R u91 Z1277 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u91 (R Z1393 u75 75) 91),Z2551,Z3868⟩,⟨(R u1 Z414 1),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2889 120),Z4049⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),(R u37 Z1911 37),Z3158,(R (R u79 (R Z775 u75 75) 79) u80 80)⟩,⟨(R u85 Z1108 85),(R u100 Z2258 100),Z3496,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1511,(R (R Z2615 u59 59) u179 179),Z3927⟩,⟨Z488,Z1712,(R u121 Z2933 121),Z4087⟩,⟨Z923,(R u37 Z1973 37),Z3225,Z923⟩,⟨(R u85 Z1166 85),Z2335,Z3560,(R u85 Z1166 85)⟩⟩,⟨⟨(R u100 Z174 100),(R u78 Z1542 78),(R u101 (R u85 Z2742 85) 101),Z3997⟩,⟨Z565,Z1785,(R u121 Z2978 121),Z4119⟩,⟨(R u91 Z982 91),(R u121 Z2106 121),(R u120 Z3299 120),(R u91 Z982 91)⟩,⟨(R u120 Z1223 120),(R u78 Z2373 78),Z3651,(R u120 Z1223 120)⟩⟩,⟨⟨(R u78 Z293 78),Z1588,Z2804,(R Z4028 u20 20)⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R Z3103 u92 92) u116 116),Z4148⟩,⟨(R u85 Z1062 85),Z2188,Z3327,(R u85 Z1062 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u112 (R u79 Z2418 79) 112),Z3757,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1456 21),(R (R Z2562 u58 58) u178 178),Z3907⟩,⟨(R u65 Z441 65),(R Z1656 u80 80),(R u120 (R (R Z2910 u104 104) u116 116) 120),Z4069⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1938 101),Z3178,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1129,(R u112 (R u100 Z2266 100) 112),Z3505,Z1129⟩⟩,⟨⟨(R u1 Z102 1),(R Z1525 u14 14),(R (R Z2620 u59 59) u179 179),Z3933⟩,⟨Z495,(R Z1734 u36 36),(R u121 Z2937 121),Z4091⟩,⟨Z927,(R u101 Z1997 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z927⟩,⟨(R u85 Z1170 85),(R u112 Z2356 112),Z3609,(R u85 Z1170 85)⟩⟩,⟨⟨(R u100 Z180 100),(R u78 Z1546 78),Z2770,Z4006⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u100 Z1797 100),(R u121 Z2982 121),Z4125⟩,⟨(R Z1036 u92 92),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z3305 120),(R Z1036 u92 92)⟩,⟨Z1235,Z2394,Z3666,Z1235⟩⟩,⟨⟨(R u79 Z335 79),(R u79 Z1595 79),(R Z2827 u56 56),(R Z4033 u20 20)⟩,⟨(R u78 Z702 78),(R u37 Z1879 37),(R u57 Z3111 57),Z4156⟩,⟨Z1076,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3372,Z1076⟩,⟨Z1331,(R u112 (R (R Z2483 u80 80) u104 104) 112),Z3773,Z1331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1339,Z2488,Z3817⟩,⟨(R Z375 u136 136),Z1606,(R u120 Z2839 120),Z4040⟩,⟨(R (R u78 Z721 78) u80 80),(R u101 Z1894 101),Z3129,Z4161⟩,⟨(R u21 Z1083 21),(R Z2220 u75 75),Z3427,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1487 85),(R Z2590 u116 116),Z3916⟩,⟨Z469,(R u37 (R u1 Z1672 1) 37),(R u57 Z2926 57),Z4076⟩,⟨Z901,(R u37 Z1959 37),Z3205,Z901⟩,⟨(R u21 Z1142 21),(R u37 Z2284 37),Z3524,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1533,Z2649,Z3939⟩,⟨(R u78 Z502 78),(R u100 Z1752 100),(R u121 Z2942 121),Z4100⟩,⟨(R (R Z957 u20 20) u27 27),(R u57 Z2070 57),Z3260,(R (R Z957 u20 20) u27 27)⟩,⟨Z1213,(R u112 Z2366 112),Z3637,Z1213⟩⟩,⟨⟨(R u100 Z186 100),(R u91 Z1580 91),(R u120 Z2790 120),(R Z4019 u20 20)⟩,⟨(R (R (R Z614 u75 75) u80 80) u92 92),Z1817,(R u121 (R u91 Z3038 91) 121),Z4131⟩,⟨(R (R Z1041 u92 92) u116 116),Z2164,Z3318,(R (R Z1041 u92 92) u116 116)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u112 Z2411 112),Z3747,(R u121 (R u91 Z1265 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R u91 (R Z1390 u75 75) 91) u92 92),Z2541,Z3825⟩,⟨(R (R Z405 u80 80) u104 104),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2849,Z4045⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R u101 (R Z1904 u69 69) 101),(R u121 Z3143 121),(R (R u79 (R Z772 u75 75) 79) u80 80)⟩,⟨(R u85 Z1104 85),(R u100 Z2251 100),Z3491,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1501,Z2594,Z3923⟩,⟨Z479,(R u101 (R u65 Z1698 65) 101),(R u121 Z2930 121),Z4082⟩,⟨Z920,(R u37 Z1970 37),Z3209,Z920⟩,⟨(R u85 Z1156 85),(R u101 Z2304 101),Z3555,(R u85 Z1156 85)⟩⟩,⟨⟨Z146,Z1539,(R u37 (R u21 Z2719 21) 37),Z3989⟩,⟨Z521,Z1763,(R u121 Z2973 121),Z4116⟩,⟨(R u91 Z971 91),(R u121 Z2096 121),(R u120 Z3292 120),(R u91 Z971 91)⟩,⟨(R u120 Z1218 120),(R u112 (R u78 Z2370 78) 112),Z3644,(R u120 Z1218 120)⟩⟩,⟨⟨(R u78 Z287 78),(R u91 (R u79 Z1585 79) 91),(R u120 Z2794 120),(R Z4024 u20 20)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u100 Z1859 100),Z3052,Z4143⟩,⟨(R u21 Z1052 21),Z2168,Z3323,(R u21 Z1052 21)⟩,⟨Z1288,(R u112 (R u79 Z2415 79) 112),Z3754,Z1288⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1447,Z2553,Z3872⟩,⟨(R u1 Z420 1),(R (R Z1653 u80 80) u92 92),(R u120 (R (R Z2906 u104 104) u116 116) 120),Z4065⟩,⟨(R u79 (R Z776 u75 75) 79),(R u37 Z1913 37),Z3166,(R u79 (R Z776 u75 75) 79)⟩,⟨(R u85 Z1109 85),(R u112 (R u100 Z2260 100) 112),Z3500,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1513,(R (R Z2616 u59 59) u179 179),Z3929⟩,⟨Z489,Z1729,(R u121 Z2934 121),Z4088⟩,⟨Z924,(R u37 Z1974 37),Z3226,Z924⟩,⟨(R u85 Z1167 85),Z2346,Z3561,(R u85 Z1167 85)⟩⟩,⟨⟨Z175,(R u78 Z1543 78),(R u101 (R u85 Z2745 85) 101),Z4001⟩,⟨Z566,(R Z1787 u36 36),(R u121 Z2979 121),Z4121⟩,⟨(R Z985 u81 81),(R u121 Z2109 121),(R u112 Z3300 112),(R Z985 u81 81)⟩,⟨(R u120 Z1224 120),(R u78 Z2374 78),Z3661,(R u120 Z1224 120)⟩⟩,⟨⟨(R Z296 u69 69),(R u79 Z1589 79),Z2806,(R Z4029 u20 20)⟩,⟨(R u78 Z651 78),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R Z3104 u92 92) u116 116),Z4149⟩,⟨(R u85 Z1068 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3328,(R u85 Z1068 85)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u79 Z2421 79),Z3765,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u21 Z1458 21),(R (R Z2563 u58 58) u178 178),Z3910⟩,⟨(R Z455 u75 75),(R (R Z1657 u80 80) u92 92),(R u120 (R (R Z2911 u104 104) u116 116) 120),Z4071⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1939 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1130 21),(R u112 (R u100 Z2267 100) 112),Z3506,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1527,(R Z2641 u116 116),Z3934⟩,⟨(R u78 Z496 78),(R Z1735 u36 36),(R u121 Z2938 121),Z4093⟩,⟨Z929,(R u101 Z1998 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z929⟩,⟨(R u85 Z1171 85),(R u112 Z2358 112),Z3612,(R u85 Z1171 85)⟩⟩,⟨⟨Z181,Z1553,Z2771,Z4011⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u100 Z1798 100),(R u121 Z3028 121),Z4126⟩,⟨(R (R Z1037 u92 92) u116 116),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u112 Z3306 112),(R (R Z1037 u92 92) u116 116)⟩,⟨(R u57 Z1242 57),Z2399,Z3668,(R u57 Z1242 57)⟩⟩,⟨⟨(R u79 Z343 79),(R u91 (R u79 Z1596 79) 91),(R Z2829 u56 56),Z4035⟩,⟨(R u78 Z714 78),(R u37 Z1882 37),(R u57 Z3112 57),Z4157⟩,⟨(R u21 Z1077 21),Z2198,Z3375,(R u21 Z1077 21)⟩,⟨(R Z1335 u92 92),(R u112 (R Z2484 u80 80) 112),Z3793,(R Z1335 u92 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
