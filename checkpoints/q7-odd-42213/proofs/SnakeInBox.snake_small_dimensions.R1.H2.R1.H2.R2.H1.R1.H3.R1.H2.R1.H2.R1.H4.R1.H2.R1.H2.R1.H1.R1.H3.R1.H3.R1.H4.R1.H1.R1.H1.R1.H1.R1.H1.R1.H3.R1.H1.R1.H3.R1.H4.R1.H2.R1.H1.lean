import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2735175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597475) (lf 57349) (lf 57349)) (lf 123705863954589) (lf 15369609413) (lf 7449747505)) (node (node (lf 110510650499205) (lf 14362894422) (lf 110510650499205) (lf 110510650499205)) (lf 385069) (lf 6376005711) (lf 3514795)) (node (lf 14161240211) (lf 3691421747) (lf 1794259) (lf 3522881)) (node (lf 7896026202252887867526) (lf 68723570860085) (lf 129757741859012) (lf 123154966773776))) (node (node (node (lf 873787397950718084) (lf 16643981347) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351717) (lf 127007083520135) (lf 3080313)) (node (node (lf 95118293082253) (lf 117661166649416) (lf 95118293082253) (lf 95118293082253)) (lf 4094042157) (lf 53331750395977) (lf 3375385)) (node (lf 99516339626131) (lf 11363464594523139899412) (lf 69825498701915) (lf 3375457)) (node (lf 1269787) (lf 103916332482716) (lf 843877) (lf 123155503644696))) (node (node (node (lf 1543577607) (lf 15771959336) (lf 1543577607) (lf 1543577607)) (lf 6641602578041397330052) (lf 110514207752328) (lf 208915598770236)) (node (node (lf 927837191354310790) (lf 139652339056726) (lf 927837191354310790) (lf 927837191354310790)) (lf 1433647) (lf 1728595) (lf 3309861)) (node (lf 47830433718291) (lf 12282405033) (lf 123710025195679) (lf 3375481)) (node (lf 1279055281468424212) (lf 140200551866551) (lf 991305) (lf 109961632350236))) (node (node (node (lf 13745036271623) (lf 139650057355316) (lf 13745036271623) (lf 13745036271623)) (lf 127005875298439) (lf 1053962173398220994) (lf 1148555359906676926)) (node (node (lf 7674638256168252850316) (lf 136354877866086) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040452239) (lf 1540282755446358086) (lf 3506485)) (node (lf 118207768879251) (lf 4228358203) (lf 1843297) (lf 3359103)) (node (lf 10551816850382935736334) (lf 1597507) (lf 68726792429645) (lf 13087522846)))) (node (node (node (node (lf 548871) (lf 13423108168) (lf 548871) (lf 548871)) (lf 88521223381137) (lf 1630279) (lf 1007699)) (node (node (lf 92919001391241) (lf 15302418532) (lf 92919001391241) (lf 92919001391241)) (lf 10994736881380318609442) (lf 16040730831) (lf 3293449)) (node (lf 29138736029715) (lf 3691405331) (lf 14967070875) (lf 3342663)) (node (lf 1261021641035644936) (lf 8389107765) (lf 129757741613220) (lf 139647641436176))) (node (node (node (lf 2483101701) (lf 17046683683) (lf 2483101701) (lf 2483101701)) (lf 55528894341157) (lf 127008023044231) (lf 8389615707)) (node (node (lf 1171471) (lf 13422649416) (lf 1171471) (lf 1171471)) (lf 7315234853) (lf 53331750363153) (lf 3490073)) (node (lf 99516339658901) (lf 846776247694688404) (lf 53332690001951) (lf 3490145)) (node (lf 10404369013426501148690) (lf 4228341791) (lf 991335) (lf 15771828248))) (node (node (node (lf 2617434119) (lf 100067638165556) (lf 2617434119) (lf 2617434119)) (lf 30239321546759) (lf 630851) (lf 1720444884831944766)) (node (node (lf 44533509398541) (lf 15772418144) (lf 44533509398541) (lf 44533509398541)) (lf 7449485359) (lf 1794259) (lf 3309863)) (node (lf 30238247673863) (lf 16711606441) (lf 140202833862863) (lf 3506553)) (node (lf 88521223397517) (lf 140200551833759) (lf 893035) (lf 126454307012636))) (node (node (node (lf 40133852209157) (lf 117659958689846) (lf 40133852209157) (lf 40133852209157)) (lf 26940786663461) (lf 7315496973) (lf 17249009888)) (node (node (lf 1543675923) (lf 16644923512) (lf 1543675923) (lf 1543675923)) (lf 3288719377) (lf 12617996332616565440534) (lf 3424567)) (node (lf 100615582834823) (lf 8254873627) (lf 193520556818512) (lf 3506559)) (node (lf 105014166282391) (lf 811075) (lf 1957999) (lf 125354929586206)))) (node (node (node (node (lf 1204357) (lf 15033720928) (lf 1204357) (lf 1204357)) (lf 303139) (lf 56630687948871) (lf 2056419)) (node (node (lf 6198790635083801870468) (lf 1925187) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1925293) (lf 13893165199) (lf 3211535)) (node (lf 29138736029701) (lf 12550856883) (lf 1794205) (lf 3342667)) (node (lf 153933305774088) (lf 33538661785629) (lf 131407143526567) (lf 10939990040))) (node (node (node (lf 11074084997) (lf 11274838056) (lf 11074084997) (lf 11074084997)) (lf 95119098552453) (lf 1646665) (lf 114248139091603012690067514)) (node (node (lf 87420906365063) (lf 139651399532616) (lf 87420906365063) (lf 87420906365063)) (lf 12685025453) (lf 123709085573265) (lf 3293467)) (node (lf 99516339626117) (lf 1396149973036711974) (lf 69825364451415) (lf 3211631)) (node (lf 102815008776339) (lf 8523341879) (lf 8121016361) (lf 86871887822876))) (node (node (node (lf 11208302727) (lf 117659824472116) (lf 11208302727) (lf 11208302727)) (lf 56628540137479) (lf 12175328519692063703106) (lf 141304358887647)) (node (node (lf 10035389090457605750792) (lf 126459138850916) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 11879702695) (lf 14698569875) (lf 3195179)) (node (lf 47832446984211) (lf 16711590041) (lf 122610245099679) (lf 3219847)) (node (lf 10805813389) (lf 1144019320927797406) (lf 1941739) (lf 10469998620))) (node (node (node (lf 79791760605864921497911300) (lf 12214689846) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10920688686960707141640) (lf 15906513101) (lf 3227907)) (node (node (lf 10134659219) (lf 17047576702) (lf 10134659219) (lf 10134659219)) (lf 401453) (lf 122060220809366) (lf 3277117)) (node (lf 118208171532435) (lf 12819325083) (lf 17248821409) (lf 10939924496)) (node (lf 7010483411371519295630) (lf 1859779) (lf 140203773452495) (lf 139648580960286)))) (node (node (node (node (lf 1335431) (lf 15436374118) (lf 1335431) (lf 1335431)) (lf 1351843) (lf 127007486189767) (lf 1859763)) (node (node (lf 9887652997286160605188) (lf 1015875) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 1925307) (lf 1712209) (lf 3277077)) (node (lf 10182836931262867980292) (lf 1482805) (lf 1679517) (lf 3424599)) (node (lf 10268893321) (lf 95509714816837451367415836) (lf 130857387704486) (lf 10201096216))) (node (node (node (lf 13221798021) (lf 123156577386536) (lf 13221798021) (lf 13221798021)) (lf 125905424130181) (lf 110514274869385) (lf 1144052309766652090)) (node (node (lf 113811198713999) (lf 14362173526) (lf 113811198713999) (lf 113811198713999)) (lf 15906218149) (lf 1008921229322191048) (lf 3490079)) (node (lf 6641530511650192507012) (lf 12282388647) (lf 69825364418591) (lf 3539313)) (node (lf 981886983952621714) (lf 69823216705591) (lf 827433) (lf 98966515908636))) (node (node (node (lf 13355901063) (lf 12080472116) (lf 13355901063) (lf 13355901063)) (lf 127004935774343) (lf 1925325) (lf 140203773386943)) (node (node (lf 114910844690577) (lf 15301836900) (lf 114910844690577) (lf 114910844690577)) (lf 12819226791) (lf 1613973) (lf 3326251)) (node (lf 84022336846697872777953286) (lf 136351657132184) (lf 140202699579551) (lf 3416479)) (node (lf 1302559) (lf 21475344444) (lf 1941613) (lf 92369580261406))) (node (node (node (lf 110511187370119) (lf 139650191573046) (lf 110511187370119) (lf 110511187370119)) (lf 11342766217) (lf 1679501) (lf 3326211)) (node (lf 10403111059) (lf 97318524493969) (lf 1794139) (lf 3408193)) (node (lf 118209782210711) (lf 1548349) (lf 8634112179769926238370) (lf 9664225296)) (node (lf 8191210140627843072142) (lf 112713432342661) (lf 1076488969238724782) (lf 12080930868))))) (node (node (node (node (node (lf 155653) (lf 1335363) (lf 155653) (lf 155653)) (lf 88521357598865) (lf 13758931077) (lf 892977)) (node (node (lf 92919001325701) (lf 15033172035) (lf 92919001325701) (lf 92919001325701)) (lf 483373) (lf 6375989319) (lf 3547567)) (node (lf 7748434236364146507923) (lf 3959857203) (lf 2056411) (lf 3547567)) (node (lf 7896026205551489900678) (lf 68723570860061) (lf 129757741858980) (lf 125353990062096))) (node (node (node (lf 1089541) (lf 16644333688) (lf 1089541) (lf 1089541)) (lf 29140078370853) (lf 127008023109831) (lf 2097401)) (node (node (lf 112710479126669) (lf 123158724870216) (lf 112710479126669) (lf 112710479126669)) (lf 3288702989) (lf 6510223437) (lf 3408153)) (node (lf 10537312403) (lf 1387141674136010772) (lf 53332690034719) (lf 3408225)) (node (lf 17044376608787) (lf 103915929829532) (lf 8121016421) (lf 125354526933016))) (node (node (node (lf 2617319431) (lf 136350717116456) (lf 2617319431) (lf 2617319431)) (lf 8412490009117514285188) (lf 114362699792520) (lf 2089087)) (node (node (lf 1187857) (lf 125359358771296) (lf 1187857) (lf 1187857)) (lf 3288719399) (lf 6107619411) (lf 3326245)) (node (lf 17044108140551) (lf 12282405017) (lf 123710025162959) (lf 3408249)) (node (lf 1279055281468424204) (lf 140200551866527) (lf 991273) (lf 117658213859356))) (node (node (node (lf 22541666164743) (lf 12214362166) (lf 22541666164743) (lf 22541666164743)) (lf 6715398561535624495238) (lf 1679437) (lf 141304358969569)) (node (node (lf 7674638256168252850312) (lf 15436054630) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8781505959783715618958) (lf 1540282755446358038) (lf 3522869)) (node (lf 87421443301511) (lf 4094124083) (lf 193520556818512) (lf 3383707)) (node (lf 10551960982613777399830) (lf 565315) (lf 130307497500845) (lf 109961766567966)))) (node (node (node (node (lf 548883) (lf 14362001443) (lf 548883) (lf 548883)) (lf 123705863938201) (lf 47834058006599) (lf 1007667)) (node (node (lf 110511187435657) (lf 15435874371) (lf 110511187435657) (lf 110511187435657)) (lf 1433773) (lf 14027448463) (lf 3326217)) (node (lf 29139004465171) (lf 12282405043) (lf 14698569883) (lf 3424585)) (node (lf 153933305790484) (lf 4094009373) (lf 1892455) (lf 85772107743256))) (node (node (node (lf 2483134469) (lf 17046986878) (lf 2483134469) (lf 2483134469)) (lf 55528894275589) (lf 7896134315035445444742) (lf 8389615675)) (node (node (lf 17043571204103) (lf 15772221512) (lf 17043571204103) (lf 17043571204103)) (lf 7315365933) (lf 6510223377) (lf 3522841)) (node (lf 10537345173) (lf 1499191) (lf 69825498701903) (lf 3514795)) (node (lf 87421711769747) (lf 8523341883) (lf 843849) (lf 136349643374616))) (node (node (node (lf 4765048839) (lf 12080144436) (lf 4765048839) (lf 4765048839)) (lf 56628540153895) (lf 745549) (lf 1720444884026638398)) (node (node (lf 44533509398537) (lf 136354475212896) (lf 44533509398537) (lf 44533509398537)) (lf 4228243495) (lf 1728659) (lf 3424553)) (node (lf 47830433718279) (lf 16711606425) (lf 123710025097375) (lf 3539321)) (node (lf 10805813403) (lf 140200551768223) (lf 909419) (lf 10469859356))) (node (node (node (lf 22541666230281) (lf 123157516910646) (lf 22541666230281) (lf 22541666230281)) (lf 3288670247) (lf 12249124497688531337228) (lf 3162371)) (node (node (lf 1812111379) (lf 1015915) (lf 1812111379) (lf 1812111379)) (lf 401455) (lf 122609976631495) (lf 3506487)) (node (lf 118207768879239) (lf 94905178124558541550665754) (lf 23623114832) (lf 3539327)) (node (lf 122606218076311) (lf 1614019) (lf 8523735143) (lf 126454441230366)))) (node (node (node (node (lf 1335429) (lf 15301640227) (lf 1335429) (lf 1335429)) (lf 319523) (lf 56630687883271) (lf 2056403)) (node (node (lf 7379454317793297612932) (lf 1597547) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1433763) (lf 16040845519) (lf 3457297)) (node (lf 29139004465157) (lf 12282388627) (lf 1843405) (lf 3457357)) (node (lf 84122774184073) (lf 68723570810925) (lf 127008828350631) (lf 92369177608216))) (node (node (node (lf 13221568645) (lf 13087604776) (lf 13221568645) (lf 13221568645)) (lf 125905692598437) (lf 4899512329) (lf 17114816731)) (node (node (lf 113809185431687) (lf 123159664394326) (lf 113809185431687) (lf 113809185431687)) (lf 11879686285) (lf 123709085556937) (lf 3391773)) (node (lf 10537312389) (lf 1396149973036711958) (lf 52232909938719) (lf 3285391)) (node (lf 120407194820755) (lf 4228243487) (lf 6912811049) (lf 10469269532))) (node (node (node (lf 13355786375) (lf 123157382692916) (lf 13355786375) (lf 13355786375)) (lf 88859811084653856798556166) (lf 1695949) (lf 141304358887615)) (node (node (lf 114908697059469) (lf 15301697636) (lf 114908697059469) (lf 114908697059469)) (lf 12819243183) (lf 1728709) (lf 3244331)) (node (lf 30238650327047) (lf 16711491737) (lf 140202699612319) (lf 3277179)) (node (lf 12684894365) (lf 4228358193) (lf 1958123) (lf 139648446742556))) (node (node (node (lf 84122371432583) (lf 15772074038) (lf 84122371432583) (lf 84122371432583)) (lf 11342766245) (lf 1679557) (lf 3252619)) (node (node (lf 10403094675) (lf 16644014200) (lf 10403094675) (lf 10403094675)) (lf 3288670225) (lf 118211594469526) (lf 3277119)) (node (lf 118209782145171) (lf 12550824091) (lf 1153045214564843680) (lf 92368640737296)) (node (lf 8191075032088930599054) (lf 1613893) (lf 140203773452463) (lf 11274616867)))) (node (node (node (node (lf 1597575) (lf 1925155) (lf 1597575) (lf 1597575)) (lf 1368227) (lf 113812943986823) (lf 1728691)) (node (node (lf 9887797121270329483268) (lf 1597564) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1053944579064430754) (lf 53331750412361) (lf 3293461)) (node (lf 86321931657363) (lf 1387141674136125476) (lf 123159933714588) (lf 3490135)) (node (lf 10805780629) (lf 103916399665309) (lf 127008761233574) (lf 13087473688))) (node (node (node (lf 7231862348606289805445) (lf 125355600674856) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413499013) (lf 114362699792580) (lf 208915598884972)) (node (node (lf 113810124955783) (lf 15772336214) (lf 113810124955783) (lf 113810124955783)) (lf 15906349229) (lf 1008921229322190992) (lf 3522847)) (node (lf 1237015) (lf 12819292327) (lf 69825364353055) (lf 3359091)) (node (lf 1286173) (lf 69823216672799) (lf 8121000009) (lf 100066027552796))) (node (node (node (lf 13356032135) (lf 15772057652) (lf 13356032135) (lf 13356032135)) (lf 100617059360903) (lf 1695939) (lf 1153061709118554334)) (node (node (lf 6493974569610265067656) (lf 139653278580836) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11745419407) (lf 14094467220) (lf 3375413)) (node (lf 84023517438318590189256710) (lf 136351657033880) (lf 140202699514015) (lf 3441021)) (node (lf 34636696870935) (lf 175926021685296) (lf 8389501029) (lf 98966650126366))) (node (node (node (lf 110512261111943) (lf 13422362691) (lf 110512261111943) (lf 110512261111943)) (lf 11879653541) (lf 15906480269) (lf 3350935)) (node (lf 12013723795) (lf 97318390276241) (lf 6376087579) (lf 3440961)) (node (lf 118209782145159) (lf 4094124085) (lf 1876069) (lf 13087408144)) (node (lf 8191210140077751713934) (lf 15369576645) (lf 1144045712696787118) (lf 12214255651))))) (node (node (node (node (node (lf 548869) (lf 1597603) (lf 548869) (lf 548869)) (lf 123705863954585) (lf 15369543813) (lf 7315529777)) (node (node (lf 110511187370117) (lf 15033983072) (lf 110511187370117) (lf 110511187370117)) (lf 876591) (lf 14027448519) (lf 3383707)) (node (lf 1220629) (lf 3557187603) (lf 1794203) (lf 3227975)) (node (lf 1253401) (lf 4094074925) (lf 125909249589412) (lf 136349106503696))) (node (node (node (lf 872488965) (lf 1015843) (lf 872488965) (lf 872488965)) (lf 29139809902597) (lf 118211393151111) (lf 2056315)) (node (node (lf 112711552835717) (lf 125357748158536) (lf 112711552835717) (lf 112711552835717)) (lf 7315267629) (lf 53331750395921) (lf 3424537)) (node (lf 12147925139) (lf 12148170917) (lf 53332690001999) (lf 3440993)) (node (lf 32437673631771) (lf 1564735) (lf 6913040457) (lf 126454038577176))) (node (node (node (lf 4764803079) (lf 11275305000) (lf 4764803079) (lf 4764803079)) (lf 1368103) (lf 114362699776136) (lf 1720444884832075870)) (node (node (lf 26939175854089) (lf 126458870415456) (lf 26939175854089) (lf 26939175854089)) (lf 4228259887) (lf 5839151123) (lf 3211559)) (node (lf 30238650343447) (lf 16711606453) (lf 140202833862871) (lf 3424633)) (node (lf 1279055281468375052) (lf 105015642808479) (lf 598057) (lf 123155772080156))) (node (node (node (lf 40133852209159) (lf 13087719478) (lf 40133852209159) (lf 40133852209159)) (lf 8486322024707295297670) (lf 7315529805) (lf 17249059064)) (node (node (lf 7674638256168252833928) (lf 139653412798566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1450033) (lf 1540278906820018198) (lf 3359031)) (node (lf 100615985504407) (lf 8254890043) (lf 23623114846) (lf 3408255)) (node (lf 10551960982613777399822) (lf 581699) (lf 130307833233612) (lf 117658348077086)))) (node (node (node (node (lf 9518817198302440767492) (lf 14362632278) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1008894837687255184) (lf 56630687899719) (lf 679987)) (node (node (lf 110512261177481) (lf 15436636262) (lf 110512261177481) (lf 110512261177481)) (lf 1417379) (lf 14966972615) (lf 3178765)) (node (lf 15944596496389) (lf 12550840499) (lf 1843419) (lf 3244363)) (node (lf 1261021641035644936) (lf 8389107757) (lf 7449927719) (lf 86871619387416))) (node (node (node (lf 2483200005) (lf 98967321215016) (lf 2483200005) (lf 2483200005)) (lf 88255274378863047984037892) (lf 8486430125394151096454) (lf 8523833435)) (node (node (lf 25840603766799) (lf 136352864600136) (lf 25840603766799) (lf 25840603766799)) (lf 7315234829) (lf 123709085573321) (lf 3162395)) (node (lf 10268876933) (lf 34638307680279) (lf 53332689936415) (lf 3539297)) (node (lf 102815008792731) (lf 4228309039) (lf 843817) (lf 10201563160))) (node (node (node (lf 9597689991) (lf 13087703092) (lf 9597689991) (lf 9597689991)) (lf 30239724199943) (lf 647235) (lf 141304358985967)) (node (node (lf 10035244958226898321416) (lf 15033401440) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 3154436111) (lf 14698602707) (lf 3457321)) (node (lf 47832447000599) (lf 12148088985) (lf 140202833862815) (lf 3162491)) (node (lf 10537361549) (lf 1144019321196298414) (lf 876643) (lf 15771861020))) (node (node (node (lf 40133852274697) (lf 125356540198966) (lf 40133852274697) (lf 40133852274697)) (lf 2751782921) (lf 14027432133) (lf 3187075)) (node (node (lf 1812127763) (lf 1925244) (lf 1812127763) (lf 1812127763)) (lf 3288703017) (lf 122609976533143) (lf 3522871)) (node (lf 118209782161559) (lf 12819341499) (lf 17248821471) (lf 83572547584016)) (node (lf 105014031999119) (lf 1630403) (lf 8523735087) (lf 136350046027806)))) (node (node (node (node (lf 1597573) (lf 15302156388) (lf 1597573) (lf 1597573)) (lf 417827) (lf 98531217785703672605851654) (lf 2056371)) (node (node (lf 1155085) (lf 16643981379) (lf 1155085) (lf 1155085)) (lf 1532079) (lf 16040714383) (lf 3178773)) (node (lf 10182728842672787832836) (lf 12550824083) (lf 1843357) (lf 3359063)) (node (lf 10268893333) (lf 68723570810909) (lf 131407143297191) (lf 98966247473176))) (node (node (node (lf 10000375941) (lf 109962437656616) (lf 10000375941) (lf 10000375941)) (lf 99517145063557) (lf 12101424440460528091144) (lf 17114816699)) (node (node (lf 96217938927759) (lf 125358687682646) (lf 96217938927759) (lf 96217938927759)) (lf 15906250925) (lf 114912724066449) (lf 3490077)) (node (lf 12147990677) (lf 1396146124410372118) (lf 69825364451359) (lf 3457393)) (node (lf 981871590655615122) (lf 8523341871) (lf 991333) (lf 10940022812))) (node (node (node (lf 13355835527) (lf 125356405981236) (lf 13355835527) (lf 13355835527)) (lf 127005338443943) (lf 1679555) (lf 141304358756543)) (node (node (lf 97316510998665) (lf 15772450916) (lf 97316510998665) (lf 97316510998665)) (lf 11879702671) (lf 1728661) (lf 3260715)) (node (lf 47832447049751) (lf 100067639099544) (lf 140202699579599) (lf 3375485)) (node (lf 10537312397) (lf 175926021685296) (lf 1925347) (lf 10603487262))) (node (node (node (lf 110510650499207) (lf 136351656640566) (lf 110510650499207) (lf 110510650499207)) (lf 92919941079177) (lf 15906480325) (lf 3260675)) (node (node (lf 12013707411) (lf 139654620758136) (lf 12013707411) (lf 12013707411)) (lf 401449) (lf 122060220711062) (lf 3350935)) (node (lf 100615985488007) (lf 16845856923) (lf 1859683) (lf 98965710602256)) (node (lf 8191210140627843104918) (lf 13758963909) (lf 131407143362735) (lf 11275624488)))) (node (node (node (node (lf 1335443) (lf 1335403) (lf 1335443) (lf 1335443)) (lf 1466531) (lf 127008023060679) (lf 137454121795762)) (node (node (lf 9887797121271134789636) (lf 17046683715) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1417261) (lf 6510223439) (lf 3211543)) (node (lf 99516071190675) (lf 1387141674136125460) (lf 1826911) (lf 3539287)) (node (lf 10268876937) (lf 103915996946589) (lf 130857387475110) (lf 109961363914776))) (node (node (node (lf 1105927) (lf 126455112319016) (lf 1105927) (lf 1105927)) (lf 125906229502117) (lf 936859236700815496) (lf 1711436586065690684)) (node (node (lf 113811198828687) (lf 136353804124246) (lf 113811198828687) (lf 113811198828687)) (lf 15906218125) (lf 1008921229322158224) (lf 3178789)) (node (lf 17044108140563) (lf 12282290327) (lf 123710025195735) (lf 3391859)) (node (lf 10478020865789331144716) (lf 96114251522628260181950494) (lf 8120999977) (lf 10469531676))) (node (node (node (lf 7305658333200028598407) (lf 136351522422836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127005875364007) (lf 1794255) (lf 1153061709118423230)) (node (node (lf 7674566190327676371080) (lf 15435915366) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040452263) (lf 1761367) (lf 3391797)) (node (lf 87421443301523) (lf 136351522816152) (lf 9371954918371161194702) (lf 3506557)) (node (lf 52231030431771) (lf 21475344432) (lf 8389501005) (lf 100066161770526))) (node (node (node (lf 84122371432581) (lf 13423370312) (lf 84122371432581) (lf 84122371432581)) (lf 11342749833) (lf 1695823) (lf 3416479)) (node (lf 14161207443) (lf 97318457409704) (lf 8255135771) (lf 3473729)) (node (lf 6715326495144419672198) (lf 4094124061) (lf 13134568224772871192612) (lf 109960827043856)) (node (lf 88521357631641) (lf 13490495621) (lf 909421) (lf 12215148598))))) (node (node (node (node (node (lf 155655) (lf 13422362659) (lf 155655) (lf 155655)) (lf 123705863954577) (lf 8412634141899923931268) (lf 1657385143260282928)) (node (node (lf 110512261111941) (lf 15301640259) (lf 110512261111941) (lf 110512261111941)) (lf 876603) (lf 14966989007) (lf 3178761)) (node (lf 15944596496403) (lf 3959873587) (lf 16846151899) (lf 3293511)) (node (lf 13745439023113) (lf 4094074909) (lf 1062975421309026468) (lf 9664692240))) (node (node (node (lf 1409359877) (lf 1335420) (lf 1409359877) (lf 1409359877)) (lf 55528894308389) (lf 127007486173319) (lf 8523849851)) (node (node (lf 918828892453707908) (lf 126457259802696) (lf 918828892453707908) (lf 918828892453707908)) (lf 4094009381) (lf 6510223433) (lf 3473689)) (node (lf 86321931657349) (lf 12148056213) (lf 69825498701911) (lf 3473761)) (node (lf 50029859676187) (lf 4228341815) (lf 6913040425) (lf 10201423896))) (node (node (node (lf 2617368583) (lf 139649252048936) (lf 2617368583) (lf 2617368583)) (lf 30239724216359) (lf 647245) (lf 1720444884832075838)) (node (node (lf 44533509398543) (lf 15033262176) (lf 44533509398543) (lf 44533509398543)) (lf 3288719375) (lf 1761491) (lf 3227943)) (node (lf 47830836387863) (lf 12282306713) (lf 123710025162911) (lf 3449251)) (node (lf 88521223397525) (lf 140200551833775) (lf 8120770601) (lf 125354795368476))) (node (node (node (lf 22541666164741) (lf 109963377180726) (lf 22541666164741) (lf 22541666164741)) (lf 1384489) (lf 5436448781) (lf 17249059040)) (node (node (lf 1204243) (lf 16643981419) (lf 1204243) (lf 1204243)) (lf 3288719401) (lf 1540282755446259734) (lf 3408183)) (node (lf 118208171548823) (lf 4228341787) (lf 193520556818512) (lf 3441023)) (node (lf 10551960982613777367054) (lf 680003) (lf 130307833036972) (lf 123155906297886)))) (node (node (node (node (lf 1106053) (lf 15033172003) (lf 1106053) (lf 1106053)) (lf 1335331) (lf 47833655336967) (lf 1666398938913718322)) (node (node (lf 110512261243017) (lf 876611) (lf 110512261243017) (lf 110512261243017)) (lf 1532077) (lf 16040714439) (lf 3293453)) (node (lf 29139004497941) (lf 12148170899) (lf 15101288605) (lf 3293515)) (node (lf 153933305790472) (lf 8389107741) (lf 131407143526599) (lf 10200834072))) (node (node (node (lf 10000343173) (lf 100066832859176) (lf 10000343173) (lf 10000343173)) (lf 99517413531813) (lf 8486466157489704943750) (lf 8523833403)) (node (node (lf 9961593105863934074886) (lf 13422788680) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879686309) (lf 114912858284177) (lf 3277083)) (node (lf 12147957909) (lf 11437260579116744491030) (lf 69825498701855) (lf 3391845)) (node (lf 120407194837147) (lf 4228309023) (lf 8121016393) (lf 139648178307096))) (node (node (node (lf 10134560903) (lf 109963242962996) (lf 10134560903) (lf 10134560903)) (lf 56628540203047) (lf 745539) (lf 141304358985951)) (node (node (lf 10035389090457605750796) (lf 139653010145376) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 7449468967) (lf 14430134419) (lf 3162411)) (node (lf 30238650327059) (lf 16711590057) (lf 140202699612375) (lf 3187075)) (node (lf 12684861595) (lf 1144019321196298398) (lf 1007723) (lf 136349911810076))) (node (node (node (lf 40134926082057) (lf 126456051843126) (lf 40134926082057) (lf 40134926082057)) (lf 2751766537) (lf 1712333) (lf 3195139)) (node (node (lf 3422773267) (lf 17046683755) (lf 3422773267) (lf 3422773267)) (lf 3288702993) (lf 122060220809414) (lf 3391803)) (node (lf 100615985488019) (lf 12819325107) (lf 17248821457) (lf 86871082516496)) (node (lf 122608365592727) (lf 1728707) (lf 110621361574202983892762670) (lf 10604216350)))) (node (node (node (node (lf 1204359) (lf 15435874339) (lf 1204359) (lf 1204359)) (lf 811043) (lf 118211393167559) (lf 1859795)) (node (node (lf 24740957921293) (lf 16644595832) (lf 24740957921293) (lf 24740957921293)) (lf 1925295) (lf 8781650092566125265038) (lf 3227925)) (node (lf 10182836929063844724740) (lf 6863008549520194945170) (lf 15101173917) (lf 3408215)) (node (lf 10805780631) (lf 68723570745373) (lf 130857387704518) (lf 100065759117336))) (node (node (node (lf 11074183301) (lf 117659019165736) (lf 11074183301) (lf 11074183301)) (lf 125906229469349) (lf 114912455614661) (lf 16846119099)) (node (node (lf 113810124972175) (lf 126458199326806) (lf 113810124972175) (lf 113810124972175)) (lf 11611185293) (lf 123709085524113) (lf 3522845)) (node (lf 12147925125) (lf 1396149973036613654) (lf 52232641437727) (lf 3482023)) (node (lf 981886983818403986) (lf 8523341855) (lf 827465) (lf 92369446043676))) (node (node (node (lf 11208417415) (lf 126455917625396) (lf 11208417415) (lf 11208417415)) (lf 127005875314855) (lf 1794253) (lf 140204578824383)) (node (node (lf 114909770817677) (lf 136354743648356) (lf 114909770817677) (lf 114909770817677)) (lf 16040468655) (lf 14161584277) (lf 3309867)) (node (lf 47832446984199) (lf 136351657132200) (lf 122609976598687) (lf 3391869)) (node (lf 6936696433977169445004) (lf 175926021685296) (lf 2056427) (lf 10940039198))) (node (node (node (lf 92919001325703) (lf 12214829110) (lf 92919001325703) (lf 92919001325703)) (lf 11879653543) (lf 1941709) (lf 3293443)) (node (node (lf 14161191059) (lf 17046683772) (lf 14161191059) (lf 14161191059)) (lf 401425) (lf 999917328870719638) (lf 3375425)) (node (lf 118208171532423) (lf 9224227824150620029082) (lf 15504023779) (lf 100065222246416)) (node (lf 8191210140627843104910) (lf 125907840344261) (lf 140203773255855) (lf 12080021539)))) (node (node (node (node (lf 1597587) (lf 1925283) (lf 1597587) (lf 1597587)) (lf 1859747) (lf 118210990497927) (lf 2039929)) (node (node (lf 86321394720901) (lf 17047249022) (lf 86321394720901) (lf 86321394720901)) (lf 3288703013) (lf 5436465169) (lf 3227927)) (node (lf 10268876947) (lf 1387137825643986964) (lf 53332690034775) (lf 3318163)) (node (lf 720660063086346376) (lf 103916332548252) (lf 1071983720075411622) (lf 117657945423896))) (node (node (node (lf 1006706695) (lf 11275165736) (lf 1006706695) (lf 1006706695)) (lf 125906229436549) (lf 936859236700815496) (lf 208915598884924)) (node (node (lf 927837190414786694) (lf 14362312790) (lf 927837190414786694) (lf 927837190414786694)) (lf 8707709976289488437388) (lf 1008921229187940496) (lf 3227941)) (node (lf 30238247673875) (lf 855784546461073558) (lf 140202833862875) (lf 3252619)) (node (lf 1279038238836817932) (lf 105015911309471) (lf 6778593321) (lf 13087506460))) (node (node (node (lf 1122313) (lf 12080611380) (lf 1122313) (lf 1122313)) (lf 127005338427527) (lf 1794243) (lf 1153061708313116862)) (node (node (lf 7674638247921714299016) (lf 15772467302) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040583343) (lf 52232641470487) (lf 3424565)) (node (lf 100615582834835) (lf 1531963) (lf 9371954918371161129118) (lf 3539325)) (node (lf 52228882882575) (lf 21475328048) (lf 8389500973) (lf 10603749406))) (node (node (node (lf 92918464454789) (lf 14362001475) (lf 92918464454789) (lf 92918464454789)) (lf 792726454291169416) (lf 5436465223) (lf 3449251)) (node (lf 12013756563) (lf 1466419) (lf 1827035) (lf 3506497)) (node (lf 7896026205551489900690) (lf 8389107771) (lf 130307497435301) (lf 117657408552976)) (node (lf 88521357631633) (lf 125907571875973) (lf 7449976881) (lf 548899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf62318c5cf0c61 0x103427048f9875e 0x23f62d4886e91f7 0x1a9447fc7470e49) (w 0x240e31386489203 0x182432449058776 0x1e40428020920f 0x1cbe3ac872e9213)) (q (w 0x1a84342871509cd 0x14a4486c18f1217 0x244629484e6921f 0x1c52489c55509dd) (w 0x1d8c37249158ec6 0x241248cc6a1122f 0x1d643ab491b8a5e 0x3248fc723123b))) (q (q (w 0xcc2490c06300ce 0xb8405f4923848e 0x249e30c8598924b 0x37a494c5eb0c8d) (w 0x2ce23080a70166 0xcca495c9150d41 0x1bac496c6490c16 0x1c6c33f86810ece)) (q (w 0x1504230492f8e32 0x183427149318a96 0x24d618083329267 0x59c278493782aa) (w 0x24ee3b187609273 0x18fc324893d8eaa 0x75a49fc6270a72 0x824a0c1ab0242)))) (q (q (q (w 0x13924a1c15d02c6 0x105c27a494582aa 0xff426d49478a86 0xc724a5c1371293) (w 0x18341c3894d821e 0x24460a38910929f 0x1c8c359c7590d65 0x1d843b1874092a3)) (q (w 0x1d6437c49538c42 0x255e3b1872092ab 0x1cec30749598ec2 0xd44421473b8d0a) (w 0x1d1c36f495b869a 0x257e2ac84f092bb 0x1f6c4308961898e 0xfec220496390a2))) (q (q (w 0x259e4ab871492cb 0x1a1436d496989c2 0x25b612b859a92d7 0x10742cd496f883a) (w 0x25ce395872892e3 0x25de2b489758dfe 0x159a4bcc9550db9 0xda40d4497b92e6)) (q (w 0x1c8c2b3436989fa 0x25f620e84f289fb 0x1c8a4bfc6090c89 0xd4c42e49818eb2) (w 0x13d24adc95b105a 0x26162ac8983883e 0x1bda4c3c3b10c91 0x1a740ac49898ec6))))) (q (q (q (q (w 0x1a7648b86f682b3 0x1eda4c5c1fd03e1 0x1ee24c6c7cf06a6 0xc0418f498f825e) (w 0xc0c32283bc9323 0x4bc41649938c16 0x265e34e83dc932b 0x21524ccc6810d69)) (q (w 0x1a043a4499b87f6 0x15a24cec7290c42 0x1c7c387499f8e42 0x268614484510dae) (w 0x824d1c1250041 0x19ec36c49a5883e 0x1d643a146d98512 0x26a631089a78dba))) (q (q (w 0x241c27049919322 0x24e62ac89389357 0x1a7a4d6c1fd033d 0x4ac4c7469f8e7e) (w 0x144428c8460931f 0x26c60fe87d8935f 0x26ce41683471091 0x26cc1a68343105d)) (q (w 0x110423684429367 0x26de3ac86dc936b 0x225e41188970041 0x13ca4dcc72b0dc1) (w 0x16d43d149bb883e 0x26fe1e0829a937b 0xf744e0c9890ec1 0x27164bc83de9387)))) (q (q (q (w 0x1f9a4d2c3ed1349 0x1d124e3c20b03fa 0x272e37d89c98e8e 0x232a36bc6d70511) (w 0x11824e6c83906a6 0x7e24e7c4ff08e6 0x241c27149d18792 0x5ac0b0802093a7)) (q (w 0x1f5c3f0802093ab 0x59c0b581610faf 0x22044a187e48fc3 0x22823f0c7e1101a) (w 0xcda4a1c4230832 0x1a1445886e50762 0xc741b786db0cc2 0x219c4278317021e))) (q (q (w 0x1a741ec49d785fe 0x22c41d8833513b3 0xd3c13182d90cc2 0xbfc07d838f13ae) (w 0x140c3e088af0c3a 0x136c23984610a22 0x4ec45582450436 0xcd24ebc33d10ce)) (q (w 0xc7436d86850dca 0x1f044278301070e 0x3c40108133026e 0xcf443389d7020a) (w 0x91410d84f10276 0x25743ad49d7898e 0xe5431f831d12bb 0xebc19849db821e)))))) (q (q (q (q (q (w 0x1a142ac86e50fc6 0xc7431386db1162 0x27761ca830113b6 0x18fa4efc7470eb5) (w 0x278e19189e192ba 0x20d430e82270c4a 0x277443383490672 0x268a4eec245072a)) (q (w 0x277442789a3826e 0x160426d88a5020a 0x118423b8473115e 0x131c4d787c109fe) (w 0xc8a4eec21b1156 0x89c4f2c2f5138a 0x10ac4ee89d693cf 0x164c2ca805b07da))) (q (q (w 0x27762ed864093af 0x1b7c33f875b117e 0x95c4348301063a 0x27ae313863e93d3) (w 0x27a64f489e7106d 0x136c264847708c1 0x9cc15c8241006e 0x22d41fd85810b0a)) (q (w 0x2144087838713d2 0xca24f4c8bb0436 0x11bc1d084450062 0x132c230802107ea) (w 0x18724f6c61b0992 0x118418789ef8a06 0x136c1fe83f50042 0xa544f6c9a313da)))) (q (q (q (w 0xd3c1a282630516 0x22ec10d81bb13d2 0x27c44d787c293e3 0x27ce237844493e3) (w 0x118448489f587ea 0x199a484c4c90996 0x13fc28189f78cc2 0x242426d83f508c2)) (q (w 0x47c010490987da 0xfb448489f9825a 0x27ee4bc831c9213 0xf7a4fec08b033d) (w 0x17c22249ff85ea 0x136a501c4991403 0x140c28d4a05880a 0x281e26d89af0806))) (q (q (w 0x28264ea83170c3a 0x2822505c4c709e1 0x136a504c19502c2 0x27e64fc89cf939e) (w 0xa54283864f0c71 0x24f431e4a0d852e 0x4dc50389f6927b 0xfb427681710042)) (q (w 0x1a7419744ed898e 0x1d52197c3af11f2 0x27e42784a0f922e 0x184c3304a11898e) (w 0xcc2509c5591272 0x189c1d8863f141e 0x65450389d4941f 0xd143cb4195898e))))) (q (q (q (q (w 0xd4442449d58f2a 0x28224eac9d50696 0x21cc1318a11052a 0x2826263821b0696) (w 0x13c430e864f0ccd 0x28243cb833d0672 0xc641338561098e 0xec41984a0993aa)) (q (w 0x285e4ec8330942b 0x160c3d14a198762 0x8250dc5d90bb6 0x13c43308171140e) (w 0xe943c6851d020a 0xf6447c8567063a 0x19fc37c87230dbe 0x19043ab875b0cfa))) (q (q (w 0x1ebc3d684a71436 0x1e541c383011432 0xd3c139878b0f2e 0x1e743c989af04ae) (w 0x91410d85610f52 0x25543ab4a1b898e 0x190450ec3d912ab 0x2886284855c943f)) (q (w 0x288e0fc81f1091a 0x2422512c419135d 0x165402d821b0832 0x289e3a786ce9213) (w 0x1e8c514c3fb0b09 0x1e2a515c221044e 0x28b63d48387135e 0x26c1448a270d19)))) (q (q (q (w 0x18de31b861c944f 0x41419189e10f59 0x26bc4f64a2f89b6 0x27b6131828b052a) (w 0xcac518c26706a9 0x1e4c13c89f49467 0x16e43d14a339466 0x27d40188a29146b)) (q (w 0x28e633087ae946f 0x1e5c1a48a370f25 0xd144f64a379466 0x28ba4f6c21b069e) (w 0x84265861d0c4a 0x1e4c1c38a2b146e 0x28cc3cb83490672 0x16c10d83ed07ea))) (q (q (w 0xe9450b4a2b8f2a 0xe5450787af0cc2 0x1e543d489cf0f5a 0x28be264861d05fe) (w 0x28b427f8a191471 0x28bc07a831706de 0x187417f83390f2e 0x28ac23084c90a06)) (q (w 0x26bc3c589ed0f2a 0x91410d83ed0832 0x1ea42c9859500b6 0x6ec2b0851a9457) (w 0x88436e8322945b 0x11745164a2f8cfa 0x16c1f684dd0856 0x28ce19c8354945b))))))) (q (q (q (q (q (q (w 0x118413385030c3a 0x1e7c21184c71436 0x165402d83ed145a 0x28b651587a90b26) (w 0x283610d8a0d04c5 0x188c506832b1411 0xd52504c26708a6 0x187450484f1067a)) (q (w 0x286c26382671466 0xfb451684530856 0x28ac2c9859500b6 0x2836253856a9413) (w 0x1d5c33e8a1b8e46 0x1eb431283890c7e 0x28b6515879d0f2a 0x1e72519c3ed135d))) (q (q (w 0x28e65158a378b8a 0x1a043b3871b1355 0xcc437486eb0cfe 0x285a4d5c3b10a4e) (w 0x19843d683a50712 0x1e5c18089ab0f5e 0x1e7c51c879304ae 0x28b45198423091a)) (q (w 0x10243ca8a090f16 0x28263d48595048a 0x28b61a78a370f25 0x1d9c38cc7470e31) (w 0x182c306898709c2 0x28224d5c5271356 0x1c2a504ca2b145a 0x28ae392870b8e8e)))) (q (q (q (w 0x1d9c374c7470dd1 0x28e639f8670945b 0x179a51dc00d0da6 0x28f62c085850572) (w 0x18fa51cca390e19 0x18fa51fc67d0eae 0x290e2b58a41923e 0x28f24abc9570dc9)) (q (w 0xc0418d4a45880a 0x28e651c8450948f 0xf72524c52709c1 0xc041984a4b8762) (w 0x293e4ac8648949b 0x7e40f983710799 0x19e633d8678879b 0x187233dc30f0205))) (q (q (w 0x1c8c2b24a518622 0x2956395871a94a7 0xec45264a578dd6 0x26064c086dc94b3) (w 0x18fa52dc91f0ad5 0x25d41ec4a5d8eaa 0x1592530c56514bf 0x260418e496992d2)) (q (w 0x298e2ed886c9303 0xf62532ca1d0c7d 0x29a618e8a6792f2 0x1592520ca410ac9) (w 0x29b64888a6b92ce 0xf72537c1ff01c5 0x9dc1314a7185ea 0x18d414d4a7385a2))))) (q (q (q (q (w 0x29de4aa863c94eb 0xcd253cc38907be 0xc042738a5794ae 0x17144584a7b829a) (w 0x29fe2e2882c94fb 0x243a540c5df0c79 0x17fc31e490f828e 0x2a1634186aa9507)) (q (w 0x12ac2b44a878322 0x19cc338800c9513 0x19ce35181908ce3 0x20ea545c4770b01) (w 0x6b40fa4a8d8b8a 0x2a462ed88a4951f 0x1b2a549c0390481 0x1bb2365c56b11fe))) (q (q (w 0x28ac21a46ed8d06 0x95414d48ff8ad6 0x1a0e34186e29457 0x9c2371ca3b0511) (w 0xbd403584ab0d96 0x23fa035c5c50efa 0x1b4c14446cb8952 0x1df61d286608da7)) (q (w 0xa6a386c70d08a1 0x19021cdc39d0736 0x176c50f48ff92aa 0x23c446a8661074a) (w 0x129c17a8834943f 0x1cd639b87349477 0x160a54ac51d0cc1 0x1d643514a978bc6)))) (q (q (q (w 0x16e44524a998dba 0x24a54ec8351537 0x3fc18b40938062 0x2854305898681ff) (w 0x2a7e34286e50ec2 0xcda550c5c5105d 0x182c3244aa3828a 0x246648c818e954b)) (q (w 0x19ae336866b0019 0x9c435387370d99 0x89c2c288d884e3 0x295c272466d8442) (w 0x1b360a683010d4f 0x29b252bc13b09cd 0x175c53a4a6d8a52 0x15943128a9494eb))) (q (q (w 0x1a043ab87290c7e 0xf7c37c86ff0cfa 0x19f428e8a52952b 0x1d1e3a386a494a7) (w 0x2aa60c58aa78df6 0xcda555c1050315 0x29ac5244aad875e 0x86c5394a6b8a4e)) (q (w 0x2abe1d2833694e7 0x2ac60c88a99063d 0x26261ef89890e29 0x2ace41b85c51141) (w 0x15aa55ac3010669 0x27c44504ab78e42 0x22ec41b85c51286 0x27c62c9805b07da)))))) (q (q (q (q (q (w 0x2a32495c92b031d 0x12642224a8d8b6e 0x2aee30085689573 0x2af633e86dd0639) (w 0xc0425389810ad1 0x27b24c0c10f070e 0x164c02d83ed0832 0x2afe1a2826293db)) (q (w 0x1b43ec8a6f0ee5 0x1a84375818f155a 0x1c5438d86850d02 0x183419a471b829a) (w 0x1b94560c4e514df 0x146c04986850e36 0x18542538329156e 0x121424688470cc2))) (q (q (w 0x5344d5845308ba 0x10241f688370856 0x211a38dc8350ac2 0x187433082ff1432) (w 0x11cc1c784610a06 0x26bc4e784db0f6e 0x9141f68423098e 0x26ae42085930b2a)) (q (w 0x73c53681f70fb1 0x1c6c24683a103a6 0xb644d588370856 0x20bc145829505b6) (w 0x27b41a2826314e6 0x91420488451082 0x16c4d18a090b2a 0x1c6e1a783ed0436)))) (q (q (q (w 0x7dc4d5c5c50fc5 0x27c40e981cf14da 0x10ac2468a090812 0x16120e9c05b07da) (w 0x199c31149f1880a 0xd3c0e983a09587 0xb6c14a828b0e36 0x74e14b89ed05b2)) (q (w 0x1392562c5c5115d 0x1c545604ac78c1a 0x26bc1d04ac98dca 0xa2c1f681d30846) (w 0x5f20e9c297052a 0x140c30e830f09da 0x136c278847308c2 0x108c31184c7139e))) (q (q (w 0x268c2c985950ac2 0xb641f6821b00b6 0x27da1d0c29704ba 0x74406f44ed8c2a) (w 0x884049806b01c6 0x146c31184ed0652 0x268c5048595048a 0x1c6c2b0834f0436)) (q (w 0x74c16882d905b6 0x1234242845d08a6 0x27b41f683a10856 0x63a035c05b052e) (w 0x7461ef8093954e 0x2afa0e9c06f031d 0x16c10d834f00d6 0xe860a68ac880d7))))) (q (q (q (q (w 0x13b631383b114c9 0x293238dc2f514f1 0x171442249f793b2 0x4ec28e84f0957f) (w 0x22ec5194acb8aca 0x2b3e2db8866959b 0x190c568c5610ccd 0xbdc5318a7895a7)) (q (w 0x7fc0108777148a 0x7ec0fc86250356 0x298e43988770cc2 0x1bfc34087290ad5) (w 0x298c1d283d915ab 0x129c43b83890276 0x28417d80e495af 0x17c036877703fe))) (q (q (w 0x1bec33f86a5031e 0xe941e183d90536 0xbdc0e846a590e6 0x7dc0ff877700da) (w 0x1a94531818101f2 0xfb448887dd15ae 0x21a443b83890812 0x298e05080e08d4b)) (q (w 0x1ddc3ee8a7503fe 0xb9417b85290cc2 0xf641ef8569074a 0x1c5434286f70e42) (w 0x21a443b83890d4a 0x182c31f46a5894e 0x1d5c56cc31d15af 0x1c8c56dc67d0dba)))) (q (q (q (w 0x43c56fc56b15bb 0x2a8412a86a50f76 0x10642468867094e 0x114c24884850846) (w 0x164c2ca805b0436 0x29a2352c8770712 0x187433082ff074a 0xf62570c4c90c66)) (q (w 0x198433e83a50df2 0x276c18e86250dba 0x1dda571c10f0712 0xb9424c809501be) (w 0x15ac0e2805f0196 0x1c8c35a819107be 0x19f434086a30df2 0x1b72572c7570eba))) (q (q (w 0xe2418e8ae314a6 0x1d3c3564a53821e 0x13ec04d81a90d1a 0x70401482f10946) (w 0x15ac2b28323038a 0x30c0ec819107be 0x1be439186df0d6a 0xb6c05f80c10d46)) (q (w 0x2b9433e867f0d02 0x18fc3ab875b0eba 0x294c30583050606 0x1eea05fc389021e) (w 0x21e435280bf1466 0x165402d887710e6 0x136a05fcad31412 0x160c0088123080e)))))))) (q (q (q (q (q (q (q (w 0x131c30e8273062e 0x16c10d83ed0856 0x14742c18a1e8183 0x10745668a7b04e6) (w 0x17442eb82630182 0x28cc14b829908b2 0x16c122821b0812 0x3061c485930b2a)) (q (w 0x1bdc34286e51499 0x19fe1c489f68533 0xe84340c4a71285 0x1a1433e87230ad6) (w 0x102431f87550eae 0x19fc1d286610c4a 0xe245048595048a 0x15840608667091a))) (q (q (w 0x282405f8ad300d6 0x2b243428ab68183 0x1f041d0c14d094e 0x102421184190f86) (w 0x2972346ca09048a 0x1824352cac90d0a 0x1ab620486cd029a 0x51427885590f61)) (q (w 0x11dc15f46df8276 0x84230839f014a 0x5c4319863514ea 0x1ec42ac84f10cc2) (w 0x1b7c19b83a5075e 0x9cc55b86850dca 0x129c539835504aa 0x1f0c20e84c70f82)))) (q (q (q (w 0x1f343e9868d0d5a 0x16c122821b07da 0x2fc569806b0b2a 0x29606083891412) (w 0x1c8c2638acb0669 0x1a1433e88c10dca 0x182436d86dd0d9a 0x43c52989db063a)) (q (w 0x9142048389014a 0x2fc1808ad30b2a 0x26e418e40a59412 0x4ec19a40c18d52) (w 0x1474372868d89e2 0x1f4455b89810d0a 0x131c4578a33094e 0xc04122841d0846))) (q (q (w 0x2ada356c8ed1412 0x28cc20c88af094e 0x1a1436d894f0fa2 0x22fc366814d1592) (w 0x102405288ed0d5a 0x29605f8a09048a 0x139c05fc9670ad1 0x1b7e2e288468d5b)) (q (w 0x1f8a4a1c6b30d45 0x102434084a714da 0x276c3068a6a8d03 0x106456249818c4e) (w 0x26e60528257108a 0x236437c8a2f1451 0x43c17a89e707be 0x28cc21587d1070e))))) (q (q (q (q (w 0x164c02d83ed1372 0x95c42288ed1412 0x100446c49b9814a 0x1b7419185bf0cda) (w 0x140c35184610cfa 0xe1c087861d0322 0x28cc03787d10672 0x107421184c7115e)) (q (w 0xfb447688451372 0x282405282570b26 0x14743128a408cdb 0xcf419c84f10c3a) (w 0xe240528593098e 0x141c2ae49b98cda 0x19ca2aec48d0c9e 0x11143ab805f0cfa))) (q (q (w 0x136c23781050c7e 0x19ce312861307ea 0x19cc23086330ccd 0x16c2b083ed0856) (w 0x2a72339c5d70712 0x189431f49f7951a 0x1f8c03787d8943f 0x28bc4888ab2945f)) (q (w 0x29142538a9c945f 0x28bc0b780210ad6 0x1c543518723031e 0x1d543ab86850cfa) (w 0x10241f6813b143e 0x1a02342c5d70712 0x72c0fc46818832 0x1c8c2b5868103f6)))) (q (q (q (w 0x146c31f87570cfa 0x124420c86850676 0x1574339845308ba 0x16c10d85610c4a) (w 0x282405282570b26 0x72e4dc866d0712 0x1584333833b0cc1 0x19f620c8a3a8ce7)) (q (w 0x1a0641b8527108d 0x1c8c1ef867d0ad5 0x19f633683890df2 0x1d5c31f86250ce5) (w 0x12342ca867d0eb2 0x19ce3368389014a 0x19f626583130c39 0x1a1609181ab0205))) (q (q (w 0x1ac3398a7f109d 0xf0c33046738832 0x213c1d088488e2b 0x19cc12b80a510a2) (w 0x1ac5048409048a 0xe8631184190846 0x15940828a870e59 0x13c4037851d139e)) (q (w 0x131c1a4833d105a 0x216c02d83ed0856 0x840828a068ce7 0x4ec0b886610316) (w 0xe943ed89630ab2 0x1bfc35583d911f2 0x1ca4396872b0e06 0x13b443084a70ad6)))))) (q (q (q (q (q (w 0x13742b0821b071e 0x212442f885b098e 0x216c51987b90ce6 0xfb421589d71372) (w 0x188c0358a090b2a 0x1902339c05b0742 0xfec42a85db071e 0x15ac02f8499088a)) (q (w 0x1d543508721031e 0x28cc56487b90ec6 0x214442f885b029a 0x102412280a51092) (w 0xe84311806b1412 0x2a52052c673083a 0x149c43086ab85ea 0x1cac37f89fe8eaf))) (q (q (w 0x26e62b289638e52 0x28cc3dc838f0eae 0x1654428885b105a 0xd2420e83a100d6) (w 0x1d5e33980a50676 0x273e3ae86e115b1 0x20a444e8a391241 0x1184570868111de)) (q (w 0x1474292844507ea 0x50427d84670932 0x7142b5856500be 0x1ca40c8818b0382) (w 0x273c39586a90d6a 0x102408789e91302 0x1ac2ca859307da 0x28240528349083a)))) (q (q (q (w 0x1d5c33983a10712 0x29ac35587d289f7 0x1edc3e1861d0982 0x102451984fb0396) (w 0xd2420e85950b26 0xe24052833b0672 0x1d5c33983a10c46 0x29ac35588f08397)) (q (w 0x22ec420861d0982 0x1d5c1c481cb0bae 0x10742ca85930812 0x29419d83390692) (w 0x19b442f40a58ce6 0x1ae0358623014a 0x296035835110bd 0x3720e5cad507b9))) (q (q (w 0xd2c03543a180fa 0x19b6266846089f7 0x22c2339c5c510cd 0xb6448446818dbe) (w 0x22bc1a98abe8d57 0x289235ac06b083a 0x211456283ed11da 0x146a36fc06b06a6)) (q (w 0x10ac394c45308ba 0x1d5e2b0805b07da 0x1d5c1a986ab04c5 0x23b42b0805b0436) (w 0x1aae03584fb0dbe 0x1aac21181971421 0x23b402d83ed0436 0x40430e419780d6))))) (q (q (q (q (w 0x15742a980ff036e 0x5543f781f903e2 0x1bdc3b18ac90276 0xb6c16c82f507be) (w 0x9141318845052a 0x21dc02d84090436 0x65c35a8353117e 0x23dc36f87d1070e)) (q (w 0x1ac2b0859315a6 0x188c27d80a50632 0x65e07981f2814b 0xc6a27dc3af1499) (w 0x176c31d455d94ce 0xfb42118a108d57 0xdd41b9861c8d6b 0x177c1c9863c8dbf))) (q (q (w 0xc041d78a168eaf 0x27c1d049218712 0x98c1e086608743 0xf0610d82950c6a) (w 0xf7a38ac6350e29 0x24243f1498185e6 0xa5c16c87d90b8a 0x16c10d835304c6)) (q (w 0x275e195806b0ac2 0x1a924f4c1fd0a35 0x27a40fc46a58276 0x2424352842b08a6) (w 0x1894319892113ae 0xa5c16d82d90cc2 0x86c122835304c6 0x165402d83ed0812)))) (q (q (q (w 0xe24568806b0ac2 0x19ca312c32b014a 0x98c41782d91212 0x18941a5835310e6) (w 0x1ac2b0805b0436 0xbd416c8a948c4b 0xd2c1a9883704c6 0x165402d821b0c4a)) (q (w 0x2941c48ad100d6 0x98c14b8908814b 0x158410d834b06a6 0x12342158ad10caa) (w 0x1ac02d83ed014a 0x27e40ca8660814b 0x98c14b82d90d6a 0x86c263834b06a6))) (q (q (w 0x15842ca805b07da 0x2b44052842300d6 0x24242e2884e814b 0x98c16c885b0ac2) (w 0xd2c1a8835312b6 0x1ac02d861f0436 0xa3c1d1406b814a 0x1ac31140a5873e)) (q (w 0x176c2c188c280d7 0x1d8c3aa863d0bb2 0x214c0a683891592 0x6563d0886b1166) (w 0xe7e1ee869d066d 0x161401885e30481 0x12cc1fb84450b02 0xe8c1fd8a3c8747))))))) (q (q (q (q (q (q (w 0x211c2dc88db0d02 0xc6447885930436 0x1f4a1d1c06b119e 0x1b6c18e810f135e) (w 0x53419a86e50ec6 0x91420e84191182 0x23dc1c488f107da 0xe8c12b88790602)) (q (w 0x195628a87d28c4b 0xe2418e8673821e 0xc0403588cf11ee 0x1a061d1825710f2) (w 0x24c4211866d09e1 0x4ec0a687f11182 0x1d64373833509f6 0xfb412286810dba))) (q (q (w 0xc0403588cf11e2 0x19b61d1825710f2 0x1fc4352c5471415 0x1b9c19a84fb0276) (w 0x114c36e842b0eb2 0xc04312866d0d02 0x9141d1825710f2 0x1ac467805b07da)) (q (w 0x189623a85828747 0xc6c110866d8b0a 0xf7c37c87590dba 0x21e418088f70712) (w 0xd4c42382f50696 0x28f454985828d03 0x236c34086b58bce 0x98c423828b0b72)))) (q (q (q (w 0x16c10d834b06a6 0xe8c3d7831911e2 0x27b453e43a38b26 0x21841a7884711e2) (w 0x21422243a38746 0x160412084710d03 0xf5a372c3f70b0a 0x284c3f383af0532)) (q (w 0x1ad422986e50856 0x214c1c485b91186 0x16c1f6821b048a 0xbd413388cd1192) (w 0x98c14582d906a2 0x16c10d834b10d6 0x1ac13385950b26 0xa6631183a30cc6))) (q (q (w 0x106435ac5c51145 0x1ac31183a30cc6 0x16041fb842a8dcb 0x18cc23085e309e2) (w 0xf04330829b0c26 0x164c02d83ed0436 0xe8c33188c90b2a 0x1b94133806b0c46)) (q (w 0xc422243c184ba 0x160423885e30482 0x154c23083f70b0a 0x22cc21581470fce) (w 0x164c02d83ed0436 0xa643d082671192 0x16e446183c10dca 0x1ac31183a30cc6))))) (q (q (q (q (w 0xce430e49098276 0xf04327890909d6 0x16e4461813b0b26 0x1ac31183a30cc6) (w 0x1f1219dc3450676 0x1ac464810f1466 0x13ae55483de8783 0xbd446683890782)) (q (w 0xe8c33182990f42 0xcec372806b0c46 0x193e4f6842a8677 0x198c19d834510a5) (w 0xcee03586230746 0xd52484c5b91185 0xcec14c89218632 0xfb4327429984ce))) (q (q (w 0x214c37288c900b6 0x188c1d186630532 0x131c26d429980d6 0xa6420e86b48677) (w 0x1ac31183a30cc6 0x193e1c783de8533 0x198c14c861f1399 0x1b9603586230746)) (q (w 0xc6c30482210329 0x214c1c483010d9a 0x53456487630db6 0xd3c43588b30f42) (w 0x164c20482450dca 0xa6441c8257119a 0x1ac31183a30cc6 0xa641a78838832b)))) (q (q (q (w 0x1ac31183a30cc6 0x1f9c09d895e8b27 0x21ac26388f90316 0x1d6437c86a30cc6) (w 0xc041e0831d0dba 0x23342c988530712 0xa6441c825710d6 0xe8c33181950846)) (q (w 0x1e820cac06b0c46 0x1ac30f8195139a 0xa6431183a30cc6 0x14e41db8648832b) (w 0x2f605e81f68533 0x26821d1c5eb0c89 0x166a0d3c1a5034e 0x17cc14d43c18aee))) (q (q (w 0x1b762a184ee8b27 0x1b96266853d09dd 0x13ca3b1c4cf09e5 0x123c2fd4931898e) (w 0x268e1f689a292bf 0x1d824d7c5770b31 0x7740e0476192d6 0x2ac05686e292d7)) (q (w 0x78c0f381a50346 0x2b62ed863c8157 0xb8a4e6c03309b5 0x277c3a249d7816a) (w 0x1d024efc63f0e8b 0x6b41bb49ed922a 0x281e2f4859693f3 0x7e2504c0530b35)))))) (q (q (q (q (q (w 0x4bc26d4a118a3a 0x3250bc4c71427 0x2d40fc46798cf2 0x28be05880e2944b) (w 0x26fa49fc3b7127d 0x270432543c7878e 0x28ce2108442937f 0x13a251cc54509e1)) (q (w 0x1c023b4c76914aa 0x2dc24b47018e06 0x60c00b817e9477 0x60e2d688e082ff) (w 0x160a529c5770b2d 0x23fc1ed4a55856a 0x1c0c35d43db8bb6 0x24f649e89028d77))) (q (q (w 0xf7214cc6270531 0x1f0252ec6211396 0x270a533c8af071e 0x28f2535c299076e) (w 0xf0c32e4a6d8a26 0x2492539ca750536 0x87418b4925892a 0x175e2eb8638862f)) (q (w 0x17e2217c3ed085d 0xfb421645f98ba6 0x15e61f88578885b 0x101a215c3ed0855) (w 0x86c131440787d6 0x99610d826484c7 0x17922fdc5d30bf5 0x17442f345e58ba2)))) (q (q (q (w 0x90e10c82428bcf 0x3fa120c2190481 0x174c4af40ff86e6 0x94e109825286e7) (w 0x17ba20ac3e50829 0x84411645ef8b96 0x18e60bb8984845b 0x2ab21d0c2090741)) (q (w 0x6c059495f82aa 0x261618089928167 0x3233bc6770019 0x19d4006466f8cde) (w 0x19d63678288801b 0xa22367c6d10511 0x1bbc1b542898daa 0x1b46387845086d7))) (q (q (w 0x11aa228c71108a1 0x1cf4307446b8e26 0x1b563a986308c1f 0xdaa318c74d0c61) (w 0x1d64307436b8eb2 0x1a4e39b86928c1f 0x1aa2235c73708d5 0x1cac35c46a98e56)) (q (w 0x1ade38186b68d73 0x18c233ac74f0ce9 0x1d4433746318e9e 0x1b3e3a886ce8cdf) (w 0x1afa34bc73f0d2d 0x1cfc36346bf8e7e 0x1bbe39f87048d8f 0xa22006c7330019))))) (q (q (q (q (w 0x1c7c34442898e66 0x1a3e38f868e8d13 0x1ac234dc71f0d35 0x1c7c38346b18e3e) (w 0x19de38f86768e07 0x1b0a368c71f0da1 0x1bd434546c38dea 0x116e22d80208d17)) (q (w 0x821f7c3ef0041 0x200401043eb87d6 0x1c1644980208deb 0x821f0c3e10041) (w 0xfc401043ed87da 0x115622a802087e3 0x8222fc45f0041 0x222401047079066))) (q (q (w 0x1c4643e80208e1f 0x82389c89b0041 0x2204010471f913e 0x1cce43280208e57) (w 0x8239bc88d0041 0x2214010473d8f36 0x1d3642680208e7f 0x823a7c77b0041)) (q (w 0x7c23040218f7e 0x1d464028460803f 0x118200ac01508c1 0x207c3a8401b8036) (w 0x15e610f857888c3 0x1bd207fc21d01fd 0x2074382420f841e 0xf8640183e08deb)))) (q (q (q (w 0x1c1a1f8c21f07e1 0x205438747058fea 0x1c3e40487108e0f 0x1c7a388c8270e25) (w 0x203439547139056 0x1cae3fe87328e3f 0x1cf2399c8190e6d 0x204439f47378f22)) (q (w 0x1cfe3fc874c8e7b 0x823a6c7710e9d 0x3c05940218f6a 0x19042ec85868167) (w 0xf523a7c4db0c2e 0xf561d789370d3a 0x1d461c383890fa1 0x1b8e18283030dc5))) (q (q (w 0x225a3a9c3fb0889 0x23a400a801b003e 0xebc0aa83328eb3 0x1dac37683328ee3) (w 0x14fc2a4801a8ef7 0x47c09687048f37 0x131420786708f6b 0x21e23dfc4e309ce)) (q (w 0x1dc2400c3b7075e 0x16d442a48058602 0x207e2da88da903b 0x2292415c5b510d9) (w 0x2362419c5b50b82 0xe3c3dc484d8b6a 0xebc43348658712 0x16ec457487d8fc6))))))))) (q (q (q (q (q (q (q (q (w 0xe1c1ea488191b2 0x22164e5862087ab 0x1cfa444c38f11f2 0x23e20afc16902be) (w 0x95c2cc4169870e 0x224e4e2831a911b 0x114244dc13f0ce1 0x13ca44fc49d0946)) (q (w 0xc344fc49938c26 0x133c0b881029397 0x4840d5830f13f3 0x2a1e184833294f7) (w 0x16e446b4a8d827e 0x159254ac5c31527 0x153c3ac4a9d8a42 0x2ade30683329553))) (q (q (w 0xe661cc82890de1 0x13ba378c00d0d31 0x4dc1f04abf8ab2 0x106c21e4ac9824a) (w 0x2b3620b89129597 0x2b4e2ab85510eb1 0xcc256cc1070ced 0x92419a4ae18c16)) (q (w 0x5400d871295c7 0x2040724ae591e2 0x1d45174ae7813e 0x2ba605080da945f) (w 0x226a575c4a30ad5 0x854346489b8292 0x1872346c4c70426 0x5ec3894aed861e)))) (q (q (q (w 0x2bc60a2833295df 0x78a579c1771305 0x24ec4964af58d76 0x1cb439086ed125b) (w 0x173c31e88ea95ef 0x189c0564af98b92 0x2bf62e7863a95f7 0x183a57fc1771375)) (q (w 0x155c27a4b01860e 0x2c16315863e9607 0xff422243838706 0x2b9c5178896960f) (w 0xb1416486469613 0xca4185835a8593 0x2c360bc84f29617 0xb141618ae10591))) (q (q (w 0x2c3e20e84ee95c3 0x282a4ebc3c513ad 0xb0c19b4b1182f2 0x172457e4b13858a) (w 0x2c56150864095fb 0x462582c37f1609 0x2a143a546f18de2 0x23dc2ac87ee962f)) (q (w 0xb1416381e69633 0x2c7620e85969637 0xfaa58fc3ab07b1 0xea41ec4b218072) (w 0x6c3834b2386fe 0x2c52592c015003e 0x19a432e4b15854a 0x2ca6263897c964f))))) (q (q (q (q (w 0x191a590c2191641 0x11cc28d462f8c5e 0x2740664b2b89b6 0x3360bb8706813b) (w 0x110a596c01f07d9 0xdfc58f4b2f8932 0xb9c17686d6963f 0x5400d871e85db)) (q (w 0x192238fc8bb003e 0x7fc58446499276 0x2c2658887ec9177 0x19821dec6f30779) (w 0x5ec2794b318c22 0x1c041ec4b33883e 0x1d1c37d83d8966b 0x2ce65538190966f))) (q (q (w 0x2ba4dfc9bf07b9 0x245c4964b3b8d22 0x246648c8336925b 0x110a59ec4c7161d) (w 0x11cc2034b3f883a 0x440928b4189b6 0x287650e89ea9687 0x2c825a2c6271481)) (q (w 0x542034b478036 0x29961c78a649693 0x1b4253bca7707b1 0x2b92290c52b0a42) (w 0x1f8a295c8f1003e 0x1592572c8b10ab2 0x15643ef4b4b92ea 0x1aa40c44b4d913a)))) (q (q (q (w 0x171454d4b4f8dd6 0x2d4624284b89537 0x15a2252c4a50ad5 0x166a5a9c1911202) (w 0x825aac4f70c2e 0x1ec25abc135026e 0x2d6609a8b5702ee 0x2cb620b841f1659)) (q (w 0x29925adc5b90fd1 0xcca5aec6270762 0x182c5afc6f7122e 0x21b25b1c3d916c3) (w 0x19442ce4b658b72 0x23425b3c41d167a 0x92c5b38b698b72 0x1bdc48b8337048a))) (q (q (w 0x5141d782f507ba 0x24b25b5c34516ca 0x236a5b6c3af0a5e 0xf7437b8b6d0b72) (w 0x2d940a283af05ea 0x2a6c5ad834516d6 0x131c4a54b5b952a 0xfe61fc844496cb)) (q (w 0x16e43834b6b896a 0x2db65058b6502e2 0xe342ef88ff07bd 0x156431c8b6c96df) (w 0x13ba5b6cb5b1536 0x2cb25b8c4170aae 0x282c279850907ea 0x4940b8810309b6)))))) (q (q (q (q (q (w 0x2dce5b284c7061e 0x2d945b98aff0e55 0x1ff63fe8873098e 0x2a6a5bac0750885) (w 0x2d6c54a83450ffa 0xfd423083ea8ffb 0x15440b88b5909b6 0x2d940ec84ef09e6)) (q (w 0x2d5a5acc4c716e2 0x14442304b57824a 0x2dca5bbc02107da 0x1f3600e8a7b0f9a) (w 0x2d5c26d83f516ed 0x131c5b88b6516b2 0x2d7438847cd8f9a 0x116428d4b578e26))) (q (q (w 0x40c5b98a0b0a12 0x74187812502e2 0x6ec5b2856116ae 0x11662638aff0f9a) (w 0x98a3e6c3b11259 0x24b62cd859705ba 0x1ff2040c08116d5 0x2a6c5ad8b6d08b2)) (q (w 0x110c4da84ba88b3 0x2bfe2ea85788ffb 0x2d5e22180330875 0xec43e686f707b9) (w 0x2d6e09284da96b3 0x10f25b5c2df0bf1 0x11643114b6d809e 0x140c2eb4b73952a)))) (q (q (q (w 0x2de626783ee96ef 0x25662b289590c89 0x22d25bdc3b7137d 0x2dfe5b98b7d8b72) (w 0x17ea5c0c1450fc9 0xd044364b838912 0xe341ef4b859076 0x5141d78332970f)) (q (w 0x2e2e12c827e9713 0xebc47c8b6114c9 0xebc0f34b61828a 0x93c1984b8d828a) (w 0x94419a424f875a 0x1b5c36986771136 0x2e464ce8564971f 0x15a2177c2ef07bd))) (q (q (w 0x153c277452d8a5a 0x2ab60a28aac9727 0x165c5cac1950b31 0x18f25ccc643172f) (w 0x541f64b9b8712 0x136c289850d01e2 0x3e40dc4b9d80b2 0x2e7e4b987488373)) (q (w 0x1d92121c3fb0485 0xa541e84ba18c1e 0x75405343cf879e 0x38c159803508f2) (w 0x58c382403581ba 0x17642c443d182ba 0x28260288a089747 0x138a5d2c91f0acd))))) (q (q (q (q (w 0x20ea4b3c56512ce 0x28fc3b24ba78b6a 0xe544818ba98c4e 0x2eb603c83ee9757) (w 0x10b25d7c52912cd 0x2ec627984f1091a 0x259a5d9c5eb0c95 0x90a5daca410c12)) (q (w 0x296c320424387fa 0x16625dbc4ab14b7 0x160a5dcc59700d6 0x15dc2c04bbb8aee) (w 0x5bc0ba8704977b 0x4dc0928704977f 0x2f0e13083c09783 0x15925e2c5590fb1))) (q (q (w 0x15dc5dc4a4f949e 0x2f2620e843a978f 0x2f2e28f84c312cd 0x2f36506891f0c81) (w 0x2c541ef4bcf8bba 0x251a5e8c38d162b 0x144c00d84ad16da 0x251e20f850d09b2)) (q (w 0x18825e9c14d09c9 0xf945eacbd313da 0x16d44434bd787ce 0x2f6e48b874097b3) (w 0xc045eec3330c42 0x2f862bb861c97bf 0x1dac35d83bb03c5 0x20c25f1c91b0a5e)))) (q (q (q (w 0x2f961a7818f00de 0x24ba5f3c0f307c1 0x191a5f4c5270762 0x1d943aa83d71506) (w 0xe24307873b0df2 0x189c1f483e70602 0x14e43b44a838762 0xf9c1f281550532)) (q (w 0x197c17081f88533 0x2f9e0968be68ed3 0x18825f5c5bb10f5 0xfec43d4bed8e82) (w 0x1ef25f8c88717df 0x2fce180831d070e 0xe9c14f82890da9 0xc6c1ef83ad0762))) (q (q (w 0x223c3ff838707b2 0xc043418701089e 0x27264e4862097eb 0x2cea5fbc5c110f5) (w 0x7841c686cf018a 0xf645918b13031e 0x1c043768a850d76 0x11343108a5d0e96)) (q (w 0xebc004888f0ffe 0xf944a240c5828a 0x32451341e187ce 0x15ac0e18bd107be) (w 0x1444787ff071e 0x22c3bc40c98892 0x12ac0cf887b128b 0x1d244b9856b0b82))))))) (q (q (q (q (q (q (w 0x1f40cf4a278c42 0x1ef40fe8a269677 0x25cc272813b0192 0x1c0435b891d122a) (w 0x1d2c3a187410e92 0x6841f383e50c42 0x289e5f383a7075a 0x45c04b838b0379)) (q (w 0x18c436a86950512 0x1394196860f17ea 0x1d0c3a086b7122a 0xf9c1f286210e96) (w 0x2c002888f0ffe 0xec41d6844f07d2 0x10642cb4097874e 0x289c44c41bd8be2))) (q (q (w 0x26c08b81be889f 0xbb4179868f0d36 0x2c002888f0ffe 0xd3441840058892) (w 0xf62002c005022f 0xbd408b41bf8712 0x1c040df884b14ba 0x113c44c86210e96)) (q (w 0x2bd438e411790c6 0xbb60f0852902aa 0x68408b87df075e 0xdf43de411790c6) (w 0x37c07186cf0392 0x1de405780890d22 0x25cc2b48499018e 0x1ffc22686210e92)))) (q (q (q (w 0xa841728009111e 0x79416380a907b2 0x1c041ee81a10d76 0x9ac19840a9875e) (w 0x2bc34886cf060e 0xb1c054883105e6 0xf641ee81e50542 0x113438086ed0d76)) (q (w 0x684004888f0ffe 0x1d2c31040a9875e 0x2c9a054c0a9015f 0x13c40dc837506e2) (w 0x14bc44e861f098e 0x220c3ef80a90a3a 0x56c34f86d28153 0x223c3ff8bdf06f6))) (q (q (w 0xe62005c00b0012 0x68444787ff000a 0x2b84005884b0d6e 0xa843a0893b0dda) (w 0x1d2c38083d914ba 0x2c02002c1850c42 0x31e1f483e706ca 0x29ec17f8b210651)) (q (w 0x263c3de860f142e 0x2c1c786271096 0xfa41f38ae1000a 0x1bb40ec887f030a) (w 0xa841bc87411276 0x1c041ec80c714ba 0x1631087430e96 0x2274005c4c71271))))) (q (q (q (q (w 0x1643f8005018f 0x31a0adc1271675 0x21fc05480050762 0x14144318883022e) (w 0x82c10281b4800b 0x31e17b83dc8153 0x45e1f383e509c9 0xf820dcc5c71061)) (q (w 0xd5a0e4c01f002a 0x185c2c38239047e 0x101414784db0bce 0x79628283e1036e) (w 0x136c135c3fb17ed 0x221c0f28101058f 0x187c28985150b6a 0x20c2002cbe7000a))) (q (q (w 0x1d2431041e58b7a 0xdd615c824086cb 0x11021ccc3fb09b5 0x7ac0be4449883a) (w 0x222c59e897d01f2 0x142dd85a310f6 0x7ae5eb887f098e 0xf82226c5a91115)) (q (w 0xc72227c0f30266 0x1e64180810f1352 0xf822ddc7bd071e 0x28e426d80f9080a) (w 0x227406484c71106 0xf641d683b1074e 0x1c0435b891d12e6 0x18843a587430e92)))) (q (q (q (w 0xe3c2dd884b1592 0x2f5c43f81a10f7a 0x18644f840c98f32 0xf8411f81cf0652) (w 0x68406287df0356 0xf822ddc0c90f32 0x3242dd80f30262 0x8845d1864081e7)) (q (w 0x24741f0831b080a 0x1d2c3a181ab0d06 0xe2406286210fbe 0x324079884b0602) (w 0x221a064c7990342 0x143cc80c903d6 0x28a2002c89910c6 0x3ce11b80c98aee))) (q (q (w 0x7020f5c3fb0b11 0x43c18e86e11332 0x18c62df88308b77 0xd4c418469186a6) (w 0x221c348887a8d3f 0x13ca348c40507fa 0x27f236ac4f1091a 0xd3c41847ff8406)) (q (w 0x27f61808af09273 0x13a438e86ed126d 0xc041ca85ba89d3 0x289e23984da8b77) (w 0x20c253dc4c71655 0xff401d823504da 0x21ec595810107de 0x63c02f880317ca)))))) (q (q (q (q (q (w 0x70c04a814d150a 0xf9c5e9871d0d6e 0x2b2453d887f07ca 0x22640d085bb1096) (w 0x2b5c35342358f7a 0x1c5c48e814d046a 0x21fc1f283e717a6 0x16ec4258ac914f6)) (q (w 0xe3c0d088990f7a 0x1de211ac7bd1132 0x21403e887b0d96 0x16ee1f183e500be) (w 0x221c52284051515 0xd4c41888910b72 0x185c08083ef0d97 0x8d43cc8be71656))) (q (q (w 0x1b2c1f042359006 0x1b2e30b8005112a 0x2254365869109b5 0x1a461f0844f000a) (w 0x1b84365c9731419 0x29ee48e89dc8e2f 0xe24545ca0d0e46 0x212c1a7863095af)) (q (w 0x2264202888715ae 0x113c26d83fd10f6 0x22544318505046a 0x18c644183e1000a) (w 0x2b8611082e504fd 0x1b3418d83df048a 0x212c366c3010712 0x1c04037883117ca)))) (q (q (q (w 0x2a140c7805f0d06 0xf941f38bd30e3a 0x2ae42b54af1829a 0x17c578887b07fa) (w 0x24545428721031e 0x21fc0a68bd30e3a 0xf9c1f28631098e 0x1a443cc83e11132)) (q (w 0x14140028895046a 0x244a318c88310c6 0x1c0436646918846 0x2a140c7805f0d06) (w 0xf941f38bd30e3a 0x244e42586cd829a 0x21fa55cc55509e1 0x2f8c44e8ab9175e))) (q (q (w 0x21fa57ac3e7028a 0x2874176889d1572 0x3e40d083af0712 0x2bd43cc42ed8202) (w 0x7c176884b06a2 0x3e40d587df144e 0x8d422786310202 0x14140d088631122)) (q (w 0x220c44c8005112a 0x8d65af83d88203 0x261a176c41d1369 0x16e4418444f8c4e) (w 0xebc0aa84e88c63 0x15342a287df10fe 0x13a628e83e707ca 0x22743138ba1089d))))) (q (q (q (q (w 0xfa41f3851d09d2 0xeec4fe44e98602 0x15dc1fd8a6c93fb 0x1714445888710f6) (w 0xd3c41885ad0b72 0x1444a81011122 0x29b4541884a94db 0x188a536c89910c6)) (q (w 0x29b444e8af58cc6 0x1600288950202 0x13c2080c4c709dd 0x13d2536c4ef00b2) (w 0x2c060bb8425884a 0x1baa59dc4c714d9 0xebc0f18ba18d72 0x20c25c4c1451712))) (q (q (w 0x1ec2204ba38b5a 0x21ec443841f07f6 0x6141aa85ab0b42 0x2f8e1a78ba2975f) (w 0xd4c5d14baf975e 0x145d78be58f32 0x97c24985fa975f 0x6a5f3c59b0b2e)) (q (w 0x1ec22189b5090e 0x16e42db883110f6 0x14245f38577110e 0x29b25f3c4291122) (w 0x19443114bf58c2e 0x16745fa8be717f3 0x2e0a5f3c4290b36 0x165c31184f50ca2)))) (q (q (q (w 0x221c43d85770886 0x96441885b90b8a 0x2f9c02b825f00a2 0x133400d4be78852) (w 0x26d427984f5090e 0x2fd602880570886 0x222a5fdc17709ed 0x2ebe0028baf17ce)) (q (w 0x18c25f3c05709e5 0xd3c489463186a6 0x18c43cc85b91062 0x2592489c899110e) (w 0x2824578887b0842 0x178c12049658aee 0x10042c0858517fb 0x3fc30e850b0036))) (q (q (w 0x25943cc835306a2 0x15dc5e385f10c9a 0x3c43188911226 0x220c5d7887f000a) (w 0x142e311889915ea 0x221a4b2c5c51061 0x2e0c2214bff8b72 0x28242cb825f1803)) (q (w 0x20c45ff85770782 0x2592601c421069e 0x300c43d8965869e 0x227444c8a831096) (w 0x142e00288630a16 0x7e2601c6111731 0x301600b80a902c6 0x1972603c06d031d)))))))) (q (q (q (q (q (q (q (w 0x160232dc65b16d6 0x1b343cc4b6b87f6 0x149c22746cd9096 0xd4c1a786cc9813) (w 0xc72605c8990d9b 0x4143a74c0d8602 0x303e18d831d0442 0x142c4458c0b1745)) (q (w 0x142e4318baf10fe 0xf7c52e838f012d 0x18843a5870117ae 0x7f43bc87bd05ee) (w 0x7843ef819f0ffe 0x1d0448a81170276 0x25e5eb87990c42 0x4bc0958bf31095))) (q (q (w 0x2f5c3cc8097020a 0x684310874b0d06 0x218c285889517ee 0x5344958bd2812f) (w 0x25c02f80790f32 0x141f383e517ee 0x25e431850b112a 0x2bcc44e852f0fbd)) (q (w 0x159400d851d159a 0x131c4488a270a0a 0x14310874912e6 0x62c082809710fe) (w 0x1e642858895150a 0x2bc285889517ee 0x10ea057c50b112a 0x2bcc3ef492b87ea)))) (q (q (q (w 0x2ebe481891b0a3a 0x183a5eec60b17b9 0x22643138baf065a 0x24ec3a183e907ce) (w 0x170443d86210e82 0xcb45a68a0a865b 0x1e6405781450276 0x142c44a809710fe)) (q (w 0x222a057c00510c6 0x107c214887b0b5e 0x2bc0b584c709e6 0x2254002809710fe) (w 0x108422040978a16 0x15dc12c859a815f 0x6d21f4c421065b 0xcca284c5090a8e))) (q (q (w 0xe622d7c1e31742 0x151c59d460f820a 0xcb6214832c969b 0x21fc0628b4d0fbd) (w 0x212a062c1a117ae 0x13d427485090252 0x5c0b5841f033e 0x26d43cd412980f2)) (q (w 0x58c3ef8299113a 0xa6603c889100b2 0x212c14c812f033d 0x6a14cc07909d2) (w 0x301402a80bb136a 0x4ac0da81b706e2 0x21fc14c80791122 0x1e6400b80a90252))))) (q (q (q (q (w 0x14540da4129818a 0x1e4094819f02c6 0x226406287990152 0x220c2828017112a) (w 0x218c002850b012e 0x18844f681168253 0x6d609d816b10fe 0x4ac42588651819)) (q (w 0x1a0c0cf8105025e 0x6e214cc6210e96 0x2a40da829900ee 0x21ec0628799002e) (w 0x225444c85050252 0x220c43180050a16 0x1aa41b24005812e 0x254c4c34097831e))) (q (q (w 0x133c08140a98c4e 0x3160b0811d061e 0x40e3ef88890f79 0xf7a094c01b0391) (w 0x224409441b5910a 0x6e60b584248253 0xfec09484ad1595 0x72603c850d0a26)) (q (w 0x161c14cc2bd0bcd 0x132c1f7823f0076 0xfec0978a130c2e 0xd960e488030a26) (w 0x474212c4cb0731 0x7241b2808507c2 0x7262bb8584823b 0x2b244a38bd510fd)))) (q (q (q (w 0xd961f3889107ca 0xe6428986171479 0x4743cc83fb06ca 0x2fdc5ec88631122) (w 0xd961d883d6823b 0x13a624384890cbd 0x8845ec826b0e9d 0xe5418e831b020a)) (q (w 0x1d0c341891d1132 0x14543de86210e96 0x47442588630602 0x22745418898823b) (w 0xe34540426b8cc6 0xc041d883328a13 0x22522c3c14d0a17 0x179a3cdc11d0c46))) (q (q (w 0x25945f748038576 0x2ffc4488577147a 0x2f8c445834f1062 0x218c289826b1096) (w 0x47608e88950f36 0x199a135c4cd14d9 0x11dc51e479b8c86 0x22441fd8bbd110b)) (q (w 0x222643189130aee 0x1a7a44ec3890635 0x21ec57887990b8a 0x1a7e44c88631112) (w 0x226443186cd1745 0x244e2d5887a8d9b 0x1b3636688891115 0x21ec2d5869f1115)))))) (q (q (q (q (q (w 0x1ac570469f8d9a 0xe2427783df0636 0x2f1c42586510602 0x20c44458887069e) (w 0x17142d585b700be 0x1c04341870b086a 0x131c506872d0e4a 0x199c43183e307ca)) (q (w 0x1a7c43f887b0c46 0x2b7a035c11d1106 0xe242638399020a 0x1a7c43f811d1106) (w 0x153c09443e380d6 0x2b242c48a6d08ee 0xfec5668399064e 0xf8c4254435898e))) (q (q (w 0x1a7c43f8667086a 0x1ae311811d00d6 0x221c2ed838914b5 0xf8e08e888300d6) (w 0xf8c42584591271 0x1ac44386310f32 0x21fc311811d1106 0x10d45b9406b8d3e)) (q (w 0xd3c1a888310f32 0x21ec34f887f0cce 0x474441806b094e 0x3ec50543e38c46) (w 0xf84281854f0c3a 0xff420f81290af2 0x110c56683f507f6 0xd5404684c7088a)))) (q (q (q (w 0x1de424c8891030a 0x1a7c43f86670956 0x220c03584a710f6 0x2f941f18623023a) (w 0x15dc5b941299116 0x20c43cc8355125a 0x110c046808b00ea 0x1de443d8129083a)) (q (w 0x1ac24c84ab094e 0x1a7c43f811d1106 0x4a6267897c80d7 0x10744968bf50b35) (w 0x1ae035889887c7 0x15aa21ac57707c5 0xe6408281911406 0xfec2638a8512e6))) (q (q (w 0x188443f874b0e92 0x218c2e0887b17ae 0x1ac44a811d1106 0x1166035889517b2) (w 0x15e603585b51129 0x110a318c3fb0875 0x5841f0469f8832 0x4b450246cd82d6)) (q (w 0x1c2e26384f10d9a 0x1de2444c3a5037d 0x7d4101856b0956 0x45c3ef813b1112) (w 0x1474385887f03c2 0x1e6408e8883000a 0x24543a5870108b2 0x18843a489730e82))))) (q (q (q (q (w 0x1c2e431806b112a 0x126425589450889 0x21ec1fd870b0ac6 0x220c2bc88870b82) (w 0x25cc22c8799023a 0x225444c86210e92 0xb1c44a457980d6 0x1e64263812f00d6)) (q (w 0x159444142c788b2 0x1e40cf470b823a 0x2226366840707c2 0x221c4448b6517d5) (w 0x3140358895058e 0x131c5138a17000a 0xb1e22c8799025e 0x218c10482030205))) (q (q (w 0x1ac44a84590f32 0x1b344c183e08207 0x1de4254887b1296 0x314163856b0206) (w 0x4744418005098e 0x1c2c28e84590f32 0x2254310874912e6 0xbdc1ef40c580d6)) (q (w 0x1ef4254c38f058f 0x1e6408181fd0ef2 0x1f7c3a5870108b2 0x18843a0891503c2) (w 0x40e431806b112a 0x16ec1f084cb0cf5 0x40c0f9819f009a 0x78408b87df0276)))) (q (q (q (w 0x220c00280c510fe 0x11643cc812f023a 0x1d244b9870b0a3a 0x22543108741122a) (w 0x15e4425886300d6 0x14a42b240059132 0x31621684ee80d7 0x2254220841d0899)) (q (w 0xe62081c0050696 0x1e41f084cf033a 0x133427841038206 0xd1c2d88830822f) (w 0x214220841d1116 0xd2c44a8103000a 0x5b45054103800a 0x171c1a38830823b))) (q (q (w 0x141a58895000a 0x1602081c10310f6 0x78630b858506ea 0x21403c842507c1) (w 0x20c40ce85c710f6 0x141a58895068e 0x15dc2d8888a833b 0x1a0c19182210b0a)) (q (w 0x1ef431083870e96 0x20c426d812b020a 0x212c1a58895068e 0x19021bac0050686) (w 0x113628a88990ea2 0x220c29489e90fbd 0x138409d819f089a 0x1d0448e891509ca))))))) (q (q (q (q (q (w 0x176423b86210e86 0x13240f08581025a 0x22540ce83750c2e 0xd0c1a583471096) (w 0x21fc00283e707ca 0x47c21241038206 0xd1c0f28894833b 0x40c44380050696)) (q (w 0x79604784448207 0xf5a1bac4570abd 0xbfc18e43e785ca 0x16f42e38bf0889b) (w 0xd2c1a388951062 0xcfa081c103000a 0x24cc19a44598792 0x15e61e189ca89c3))) (q (q (w 0x13d4278842916f1 0x1b3601c82408b77 0x28ea385c57712d9 0x189c4ac4779895e) (w 0x6c00f873690c7 0x19ea3d4c7a9002a 0x65a443c4cb024a 0xdc40db419781e2)) (q (w 0x12b4259801a836f 0x534499833286e3 0xc72444c915122e 0x13345c946e38dc6) (w 0x24e60b189ac899b 0x18fa0dbc1b703e5 0x9fa4a2c627072a 0x251e03f823105f6)))) (q (q (q (w 0x1afc0ab8ae30459 0x254e36b86d30cee 0xe4c18d82a90c81 0x1392154c91d136e) (w 0x1bb448a83350096 0x25660ab874b0e82 0x25961a785b90fe5 0x227610882151139)) (q (w 0x83a4c1c38f1481 0x2cdc0c549cb81e2 0x27b658b819093d3 0xf024d7c25d135d) (w 0x5b45944a03883a 0x25fe4bf84e2940b 0x5400d801f041d 0x205c0798812841f))) (q (q (w 0x17042d485b5100e 0x3ce41085c30fe6 0xe6251dc14d0669 0x18844104a81898e) (w 0x18742c784f69593 0x2b862bb8b1c95bf 0x2eea578c34f0fe5 0x155c1074b1d8bb2)) (q (w 0x221259bc81b0aa2 0xfec40b8bbd0aee 0x25943f988130b5a 0x2bc2442c81b069e) (w 0x221440349658b8a 0x1fda079c0f312ca 0x26dc442c0f3113a 0x2596247842a913b))))) (q (q (q (q (w 0x14441074af18b32 0x25b2107c81b0a32 0x1be44ff496d95e2 0x1fdc44e8389169b) (w 0x20841a487f301e6 0x2dce44e87430c42 0x84c5b98a3b0ff5 0x28ee44e86e7042a)) (q (w 0xe241a989ff0fe5 0x1be456480f30fee 0x227451d878f0e86 0x2b2623884449477) (w 0x20925b9c4710b01 0x26a418d4a3b9476 0x2de6047819e9353 0x136a5c9c5270ac9))) (q (q (w 0xcf41e04ba3820a 0x205c594841d086a 0x17142d68813100e 0x202c40d82670b72) (w 0x13c4e54baf9476 0x202c22084f3005e 0x15643ea49cb9476 0x1b6c48b8aad0d1a)) (q (w 0xe1c50c83231052 0x272c20b820f0f66 0x84c1cc83fb020a 0x3cc3fb8211042a) (w 0x202c1a487fb098e 0x201c5d787f31476 0x131c4e584da841f 0xf7210aca3b1016)))) (q (q (q (w 0x1cbc37b857d0c06 0xebc55686e7122e 0xfcc1fa8b370faa 0x205c20e8b3d042a) (w 0x201c10788130b42 0x1fec10b82110426 0x1fcc51d880b0692 0x227450d420f975e)) (q (w 0x188c3318825101e 0x2274412420f841e 0x83c4148a590dce 0x1fdc10983490ff6) (w 0x3ce5d787f301e6 0x204c4038435102d 0x1fcc2dc85c50b5a 0x3cc3c783530696))) (w 0x3ce51d880b1036 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(5,140202162249881),(6,14794586003383372529668),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(26,7674566192526900969608),(53,193520556761119),(64,112713431916677),(73,176473294159880),(75,66522131382280),(78,45199187730642313031055823870435065860),(82,12685050012),(84,572025880273731639),(85,3189150858733221330172583010611119795462086660),(86,1711436586065633340),(87,1040442027995627655),(89,38884340957047103400135936313234882695),(94,67103020796438582157107354),(95,188572754493520),(96,1265544484197122068),(98,69521425950599287018160262),(99,21475344401),(100,127008962584740),(102,68916704534140921744228452),(121,2039843),(127,100067639189659),(128,14899929286),(129,1253443),(139,122060489285782),(142,122060220588185),(148,1040449724912681107),(172,118476722705714804257079302),(173,5903665252851260727429),(175,6752319063033396625460),(180,1441182120885346333),(191,963870386419859607),(193,136354877866025),(202,1121523314164293758),(203,8191075032088595030158),(206,125907571515539),(211,17613853160286055090968586459025743899),(218,8120664112),(219,4503234731599910820776388678795406),(220,999917328669024391),(222,1148544913740783817),(223,175930249560117),(228,127008962543780),(229,53331683164208),(232,270242367599198216),(233,1261048030589820950),(240,8449559153044570308740),(242,936859236566376601),(245,129757741654180),(278,10773348923201055662084),(282,279256165937201174),(288,810742502202318980),(289,905331838540906661),(295,1396172513025081391),(297,10847144907794660253702),(305,819750800968704134),(306,1035927981531652230),(309,122060489285767),(312,10367286364749420593160),(324,14794766160564486242338),(332,15906472077),(340,1878069767647412269),(355,21475328017),(356,1720444884831576111),(374,1040449725181534344),(375,175925887344657),(395,837769598330101906),(406,1040457422433755271),(407,2213857014314992656406),(413,14430011540),(434,1441221703773904944),(436,1270082716897075218),(437,126035017979635242799349786),(440,8634089656273023344775),(441,139654017376430),(442,9371954918370355814558),(449,208915598368797),(460,125908175888532),(461,8633927506343123763357),(463,279253416688271382),(464,7674552683927042113669),(465,1720444884832018526),(478,120897230824728158263427102),(480,127008962560166),(483,9408893424920318804130),(486,628940642055360348704992313486),(487,139650796011678),(488,6198822165229935296552),(490,3209981195945246973981),(493,563005482919755824),(496,80273342496835),(497,70730683861149587309248680),(499,175933739221052),(500,1040457421494231175),(501,887298196832829572),(502,896305396087570564),(503,950348591616016516),(504,124804368744580),(508,936861435924906117),(515,1026932878649892996),(522,12027736546106405347334),(530,125907571474579),(533,963883583378350214),(534,1035941177416278150),(535,1035945575865442438),(538,70730683874660386191360168),(548,1040449724913057928),(550,1387207095547764756),(551,1720444885033271351),(552,15053020595190753755202),(554,923326993851793540),(556,9408663734191356371094),(557,932334193106534532),(559,986377388634980484),(560,119860593524899),(565,15680218895398507937804),(594,193520556679185),(596,175930249289745),(614,140202431144134),(624,103374594981762691779313686),(628,1153061706366836926),(629,270242367599198228),(630,69827377463351),(637,1396146124611698719),(638,228704928907344),(644,208915598884909),(645,1396185707164639254),(656,122408425186410819356295234),(661,1144034165945630846),(662,1585320400517718047),(686,279256165802983460),(700,77078245219249011094184093),(707,11437553330685045284889),(713,77077839598069161934553250),(727,28412044404934394966654998),(733,8523395679379461947524),(747,139654822838458),(754,15906668748),(755,15906472108),(759,13503584176538181550126),(764,131407076245678),(765,139654017433774),(775,125908175888405),(786,1031448573240713380),(791,1720444884026376251),(792,125908041670854),(795,1017933926403367090),(796,1148536115969646727),(804,1860056473280430142),(807,175930249445405),(810,139653077254172),(813,9445881521098660233422),(821,14351864145614343290884),(822,125909249663140),(823,14499438098204019703812),(824,14647012050793696116740),(825,9371959368633400107029),(826,14352044302795457003554),(827,14942159955973048942596),(828,15089733908562725355524),(829,7748447747163028619411),(830,137454121574547),(831,562984041973194790),(832,936859236566245509),(833,3547445),(834,7748434239113395355795),(836,3318025),(837,3350793),(839,3318029),(840,1148544913002610895),(841,3481873),(843,3252501),(845,3318037),(846,2629943),(847,1040445877025054856),(850,123709487833238),(851,26297162157928486757777430),(852,3514649),(853,208915598884965),(854,3579091736498750930966),(856,3318043),(857,3416349),(858,123158724870185),(859,3547421),(860,3514655),(861,3547423),(863,3252517),(865,3350821),(867,3252519),(869,28790497353),(870,887308094182588581),(871,14499618255385133416482),(872,14942340130748496445506),(873,14610298719827390726178),(874,118211594543254),(875,14905446625006743552034),(876,15089914065743839068194),(878,1013428127752904902),(879,124258908332187),(881,419245489656327939787882393938688118669316),(882,123709756727494),(884,3449143),(886,3547447),(887,3252551),(888,163423802475829895813851561988),(890,80273342496875),(896,3547457),(897,3318087),(898,756685010740740136),(899,1026900988382969956),(901,1040457421293019305),(902,14610298737421724516418),(903,900800198816596040),(904,80273342496892),(905,1143994578694602878),(906,1148548761762881695),(907,20737433673),(908,3449175),(909,563017030878797865),(911,981902380337037398),(916,15034081436),(917,819735405523927094),(921,1035908187637710950),(922,3481969),(923,684627416702812184),(925,1860053722890649650),(926,1008886589873487968),(927,810728206269186100),(930,3121529),(931,3449113),(934,657604719426961424),(935,114856402354971227422957628),(936,10469482549),(937,125908041670792),(939,1711436586065240109),(940,1117012568181407864),(944,3137845),(945,118210788769939),(948,633902377326325282232486584470),(952,1396163716932059167),(956,71939277553794800009076881),(957,1724912745834758166),(958,1148555359906676799),(973,17248813183),(980,981897982155882520),(986,756688860038086696),(991,8052963392049551181626759792738308),(998,1860056471401062422),(1003,711649014467035166),(1008,689133764974657566),(1022,8265069197059324772488),(1023,7416307274094698725521),(1024,139650191056927),(1025,15906472125),(1026,1396163716932083743),(1038,125356406153268),(1039,139653278580857),(1045,125356540370998),(1049,15302459513),(1062,15301836921),(1073,572025879535558750),(1074,98966516506685),(1086,900819991636017215),(1088,125357748355193),(1090,20670554147),(1091,99516138307731),(1092,15237433991081979469849),(1094,1071983720075288745),(1097,270245118056202276),(1099,1116972980930379896),(1101,119988322814686348131360772),(1103,15053020599039849799746),(1117,5030552625516973389041000359534712),(1148,175925887426591),(1149,12618036868861838114889),(1150,126456051998774),(1151,176480005750844),(1152,2892057),(1153,1720444885033271358),(1154,14093884498192558907423),(1155,1720444882952806462),(1156,125359358738473),(1157,1265563178176659478),(1158,3468379737509561810952),(1159,3579060201952221798408),(1160,12618009843414641926169),(1161,13422616643),(1162,3383639),(1163,3383607),(1164,2287643984011888607240),(1165,14093884498192760234015),(1166,3416445),(1167,3121505),(1168,100066833662005),(1169,11437260579116744564777),(1170,131401304367238),(1171,130857387319462),(1172,1720444884832018494),(1173,114362968252614),(1174,8523413684433464918150),(1175,12655038443398636167190),(1176,14430027926),(1177,1540282755446104086),(1178,1396149973036736534),(1179,11437373172956055117855),(1180,5866771764703707332743),(1181,3383679),(1182,38388007008281438160666684),(1183,572025877991751711),(1184,56826191963905616159858828),(1185,2335001),(1186,1711437685778194461),(1187,779215655408902277),(1188,115462211010693),(1189,115462211281029),(1190,11363464594523139842073),(1191,1387154318519672857),(1192,2892061),(1193,231979223440663917566649080893901694027242964015792132),(1194,3121473),(1195,2892087),(1196,13909236889828251287559),(1197,84120693014568),(1198,3121461),(1199,1396163716931960863),(1200,140202162249878),(1201,23689920553),(1202,1076477972109123718),(1203,436900846740586518),(1204,436900846740586566),(1205,85837238357772440172732436),(1206,571996610354761197641585180806),(1207,8523413693780588945577),(1208,1040455773166575782),(1209,3514721),(1210,2892097),(1211,176478126587984),(1212,2629941),(1213,235851754487888),(1214,1040449725517078678),(1215,115465033918161135642271766),(1216,175925887311889),(1217,563017030140936221),(1218,7748667831708851914846762539794462),(1219,1720444884831944759),(1220,23018831920),(1221,57429843203460139597349006),(1222,702645662562713628),(1223,84122639171612),(1224,544965795038658580),(1225,138003139313814),(1226,756688860037414952),(1227,20871364656),(1228,3514653),(1229,905331839077220404),(1230,2891897),(1231,226505905651792),(1232,2150158270771006118241827568320546),(1233,896315842521899142),(1234,7933005284632488460420),(1235,3088693),(1236,544968543817842724),(1237,109961766314014),(1238,5866771764703841648776),(1239,1071983720276615343),(1240,6198831174628346757150),(1241,84116263829544),(1242,112713432350856),(1243,3416373),(1244,53332622671913),(1245,968389382095683719),(1246,125354527105048),(1247,572017632124321840),(1248,3137857),(1249,25703202864),(1250,20737130544),(1251,725165861937872926),(1252,3448953),(1254,115458654150789),(1255,1927609364018274324),(1256,77077212179048040338997390),(1257,115465033918152339079282710),(1258,136892821962776),(1259,71937838568131166416920721),(1260,20871364668),(1261,4612235486722340921369),(1262,208915598712892),(1263,207266331443260),(1264,169882936098876),(1265,4612235490570833002516),(1266,270245117452124180),(1267,454896551270359060),(1268,279256163923705876),(1269,208915733127228),(1270,207259619721224),(1271,124259512500402),(1272,125909249327237),(1273,112713432334472),(1274,13758963848),(1275,15302459560),(1276,7932901679850289528979),(1277,1445688469291941908),(1278,11437553313092724842521),(1279,21475328041),(1280,114362699776009),(1281,1040457422434017446),(1282,1040449724912951449),(1283,127008761233519),(1284,127008760733831),(1285,14899929238),(1286,23623114825),(1287,4686035977664687652902),(1288,7010483411371250794591),(1289,115461875736729),(1290,1396185707164614694),(1291,118210654806169),(1294,69827377479740),(1295,208924054626364),(1296,9371954918370892693659),(1297,5152286701149998147341654684778638),(1298,67102393539577835217404049),(1299,14094540948),(1300,125909249630372),(1301,70730683680981960566825122),(1302,3137847),(1303,62871559003799854343397511),(1304,100067638968361),(1305,1040445876621869191),(1306,125354526449688),(1307,109961363660824),(1308,1148541614467727510),(1310,1053968222054351044),(1311,229256563998780),(1312,563017030140936252),(1313,563017030140821564),(1314,1053968222054350981),(1315,1387141674270367780),(1316,12618144956902162448454),(1317,175930383720496),(1318,1396149973036736550),(1319,572024229395677246),(1320,1126024165750956215),(1321,130857387729094),(1322,1031448571361468580),(1323,1540314091997552710),(1324,1396185707164639270),(1325,563009333559427132),(1326,8120680496),(1327,23689936956),(1328,53332622688316),(1329,62870636653085369849487502),(1330,68727664525341),(1331,109961632350269),(1332,279256165802983444),(1333,572025877991653407),(1334,122060220809351),(1335,1396161517908705302),(1336,21475344425),(1337,633902377769191254640641196191),(1338,1148555905367113890),(1339,563017030878871612),(1340,563017030878797872),(1341,229256563826748),(1342,139651399532585),(1343,98967321387060),(1344,125908511432852),(1345,572025876649533493),(1346,3547417),(1347,1396149973036482579),(1348,193520556818449),(1349,563005485268672572),(1350,1396149973036507155),(1351,67102393593621030745907350),(1352,1026930674592751688),(1353,136354743648297),(1354,16644866089),(1355,1031448573240516772),(1356,2531609),(1357,15302459433),(1358,193522570109019),(1359,1860056471401062438),(1360,100066833014838),(1361,11437260579115939127321),(1362,1720444882952634419),(1363,2629913),(1364,77078171589914098054824056),(1365,153941627314198),(1366,1396146123605008409),(1367,1396220891536605206),(1368,1955580071587468181512),(1369,117661167321174),(1370,1396146124611698710),(1371,1396161518378606614),(1372,1148536116574019734),(1373,1585328098240086065),(1374,1878034033519509524),(1375,1148536116573946015),(1376,103374594950228148538884118),(1377,17047691488),(1378,13422788649),(1379,1540278906014556182),(1380,1067465825119142024),(1381,7674777890300112208007),(1382,1148536116574019785),(1383,109963377418294),(1384,17249058913),(1385,9150589481488032718968),(1386,21542740048),(1387,563005485268672565),(1388,1002751380351690879196421210116),(1389,1878069768117198868),(1390,1589839391965487124),(1391,619042261483807790925434208406),(1392,1071983720276877513),(1393,11437229051169969717255),(1394,8228216240753963761694),(1395,62871559003799854209179781),(1396,53199119357155448965939336),(1397,23623114829),(1398,1126024165750907027),(1399,76774722469722402436710526),(1400,69823804974946436332699782),(1401,999917328266420359),(1402,17114800353),(1403,13023973324872827199510),(1404,25502244924),(1405,1711437685778587708),(1406,25502392427),(1407,15436906723),(1408,999917328669073543),(1409,968387732626989206),(1410,25502392379),(1411,114362699284613),(1412,9150584977886995742750),(1413,74960337607122626161082516),(1414,968389381894627487),(1415,1040453574143393993),(1416,122060220588191),(1417,1396146124343336982),(1418,1711543788650332205),(1419,3088665),(1420,1004420922860339230),(1421,10551960975468025602070),(1422,127008962281581),(1423,175930384293947),(1424,108312969494662),(1425,175930249535519),(1426,8634103167071704154212),(1427,9408965513853189996734),(1428,127008023060630),(1429,1008926177392558228),(1430,579421832775745762476176982148),(1431,110514207260753),(1432,1148548762098712766),(1433,968389382095954055),(1434,29058646076),(1436,176473294143496),(1437,14899929223),(1438,127008492937417),(1439,1040449725382860936),(1440,1026936177184374916),(1441,1026936177184645267),(1442,572025878663118908),(1443,70730204155725630730969234),(1444,70730573144651400432124101),(1445,21542740062),(1446,27917778985),(1447,1400633229484130312),(1448,1008921229187940551),(1449,3579091732646768836616),(1450,8523395679381877997718),(1451,114362699792517),(1452,572008833413939222),(1453,115461875736723),(1454,69827377422365),(1455,1445689568937787414),(1456,4611956264643680509977),(1457,553976843054014486),(1458,118210990350469),(1459,9482774998799712067750),(1460,126459138850857),(1461,129757741859017),(1462,7674750867053080666247),(1463,8389001261),(1464,968389382498754719),(1465,1031448573509214404),(1466,936859236700397703),(1467,17047707834),(1468,7416352313939464470676),(1469,572017632124207135),(1470,125358687567913),(1471,8412530502476195242009),(1472,7895918079571503816727),(1473,139654017458350),(1474,1026920227554115624),(1475,175930249445421),(1476,3468235611326772363289),(1477,8523188488507969568903),(1478,10551960978765486694414),(1479,28317776302989068642130713059196548773031746617348),(1480,8120967262),(1481,193522570109015),(1482,9187550532427432124542),(1483,1121527164602957950),(1484,1148554810150936802),(1485,1711436586065690677),(1486,579423948211471653439678988439),(1487,3088737),(1488,2547999),(1489,14094467093),(1490,209463475421264),(1491,125355600846888),(1492,210565000568892),(1493,4686035996356855111709),(1494,63778253305456582278062212),(1496,8486470663288422318214),(1497,1720444883556876350),(1498,4612122919274128310294),(1499,563009333559263249),(1500,1121527164602957921),(1501,129757876101284),(1502,129757876101316),(1503,6752265023136403062824),(1504,815243901531111464),(1505,1040457421293019271),(1506,9408843898517549547550),(1507,1121527164602982497),(1508,1040449725382860996),(1509,53332421566486),(1510,563009333559369788),(1511,563003284903239740),(1512,208928685137965),(1513,12617964804669589348377),(1515,544983388164382745),(1517,3088695),(1518,554009278781251606),(1519,544969643463712790),(1520,1126026915805282482),(1523,968389381894496391),(1524,12655038445049581330454),(1526,3375225),(1532,140204444606687),(1533,8191322758108935348359),(1534,71637304344289428509073540),(1535,15301369897),(1536,9372022460269601341576),(1537,1148555910400819431),(1539,1261048029516054545),(1540,14093884498192760496183),(1542,1387141674270367764),(1543,940927525594490895379229745202)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2735175,get4 s2735175 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2735175 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a2107c57712dd 0x4b4595412982c2 0x84e23b85e68423 0x1a0c44242158b06) (w 0x208441286210e96 0x131c30740f381e6 0x40e0818798842f 0x40a14cc47b0531)) (q (w 0x131c55c447b97ae 0x183e1788b6e8afb 0x12f625f84530979 0x1e1225fc4cb1685) (w 0x225a346c843011a 0x1d8a397c84300f6 0x43456c476381e2 0x7c5a3478f81e6))) (q (q (w 0x1ece115831e8f33 0x138648b891509c1 0x1f56262814109c9 0x176c52d47f3881a) (w 0x1fee0a6818c8fef 0x138a403c8d51649 0x2e7c2b5480b8282 0x5441848334901f)) (q (w 0x14bc29488c09027 0x1f9429387f0902f 0x17044574817902e 0x2086326861c9037) (w 0xb8a412c5f30cc1 0x12ac3b748298bd2 0x167c2e985928edf 0x22164ef86208b27)))) (q (q (q (w 0xf5a05ec3cb0179 0x14c27a489d96be 0x1074372496f809e 0x18b429886448dcb) (w 0x51c29984e28a63 0x18b65ee86468a67 0x63a384c7090829 0x3cc05549cb828e)) (q (w 0x69e07981a68157 0x32335c0f30cd5 0x3cc337400d81e6 0x19e607986788cdf) (w 0x19da338c0f30ce1 0x3cc36b467781e6 0x1b6607986d88daf 0x19d2369c0f30da5))) (q (q (w 0x3cc367467581e6 0xa2607982888d9f 0x26823dfc0f30f7d 0x3cc37849a181e6) (w 0x226e079889a8de3 0x1b8a4efc0f3171d 0x3cc4a946e381e6 0x254e1db83d881e7)) (q (w 0x286608d8127112d 0x94a50dc3fd0881 0x159251dc6770d92 0x13fc2af4ab992e6) (w 0x22d406488b695b3 0x19dc36b4b259142 0x14bc1db8a60966f 0x2d1e2bb888c9687))))) (q (q (q (q (w 0x2ca420e833d0b39 0x2cd659a876a96bf 0x2dbe038866b0d0d 0x2e3e11686770d81) (w 0x7c00a801b0e79 0x19e422848c99192 0x2ebe2d387a4973f 0x2f56267817309e1)) (q (w 0x10f25ebc227063d 0x289c0178bd988de 0x86c5154be387ea 0xc740168b8e9457) (w 0xc744304b8f8636 0x2f9631f860b0c4e 0x166a0acc66f02b1 0x2fbe12c8beb8852))) (q (q (w 0x2fc6292851f0e19 0xebc199869d11f1 0xc040a683328d3b 0x17542e88b6a97e7) (w 0x2fde029842a97eb 0x165a602c4090b39 0x174c605c59900b6 0x1bbc20a4c118baa)) (q (w 0x10a45fd46ef8e1a 0x304e1258a4c97f7 0x24a2125c24b1545 0x2fd44554aa38c4e) (w 0x2cec26380c49157 0x2fd62ef89a0818b 0x16ac455c8ab11a9 0x305e0a684e6982b)))) (q (q (q (w 0x18ea384c6790e11 0x102452b4c198c4e 0x18345e94a57867e 0x1b342c04c1b866a) (w 0x174414886cd8b06 0x54427142918baa 0x307e02b8262983b 0x2d66293814d16b1)) (q (w 0x30862938be909cd 0x67c093811b07d9 0x174c44642098412 0x2a94198488d8baa) (w 0x1d2c3a086ed1276 0x2ade55b8bd2954b 0x24543a586ed029a 0x25e41eb4c238e82))) (q (q (w 0xe9409d833e984b 0x30a635f86d2984f 0x2f9a615c1471219 0x17442c14be780b6) (w 0x16b446f45d18baa 0x16646088262985b 0xa5e2ea82970ba6 0x30b24ecc9d917e5)) (q (w 0x192a608c841052e 0xec45f489330ef6 0x2e3a616c527029a 0x304c18e833301d2) (w 0x142405682510602 0x1bb4313838914b2 0x1d9448e876b0d06 0x2962617c3b11546)))))) (q (q (q (q (q (w 0x22342cc8873048a 0x237a446c5d50ba6 0x174c5cc8c318b42 0x2e6446f8c150baa) (w 0x30c260ac5d50ba6 0xa5e1a2834f052e 0x223446fcc2f11bd 0x1d7c1a486ed10e6)) (q (w 0xe242dc80ad1082 0x189c448829710b6 0xa5e4768c1511e2 0x21061a2834f1821) (w 0x9cc439859911bd 0x210442d82910692 0x23c414b88d50ba2 0x17542e988ed182a))) (q (q (w 0x2d2c1ef42919122 0x174617f8330852f 0x174e1ee8aa71395 0x1dea2eacb3907bd) (w 0x113c497877b9266 0x216e1d8814d1083 0xf5a439c2270635 0x10b2446caa31382)) (q (w 0x4244ef489180aa 0x237e2938c1691ab 0x1a12476c3030635 0x1a16265831302de) (w 0x92636982490ce1 0x19e2478c2f507ad 0x18f2553c1410296 0x10aa59cc62b0702)))) (q (q (q (w 0x189c1d14b4b80b2 0xe3417883d68747 0x305644f85689823 0x22ae2da85c11155) (w 0x53402280431835 0x94c36786c4982f 0xed41d586d69837 0xa4445588e89863)) (q (w 0x22ae08f819e8523 0x1dc2474c245066d 0x30ce29481551266 0x1b4a61ac1570ce1) (w 0x1a5408a4c37874e 0x9a418d4c398cd6 0x1bb434183d7149a 0x129c2b142698e02))) (q (q (w 0x19e420984e49877 0x18ac31e4c3d954e 0xe141148322987f 0x310e1a1886a9883) (w 0x166a622c37f187d 0x173439d4c4784c2 0x2c402e45cd8b9e 0x23b61c088ec80bb)) (q (w 0x31261d483b30da5 0x1e82625c60b0c75 0x5445434c439886 0xa6e148829a950f) (w 0x2912059c2910165 0xa441cd4a458522 0x28f61488a3c8737 0x29ca1e3c291078d))))) (q (q (q (q (w 0xa4400a4a738522 0x6e148801a802b 0x2d2200fc291003d 0xa445ce4b498522) (w 0x2cb61488b2c973b 0x10d21f1c29107c5 0xa441b844358522 0x1e66148879886e3)) (q (w 0x562148c2911455 0x214a0acc10301d2 0x5439f4a2b9886 0x31361d686d69887) (w 0x313e00a801f0e55 0x10f2628c01f0e21 0xc044ac4c53811a 0x7c00d8c4298ab))) (q (q (w 0x5400f87049887 0x31661e5829a98af 0x58c05d81b703f1 0x316e1c48640836f) (w 0x314262ec60b0635 0xf5a628c0150036 0x317e18d8b8f053e 0x31861bd83850dad)) (q (w 0x18fa631c38f0f6d 0xf2c3b44c6598ba 0x20961e588248ed3 0x1eda633c76914e5) (w 0x8dc0e449b19362 0x46c093873c98d3 0x31b635e822c98d7 0xefe1e283bf0535)))) (q (q (q (w 0x5400f801b0041 0x10fe238843e878b 0x31be1c282290635 0xa4441286110b25) (w 0x6c62b45938536 0x313e00d8c4e98af 0x31c61d682eb14b9 0x2a1c639c2cb04a5)) (q (w 0x17b43234c759026 0x191c2ff83d68bdb 0xefc547829a98ef 0x2bc6578859a951f) (w 0xea63cc3730b31 0x225a63dc5890532 0x1d6263ec15d02c6 0xb640fc4c7f8a1e))) (q (q (w 0x29d42bc42d985b6 0x5340c542db8536 0x32062a587588af3 0xf6a641c5530eb1) (w 0x5743f443db85ee 0x11d42f34c858e0e 0x1ce2644c583190f 0xaec64347398e02)) (q (w 0x127420886ac990f 0x17745fa4c8b8a4a 0x32360ae873e97eb 0x143e2878517003d) (w 0x1982647c2eb07b9 0x145c63f4c918bee 0x324e186829a98ff 0x632641c55b1905))))))) (q (q (q (q (q (q (w 0x12142174c9580ca 0x1672217c441088a 0x17c42154c978bd2 0x8e41ff85889933) (w 0x8cc52a827e9937 0x327630b8a3c94ab 0x327e2b5897507bd 0x23ea650c2450669)) (q (w 0x15aa05fc4a7017e 0x19c462448fb8956 0x1b417b85d49947 0x175602f8b2e80db) (w 0x10462098411173d 0xa6a597c409192d 0x8b264bc2fb05f2 0xbc41ef4c299852))) (q (q (w 0x94420986a6994b 0x31361d38c4c994f 0x62a654c0290645 0x8842c24cab828e) (w 0x329e0ab8ca6995b 0x17d424984950799 0x25964b2892c879b 0xc8a557c6ed155d)) (q (w 0x16dc46b4caf8d06 0x32ce03c88969963 0x230a02bc0570b35 0x170c5d345bd8b7a) (w 0x32d62e18834974f 0x230a65bc5c3108d 0x17cc2cc4cb98b6a 0x32f62e1882c9977)))) (q (q (q (w 0x10f265fc5c31079 0x31e42cd4cc1891e 0x330e20c859c98f3 0x7c00a801b0e1d) (w 0x331e2d488d0998b 0x32ee14d82911975 0x902659c0851965 0xabc2c14cc9801e)) (q (w 0x9145974ccb8d9a 0xf0e1e18c58965f 0x39406e82d505f9 0x31662a98c5685ab) (w 0x63a60ac6d91829 0xbac6304ccd80c6 0x334644486a0999f 0xf7a669c5f3135d))) (q (q (w 0x309418e497792ee 0x2f266ac3010762 0x130c29940bd8ab6 0x1c261f287088a67) (w 0x1bba16dc39b05b5 0x5c0db46ef87ca 0xf362f883cc836f 0x10425fac5c917e9)) (q (w 0x1c63a43e587ca 0x6de22e81b68823 0x31d61a983490f2d 0xcfa66bcaf50f5d) (w 0x150464046158c2a 0x26604c846a9903 0x110a235c48f1695 0x28945474b4b80f2))))) (q (q (q (q (w 0x12b400a4a25877e 0x17c43bc4a8f8966 0xeb436c47798ab6 0x6bc0fa4cd9874e) (w 0x156c1e58c9099b7 0x15dc2f88b989923 0x337e60b818e99bb 0x338648b89150e8e)) (q (w 0x15aa671c6f70df6 0xbac36c495792ae 0x170c41c4ce585e2 0x211c2d888e499cf) (w 0x32d62e08cb48b63 0x29245528b2f0c95 0x1d0449d89150a4e 0x33a62e1883e954b))) (q (q (w 0x192a675c42107d9 0x18642f4833f074a 0x102409d859b0b3a 0x245449d8a4909c6) (w 0x2c5c0c54a498a4e 0x541f84b178c42 0x331a676c01b003e 0x16d43e34cc78b6a)) (q (w 0x18641888cba99df 0x33ce2da881499e3 0x2e3a67ac5a910ad 0x323267bc28306f6) (w 0x16a44534c8d82c6 0x33ee311885c99f3 0x2ac603782271561 0x1b8a485c90b0315)))) (q (q (q (w 0x33f662083230456 0x20d267fc5b910a9 0x340e41d8d018b6e 0x341620c83f50f51) (w 0x22b2683ca350f25 0x24040c54d098b8a 0x1bc2538b529203 0x2ae655c874896a7)) (q (w 0x333e1ec8ccf07b9 0x16e43e34d0b9862 0x343e24187089a1b 0x152c688c0b703f1) (w 0x7e424380e29a27 0xa241de4d15816e 0x345e169829a877b 0x21b268cc2b504fd))) (q (q (w 0x95c4b64d1b8b6e 0x62c61383d892db 0x26764ce8b92984f 0x309a5c9c2f11861) (w 0x27c2226c387089a 0x295a613c5770472 0xe942f4859d124e 0x292430489070c8a)) (q (w 0x191649d89150a4e 0x1b5a524c5b50fd1 0xf7a1bec37d0716 0x31821c5c3d91726) (w 0xa06685838b0502 0xcfa1c5c5c110cd 0xc72188c3c70622 0x17043ce4a578606)))))) (q (q (q (q (q (w 0x17a46028c229727 0x53449d862d0c42 0x18b60a6891711d2 0x2fb2602c4b70889) (w 0x1734367462d8c5a 0x94c51d86c5098a 0xa460b82a706c2 0xcd43fd8c0d0596)) (q (w 0x2a14341891517e6 0x18843a587410dda 0xcac00283011322 0x2cbc4bf42a7829a) (w 0x1cfa3fdc8df09c2 0x12842b548df8246 0xc8c14f83de8943 0x14742b2497f870a))) (q (q (w 0x245449d87fa9323 0x27623fdc527029a 0xcac1aa4b2f875e 0x24ec4838aa49a17) (w 0x1042483c5270e82 0x104636986770d8e 0xfaa363c2f50fb1 0x1004230801b003e)) (q (w 0x17043f14aa5880a 0x347e65888ac9a3b 0x2436032840f1219 0x1c22690cd091085) (w 0x17044274d23808a 0x349e4ce885c9a4b 0x2432666c14b1999 0x88c079490d8296)))) (q (q (q (w 0x2aec5ac4227844e 0x274a694c527185a 0xec42858be9145a 0xd2453f4d2b8a4e) (w 0x1fec3908d289a5b 0x1418082269a53 0x305c51d42278656 0x13942928d229a5f)) (q (w 0x170442e4d2389c6 0x34ce26184e29a63 0x307261cc1031871 0x13142714c1d898a) (w 0x1dca0accc3902b2 0x339a69ac2f505ee 0x372673c8cb068e 0x122400d4d378162))) (q (q (w 0x55c5714d3988da 0x3096612887295c7 0x8b23d9c1130f65 0x2a646064d3b8056) (w 0x3040c54d3d8316 0x53469fc10f0183 0x24cc18e4d418602 0x1a8c35089b7122a)) (q (w 0x28840fc4d438316 0x288605a8d1503e2 0x30ce48b89151865 0x2e2268ac4c90c39) (w 0x21525c4c30901d6 0xe1c69f4d458b42 0x169441d4d3f8602 0x35260a68d3c9a8f))))) (q (q (q (q (w 0x167a6a5c307166d 0x97e2fa825f084e 0x4e22fac5c119f1 0xbd41ea4cf981e2) (w 0x118623083ee87ab 0x33461d78cd11955 0x35362e285ad114d 0x353441a85ab1079)) (q (w 0x24542048ab69a9f 0x914350859d122e 0x24660a68919031e 0x274a55bc5391855) (w 0xeec0aa892f0ef6 0x24be390806a8ef7 0x17dc32f49d39866 0x354660e8c389857))) (q (q (w 0x1dea6a9c08b0889 0xbc462645398a72 0x1c123bdc3df07b2 0x28be0ff8ae7145e) (w 0x1392573c067154d 0x35565538679098a 0x355e25a84af18ad 0x171c2bb8b6b1161)) (q (w 0x17ac29845b18b62 0xdf41d68c8e8a63 0x7925b5c6d10ef6 0x54461a41e587f6) (w 0x323e0218670986b 0x1b3a6acc37d0ef5 0x12bc34f4d5b874e 0x357e5758b6a9abb)))) (q (q (q (w 0x358608881090cf1 0x11026b1c7030d91 0x23c0ce83fb19d6 0x11b42c04ceb984e) (w 0x33aa236c4b908e2 0x3282675c0c90432 0x3286369827f186a 0x63a483c9070c41)) (q (w 0x2a1448a83351a5e 0x1d2c3a083ad0dda 0x18845ef81110212 0xa9e0a68301054e) (w 0x1f22697c5a90f49 0x541f74d658b52 0x1136087844c9acf 0x35a610c821f1451))) (q (q (w 0x1af4335888f0ce9 0xc0c182814b045a 0x62c4bf8323058a 0x43c0da83d9063a) (w 0x1a0c5428701070e 0x642182c6210e96 0xe1c08783051952 0x18843a58683150a)) (q (w 0x1edc0b487d8860b 0x14c21d4169905a 0x16a465f466b888a 0x223e09b87368d7b) (w 0x104e0a5841309cd 0x3562405c4c51015 0x33da654c18b0f1e 0x337c6544cbf8606)))))))) (q (q (q (q (q (q (q (w 0x1efe61a87be99ef 0x30e2324c6490e81 0x17044514d5981d2 0x249c16b827e9ad7) (w 0xfac148829b1412 0x238216bc30f061a 0x1572186c8ad0b56 0x25e44394927870e)) (q (w 0x20ba439c38707be 0xc6a4bcc8470762 0x1b1411586cf06f6 0x55c63782531476) (w 0x1a0c5268a870666 0x17e2129c3010dda 0x13dc16e8595091e 0x197432f86130c2a))) (q (q (w 0x22a410788d28c2b 0x83e67485c10b6a 0x1672674c5451415 0x29da32ccb550cb2) (w 0x1c6c4754b558712 0x20fc38dc5cf0b92 0x21626b6c8710692 0x35b64388d6d068a)) (q (w 0x23746b6820f11cd 0x2d7a107c8711172 0x216245ccb3d17f2 0xd241a2883f0e36) (w 0x2d7c2d488e696bf 0x2e6a107c20f10e2 0x2e6c42c47458e8a 0x2fe6242810096bf)))) (q (q (q (w 0x29025aac3b716a9 0xf543f74d6d872a 0x21dc42287d1117e 0xebc17a882e87ab) (w 0x18f26b7c3d907be 0x914198830717ea 0x17a442a85770b32 0x2b429d853510ae)) (q (w 0x113c49486470bda 0xebc33188610c4e 0x2fd444f852c8a6b 0x18a419882470db2) (w 0x1904582860f0c16 0x1bdc48b83af14ca 0x1bfc4b986f9123a 0x214c29dc38f11f2))) (q (q (w 0x245c49d891d0a6a 0x216447c86f70df2 0x107442b4535871e 0x16b40b384f5109e) (w 0x147429288510b8a 0x1b645fa889f0ace 0x24a642c81850206 0x18a449483ad1245)) (q (w 0x18fc3208b050c16 0x1bfc48b891d12e6 0x183c1ef86f70df2 0x14d43ed838f05ea) (w 0x40c1a9882d13aa 0xb62491c351030a 0x16c19b82630276 0x15dc2cb8599048a))))) (q (q (q (q (w 0x2b428e85e910aa 0x24ec48e844f0c8e 0x215c37b86f9122e 0xec417a888d07ae) (w 0x198c10288610c4e 0x14d43ed892310a6 0x217c41689d5071e 0xd4c0c281030f72)) (q (w 0x92216cc3510696 0x28fc37c4249848e 0x293229ac2f507ae 0x14d4446c62b0492) (w 0x1bdc48b81030216 0xc6c1128223063a 0xf5c37c89b70602 0x17645cd453585ea))) (q (q (w 0x15dc3e985830c4e 0x1f143e387c90cc6 0xc6c57c82210a6a 0x24744db8301184a) (w 0x1bdc48b8c130df2 0x14d63a882f507ae 0x192c16f82e11421 0xf042cc85e906e6)) (q (w 0x142c52c813b048a 0x15dc331820511ee 0x236446687ef11c6 0xc0461281850a6a) (w 0x1bdc48b8c131276 0xb643a882f507ae 0x14742f489be85c3 0x4ec1228a0b0b32)))) (q (q (q (w 0x198c47b850b14b2 0x233447188bf0aee 0x1bdc48b893711b2 0x1f4a29ac75107ae) (w 0x18fa491c7c50cc6 0x245c081814f111a 0x894111891d0dee 0x1be44db83010636)) (q (w 0xdaa494c2f507ae 0xcdc4468249034a 0x27ac49189290216 0xc7457c8223044a) (w 0x304c17085350636 0x1be448b89b7123a 0xbd41eb8c250dee 0xc043a881850206))) (q (q (w 0x17fc5cd41a585b2 0x1a0c49d875f0c8e 0xc0418e8cd50db6 0x12451d42238c4e) (w 0x24ec2858a590bda 0x27ac3af87550dda 0x30bc111810b0226 0x20e433188470c4e)) (q (w 0x40c0d288450f6e 0xb643a88353030a 0x25e457a8838834b 0x1a0c113831a844b) (w 0x1902113c3010dda 0x19dc62682e18bbe 0x89c3af830115c6 0xeb41d3810b0226)))))) (q (q (q (q (q (w 0x1d3c1fd86b486d7 0x1b9c4db831b0442 0x22cc113875f06d6 0x41408581130016) (w 0xeb418081850206 0xebc3f388c7074e 0xc72113c5b91186 0x233417a8227138a)) (q (w 0xb64180875115ea 0x69411283b11246 0x29f2113c3530696 0x16b4472453587f6) (w 0x16e446d8535177a 0x1a9229ac3b10bb2 0xc741b588c102ce 0x61408186ed0d06))) (q (q (w 0xec43f888ef0602 0x1d7c32045ff875e 0x233c47b85350bfe 0xec44918225044e) (w 0x1d441a58353034a 0x1c041ef41a585b2 0xbd43a889eb0ebe 0x198c43c882f10ee)) (q (w 0xd2c1a981a510d6 0xfec6a641a585b2 0x8842c185890aee 0x18fc2ec860b0636) (w 0x1be44db891d0c82 0x1f742dc8d6f10da 0x8963a8882f10ee 0x14ec446836b0fc9)))) (q (q (q (w 0x1dc441b42278216 0x117406282270fb2 0x15dc1fd8b2b09fe 0x17642c185890c2e) (w 0x18fc110802d020a 0xc6c18e8af90c82 0x1be448b89b7123a 0x1d441ef860f0dee)) (q (w 0x1f22113c3010ac2 0x24746098641163a 0x1bdc37c8221122e 0x26341d78d6f0aba) (w 0x40c30f82270f62 0x1d441a58353030a 0xb461442278602 0x29944938a690c56))) (q (q (w 0x20fc3db87d9075e 0x89c17a82f105d6 0x15ec180875106a6 0x238c21a8ac4844f) (w 0x23e437b89171826 0x21143f783d5075e 0xb641128751044e 0x89e0d283530696)) (q (w 0x1f441b5c2f510e5 0x1fa21eac84511b2 0x14d638d85b90a76 0x5a441d8a7b0df1) (w 0x16e429a87c682d3 0xd4411383d502d2 0xd2c11283010ea2 0xb640c2810306a6))))) (q (q (q (q (w 0x11a404d4169834a 0x89e1d785d2844b 0x16642cb805b04c5 0x11a639c860687ab) (w 0x1b3229ac41709dd 0x14d229dc583056e 0x18cc57645358a86 0x96455288970992)) (q (w 0x15dc2cb859b0be2 0x34642f345d3984e 0x17fe2158bf704b2 0xca430e82bb14e9) (w 0x268c12a84cb061e 0x123c2138599112e 0x14c5c546a59046 0xc3c16b8897056a))) (q (q (w 0x2a9426486330c3a 0x8dc2e985830d4a 0xb5e61385771046 0xfec200857f0bfd) (w 0xe546a0457f8852 0x143427f8b268ba7 0x8cc65d836f0c66 0x1874411857f0b06)) (q (w 0x2a9426485770c66 0x3ec2a785ba8aff 0x18742bf88970856 0x208c55284c90c66) (w 0x15fe1fd8c270aee 0x17fe2f884230b2d 0x1a960bd817307d5 0x1c6e2ef85db171d)))) (q (q (q (w 0x1ce60c780270315 0x245c3a38a8d0cf2 0x257a3a7c6f70df6 0xfc0218b8d1742) (w 0x2e2439c818f0de2 0x14a46198cd10d42 0x32c2b44771829a 0x22243508721031e)) (q (w 0x323c0c74873829a 0x2a1454683370e72 0x1144252872d0dda 0x1b4c36c88730a4a) (w 0xf741c6837f05d2 0xba60a68bcb07b2 0x63c2528043173d 0x2a3419b85250e72))) (q (q (w 0x245c444874712e6 0xba437b86fb0dfe 0x1b4a174c14d1796 0x2272439cbd1160a) (w 0x144c662488d989a 0x5666a88158913b 0x29743108bdb1625 0xc1c0218b3691df)) (q (w 0xccc19b8739031e 0x1bb45468a8511de 0x13ba491c6210e96 0x2d0a493c3ed07de) (w 0xe245a14929870e 0x26363148bf4926f 0x26321c1c3830c7e 0xe244d4498d8c56))))))) (q (q (q (q (q (q (w 0x27165bf88369353 0x284610d821f0b35 0x310a406c80d083a 0x205253dc5550a9e) (w 0x86414685b9042a 0xb451d4215843e 0xf5a571c04901d2 0x8543824aed8712)) (q (w 0x1e444118353042b 0x1e4600c8013003a 0x4c387c5c10e1d 0x101a589c01d0032) (w 0x645784407954a 0x4025c4c21f0436 0x3246794b8b8a8a 0x16a458988190432))) (q (q (w 0x29a23c8c7911627 0x2de41ab4b9f875e 0x87c10c866c96f3 0x1662336c5830bce) (w 0xdca5d0c21f0436 0x284431184c71042 0x16ac40c8ba11712 0x87c10e85c11046)) (q (w 0x19b25d0c4310526 0xa3610f8219051a 0x225a1dcc3b90c5d 0x4c00e862f9626) (w 0x2343a6466d8032 0x7417282f704fe 0x86c10c80190026 0x2e8440482f50fea)))) (q (q (q (w 0x13044c484e48433 0x20840a684090712 0x20342cd88270cce 0x168440c8bb90c46) (w 0x86c10e8d690e0e 0x8643c88561043e 0xd3c39f83490e56 0x643368ba11012)) (q (w 0x205210cc01d0026 0x86410a421d851a 0x85600c8013003a 0x166410ccaf506e5) (w 0x8642cd428d8782 0xa4c10f821b0b32 0x1cca10ac2151022 0x4c00e82150b42))) (q (q (w 0x4c317821d0032 0x632009c019003a 0x151c58840198086 0x8662cf8732842b) (w 0x4c493421b848a 0x1dec1c68c4c843b 0x4c1f68b8a8527 0x13cc1a4817c8b3f)) (q (w 0x19b604684408c5f 0x28a44b882750881 0x33143828733100e 0x17042e185a90b6a) (w 0xfb41f5845f07e2 0x9d6009845508b6 0x8d2404ca3d100d 0x1caa40cc3010712))))) (q (q (q (q (w 0xf6437b8917126a 0x5f24c4c13b0712 0x13bc2798559142e 0xfbc1f683eb068a) (w 0x117c22d82750eb2 0x13ca50bc01308aa 0x2e8c4f449899312 0x262409d816d0e6e)) (q (w 0x285c39f838909e6 0x1c441f783ed07d6 0x156449349898026 0x2c4e2da88089623) (w 0xc6c62d85db0459 0x2a14341891d0e72 0x1cb4391860b0d7e 0x15945208c4905ea))) (q (q (w 0x1bd41c4860f052e 0x4ec0b687d70e6e 0x13bc279851d0ab2 0x167c46483ef07da) (w 0x4c22f845508b6 0x167e50b873f1312 0x1cac1d78b110fad 0x1c444c480130b3e)) (q (w 0x17a42f582188b3f 0xcf438282f5137e 0x1f5c1db83f10c5e 0x1474279859f0e26) (w 0x4c1f683ef09de 0x18be50387328433 0xfb458681850431 0x86a10cc01307de)))) (q (q (q (w 0x26fc54f8bb30bd2 0x24ec00983ed07e2 0x86e1d883dd0dee 0x86c399c51d124d) (w 0x167c389801305ea 0x352a39bc2190e56 0x1ce4546833300ca 0x1f5e3a386e9031e)) (q (w 0x18ba399c0130e65 0xfb41f8864b1766 0x4ec3eb462f8026 0x19b466247d789e6) (w 0x1d3431787670fae 0x86c17b82f105d6 0xec439b87050e66 0xf8437a82190e56))) (q (q (w 0x116c1f683eb08be 0x1c4c00983ef08aa 0x9d444b42198b3e 0x12dc62942198432) (w 0xbd43a687050e1e 0x1f3437b83dd05ee 0x1c4c00983ed07d6 0xd4c382421b8b3e)) (q (w 0x1f3437b83dd05ea 0x157c395821b0eb2 0x13cc09d816702da 0x167c38983ef07da) (w 0x116c22a82190f52 0x87428e801308be 0xedc3f084f28437 0x1c4c10c87a90436)))))) (q (q (q (q (q (w 0x116c1f6845f0b3e 0x137400983ef08aa 0x165c16e85fa8433 0x2840eb421b8b36) (w 0x9d62dc8808843b 0x116c1f5845f07e2 0x31721f0c01308aa 0x157e3ab83930452)) (q (w 0x10ec220808d0975 0x117c66283ed07d6 0x1c14009845508b6 0x23c220459f87c2) (w 0x136c2cf85150272 0x33141f783ed07d6 0x116c1f087050632 0xf86009845f08aa))) (q (q (w 0xf861f0834f0e7d 0xfc41f08b13112d 0x115422d845f07d6 0x9d438243e18026) (w 0xfac22f83f107c2 0x16dc009845508b6 0xfac22a8a3d0e0e 0x221213ac3f10026)) (q (w 0x8140db43e18c16 0x182427241b78a96 0x18be3198d148b3f 0x22b40378ab711ea) (w 0x3243ac8409117a 0xc2c2c2858308ea 0x15dc421835d06b6 0x15fc2c2466d830a)))) (q (q (q (w 0x9fc1728a6b11ea 0x25b412b8053084e 0x6142bb835911e6 0xb5c634457f917a) (w 0xb5c29c88f485af 0x22f42bf834110ea 0x106468442d78192 0xb5e16b88430cda)) (q (w 0x14e63808a851951 0x10ec2bfcb731479 0x1bd609684da8cdb 0x1bc2337c1090cdd) (w 0xcac0028a8717e6 0x23942d688468e1f 0x1434289852b0832 0x19044aa89fe8e27))) (q (q (w 0x3192399c38f0e57 0x218239bc9b7123a 0x188a3a6c8f5069e 0x14945b547d795a2) (w 0x1f862b28aeb0a3e 0x1aa454286ff0e5a 0x25b63eb88f49013 0xfec2b787130875)) (q (w 0x211c31185b911b6 0x211c4b688cf14fa 0x211a389c8f50e9a 0x1cdc5a6474d8b72) (w 0x211c11088f70712 0x26261fd81e092db 0x281e50687370e45 0x5345238a99031d))))) (q (q (q (q (w 0x26264c48398942f 0x157253ec551022d 0x2b544c04a998712 0x14540d286229303) (w 0x20041808a98953f 0x126c356480190f2 0x16ac458449b8a4a 0x2ade28a88ce8d5b)) (q (w 0x29a568c56f119d 0x2b440728ab708f2 0x39223cc8cf040e 0x11e415b8ab78ade) (w 0x1be41638789040e 0x9ec43c8a47136e 0xe24110834904fa 0x9ee31188cf11ee))) (q (q (w 0x1a0c2ed875f18b5 0x21e411c8a4711b6 0x23dc1c4834904f6 0x23d44b687d70442) (w 0xdc26d427b8e26 0x236a15bc4c70072 0xd2440044798b6e 0x23d447b87f10442)) (q (w 0x9ee389827b12da 0x1cda389c5131479 0x123455248018712 0x131c2dd84f309fe) (w 0x165c24984ee891b 0x123c24984f492db 0x194024818e95a3 0x2bbe0b98aee95ab)))) (q (q (q (w 0x5202bc0571259 0x1b72586c5190a22 0xa940da46dd8846 0x3e40eb42a58556) (w 0x132c5ad40f981e2 0x2c4626484da8557 0x9ea170c39705c1 0xc044d443978b86)) (q (w 0x1b1466f8c729627 0xeb41d383350d9e 0x207a5a6c14d0666 0x23dc5898861046e) (w 0xe5c423822104f6 0x207e2ed88f6872f 0x176413d82670b61 0x21822d8c81f11b6))) (q (q (w 0x16c442382371002 0x1d0c110881f11b6 0x16c613d88f70c42 0x2184400c341196d) (w 0x247430585b11736 0x9ec47b86210e86 0x21e22d8c39710f2 0x26a443083971002)) (q (w 0x9ec47b82210b62 0xe5e29e811684f7 0x1bd22d8c5511549 0x185c2c246f587fa) (w 0x172400c3fb0732 0x2c45118a2105a2 0x15dc5ca8a52903f 0xc040878a689443))))))))) (q (q (q (q (q (q (q (q (w 0x2d6e2d088d89447 0x2d125b9c5ad11c5 0x105c00a4b458a4e 0x32442b4b2d965a) (w 0x17142d68855109e 0x15dc4f84b8b8b72 0x16dc2d5885510ae 0xa2c1328946972b)) (q (w 0x3c2b084bb0bce 0x9945ce885284cb 0x215c2d088551936 0x13bc0be8b3d16e2) (w 0xd241a987f91416 0x1114237800f0022 0x2e5442783fd010e 0x2cb2132c4c7056e))) (q (q (w 0x11bc132844109fe 0x213c1fe8087088a 0x9963fc82b7172a 0x13fc243846f1885) (w 0x16840f58854928f 0x2cb413e885708ee 0x251c21d8445083a 0x26fa5cac7f909fe)) (q (w 0xbdc43085e90762 0x9e43ba8b670b3a 0xd244248623011a 0x251c22149bf883a) (w 0x168442b841d137e 0x14745ca83fb10aa 0x215c5408d44937f 0x282c4938b3d01e2)))) (q (q (q (w 0x2ef25cac7f91676 0x215c12083fb0572 0x16e42d68b8b10aa 0x26fe5ca89bf105a) (w 0x113a5c5c91d0d55 0x27545cac8651752 0x16b441649d5830a 0xf525d1c8571743)) (q (w 0x160c24785e70516 0x28f41ff8b210856 0x442bb805700b2 0x188c28a82d89753) (w 0x2f6e093819e9767 0x29da609c8ff0c9d 0x2d8e2ed886516c6 0x1cfa612c5131885))) (q (q (w 0x215a629c16b02c2 0x16439f4c658b42 0x31a630b84cb00ae 0x31a647c51105b1) (w 0x159c3ba872d0e02 0x10642218499095e 0x289c5a08c8f1886 0x188c0cc83af18d2)) (q (w 0x14a40af884906a6 0x32343ed8c5310a2 0x11aa646cbb310a6 0x15dc63480570732) (w 0x57c6298c8d178e 0x57e1a98bb310a6 0x213a235c5f10b39 0x10141fe88550b7e))))) (q (q (q (q (w 0x57c1a9882d09b6 0x10ac20189f28b7f 0x15c5dc848f1886 0x16fc30b84c70992) (w 0x2ecc429834b0332 0x57e0af800f06a6 0x24ba201c5a510ad 0x16b442b45a59112)) (q (w 0x24be3e686f68b7f 0x16ec0bb8171124d 0x27ce0078138924f 0xd52634c3b11091) (w 0x1872646c16702f2 0x3c407a84f10a0e 0x32a607d861c8a0f 0x141c26d8503091a))) (q (q (w 0x10ea246c577098e 0x141e59e841d128e 0x15aa407c80f0c41 0x27b431049019202) (w 0xfec2838cf493db 0x3092283c81d1a4a 0x131c36e8c258a1a 0x3316008848c996f)) (q (w 0x4e42148c5309e5 0x29ec2784cd18e7e 0x1334135842c99ab 0x1a4032867099bf) (w 0xfec2bb8a3c99e7 0x11bc68cc81d1a2b 0x164a6a2ccf51a4a 0x310a2c9cc9715d2)))) (q (q (q (w 0x15bc3114d4b8a22 0x35464298d4510ba 0x191a67dcd4519f5 0xd245d04d6f8762) (w 0x2e866a2885d1092 0x14042cd83391041 0x337451e8c43086e 0x199c2378bc70aee)) (q (w 0x351442e8d510ac2 0x2e8442b8cff19f6 0x21744248349105a 0x7fc4e843399a8a) (w 0x12f4333848b0e52 0x4ec3ed846f0972 0x251c03781d31396 0x1cb45428cfb0ac2))) (q (q (w 0x213c6a884990ad6 0x27441a4882c93a3 0x21246a2885d0672 0x1e541a588488673) (w 0xce66a2885d0672 0x21524e8c46f1a95 0x219428083990fee 0x217c62184b913a2)) (q (w 0x35442b0846f0932 0x1e5440485788973 0x1ee425c8105191e 0x21644258c4313a2) (w 0x351442e8d5108de 0xb1a25cc33919f6 0x32723fbc8fb12ea 0x33fc404c39907f6)))))) (q (q (q (q (q (w 0x25d61a9812b105a 0x312c2f7858d0669 0x247439a86070e62 0x1c9c5fa86cf0dda) (w 0x2f2c1d6872d0e46 0x1e540a682e911f6 0x1fdc1c6837f12ea 0x212c257877505ee)) (q (w 0x11f419c849910b2 0x190c23784b90e52 0x217c6a885610cce 0x16366a2885d19f6) (w 0x1c542c987f310ad 0x1f6c41686f103fe 0x62c39c805f00ca 0x5340c7877103a6))) (q (q (w 0x74e0dd87f91096 0x1e542c9c5c512b5 0x1c84542891503a6 0x213c25e856b0e5a) (w 0x251c24c86670b1a 0x1214244833919f6 0x158425c87290916 0x4020e9cd451aa2)) (q (w 0x74c428846f16a2 0xce66a88561128e 0x5c422f82651919 0x310c08b826b0ff2) (w 0x74c428846f17f2 0x9ae4a38d4510ba 0x2194082896b07b1 0x217c288833b0f72)))) (q (q (q (w 0x1c0435b89730ace 0x215222fc75f0eba 0x19042ec85db0b12 0x219416c8cf9006e) (w 0x1f6c22f85110676 0x13bc08b843704d6 0x2fe462185010672 0x354467d81d310a2)) (q (w 0x11bc6a2885d10be 0x21720e9c499128e 0x2f74324426b8a0e 0xb661dd81450c42) (w 0xce629783b70c95 0x15a222fc1710e7d 0x2cb427a448b8a5e 0x12f603c843c8973))) (q (q (w 0xb62280c0851759 0x114c1ba42d98a5e 0x16360398d3686eb 0x213a2f7c50710a1) (w 0x181e67a85c119d6 0x26ea324c42909e5 0x1ce433b4715898e 0x2a341c68b1b0dae)) (q (w 0x1aec1ec83dd163e 0x1dac37b86a10dda 0x212c1dd844f0f9a 0x212401e885f10b2) (w 0x1f6c09d87951666 0x29b428e871502ee 0x29ea398c4c7109e 0x29b43988861136a))))) (q (q (q (q (w 0x213c20f8715009e 0x74c5a54715898e 0x1c56427841f0e2a 0xcea398c12d1399) (w 0x64e62981930066 0x289c27f8439080d 0x14c39f811f0676 0x282c39884f30daa)) (q (w 0x100a0c9c193098e 0x213c202885502be 0x4b442e833b07fa 0x26820afc50718a6) (w 0x263c4d644038c56 0x16ac38a44078f72 0x47c66883ed10ae 0x3354513812d0256))) (q (q (w 0x57c27987f910c2 0x101c56c4731898e 0x101c0dd89d4880f 0x1b5428e87310c86) (w 0x217442f8a0b1766 0x131c0c9815f0a0e 0x188c65b866682bf 0x26fc42741938c86)) (q (w 0x215c5d185ab04ca 0x4cc46f41938326 0x282c07883ec880f 0x117a283c1011676) (w 0x6c44fc445f82ee 0x1cc600b89f28363 0x196a135c19304d5 0xa8449147358c66)))) (q (q (q (w 0x33e401784448543 0x168442a8a8107f6 0x3ec410477182be 0x215c39f8bc70aee) (w 0x16dc2d5826510aa 0x131c31185c5105a 0x2bd4429826b10c2 0x218442e8b3b1416)) (q (w 0x35b2132c84f04d6 0xb7c2fd47f38c4e 0xff43528b2891bf 0x21141a987ac928f) (w 0x166c21c81c892d7 0x25d62bb827904fa 0x27824c7c75f0c7d 0x44433749ad8c4e))) (q (q (w 0xdb41588d168cdf 0xdb6267817c8563 0x26ee3cf810f0f85 0x26fe09e81431945) (w 0xea61d983a90ce9 0x27ba4e6c421188d 0x134431b49d189a2 0xcf619e867a8c6f)) (q (w 0x9744d782df067d 0x187453a8c7885bf 0x742bb830b0996 0xcf24d7c28f052a) (w 0x132c36f89af024a 0x494194433d8aee 0x8f42c182bb0dbf 0xc2c2bb825d0536))))))) (q (q (q (q (q (q (w 0x237a4d7c33d003a 0x3dc19f861d0cae 0x166c247830b01e2 0x3de2bb89af0b32) (w 0x8f42c182bb0651 0x3f45bb861c8577 0xaec14d8cd305be 0x15dc00e833d01ee)) (q (w 0x35a45c4401d8616 0x16144f883ea81ef 0x9841f6823f067b 0x742bb85990b2e) (w 0x8fc13a48df81ee 0x135c2c2433d867a 0xf1c30e823d0576 0xb7c19f83730cae))) (q (q (w 0xcf4130859b00b2 0x3dc00e830b0aee 0x7419e40f791be 0x311a00ec0130aee) (w 0x3dc00e82bb8852 0x4c401d401d8aee 0x24e04989fe8077 0x3de3d582d70fd9)) (q (w 0x4c62eb845d0bf5 0xb5e17582f10779 0xb7e2f8862f0035 0xa6a26bcaa50b01) (w 0x32d469043118622 0x237e2f184d68c5f 0xc442bb82750036 0x164130801319a6)))) (q (q (q (w 0x1444398431184ea 0x7224d7c4c909b6 0x15dc55284d717fa 0xfdc21f8bbc93ab) (w 0x10fe2bb8a090842 0x27ce1b982950bad 0x27e619f830b06b9 0x24ec3a5870118ed)) (q (w 0xe243138b9b0e82 0x223a58dc743123a 0x1a04120488f824a 0x47c09682749697) (w 0xfb41f5844096a3 0x2e8623b8a3c9713 0x190416284651341 0x2f4458283df07b2))) (q (q (w 0x1140218ac09747 0x1d0448a874b0dda 0x10546b18c729583 0x184431a8cba975b) (w 0x1ce4025870e97bb 0x5346118579066e 0x1c3e3a58a850dda 0x19c408c8019066d)) (q (w 0xcd200cc6971136 0x1d6234bc33318e6 0x7da5fec50d0a26 0xab41124c23835a) (w 0xab609a8406844b 0x223a0d8c3150361 0x81c6894407825e 0x2a0e5418c2e911f))))) (q (q (q (q (w 0x2fe24b6c42312d9 0x12c5d64bf9890e 0x30be0098c66975b 0xa32512c1ff1449) (w 0x102c24d428d8aee 0x126e66b87aa8817 0x1692477c3ad11dd 0xe3c60945a58a52)) (q (w 0x21ce57e88729827 0x211257ecafd1745 0x16a44714ba38b86 0x2d7e2e48b5e9887) (w 0xbba623c38d1245 0x5413a42ef871a 0x230c2d388c49897 0x319e314863e98a7))) (q (q (w 0x1aaa63bc3530f49 0xe544a646ab8c4e 0x32361ff8584929b 0xd861b183610665) (w 0x2e821b1c5b31145 0xff401d4ba18aee 0x15145364c8f813e 0x2276286889c9947)) (q (w 0x2cd61d88b351add 0x2f4c27185251759 0x16844364cb7829a 0x334667986d29977) (w 0x7da66ac3890369 0x65c0d581d70562 0x154c0fe8cda99af 0x33e62898c5099b7)))) (q (q (q (w 0x238a67dc53d0a86 0x182c6b74d138b56 0x14543a882349a2f 0xc04505813b1a43) (w 0xec41a7885f19f6 0xd2443b8af511ee 0xbdc5254cfb908a 0x217c1808d209497)) (q (w 0x22fc4b5814d069e 0x21141a4887719f6 0x348628a87d099f7 0xd2443b83b119f5) (w 0x2bd447b4cfb908a 0x171467dccfb1a6f 0x2f6a6a5c8af1a8b 0x158454f4085810a))) (q (q (w 0xccc2f48d16953f 0x91448b893b0b3a 0x10641ee839f0dee 0xec4286851318a2) (w 0x1eb40a68cfb05ea 0x2f6e6a288af153e 0x2dca68bc5b911b1 0x33e25edccfb17b6)) (q (w 0x16b447186dd0a1a 0x33ec5ed88bf098e 0x16e467d4bdb9a6e 0x8840648b7299f3) (w 0x27fc37c89b70646 0x352c67d85150ea2 0x217a67cccf911b2 0x2f6c43b8cf9068a)))))) (q (q (q (q (q (w 0x217c0878d2099f3 0x21dc54f87ad068a 0x248a54fccf917b6 0xa0e1438283074e) (w 0x22ba143c42b1259 0x10456049238b56 0xd445d188f29583 0x156c40f4ba3869a)) (q (w 0x5842678a3897b7 0xab443289b89473 0x289c0828b530e2a 0x2184505851d14f6) (w 0x2d4e09d84c704d6 0x2b9e0c58ae70321 0x147c67cc89f0ad5 0x9ac4304cfb8aca))) (q (q (w 0x34de28a87b89a43 0x124401b81970271 0xfec2c486311012 0x1ccc2ec85db10aa) (w 0x3094289856d0ae2 0x1f6c69b81bb03a6 0x64c17a885114d6 0x217c3118af510c2)) (q (w 0x21741a4882d1766 0x65e0a380928327 0x2142535c42116e9 0x149c42d426b84d6) (w 0x28c60c28a3090b7 0xc1e1bf83070469 0x2dd64b9874f19f5 0xf741cf86ff049a)))) (q (q (q (w 0x1bfa126c14d05d6 0x625bac14d16ea 0x1bb45428a870e72 0x1b641c78cfb0e5a) (w 0xc1c60883d90da6 0x217c424824d029a 0x2dd200cc8591096 0x6437b86fb19c2)) (q (w 0x21240a6884b10b2 0x33860a68ce28033 0x1c0a681190315 0x12c56341198002) (w 0x245c48a83370666 0xa2434c81190d42 0xf741ec82eb071e 0x5341838ce11822))) (q (q (w 0x1a6628a88648233 0x245c48a8ac70665 0x6434c8852958f 0x319c228469990be) (w 0x2b1c48e85dd0906 0x1be43a78a771112 0x8d41ec860b0dee 0x212c42c81190d32)) (q (w 0x466424814d10be 0x20b42e28193109d 0x1e5408c861f0692 0x31a443041199766) (w 0x1d3e57a83490d33 0x187c0c98af50d31 0x1a663a781188327 0x1a6453f8193109d))))) (q (q (q (q (w 0x198c69041198232 0x46608c88510c46 0x74c20e877110ad 0x1fe459681170a22) (w 0x464311866714f6 0x188c3338a7b0202 0x185c33641938232 0x11c42c4466d89de)) (q (w 0xfdc4da843b04fa 0x9f423b85888d33 0x64c1fb81d3088a 0x1c541568b628327) (w 0x10c442f84c7144e 0x64c42a8145075e 0xfe604383f88e2b 0x1d3e27a85591585))) (q (q (w 0x117c3a7841d18c9 0x1e5438a87db07f2 0x64c42a811906a6 0x74c58343f983a6) (w 0x29ec333445f810e 0x46430b862309de 0x13bc53d821a8e2b 0x2fbc10c84cf12da)) (q (w 0x117c632841d0e2a 0x64e0c9885507f2 0xfe61db852f149d 0x64e0c983491091) (w 0x117e26385071681 0x1c5630f819304c9 0x2b5416680eb166d 0x78c608818b0e72)))) (q (q (q (w 0x5145568b23171a 0x21842ac87db075e 0x2a1435d893b089e 0x1cb439087010dda) (w 0x1e5438a851d0aca 0x217c425885906a6 0x4644298193109e 0x29c2075c3491092)) (q (w 0x20b42b2872d0e02 0xebc08c885301d6 0x348428e85590fb6 0x131c5558a268327) (w 0x3ac416879516a6 0x29ec2b2872d150a 0x348428e811910a6 0x64c424834b10be))) (q (q (w 0x107c04582088327 0xd545ea873e83c7 0x107c2dc885507fe 0x57c0c980eb105a) (w 0x1a941ff8cfe8413 0x1fe410484f506aa 0x57c0c980eb105a 0xb36017833a8413)) (q (w 0x2f5439f81d3088a 0x21543368355083e 0x57c0c9882d0b72 0x992075c20901d6) (w 0x3ae07581930c3e 0x57e02f81d30889 0x185c0f080311451 0x1aa437f864e8327)))))))) (q (q (q (q (q (q (q (w 0x41415681910f72 0x1114029819309b6 0xbd442a81d30c62 0x57c42f82670b72) (w 0xfcc2e2884f0327 0x5340af818e83a7 0x2e1a0afc0eb10a2 0x33ec0f0c6d905e2)) (q (w 0x1aa454286ff0e5a 0x641d383ad02be 0x212c42c83491092 0x214c075885110be) (w 0x74c41683f30232 0x2a14219818e8413 0x21240a68a0d0e5a 0x3ac428811910a6))) (q (q (w 0x20b41a48209109e 0xe3404c41d383a6 0xa4c320868f0da2 0x1c9c3808539123a) (w 0x129c506872d0e46 0x301c1d683a717ea 0x1d1c0c780650e72 0x2f2c205884b10b2)) (q (w 0x464429885f029a 0x2643928a0c8133 0x214c69688490032 0x74c07588510232) (w 0x28ec5378d228133 0x204a0e9c6e90e32 0x16840e984c5196e 0x305c0af83fb10aa)))) (q (q (q (w 0x5341d6818f0e72 0x212c4248a310032 0x3ac428811910a6 0x1d1c38c8099109e) (w 0x266c0c9415f8dd2 0x26604c884f0b72 0x264416834902bd 0xe9c1d681e082bf)) (q (w 0x33ec1a488490032 0x20b40af86fb0e4a 0x217c42588590132 0x46442980eb10a2) (w 0x2661c78a8a8033 0x3ae1c789630ad5 0x24b208cc38f193d 0x164a0afcbf71412))) (q (q (w 0x64e00c87950c3e 0x1e544ad85b91335 0x2d2a0e9c61f0032 0x2ef451e82b908e2) (w 0x15dc0e981e18392 0x256c2dc885506a6 0x16fc30f80190f2a 0x1e544ad8193109e)) (q (w 0x28fa00cc61f0032 0xf620c9c7230c12 0x6469341d38762 0x21941ec420990c2) (w 0xa4e00c8d3084cb 0xab62bb83fb0e25 0xfce41685b910aa 0x27344f9867d0e7d))))) (q (q (q (q (w 0x2d1c613870b0a1a 0x213c1f9881d0aee 0x217410488530526 0x826430826b0032) (w 0x9ae00c8cbd10b9 0x2144035851510a5 0x19c4022859e87e7 0x9944328c49015a)) (q (w 0x9fc119885507e6 0x17c14e884b10b2 0x24543a1891d012e 0x1c043a489730e82) (w 0x18843a58a850e72 0x6442e885110be 0x312403086708867 0xb9417d83dd0eea))) (q (q (w 0x1c0454287390866 0x1f6c04b86210e96 0x216409d817302de 0x26cc3ca82571096) (w 0x6442e82670656 0x992219c0e7053a 0x1d24380897307e6 0x217442f86210e96)) (q (w 0x1962132c3a50032 0xcfc3ed8265083a 0x824189843308b2 0xfa440e426584ae) (w 0x20721f9c01910ba 0x21c13f82b51936 0x9941f9873f0462 0x8c600c885d04ae)))) (q (q (q (w 0x309c39f80fd17c1 0x33c419f8bdd07d2 0x1fe411883c704ae 0x6442e881d0412) (w 0x64692885c81fb 0x29d452840fd81fa 0x3f413542098536 0x6467a885c81fb)) (q (w 0x99657e856a8463 0x1ce41f243c7871e 0x18ea1f9c4e707d3 0xfa2219c56308ca) (w 0x14a448881471016 0x217407e8cf487d3 0xeb433a40fd8032 0x2a629380a8889f))) (q (q (w 0x217222ccceb1039 0x215229cc01917da 0x217413585b50c0e 0x11fc4bd45938032) (w 0x53431084e70e92 0x14e448a85930f2a 0x217407e88490a4a 0x31ca23fc8530032)) (q (w 0x10cc36886c90b52 0x138c02586090986 0x2164270888909ce 0x11fc13582671096) (w 0x1d0c48e8795029a 0x1d244b98741122a 0x3f442488530c42 0x10ce00c885d10be)))))) (q (q (q (q (q (w 0x214c00c880f10b9 0x1a2c560807088ff 0x129c44f80970e72 0x10cc28f88fb08fe) (w 0x9ac133884b10b2 0x1d2c5428795029a 0x214c310874912e6 0x6442e80fd1092)) (q (w 0x217422c826a81fb 0xa4c42780fd0032 0x17bc00c885d19ea 0x311a07ec01910ba) (w 0x3252135c8f9028a 0x117439a42938292 0x3f4259892a8867 0x6442e8d251a32))) (q (q (w 0xd8436942318462 0x61e5468cf3030e 0x217469284191849 0x33d411880fd0032) (w 0x224200cc01910ba 0x121438f40fd8922 0xd862da88b48463 0x18843a5870104d5)) (q (w 0x116602d844084d7 0x1fa223fc6330cb9 0x30e2248cb7f00d6 0x8d4016814f02a6) (w 0xebc1808a9914d2 0x2a1c1d68c3689c3 0x1b0435f869b022a 0x321229cc02d045a)))) (q (q (q (w 0x1c1a2c9c1d902c6 0x6ac14d880717b6 0x262c0fc81ad035e 0x2842c981ff102a) (w 0x5d438341af8146 0x156c40341758d0a 0x201a2f7c5110b7f 0x1c1a2a0c5410a96)) (q (w 0x201a303c17702e2 0x8d2318c5570aa2 0x18ee5f485271266 0x18c40e6860703e5) (w 0x2d404f80a303fe 0x196642d886c8c0f 0x5d446d866d8f46 0x230c0f980bd0b26))) (q (q (w 0x14540e688d9100e 0xb9441440bd8a22 0x2f20e6cb59185a 0x2d404f80a303fe) (w 0x21b205ec607116a 0x6bc0ba87a3039a 0x7fc16982d1103e 0x236c45a80b5013e)) (q (w 0x275c32c41af9186 0x1cc06a80510f46 0x3540d780e281ab 0x181c45a80b511b2) (w 0x150446185ef11b6 0x144440384870926 0x35605e80a303fe 0x1e8c2c987ff1681))))) (q (q (q (q (w 0x132c43688d910b6 0x230c06a87070d0a 0x2f42f7854111b6 0x27c0518607116a) (w 0xf0c2ad81f6817b 0x22d40d880cc81ab 0x164c43687a310b6 0x205461181f3077e)) (q (w 0x132c38340cd835a 0x67c3ff80731682 0x7bc436885b0f46 0x19b20d7c815077e) (w 0x6bc0f8859302ea 0x236c0668631116a 0x145446c88c301aa 0x205405e829b035a))) (q (q (w 0x201c05b809f0142 0x75405181ff0a22 0x2f61a38ba68147 0x1464066c511100d) (w 0x121c40340d5816e 0xac427f80e108de 0x7cc091881503ae 0x6ac05181ff01aa)) (q (w 0x5d6258850e81ab 0x620d6ca5f1419 0x1a841ce891717e6 0x18ec46d818f0786) (w 0x38402f81751186 0x21b445a837901b6 0x5c407c87a319ae 0x164c0f681ef02de)))) (q (q (q (w 0x20541d280d50276 0x16fa06ac0a303fe 0x2dc06640e189fe 0x14640ff80e103ee) (w 0xde431d80cd91b6 0x3841d880cc81c3 0x2dc2a581f6819b 0x22d406688c30a1e)) (q (w 0x4ec0b7817110da 0x33606a81ab03fe 0x7d427f8519100d 0x7fc0d581f1016e) (w 0x75a066c0d5019a 0x7fc0d580cd0246 0x250c0e240cd8146 0x1a3c44d809b0316))) (q (q (w 0xe9c1d68c4d0da6 0x3862aa8aa881ab 0x3e620e89470881 0x620b7c16b0c91) (w 0x57413a417586a2 0x6c62a78432835f 0x736099812304e9 0x24f20eac1331291)) (q (w 0x303443441d78c4e 0x259c3048a4e83df 0x5c450542b18a4e 0xb440ea827485a3) (w 0x2412169c4c715e6 0x5621dfc9fd145a 0x32741cc4159805a 0x143e2a781168963))))))) (q (q (q (q (q (w 0x2caa2a0cb29198d 0xd0400c45bf8a1e 0x25341ca83e08683 0x17be189827487c3) (w 0x181e3a4897300d5 0xf8631089a707c1 0x5ce0bd817304e9 0x2ada318cba30f59)) (q (w 0x1c041638777040e 0x2e6c3ee82790ebe 0x199c3138b55051a 0xa64145862310f2) (w 0x8cc2c182b50bb2 0x642bb88770712 0x2f34433463b869e 0x18ec57a886b1452))) (q (q (w 0x160c43b85d90712 0xd3c00c85770466 0x196664481c88c77 0x281c433466d8aee) (w 0x884109858107f6 0x21ac43b83890cda 0xd3c00c857715ea 0x143433342138c76)) (q (w 0x313a33ac2130c46 0x188c33386750a26 0x16641e0848f0426 0x135a109c57704e6) (w 0x84c33644d788ee 0x90433642138c76 0x19b65d08bbc8c77 0x84c550467587f6)))) (q (q (q (w 0x1922109c67510ce 0xf7a345c42900ae 0x18dc00f446988d2 0x101423b8bbc8c6f) (w 0x9d434dc577148a 0x253428887c08d4b 0x27fc2e286f9136e 0x4245c746bb8712)) (q (w 0x20d44188717063a 0xbfc1c4857b0d76 0x2f0c02c8311067e 0x9d401e8261139a) (w 0x1a6c31d867d053a 0x194c00e80190692 0x33742bb8bb90c9a 0xc462b086230cce))) (q (q (w 0x21142bb89cd1589 0x15dc33e86a48d77 0xd2418886bb0d4b 0x199c2bb8bb90c9a) (w 0x1a92188c5610c46 0x199c2bb8bb90c9a 0x28da35dc5610c46 0xc443c986bb139a)) (q (w 0xc462bb83490696 0x1b3235dc34b0f59 0x2b1442246c18bce 0x1ba666982088d93) (w 0x2f82188c3110425 0xaec5908313099e 0x193433347078aee 0x15dc4e686230d4a))))) (q (q (q (q (w 0xae415b82408e17 0x1c4e00e8bbd0392 0x1c56389840502e5 0x188c55283970ccd) (w 0x108c5cc87150e26 0xdca1cbc5770b2e 0x1c1c14589930c9a 0x742bb85830d9a)) (q (w 0x2dec3f347078c46 0x45c53e88cf0a3a 0x20e417a88c90a1e 0x86c1458372822f) (w 0x11d408b8af50d82 0xe5c2f48ad10e0e 0x742bb87130e2a 0x2af208bc2130622))) (q (q (w 0xe5e53c86f90c16 0x1a92383c2f513fe 0xa3c1b981311786 0x15dc36081318516) (w 0x1b32389c475003a 0x742bb87130262 0x20e438586b48263 0x4c631181310cc6)) (q (w 0x2ef415c869b0481 0x1a92366c1c9003a 0x1174360828f0bae 0x742bb842b08a6) (w 0x2e6413086cd07f6 0x1b3409885990b2e 0x2a7c46641318aee 0xc4408b81308baf)))) (q (q (q (w 0x45e10983490426 0x4c6351891d1889 0x84e1a481171a35 0x1dda188c5210501) (w 0x12642558443011a 0x13341768c4e8a43 0x10742638acd04f2 0x296a352c62316ce)) (q (w 0x8ac55345218a42 0x2a14341818b0646 0x1eec3af889f021e 0x13e42888c5b14b6) (w 0x21b42ed8871000a 0x27d462746c18712 0x2edc3bb46c18d82 0x21b42ed86c1011a))) (q (q (w 0x21a429084190712 0x199c2ed83890d4a 0x64109886710ee 0xd4c3118797069e) (w 0xd2408b886d10d6 0x144c2868c4e8427 0x23425b84430832 0x1d7c38082c70eee)) (q (w 0xe2408b886d15f6 0x84c43b834f0032 0x2bd443c45218692 0x2b3c1a482130a42) (w 0x84e08b834910da 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(5,140202162249881),(6,1805979735667294212),(9,163),(10,119860593524869),(12,1474612),(13,119860593524871),(14,127008962437301),(15,119860593524883),(16,702641815212294172),(26,7674566192526900969608),(29,59244043621148172366184581),(43,8523413684433464918167),(46,59847953106111429574983815),(53,193520556761119),(54,328795759824764945),(64,112713431916677),(66,7416311779893550694533),(73,270238519308501000),(75,66522131382280),(76,563005485268672541),(78,45199187730642313031055823870435065860),(81,8412431456273702166628),(82,12685050012),(84,4686036011202611175479),(85,389300641935207681905832873525591345864708),(86,1711436586065633340),(87,1040442027995627655),(89,4422080338314117699579800034803847),(94,125356607742073),(95,3800466180030908219465),(96,2213848007114865426452),(98,1035949974515990728),(99,21475344401),(100,127008962584740),(102,68914638489795267929342052),(106,1182042952329075897394301008733570101416165380),(112,9408956492909435781240),(117,563003285104304157),(121,28317776298909169624835092882556359134184931999748),(123,5030609579222663386533486058995832),(124,8523364146486898344072),(126,126457260597391),(127,100067639189659),(128,14899929286),(129,548888),(139,136904701681718),(140,563003285104361501),(142,122060220588185),(148,1040449724912705683),(152,154489773195323),(172,6936816843471758707284663626539014),(173,5903665252851260727429),(175,571996610354788228586070671497),(180,1157562004036354201),(183,1040449725516685447),(185,118209782145156),(186,16711360564),(191,963870386419859607),(193,136354877866025),(195,3456759797626365318940746173074582111040741385),(201,194072191590460),(202,1121523314164293758),(203,3210003707345173159944),(206,125907571515539),(210,1157562003902111840),(211,2150128559605231334346751075393563),(214,53331213402172),(215,716156463525970052),(216,1153061707776221399),(218,8120664112),(219,8301967165713808564359),(220,999917328669024391),(222,1148544913740783817),(223,175930249560117),(228,127008962543780),(229,53331683164208),(230,10537312390),(232,270242367599198216),(233,175930383761463),(234,115462211084421),(235,4686036004055584063548),(240,571997517491852277129686614169),(241,532374972757682964120619630737),(242,1031438677367398553),(245,129757741654180),(247,93095184136492409348857876),(260,77077359874610465344946338),(263,7181353014),(264,8265123245199837044869),(265,136904701190198),(266,123709488029855),(267,125908511432725),(268,118207298977924),(269,1144041314113405126),(270,56825896815999337094086801),(273,38388006738039069622050836),(274,1207024624592855044),(275,3209981193195327004680),(278,10773348923201055662084),(280,8043744301370278731862),(282,279256165937201174),(288,810742502202318980),(289,905331838540906661),(292,2150098843603716459575852614696964),(293,93695551328666361425813529),(294,262472607989657013525521227801),(295,1396172513025081391),(297,589386673847065438610858651662851745628200),(303,1040455772629491847),(305,819750800968704134),(306,7708187255893969360900892949758012),(308,130868507639794965915516969),(309,309521583738395426547699015705),(312,10367286364749420593160),(314,9798992004),(317,17047003262),(320,1819630179841818677),(321,4464409335852402155542),(323,571996610354788228586070671494),(324,1806001728584532012),(326,9187519006130461589670),(328,1040433780048076967),(329,10330505474288394600455),(331,53332622671920),(332,1941645),(333,102266259734690),(336,2454434025279744316572234514898966),(338,8121065517),(339,299612320325492936210538364953),(340,1878069767647412269),(341,13154820243),(342,127008962781385),(344,572010484828979222),(347,14429757573),(349,1040455773166428295),(355,21475328017),(356,1720444884831576111),(358,118210654445701),(360,122060220391571),(361,999917328266420381),(362,62870489056614781230874760),(363,38085074311363111414013982),(364,4686017983607143129113),(365,77075699505508196780597405),(367,77077839584555615481380999),(368,208915598254109),(372,2535563673064448460006931931799569),(374,1040449725181534344),(375,175930249420817),(386,36573695783999581769146393),(387,562984042241646614),(390,136354878521464),(392,792320012448562785433919438901),(395,837769598330101906),(406,1040457422433755271),(407,2213857014314992656406),(412,1720444884026662943),(413,14430011540),(414,8449626698791435518086),(416,12282306612),(432,125358687854678),(433,1008916274606768169),(434,1441221703773904944),(436,1270082716897075218),(437,454892702778335261),(438,64987548150027427373047942),(440,1013429776953188487),(441,139654017376430),(442,1144037465621373086),(446,1819512527667970077),(449,940872212810493491212571754525),(453,109963377582134),(459,97020909196514167320084500),(460,125908175888532),(461,851279847053607069),(463,279253416688271382),(464,7674552683927042113669),(465,1720444885033345118),(468,1751958533391613983),(476,1720444884026351671),(478,311992928758686608703401328670),(479,38388006882151508784439321),(480,127008962560166),(481,1148522919883980959),(482,981897982155915292),(483,7708187255893969360900892949757981),(486,72241841050081336164081814),(487,139650796011678),(488,6198822165229935296552),(490,8781690634856698331304),(493,563005482919755793),(496,563016477431799833),(497,8523413693780588937384),(498,262474421489161483201370275844),(499,175933739221052),(500,56830176156968597781785874137180528665),(501,887298196832829572),(502,896305396087570564),(503,950348591616016516),(504,124804368744580),(505,465552803077886752121695516220810607116306),(508,69827176439839),(513,2535605765745977991584529250631724),(515,99515802632216),(517,436896997912944662),(520,36997716954740925359774937684648262051865944965124),(521,12618036868861837647879),(522,12027736546106405347334),(530,125907571474579),(533,963883583378350214),(534,1035941177416278150),(535,8486466154740724072582),(537,1153061707776245979),(538,8523427204579471048872),(543,1040457421762928775),(548,1040449724913057928),(550,792374722761754633654071697433),(551,14352044305545041469484),(552,15053020595190753755202),(554,923326993851793540),(556,905331288449286279),(557,932334193106534532),(559,8412715214939754872964),(560,65894242622850078675615876),(564,495455338007855152),(565,1148544912465641638),(566,8449626722434090123464),(572,139653278580809),(573,66526292500535),(575,1153061707239350462),(581,1585336894332993567),(582,69823915677937120580886660),(584,871578703107058725798015213593),(589,1013393487498772504),(592,193520556679241),(594,193520556679185),(596,175930249289745),(600,1031436478344364180),(604,67103426737414140121596054),(606,7674750867053080682631),(607,125357748822163),(614,140202431144134),(619,1031448574113202381),(624,37781145719973125499879448),(628,1153061706366836926),(629,270242367599198228),(630,69827377463351),(637,1396146124611698719),(638,228704928907344),(640,7785431311701242953865),(643,999917325649092740),(644,208915598884909),(645,1396185707164639254),(647,140202431144086),(661,1144034165945630846),(662,1585320400517718047),(664,1720444883556851799),(665,1540281106178498585),(666,1013428127752904905),(668,421967749281364223386256700565464404918293),(669,8707894651362471116941),(672,1026938926030569593),(686,279256165802983460),(687,14020912673430744506413),(700,1261055728110739476),(702,140202162643094),(703,125909249695940),(707,11437553330685045284889),(710,62870046294220767264604295),(713,8412431454075081490532),(719,1540298698364862486),(722,3579060197555785949209),(727,28412044404934394966654998),(728,8449613206687204286623),(733,8523395679379461947524),(734,1026943868463743017),(735,77077286110167010842427540),(742,227056332455986),(744,1396214294936739878),(745,4612077861835095908377),(746,110514206810121),(747,16711123040),(754,15906668748),(755,15906472108),(758,1720444884831682607),(759,100617327526020),(762,15436677241),(764,131407076245678),(765,139654017433774),(767,1148544913740849359),(771,207264452108319),(775,1024045),(778,77380661294731186580938902),(786,1031448573240713380),(790,69820152100722944894230553),(791,16644636840),(792,12147720216),(795,8338856175002692501651),(796,1148536115969646727),(797,8523427185336071291012),(802,124830114095222515898785879),(804,1040449725516660871),(807,175930249445405),(810,139653077254172),(812,1040457423171977380),(813,9445881521098660233422),(821,114362699776135),(822,15504023748),(823,14499438108649850052614),(824,1787965337157812228),(825,9371959368633400107029),(826,15504023753),(827,1823994134176776196),(828,1842008532686258180),(829,7748447747163028619411),(830,137454121574547),(831,562984041973194790),(832,936859236566245509),(833,3547445),(834,100615985537171),(836,3318025),(837,69823804979455532377374855),(838,9150490359409638965264),(839,3318029),(840,1148544913002610895),(841,3481873),(843,767611684168060962188527058950),(844,1031437028100194473),(845,15504023685),(846,270246217567690774),(847,1040445877025054856),(851,26297162157928486757777430),(852,3514649),(853,208915733127269),(854,139651399532647),(856,3318043),(857,3416349),(858,123158724870185),(859,3547421),(860,3514655),(861,136901479596056),(862,15436415097),(863,3252517),(865,3350821),(867,92369580335134),(868,13423149180),(869,28790497353),(871,1769972931565568044),(872,14942340130748496445506),(873,1783483730447679532),(874,118211594543254),(875,1819512527466643500),(876,1842030525603495980),(878,1040455223410835663),(879,846776247694688403),(881,51177427936563469212387987540404125700),(882,1040455223679312073),(884,631419243951253399769156255906),(886,3547447),(887,262474119257666047147497807878),(888,19949194611137382822494212),(890,115462211051653),(896,3547457),(897,3318087),(898,756685010740740136),(899,4612172440176049856532),(900,30830486416546749686530052),(902,14610298737421724516418),(903,13909236878833134829593),(904,80273342496892),(908,3449175),(909,51177813408810595619684113652467777542),(911,981902380337037398),(916,15034081436),(917,68726724984873),(919,74960817064825511073480744),(920,810733705035423879),(921,68726724829213),(923,1878069768117198884),(924,153933305790469),(925,1860053722890649650),(926,1008886589873487968),(930,1697925787183579189),(931,3449113),(934,139649252048997),(936,10469482549),(937,125908041670792),(939,1711436586065240109),(940,1117012568181407864),(944,3137845),(945,118210788761747),(948,77380661294709194334920854),(951,711647912471961630),(956,77077544328550300773507217),(957,1819630178432155703),(958,1148555359906676799),(967,14942159953224739758086),(968,1335320),(972,981897982156251301),(973,17248813183),(980,981897982155882520),(985,11363649242107862032389),(986,756688860038086696),(991,983027757818548728225922998276),(998,1860056471401062422),(1002,1540278906014343187),(1003,17047691361),(1008,871606505633623524486425272349),(1017,4686035998008270037021),(1019,6510051345),(1021,124830113842983000930181145),(1022,8265069197059324772488),(1023,7416307274094698725521),(1024,125907571605652),(1025,15906472125),(1026,1396163716932083743),(1027,1026940575633997924),(1028,125907773235348),(1029,1540282755445891091),(1030,127007083225174),(1031,8120967248),(1033,1396163716931960851),(1035,1144031963700273247),(1036,562984041973194774),(1037,13422788729),(1040,9482775003198496850098),(1042,9408965504507206557855),(1045,125356540370998),(1049,15302459513),(1056,38388006882169101574660118),(1062,15301836921),(1069,4686035998007800291353),(1073,572025879535558750),(1074,98966516506685),(1081,1783634381123854382),(1086,900819991636017215),(1088,125357748355193),(1090,68727665008700),(1091,99516138307731),(1092,15237433991081979469849),(1094,1000287590490664064107285938198),(1095,8301967182756440096913),(1097,270245118056202276),(1099,1116972980930379896),(1102,123708884189256),(1103,15053020599039849799746),(1109,720660063086338184),(1116,9408961000907109638327),(1117,5030552625516973389041000359534712),(1124,1008926177124515936),(1130,28317776302989068642130713966038496449290116964356),(1135,8449626719135353905325),(1140,1396207697866973206),(1142,1387177408666705956),(1143,66524144853014),(1144,175926021685289),(1148,175925887426591),(1150,126456051998774),(1151,176480005750844),(1152,436893145997950996),(1153,1720444885033271358),(1155,69820152100728444130148407),(1156,125359358738473),(1157,3468379737509561810964),(1158,423386198627786759),(1159,3579060201952221798408),(1161,13422616643),(1162,3383639),(1163,3383607),(1164,71939609054679745840750600),(1165,14093884498192760234015),(1166,3416445),(1167,3121505),(1168,100066833662005),(1169,13422788711),(1170,131401304367238),(1171,8523395679379462021252),(1172,572010482547023901),(1174,8523413684433464918150),(1175,1445725305682976790),(1176,14430027926),(1178,1396149973036736534),(1179,572025878662783007),(1180,5866771764703707332743),(1181,3383679),(1183,572025877991751711),(1184,56826191963905616159858828),(1186,1711437685778194461),(1189,115462211281029),(1190,11363757328498918924313),(1191,1387154318519672857),(1192,2892061),(1193,175930383761439),(1194,3121473),(1195,20871651408),(1196,13909236889828251287559),(1197,84120693014568),(1198,3121461),(1199,1396163716931960863),(1200,140202162249878),(1202,591805162583386717836973244550),(1204,436900846740586566),(1205,136897519484952),(1206,1040455773166649551),(1207,122060220211335),(1208,1040455773166575782),(1209,3514721),(1210,1040457421494231177),(1211,436900846270644272),(1212,1144014372185038888),(1213,235851754487888),(1214,1040449725517078678),(1215,1441321209106374676),(1216,436893148346916881),(1217,563017030140936221),(1218,7748667831708851914846762539794462),(1219,1720444884831944759),(1220,8449514108251398111364),(1222,4612240021110173220910),(1223,237502901207100),(1224,23624147041),(1226,756688860037414952),(1227,20871364656),(1228,3514653),(1230,69827109331031),(1231,226505905651792),(1232,262470492037476332793191841836),(1233,896315842521899142),(1234,7933005284632488460420),(1236,563016477431971876),(1237,109961766314014),(1238,169883070341180),(1239,986396082614501511),(1240,6198831172421740118044),(1241,84116263829544),(1242,112713432350856),(1243,3416373),(1244,53332622671913),(1245,7895909108658213396501),(1246,125354527105048),(1247,262463237929012188375112933380),(1248,3137857),(1249,25703202864),(1250,68916667739741308687400985),(1251,725165861937872926),(1252,3448953),(1253,1261055726500126728),(1255,1927609364018274324),(1256,124259512238227),(1257,53332152868895),(1258,571997517196726894896272965764),(1260,3210012724991399206937),(1261,4612235486722340921369),(1262,208915598712892),(1263,3456759802610970293228846808983953707041439748),(1264,169882936098876),(1265,4612235490570833002516),(1266,270245117452124180),(1267,454896551270359060),(1268,279256163923705876),(1269,208915733127228),(1270,66522131365896),(1271,124259512500402),(1272,125909249327237),(1273,1144052310102196423),(1275,15302459560),(1276,74960411403106120388247702),(1277,1445688469291941908),(1278,11437553313092724842521),(1279,21475328041),(1280,114362699776009),(1281,1040457422434017446),(1282,1040449724912951449),(1283,4612122907727444221988),(1284,127008760733831),(1285,14899929238),(1286,23623114825),(1287,4686035977664687652902),(1288,15503769763),(1289,115461875736729),(1290,1396185707164614694),(1291,26296350433634148675690504),(1292,9150292209824074612856),(1293,110514207260805),(1294,69827377479740),(1295,208924054626364),(1296,1121527164602982526),(1297,2287666511357753401369),(1298,549700692145365843257385468049),(1299,14094540948),(1300,125909249630372),(1301,1008859096713429016),(1303,4219238902654275056262650025615400),(1305,1040445876621869191),(1306,125354526449688),(1307,109961363660824),(1308,1148541614467260563),(1309,252559716987521837668862312452),(1310,125909249654980),(1311,229256563998780),(1312,563017030140936252),(1313,563017030140821564),(1315,1387141674270367780),(1316,125354929758238),(1317,175930383720465),(1318,1396149973036736550),(1321,130857387729094),(1322,8449626694393858932872),(1323,1387141674538803220),(1324,1396185707164639270),(1325,563009333559427132),(1326,8120680496),(1328,53332622688316),(1329,62870636653085369849487502),(1330,68727664525341),(1331,109961632350269),(1332,279256165802983444),(1333,1040445876621942919),(1334,122060220809351),(1337,77380661294708645384437919),(1338,1148555905367113890),(1339,563017030878871612),(1340,563017030878797872),(1344,125908511432852),(1345,572025879065452597),(1346,3547417),(1347,1396163717401862163),(1348,193520556818449),(1351,1013429776953188485),(1352,1026930674592751688),(1353,136354743648297),(1354,16644866089),(1355,1031448573240516772),(1356,562984041838952484),(1357,15302459433),(1358,193522570109019),(1359,16711950460),(1361,1720444885033345086),(1362,125908712800453),(1363,15089828501747556081668),(1365,153941627314198),(1367,1950163645703176214),(1368,30528070408622419048865812),(1369,117661167321174),(1370,1396146124611698710),(1372,25300836446),(1373,1585328098240086065),(1375,1148536116573946015),(1376,1697904891965546503),(1377,17047691488),(1379,15237402456538739040278),(1380,1067465825119142024),(1381,7674777890300112208007),(1382,1148536116574019785),(1385,9150589481488032718968),(1386,1261048030455603207),(1387,563005485268672565),(1388,1144037465621381278),(1389,1878069768117198868),(1390,1589839391965487124),(1391,619042261483807790925434208406),(1392,1071983720276877513),(1393,252559716987521837670137520149),(1394,8228216240753963761694),(1395,123622995624126564679229460),(1396,53199119357155448965939336),(1397,23623114829),(1398,1441220604396478512),(1399,9371914363979785339006),(1400,8523413693230765883526),(1402,17114800353),(1403,13023973324872827199510),(1404,25502244924),(1405,1711437685778587708),(1406,940931148534549566186618110012),(1407,15436906723),(1408,999917328669073543),(1409,968387732626989206),(1410,25502392379),(1411,114362699284613),(1412,9150584977886995742750),(1413,74960337607122626161082516),(1414,13825712261),(1415,1040453574143393993),(1416,14698446996),(1417,563016477566214180),(1418,1711543788650332205),(1419,66522131382292),(1420,1004420922860339230),(1421,1697926886896156725),(1422,127008962281581),(1423,175930384293947),(1425,175930249535519),(1426,7895945109968381460552),(1427,9408965513853189996734),(1428,127008023060630),(1429,1008926177392558228),(1430,8043748802220925706402),(1431,3210003715043230998553),(1432,1148548762098712766),(1433,968389382095954055),(1434,572024230267813943),(1436,1711436585125765173),(1437,14899929223),(1438,127008492937417),(1439,1040449725382860936),(1440,1026936177184374916),(1441,69825498415135),(1442,572025878663061564),(1444,8412697195593711812805),(1446,465557791212017646649586086181093417222169),(1447,1400633229484130312),(1448,10268876934),(1450,4686036011753104908319),(1451,114362699792517),(1452,4685909891718528237593),(1453,15301836903),(1454,69827377422365),(1455,1711466822836895851),(1456,4611956264643680509977),(1458,118210990350469),(1459,9482774998799712067750),(1460,126459138850857),(1461,792313664997628419433094897693),(1462,7674750867053080666247),(1463,178283314408939000453610389508),(1464,968389382498754719),(1465,15436054569),(1466,6510915955380175863100593183858694),(1467,17047707834),(1468,614079014723409830200397185172),(1470,125358687567913),(1471,8412530502476195242009),(1472,7895918079571503816727),(1473,139654017458350),(1474,1026920227554115624),(1476,7416320781044350500996),(1477,229256563998821),(1479,51177306242105847302383458256748167174),(1480,8120967262),(1481,109961364316184),(1482,6641530497904686121015),(1483,1121527164602957950),(1484,1148554810150936802),(1485,1711436586065690677),(1486,68009825913684786888851607),(1487,2213857015965065404436),(1490,209463475421264),(1491,15302197369),(1492,571997517049143922462152646789),(1493,4686035996356855111709),(1494,30830486416546752706707495),(1495,1035911483957256216),(1496,8486470663288422318214),(1498,4612122919274128310294),(1500,1121527164602957921),(1501,129757876101284),(1502,129757876101316),(1503,6752265023136403062824),(1504,815243901531111464),(1506,9408843898517549547550),(1507,1121527164602982497),(1508,1040449725382860996),(1509,53332421566486),(1511,563003284903239740),(1512,208928685137965),(1513,12617964804669589348377),(1515,11363649242107862130708),(1516,923348437818704008),(1519,544969643463712790),(1520,1126026915805282482),(1521,945868635180155013),(1522,114859317201752446468587540),(1523,118211594215559),(1525,1040455773166289031),(1528,119687567288493311217205314),(1529,11437373172956055117849),(1530,37782953658532082238308398),(1532,14430118095),(1533,8523395679382683246727),(1534,136354543026296),(1535,15301369897),(1536,9372022460269601341576),(1537,1148555910400819431),(1538,1013420430231478408),(1540,14093884498192760496183),(1541,130857387704455),(1542,1387141674270367764),(1543,940927525594490895379229745202),(1545,68726724886557),(1546,7139670653093636008748580189093932),(1547,103374594950219900188172295),(1548,208915733127276),(1549,262474118076930293647676858374),(1550,1540282755446136851),(1551,819750800968704151),(1552,4685909891719534927894),(1555,127008962322565),(1556,262473513614020486333089488900),(1557,9445881505703953678511),(1558,4685968444013389733913),(1559,77380661294707545067479190),(1560,1819524075560099884),(1561,1860039978256883743),(1562,14647106643980540108804),(1565,193520556818505),(1566,8296352310013454361379438493581316),(1567,1711436585125773371),(1568,1387164214124453908),(1569,15436054649),(1570,208915598770235),(1572,1783483730783207455),(1573,981897982155833478),(1574,1819512527802261548),(1576,119860593524860),(1577,1035953273653952553),(1578,13909236889828251312135),(1579,981897982156013608),(1580,77077249176143169047486504),(1581,208915598770229),(1582,1387176309222187044),(1583,435612606965043339685143058709363996901382),(1584,1819512527668027438),(1585,756690507694317608),(1587,208915598630972),(1589,8264848494286016135264),(1590,14315123785353289572356),(1591,1387164214124494893),(1592,8120623151),(1594,136900539498520),(1595,1121522762394681368),(1596,1144041314113142950),(1597,8449491581455825961093),(1598,9150301217023463555192),(1599,1117016416471720056),(1600,9150598493085333971064),(1601,9408956492908697215096),(1603,15906414781),(1605,463924093772226582),(1606,1031448572972007557),(1607,60755200895666459170111621),(1608,1148555357825917087),(1609,815249950523097250),(1611,837766848812695697),(1612,77077839584549018143350918),(1614,125908243022020),(1616,231985618279807768216952967456761655953773283605053444),(1617,1148541614467727495),(1618,21475328045),(1619,3800421137435417001991),(1620,1126024165750661267),(1621,1261055726500126740),(1622,125909249589285),(1623,1950091627557322772),(1624,136354743648329),(1625,9150490368207477612664),(1626,13423149177),(1628,125359358943328),(1629,125356540223542),(1631,762601289780520574314646487046),(1632,8818480529768602697864),(1633,1071983718800367782),(1634,8523427206779433664659),(1635,15436906617),(1636,810742502202318983),(1637,8707894651362471190696),(1638,1261055727171215367),(1639,1819630178432172085),(1640,2150116177182228783602249391816713),(1641,1148544913941913775),(1642,68727597342768),(1644,1842030525939114028),(1645,77077101530108245583274134),(1646,1148554809681158351),(1647,77077507502626044510847176),(1648,1445703312832929799),(1650,224857241894961),(1651,1117015865172369504),(1652,140202833797270),(1654,124809201172684),(1655,125354795540508),(1657,14647043593583743614985),(1659,3813863041891659532259938387156788760100937750),(1660,15054128489496455102530),(1661,15054128489496455077954),(1662,6247244631740855176926266120110086),(1664,109962437894184),(1665,125357748715560),(1666,69823509768493911933911064),(1667,125355601100824),(1668,136352864600105),(1669,98967322034231),(1670,125354794885148),(1671,30831113605845255811284996),(1672,67103020796430335752716433),(1673,15436054601),(1674,127008962609353),(1675,15301836841),(1678,109961766969374),(1679,136354744303736),(1684,8522967772538641768473),(1685,4685909891718528278550),(1687,126454038732824),(1689,1540282755714834454),(1690,11275468849),(1692,1076480171736342663),(1693,10773348923201055662093),(1694,2213857015963387609108),(1695,247727118509875222),(1696,3210003715043230982169),(1697,28412966764657727445843988),(1699,1026913080930017320),(1700,3210003715043230949396),(1702,15436677161),(1703,15436677288),(1705,936859236566245521),(1706,1012738318503066872746860396548),(1707,8043721778971679006760),(1708,1033125767164584837124),(1709,14499618258134516482092),(1710,1040445326866129032),(1711,7140200494150643926110192521371677),(1712,15089733919008555704326),(1714,126454307168284),(1715,65894242622850079749456006),(1716,15369576611),(1717,123158725075040),(1718,4612235510914549719069),(1719,1720444884832075831)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2735175 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21b410985b9105d 0x5dc3244521822e 0x16e41a587928d4b 0x1b62360c2130a42) (w 0xd2c29046cd871a 0x1b0608b86c10f46 0x1482385caf5108d 0xfd462b4713868a)) (q (w 0x17c22184450832 0x20dc286814b0312 0x2a1434184b719fa 0x1d7c69a82eb042a) (w 0x2d5457d8a790fb2 0x20d457a88470c4e 0x176c08783950b6e 0x20fc418883b0f6e))) (q (q (w 0x26dc48e8be48e2b 0x2bd417a864f0df2 0x343400c810f072a 0x84c29081170e2a) (w 0x1c4c00c85150d82 0x45c54d46c1953e 0x1c4e10981171a06 0xbac5428cab0779)) (q (w 0x29dc31e8a790ebe 0xc74620860b0606 0x1a7a38ac5db0712 0x1dcc2888c571aae) (w 0x25cc67d469f80be 0xb1c03086ff0cf2 0x43c3db85190d3e 0x20c441f81110212)))) (q (q (q (w 0x2ce4672469f8712 0x1be43af8cfb07be 0x1b844db868312e6 0x4c40c747178712) (w 0xef2098caa70db2 0x2a1448e89cb1672 0x4c467d872d0e46 0xf7c0df82eb05e2)) (q (w 0x2a9c67d41318712 0x1d1c4b9818f0e4b 0x1a7c09886fb0dfe 0x190c38b87150222) (w 0x21142ed86230cce 0x20c441d8793106e 0x1b041098117107e 0x14841a280190696))) (q (q (w 0x19e467d41318e26 0x1d1c4b98ccd0d3f 0xe244ff86fb0dfe 0x16e446988b511b2) (w 0xd1400c81090222 0x25cc5738cfa8e27 0x27fc37d86ff0e8e 0x345c2dc838911a6)) (q (w 0x2df41a28bff0032 0x148408b8bff0e26 0x45c0988a350262 0x20d2098c5210696) (w 0x1d744b98a0d1172 0x20ec42285db18b6 0x1c4c45c8a9a8e27 0x14841a280190262))))) (q (q (q (q (w 0x1b0456181170426 0x14865bf80188263 0x84c389c9091071 0x45e09886c1022e) (w 0x4c61c3810f13cd 0x62109c61712f9 0x1fc13f46c1869e 0x1c5648787ee80ff)) (q (w 0x300238bc9c11205 0xf0449682dd00a2 0xb762bb81170656 0xf1a393c06d0f11) (w 0x11bc21d473598ce 0x304c3e9473f87ea 0x199c2ed82f70a2a 0x1e2413d80c911b6))) (q (q (w 0x1d3e31188f7011a 0x2723b8c6a9139d 0x17843478043008e 0x316c115888d1476) (w 0xaa43498335129a 0x245c4db891d0e6e 0xeb437b86f90dfa 0xcac00289d907be)) (q (w 0x11e1c4814d0602 0x199c289850d0a55 0x199a04ec6230832 0x188c04e84430ade) (w 0x32446d874d0e9e 0xc3c36f409d84f6 0xdae180836a8a57 0x34ca36fc3671341)))) (q (q (q (w 0xe3c32a474d8a3e 0x22c232ac8f70cce 0x1caa3a7c09d08f2 0x1dd647b88470caa) (w 0x1ebc32a80df0e4d 0x12543ba835304f2 0x2e0c1b985fb0782 0xa642f3828b056a)) (q (w 0x15dc51085830bb2 0x274458827b0e9e 0x199a06fc62308e6 0xd3c3d780190ce6) (w 0x160c2ec877506a6 0x37c13d874f0aee 0xe5456e40df8c46 0xe3c037809286e7))) (q (q (w 0x37c0e484788127 0x27604e88b104f6 0x2d0206fcc030cc1 0x1b6467d427b961a) (w 0x2be41ef829f08e7 0x24744b986f70636 0x1b9c3758917136e 0x167c31f44798712)) (q (w 0x1a8448e89150bf7 0x10c025818f0d46 0xe9c23c83351476 0x141c489d9075a) (w 0x424180814d0656 0x16dc45744798222 0x245c079827f011a 0x88414f82e50f0e)))))) (q (q (q (q (q (w 0x285c0e882c70d42 0x28ec0218ce1031e 0x5341958005048a 0x23ac08881090602) (w 0xe9c1d6826708f2 0x130c67c404393b2 0x19dc36c80450d4e 0x63c1ef877b053e)) (q (w 0x1aa44b986f70636 0x1b9c3758917136e 0xcac0028043066a 0x4440848301029a) (w 0x162c133847911d6 0x45c4ec83a7075a 0x130e4cb8bf28087 0x37e2f8855b01bd))) (q (q (w 0x144406f851918a1 0xe941d787ef0cab 0x2ba2261c1170986 0xbdc3c381ff016e) (w 0x19541e1851918a2 0x195617280130a22 0x17c32a89d30fdd 0x2fcc37586a9031e)) (q (w 0x53402184c307a6 0x99c04e84790fa2 0x10e087858b022e 0x1f44231851118a1) (w 0x149428f894f0da2 0x1a5c025890b17a6 0x313436780df0d8a 0x142c588eb0fde)))) (q (q (q (w 0x1a8c4db82670656 0xc0419a8c33122a 0x2fcc1d383ad074a 0x5340c586a1122e) (w 0xe24606404b822e 0x1bfc4bf804b01bf 0x62c35186a9136e 0x27408b814d0086)) (q (w 0x1b641d6824c8087 0x12e195800519f6 0x1aa448e86ff1629 0x12a23cc38d0d46) (w 0x33845ba8973074e 0x130e19580050dfe 0x2dba183c3a7060d 0xba41ec8a87030e))) (q (q (w 0x130c1958005049a 0x2a140c78c170e72 0x1c8448a872d0dda 0x61e0a683070096) (w 0x61c1d684111899 0x24540c78739182e 0x1cb439086ed150a 0xc1c19580050096)) (q (w 0xe3c0d64187829a 0x104602186c0849b 0x1b4a32ac2f712ed 0xe9c178802d0f7e) (w 0xf7c18e831b075a 0x1c04341891507b2 0x142b4872d0e42 0x19ce25383010656))))) (q (q (q (q (w 0x103e0ab840f09cd 0xe24353c5dd14b5 0x1c9c368877a8e4f 0xcac00285250a3e) (w 0x3362393c3890e02 0xe2438083d90c1e 0xbc40468ca08e9f 0x1e741d683a705ca)) (q (w 0x1433983d907be 0x1bb438087a70656 0xc7418d802d0442 0x19543b683010d06) (w 0x10441c487a70e4e 0x34142214655822e 0x1db427c808d088a 0x129c255889f0f3a))) (q (q (w 0x143a786550932 0x10443d381170656 0xfec4ee87a28cab 0x1e743b6808d088a) (w 0x19ce24c84a70956 0x15aa393cd390885 0x1954396875f0ce6 0x190c1a780190712)) (q (w 0x1a0c38d81d68cab 0xc041c4815702a2 0x302400c88410ed6 0xcac002834f0762) (w 0x2742938267022e 0xb0c12941518caa 0xc740ab815883af 0x1a0c38c850b0636)))) (q (q (q (w 0x2eac3b587670dda 0x13820accc091686 0x156449342538712 0xb0c129878c8587) (w 0x1a4408b878b161a 0x4ec2874253898e 0x29a4082869d1656 0xe242b08301075e)) (q (w 0x1fa270c1bb098e 0x12a41ef876d05ca 0x176c62d875f0e02 0x309c15b81950f46) (w 0x1e342ac82c309de 0x199c321825309c2 0x45c3cf84c70c46 0x25ac1c485610f22))) (q (q (w 0x99c1a7801906a6 0xd4c133896b02a2 0x16642f48d6e80ff 0x283c3aa82451276) (w 0x142a0a8c62713d6 0x15d4376873b09be 0x5445ca875f0eaa 0x189c180851513d6)) (q (w 0x1ea20cac0190712 0x131c36e8a270a1a 0x88c08281950f3e 0x175c04e83890762) (w 0x1fc3d086230cc6 0x45c1a9834f0032 0x656016867680ff 0xc746378c4d02ae))))))) (q (q (q (q (q (q (w 0x293419a88130636 0xcac00286ed0d06 0x257462d41578602 0x137e1d8822284a7) (w 0x341a270c16b04e9 0x19d451b457580fe 0x15d603f87930aea 0x195608b83b10139)) (q (w 0x19ce3f485b90fb1 0x57c143812b1271 0x3c0ad892482bf 0x56e0b382c303f2) (w 0x1a02042c0851311 0x2e241ff8ba908de 0x31ac042819902ba 0x45c195857702be))) (q (q (w 0x58c66d88c8810b 0x56c0af8085087e 0x28840d28651138e 0x16e4461857719ba) (w 0x20e4321832b0632 0x5d4042c7e7022e 0x195457a83af0c46 0x1e4403f8117074a)) (q (w 0x10d435a415b8aea 0x1bdc48b88051166 0x194c2eb808515da 0x6438986231442) (w 0x20e419582f506a2 0x15d43c88643022e 0x216561807f02b6 0x2720afc30104d1)))) (q (q (q (w 0x13842dd419995ea 0x189c0af898e834b 0xe244f542698712 0x175c1a88019087f) (w 0xc6c2f68ae289c3 0x1a0c49d850b14b2 0x13843af87550dda 0xc041c4822304d2)) (q (w 0x162c31383510032 0x175c08b832b000a 0x9220adc57502b6 0x18ac526833301d2) (w 0x9a6180832b000a 0x216042815b0331 0xfec2bb835103c1 0x666147831682b7))) (q (q (w 0xa1c1a885e31991 0x33745de81c9147a 0x78608b832b0aee 0x6960d281610b75) (w 0x2c0a143c6510d36 0x115c4ea44e182ce 0x155c080450b85be 0x10643bc44238846)) (q (w 0x2e642f8827a8bc7 0x163213dc6190c36 0x33413a458d8406 0xb5415a8cca819b) (w 0x2594045835101ca 0x45c1958577178e 0xfaa2f6c08500fe 0x22c1fe85931156))))) (q (q (q (q (w 0x2c32045c2031aa6 0x1f1c06683a1016e 0x229417a84a70232 0x21403f883b0116) (w 0x16342f6808b8f22 0x14ea066c5750406 0x1fc2bb83510532 0x1acc0d081c28533)) (q (w 0xf7c1e186f903e2 0x1cc07182e50566 0x25410181630162 0xe3c276809d0116) (w 0x33414c80a30f8e 0x22e2ba8791022e 0x18ec04ac19905bd 0xcac1a886230cce))) (q (q (w 0x15dc2b0807f022e 0x28e00b8085178e 0x2082066c3510481 0x3320ccc5f31926) (w 0x114c2bb88df00fe 0x18940e440cd88ae 0xcac4b280a3019a 0x15dc2ba807f022e)) (q (w 0x28ca051c085178e 0x194c0fd40cd9412 0x1e6404e81b30aa6 0x2ef449d83f71812) (w 0x57418d82b90db6 0x10641f682210482 0x33449689250192 0xd4400c83010712)))) (q (q (q (w 0x45c19580a30c46 0x15dc2ba879100fe 0x1a02051c085178e 0x28c007896507fe) (w 0x45c1958577178e 0x28e2ba808500fe 0x45c19589651731 0xe2425589808343)) (q (w 0x1fc41d83510032 0x22c0518783010a 0xe244c0408b8aea 0x126404283510032) (w 0x2a6a051c07f1076 0x144428c8807095e 0x126404281190f8e 0x20ec17a80a30f06))) (q (q (w 0x28e2ba808b00fe 0x2f1c244815b08d9 0x1fc04580a30aee 0x22e2ba80850ac2) (w 0x1bb41ef88050d8d 0x27fc3ec40a38e02 0x157439b83af0df2 0x316c2ec85830442)) (q (w 0xc041c480a30ebe 0x1fc08b83510032 0x15d2051c5770aea 0x20640ba41b386a2) (w 0x28c3f483af02aa 0x22e2ba81170116 0x15d40ad807f1566 0x22e04588b500fe)))))) (q (q (q (q (q (w 0x20da051c62707f1 0x70e045807f0b72 0x316a097c12f0031 0xbdc1ef86f9123a) (w 0x2c4400a41c98712 0x574382808107fa 0x1dcc2f187ff02c6 0xd4400c807f0392)) (q (w 0x414129831c82bb 0x57433341c98712 0x340404285610c46 0x1fc2ed85b90392) (w 0x6408b83010116 0x8d20aec57506a2 0x16e43ec83af02aa 0x20d20e4c3010712))) (q (q (w 0x6cc00c41f18b72 0x1fc0e1815d0392 0x20ea045c08b022e 0x2afc333415d8bb6) (w 0xf8c20e86230c2e 0x158403f81170656 0x22a0d9c08b010a 0x2142b08ac30016)) (q (w 0x1fa421a89aa8387 0x22c08b832b0b72 0x70e0e1807f0fb2 0x1e4c3c681b3146d) (w 0x23a20d9c07f0386 0x70e279859d0276 0x316c31f82690e35 0xb419580050c1e)))) (q (q (q (w 0x245c1808a691532 0x247457c89b70dee 0x54c1c483d90df2 0xe241d78a6901d2) (w 0xebc00c88190602 0xd440a9c1b3022e 0x208418782188393 0x2f1c311869b0d16)) (q (w 0x2742dc87a30aee 0xf7437b893b1236 0x7243c982f5098e 0xebc045807f0656) (w 0x6cc0a98085022e 0xcac10983e28117 0x22c46c4153822e 0x2f1c14386228367))) (q (q (w 0x6ce3c880850366 0x18ec20080170129 0x56c34d81e10342 0x1fc08b832b06a2) (w 0x23640428bc70aee 0x22c3d6808b0366 0x21604285611586 0x25608f816f04e9)) (q (w 0x211208fc4b50889 0x22c03f815b8b72 0x2bdc55d407f810a 0x2d41e581f6810b) (w 0xb6c1cd821c8117 0x22e09081ab0116 0x12c1c685df0e55 0x204a025c14d060e))))) (q (q (q (q (w 0x193c0c586f104da 0x1cb438086ed150a 0x1403380630096 0x12e17a814d0656) (w 0x2d5a033c2dd14a5 0x15643334121951e 0x6ae0a68b808343 0x6ce1d88d35073d)) (q (w 0x726289850d0035 0x72413a850d003d 0x72600c894b0a26 0x20ec3e3838f11e1) (w 0x1d94380891d0d56 0x2e413141e18ed6 0x2cd205cc59d092e 0x7846b741f7871e))) (q (q (w 0x17a40f0c6270762 0x2442b685150172 0x1fc0c281170656 0x19d454f8623069e) (w 0x12b42218af5013a 0x14540f040918832 0x244028859d0bd2 0x72425684190886)) (q (w 0x27433a8a9f1296 0x641a7811715ea 0x12b41b88d668123 0x106400a40b98966) (w 0x3341f7892d0a26 0x185c26484cb0172 0x45c19580130122 0x22fa048c019069e)))) (q (q (q (w 0x230a05cc5d70e2a 0x19040ae85b90922 0x1be437f891d12e6 0xde405c8d3507be) (w 0x1944492832903f2 0x2e6402f80310ca6 0x11bc333820d088a 0x106458680150102)) (q (w 0x24b40c0833d0812 0x61408b832b07de 0x186c311834f00fe 0x132c26384c90c2e) (w 0x20600984d309aa 0x2e62108a090881 0x1f120aec01508c1 0x2020e4c5d716ba))) (q (q (w 0x20630b84d30172 0x78626d80131345 0x1dca101c01307d9 0xb9406580e305ea) (w 0x1bdc39083dd0ad6 0x7a40f68ac71232 0x308404e8661074a 0x271409d807f022e)) (q (w 0x1fc0c2817f069e 0x1cca065c1170656 0x230c071c7c50bb6 0x221c06585d71072) (w 0x13fc28185050b1e 0xc3c00f89d10a22 0xfec21b84390406 0x107421081e107ea)))))))) (q (q (q (q (q (q (q (w 0x252c1a784090832 0x38c2eb40cb8102 0xfec48440e38a22 0x786155834f1072) (w 0x159c1cf86010671 0x1bb457b82450ed6 0x124c0e1809d0b3a 0x1f6400f83af159a)) (q (w 0x4ec0b8851d09fe 0x2dfc41b8153167a 0xfd41a7807f022e 0xac20e1c2ab07f6) (w 0x307c2ce41e98762 0x7b62f8855b104a 0xf72109cc631089 0xe3c3e582f50986))) (q (q (w 0x90c14e82131a2e 0x8761fd83790a56 0x2b1c3a387390e11 0x1bdc37d8ce10a4a) (w 0x10c410e83d914c2 0x1dea10ec14d01ce 0x2112120c9ff107e 0x10542cf863f13fe)) (q (w 0x159429282410e06 0x247448a86ff0e5a 0x1a8c35086a9150a 0x5342c580010e72) (w 0x352000c11700fe 0x1fdc0c38a5b0946 0x21143db85db0c1e 0xcac002883f1076)))) (q (q (q (w 0x63c2ea856a81ab 0x1bec37f874712e6 0x44ff80d484d3 0x608b807f0b16) (w 0x172447587330f95 0x18c1388ccc81ab 0xcac00282490cee 0x2a143968cf880c7)) (q (w 0x313436c80630e72 0x884121829d01aa 0xde41e982130a56 0xeb41d382690002) (w 0x7c27c8511043a 0x162c0f4809d03da 0xfd40738431000a 0x24b430882ab07f6))) (q (q (w 0x5fc0a6834f002e 0x45c195807f030a 0xa2c121400189ba 0x16740e782630a56) (w 0x34a404e85f11656 0x433d8505003e 0x4941fa81e10386 0x45c19580170556)) (q (w 0x32c040834f00fe 0x1984557872c8003 0x110c24c84870ad6 0x18442ce824500a2) (w 0x255a031c1bd0be2 0xe9422183370932 0x1674330824500a2 0x12644ab833482ff))))) (q (q (q (q (w 0x164441080cd05fe 0x17433940cd848a 0x2a140c7805f0ffa 0x7cc3b741c38e5a) (w 0x29ac221820d009a 0x274c0e1856b0932 0x140c282817f019a 0x289c00d851109fe)) (q (w 0x34a404e8063030a 0x45c311807f029a 0x11bc03a84ba809b 0x12a03ac43b0882) (w 0xb840c3404b81aa 0x12e025883f0f6e 0x63c0258d171089 0x1c8c542891d0316))) (q (q (w 0x110c24c856b0e5a 0x6c0268511009e 0x18c03a83f509b2 0x34a404e82750cea) (w 0x1fc08b858b029a 0x32c040894b069e 0x12e00c80910002 0x2dfc41b8be716cd)) (q (w 0xd3c03f82750cea 0x1122026c94b0c46 0x13c27f859d0e4e 0x1c140a98b3d17ce) (w 0x1340338b7f106e 0x12c4a5834f00fe 0x24400080cb0102 0x1df404e404b8032)))) (q (q (q (w 0x9140a681b3073e 0x165c2ce88b30c22 0x12bc2448b3d05ea 0x45c237801b090e) (w 0x199a026c83900fe 0x14400d859d0be2 0x13421d844307ea 0x38c33a88c2809b)) (q (w 0x12c41c873d009a 0x2044a580cb0002 0x24400c8623069e 0xcac0028d5e8003) (w 0x20dc0c388448097 0x19441ba404d907e 0x18e1a789f680a3 0x19e31381f70f85))) (q (q (w 0x2cc033814d0365 0x1d6214859c80cf 0x20ec4bc85db14ed 0x2461c787c28103) (w 0x189c54d82130101 0x15842eb8663013a 0x45c195834f0a2a 0x2f8414a8b768103)) (q (w 0x9d44b2830f07aa 0x2ce2bb81170656 0x1fc08b82fd00cd 0x15dc60585e91412) (w 0x3740d581b280cf 0x19c11e8583057a 0x125402b8245079a 0x302c5048427051a)))))) (q (q (q (q (q (w 0x2a9436e80b304be 0x15dc34d8a3d09a6 0x15bc2b8809d0102 0x1fc08b832b0cc6) (w 0x1454289850d069e 0x15e31185610bae 0x22ca033c01b1895 0x15c35a4081938a)) (q (w 0xb7c26484d68167 0x15dc11e83250332 0x1b2439987c08197 0x32c2c185d90b8a) (w 0x4c08b832b12ca 0x2f82065cbc70aee 0x2cec2638275061e 0x2f1c328864d0196))) (q (q (w 0x199c394834f0166 0x18c311869b00ae 0x1342bc88368167 0x1f6454282f10586) (w 0x129c1d7872d0232 0x21143db824d141a 0x1a6c0598839106a 0x4c03186230cce)) (q (w 0xd3c03f80570b16 0x72408b404d822e 0x64000804c80c7 0x199c66e8aa4809b) (w 0x2ce2bb8623147a 0x89a065c9d30ce5 0x228c3f3806f05ea 0xe6c64880cb1072)))) (q (q (q (w 0x1a4401c80810652 0x184430b8b4109b6 0x199c13d85f11732 0xd3c03f81170c46) (w 0x12fc0338013026a 0x13428885190166 0x6000801900ae 0x1d201cc01f00cd)) (q (w 0x1365dc83f104b2 0x57202bc1350031 0x20fc02540678036 0x2a1439686a90dfe) (w 0x22fc5ae87c28097 0xa6c2f9809c80eb 0x17a408b835f0772 0x2ce27f80388103))) (q (q (w 0x122a065c3871445 0x32c00040cd95ee 0x35603f81170762 0x12245c184cd0071) (w 0x1a644ba82550886 0x107421a8ae11406 0x2ef206ec1170656 0x25d468a83f71592)) (q (w 0x61408b832b06aa 0x38e000831900fe 0x242a08cc3150c6d 0x1d603a814d0a4e) (w 0x22cc3f38865165d 0xc6403f81170bae 0x219419741538002 0x54c02188bf0fca))))) (q (q (q (q (w 0x35c06981f30356 0x3ec28880a5057e 0x133422187fd01fe 0x9dc14886431042) (w 0x1944122827304f2 0x165c2cd821b125a 0x418083190656 0x5c311807f022e)) (q (w 0x257432040d389a2 0x21942ed80d7929a 0x22fc45a87c302bb 0x5743e2417f8632) (w 0x5fc20885d71186 0xd5433386430a22 0xc0418c81850656 0x107403f81170002))) (q (q (w 0x188c07185e501a6 0x27ba069c01f0232 0x7d40a941198992 0x9fc321841101b2) (w 0x165433384bb02fe 0x1fc08b80010602 0x2ee4031809c81b3 0x13fc01b80d91732)) (q (w 0x3fc18b836f03aa 0x46422284c909b6 0x80c043801507fa 0x38c20e84210302) (w 0xcac1aa80d30c46 0x6140008319022e 0x286c5c4401580fe 0x28442cd825904f2)))) (q (q (q (w 0xcac0698355002a 0xc6403f8185022e 0x6f433340158002 0x13ba00ac623002a) (w 0x9e40ad403789fe 0x124c243859d0886 0x13bc46c803718a2 0x2e2c3734037883a)) (q (w 0xefc12287e9066a 0x124c04e859d0c4e 0x4180869116e2 0x25f409d807f022e) (w 0x18e20e84ef0a3a 0xdc03184ff19d9 0xde30b841d09de 0x1f142ed82531299))) (q (q (w 0xc040bf84111186 0x34e03f81170002 0x45c19583550a22 0x418c807f030a) (w 0x188c01b8ced0f36 0xf6a06cc0e3002a 0x10c45a877f0712 0x11a07fc00100fe)) (q (w 0x231c461878105ee 0x19841d280ff1166 0x9e42218d5d090e 0x99c32185f10b3a) (w 0x116c07383550cce 0xc640c2832b0b16 0x184403f81170002 0x38c01b8623043e))))))) (q (q (q (q (q (q (w 0x185c0ea80d90832 0x9642354047802a 0xcac02383550cce 0xc6403f8185022e) (w 0x36420c86230002 0x10a023c0d90e52 0x22fc0a683551a56 0x5401b80470bae)) (q (w 0x1fc0c281170656 0x5607180010632 0x107403a8043117d 0x41439f85190812) (w 0x1fc08b8001144e 0x10a01bc0150bae 0x22fc2f48047985a 0xdc30b84c71772))) (q (q (w 0x175c000807f022e 0x366328809c806f 0x45c195803706a9 0x418c807f030a) (w 0xfd42378bc8806f 0x25c413c82ec81ff 0x1d4410809c8233 0x289c082812301ea)) (q (w 0x166c10184090996 0x1fc08b8279010e 0xfd405c8bb90c46 0x11a205cc0150232) (w 0x1dfc1c482f70bb6 0x12d433386430086 0xfd405c84450932 0x45dc85e90232)))) (q (q (q (w 0x188c01b801500fe 0x102403a80d28087 0x289c082873f0a32 0x38c03f811701fe) (w 0x1d630b8037002a 0x10c2f480471169 0x45c03a8bb90232 0x54071800100fe)) (q (w 0x11e046811e8087 0x26dc48e855f1341 0x11a437c8629093e 0x176c17b82c714f2) (w 0x231c08b832b000a 0x2e5a03ac0010712 0xeb403a83b10bd2 0x11c3c08235060e))) (q (q (w 0x418083f50712 0x230c01b801508c6 0x10c459814d01c6 0x5408c811700fe) (w 0x684028859c8087 0x107417684ef04f2 0x10c3118617002a 0x146427680d28087)) (q (w 0x38c08b83890086 0xd540008037002a 0x418c81850656 0x2bea00ac07f022e) (w 0x202437387c7123a 0x1f0c08285870a26 0x32c1c485150446 0x2a7c57a809d0762))))) (q (q (q (q (w 0x45c03f8001002a 0x131c0318038806f 0x1b9406e8a9f01fe 0xe200ac037002a) (w 0x343c27140378966 0x1abc1b489da8087 0x4fc0a48025001a 0x62c0e281c1028a)) (q (w 0x1b8435489990322 0xcac002894d072a 0x408781170602 0x2a945a4404780fe) (w 0x282c5ce850d0a26 0x1b7400980150202 0x144c01c4051898e 0x1d602388be80c7))) (q (q (w 0x2cec50580fb0431 0x2f1c31188210ca2 0x2e626385770d36 0x4ec0a28b191415) (w 0x11c00081171a7e 0x11e03a80d500fe 0x545a081230099 0x108c0be404d898e)) (q (w 0x440078b0d0daa 0x1fc0c281170656 0x3643114011898e 0x211448b804d13fa) (w 0x4ec0c58ab10d42 0x1c4435286490fde 0x2d0422f81050246 0x45c000830111b2)))) (q (q (q (w 0x1fc00a88af104e 0x199a026c011098e 0x158402686230172 0x146400f404d8fa2) (w 0xf1200fc275091a 0x7c010848d09ae 0x131c613896d0026 0xd54010c32d0aee)) (q (w 0x418c81850656 0x1d6023807f022e 0x1f1c05cc0110585 0x21f2069c0130fd2) (w 0x34c2db87c10172 0xec41d7809d0026 0x2e600a81170656 0x4432085db0f8d))) (q (q (w 0x1be4082891d1682 0x131c05c81bf14d2 0x45c180838900ea 0x4023804d002a) (w 0x1ec41df809c809b 0x14428e85470a8a 0x146000807f022e 0x14203ac38909bd)) (q (w 0x3032028c5d70a2a 0x147408289870ec2 0x131c008845f1682 0x41c48015022e) (w 0x175c408809d0c4e 0x4145cf87e68173 0x131c0088b410586 0x20443e283890172)))))) (q (q (q (q (q (w 0x5408b830100a2 0x7a028c0010bae 0x131c00880210d16 0x33742bb81170656) (w 0x463e2881100a2 0xe2400881510139 0x42eb81170602 0x542008c0510aee)) (q (w 0x2bd404e85770712 0x4408b80010602 0x11c02685d700a2 0x11c28a87c28023) (w 0x27040df401f8022 0x8631383b11ade 0x1f0c28885190e3d 0x8404e8cdd008e))) (q (q (w 0x445f8bc70bd2 0x4400f88b3022e 0x861d78818803f 0x11e31e895d1819) (w 0x228400f85b71169 0x2008c0150022 0x2b5451d401f8712 0x4243768a85066a)) (q (w 0x7c57c80470ebe 0x142c585cf050a 0x45c0a683010656 0x13603f80110002) (w 0xe24028c3b10469 0x41808af5013a 0x45c03f8011029a 0x4442d84108173)))) (q (q (q (w 0x1fc00a88a3022e 0x16dc0f885b70172 0x342c08b40d3802a 0x418c807f030a) (w 0x31e4247850a81ab 0xa3c18b828b0782 0x418c800f0c76 0x137400a8965002e)) (q (w 0x45c19585770022 0x36613380d4802f 0x2e44518d290821 0x4400a80d9106a) (w 0x267a05cc11700fe 0x37620887fb0a4e 0x38e008807f022e 0x91419a86cb0dd5))) (q (q (w 0x38c41d8bc7002e 0x5340008301094e 0x4405c80d3022e 0xe4c367401780fe) (w 0x26dc49d8c0d0102 0x19bc0c586a30d42 0x282434b8a550d8a 0xb2c5788599007a)) (q (w 0x162c5f98335048a 0x4180832b000a 0x440a684dd002a 0x2062bb811700fe) (w 0x291c14e82210cb1 0x194084801f171e 0x26dc354818f0316 0x1404086e70dd6))))) (q (q (q (q (w 0x45c0a683010656 0x1fc00880b90026 0x15dc00080d301aa 0x7c08880468103) (w 0x45c2e485cf009a 0x27200fc07f0002 0x41808af500a2 0x45c03f8011029a)) (q (w 0x7c04088c30712 0x2e40698001002e 0xe2000c0b90b8a 0x7e28880178a32) (w 0x14fc01c40478f8a 0x14628a87c0809b 0x45c06c80dd1089 0x175c253807f0022))) (q (q (w 0x600a8001115e 0x31d2008c5a10f45 0x31dc1a780191506 0x562b085d70002) (w 0x2bd400a83530f5d 0x254c4e08aa2802b 0xec440c407f876e 0x27616387768103)) (q (w 0x2e618083b114d1 0x20e2069c5a10f8d 0xe9c22740d58e16 0x3762d0883a81b3) (w 0x2bdc54440e39012 0x11bc20f84bc81eb 0xfd42638b2b0f6a 0x2e3c2f0870c81f7)))) (q (q (q (w 0x42c08989590ce2 0x303432086090c52 0xc041ca82a9110a 0x1d0c48e874b0d06) (w 0x26542bc8792822f 0x14942b14119820a 0x45e08b811f893a 0x1eda0a8c5a31085)) (q (w 0x181c31041538a32 0x5762ad8c5882b7 0x136a0bec55b1a21 0x105c270417f8c26) (w 0x2e9c15686bc8303 0x14bc55c41879086 0x6866338afc8333 0x1c120c3c1870c5d))) (q (q (w 0x131c5138be30ec6 0x6ac0278bd88357 0x2b3462b893107ea 0x1eda0d5c4cd098e) (w 0xebc13541b38a2a 0x84c1c480568387 0x4140a289e88393 0x30320e7c1c9075e)) (q (w 0x1e4c37c8995136e 0xebc0e481cf07b2 0x1b5462b41cf820a 0x441e41e18a1e) (w 0x7a642386650bd6 0x3b4020802516dd 0x7140e0818b0322 0x25ea0f6ca850d6e))))))))) (q (q (q (q (q (q (q (q (w 0x147441a89cf094e 0x1ed40958b3b01f6 0x41422b8561132a 0x21142638a270392) (w 0x276c49d898481f7 0x190437986290eaa 0x180414481a71342 0xf7c1b382eb0c0a)) (q (w 0x159c24e860f037e 0x26c01185070a3a 0xd9c17586d70d1e 0x1be40df82c707be) (w 0x25cc0e281c115b6 0x273c30787b71332 0x1fd441f88310a32 0x289c0e4810508c6))) (q (q (w 0x23e45e2409b898e 0xf641a2882f12f2 0x20d420f81aa83e3 0x25cc1d18a0d108e) (w 0x7c437b86ff1276 0x4dc5e085070a3a 0x3ec3c9809b0032 0x1fd42638a270392)) (q (w 0x26e000883d108a 0x15e407dc345105d 0x7c641b86fb0e8e 0x11e44d0872d023d) (w 0xe9c08c8bcb150a 0xb141a2882f029a 0x1e4c0f883d907be 0x20c408281c9132a)))) (q (q (q (w 0x7c600c8837107e 0xfca07dc14d01f5 0x1c8454289151016 0x2f2c41f85650e5a) (w 0x20f400c846301f6 0x9020fac8370002 0xd1441785190426 0x2f2c0fa85250da2)) (q (w 0x20dc41f883101f6 0x7d6231809b0032 0x7d40fbc3510f25 0x7dc00c41f58032) (w 0x41c1f285fa83ef 0x118c41f87b70426 0x2114000883d1796 0x1ce428c809b106e))) (q (q (w 0x1d1c0fb80fb0316 0x1be437d8915123a 0x20dc00c81f50dee 0x9433840fb8136) (w 0x7140a5814117e2 0x26640c581910aca 0x2b6c4e786a30e46 0x2b6c37c41f5821e)) (q (w 0x80e1c4877083ef 0x20fc41881f502a5 0x1b7a106c38908c6 0xb1428f85250546) (w 0xf7c2b281c50382 0x1be4391899907b2 0x8661c48adb139e 0x118c41f883102a6))))) (q (q (q (q (w 0x20bc1808ca68437 0x25a45f886710696 0x441e883f1062 0x18a428f8982843b) (w 0x42c089821d07ca 0x54c000883d107e 0x118c0828a270982 0x20dc10d820d0f26)) (q (w 0x26e04d884501f6 0x26642b584670389 0x86456d89cf0e46 0x26540e4812b0f6e) (w 0x414422883f1062 0x211c49b87d881f7 0x1b5462b854f0aa2 0x131c3da8a6d02d6))) (q (q (w 0x211407d8837132a 0xedc38b40fb8136 0x15443ec810b92a6 0x282c36a851d18ae) (w 0x14bc38b420d898e 0x6210cc953076e 0x5e45e0882f0102 0x4ec10c87d902ee)) (q (w 0xd52040c1c9041a 0x282c59d81791782 0x77460a420d8ab2 0xf7c0e082f10766) (w 0x1c8c4cc81bf1646 0x13e456d89cf0df2 0x6409987b70a36 0x3c40bd8bc10e0a)))) (q (q (q (w 0x4142b0883f1062 0x1f640e7882f0392 0x26c0408847041a 0x211c0f0884501f6) (w 0x26c42284c70102 0x5ee1a280188103 0x73c294882f1a86 0x4140e48837028e)) (q (w 0x20bc0258118839f 0x7c4223804b868a 0x1edc27c88370032 0x7b43af41198a22) (w 0x1c8c1e384a1094a 0x2b6c22381e18df2 0x14443db811903ea 0x20dc41f883109f2))) (q (q (w 0x78208cc1050392 0x7860fa8adb0896 0x71e0fd81c703f1 0xe941e489d9105d) (w 0x48c38280bb038e 0x20c40f087b70266 0x156c23e8105107e 0x112c02587b68177)) (q (w 0x2ec00c81f1026a 0x1f6408c8c5708fa 0x12e0e48837039e 0x7142b5846703e1) (w 0x20dc41f883103c2 0x1a8c35981050392 0x111c3db8a850e5a 0x80c00c81f1026a)))))) (q (q (q (q (q (w 0x2d1442340bb820a 0x2ec0c5813b0096 0x20408288370392 0x26c42280fb0f26) (w 0x20625186a68097 0x18cc2878ca90e09 0x6ac57f8c57083e 0x131c5408acd07fa)) (q (w 0x11742a78cde8177 0x4660008d4e81f7 0x46209ac4051a8d 0x26c025833b0176) (w 0x155c62b40bb8002 0x4d4382411989fe 0x4645058b3b02e2 0x211441a80a30fb2))) (q (q (w 0xcec04d8001107a 0x28e05d88470096 0x20f40518a8101b9 0x62051c04b0002) (w 0x18a452040bb861e 0x4071883c81bb 0x46a7804b0136 0x29943058a688097)) (q (w 0x43c4bf409b870e 0x2e6c14f8c5c81c7 0x4661c282a507be 0x9fa09ac16b1651) (w 0x9433b41ab864e 0x6440e28149027e 0x2a1435b877b0316 0x76c1de41498e02)))) (q (q (q (w 0xf640c582eb06ce 0x1c0430781490c9e 0xe3c35b81c1150a 0x71e1ce80188293) (w 0x620e4c23b0031 0xca400c41cf845e 0x7b64a0801883c3 0x6209cc3190271)) (q (w 0x4dc00c4125824a 0x7c61938018826f 0x620fdc34d0031 0xc2c00c420d8686) (w 0x86e11b80188433 0x6210ec23d0031 0xc641ae421f847e 0x89e18c83588447))) (q (q (w 0x292117c31906ad 0xe6c00c40a58632 0x8ee5098018846f 0x6211ecb0b0031) (w 0x2d9400c423f970a 0x90e4d180188483 0x2de2124c2db0031 0xaac00c424d8632)) (q (w 0x7600e801884a7 0x6212fc31916bd 0xcf400c403b8076 0x9a618c89ae84c7) (w 0x1cc2135c4070031 0x323c00c426d8632 0x9ce318801884e3 0x262213bc52b0031))))) (q (q (q (q (w 0x22c00c427b8632 0x660d580188117 0x20da010c1550041 0x16b445b41ab8b5a) (w 0x16ac45b42858002 0xa262d088b4850f 0x16d445b8d151169 0x19a432f428d8b52)) (q (w 0x173c4b98116851f 0x1431088850e92 0x23ca08bc3950656 0x144c4044291953e) (w 0x10642868758852b 0x144c2d0844311c2 0x1a3214cc29511ae 0x12a2061c0c3152a))) (q (q (w 0x176c061878511fe 0x30e3e7838f11ae 0x30c14c84ad17f9 0x30e28a8291052a) (w 0x27fa148c4a90f05 0x2bd406141f783ee 0xa561098ada8187 0xb1a01bc4ad006d)) (q (w 0xa661c482f7072e 0x90c13186170731 0x94c21d844500a6 0x98e1bf86cc80a7) (w 0x107427786170379 0x110c07a868c8547 0x5141dd88ad0a42 0xfc0558b6e81eb)))) (q (q (q (w 0xc740c481e70722 0x1aa435c8bd70f66 0x1b9c37581a3136e 0xc0408789fd0b5e) (w 0x514596848701ea 0x1fb41ba8ad90776 0x1474411889511ce 0x1f3c2b0864309fe)) (q (w 0x22f44568a8111ae 0xfc5138ad2807f 0x62201fc8bd098e 0x15643f681451402) (w 0x1aa43af894511ea 0xc044a686e10d06 0x10ea055c8bd115a 0x4941208897083e))) (q (q (w 0x22b423788f30156 0x2ae26c8105117a 0x238435089170495 0x1cbc0278b290312) (w 0x17c0a2882308b6 0x4945a789fc81eb 0x51402f802f01ea 0x1fb4243843d0776)) (q (w 0x2b4c3ac8b2d11ea 0x41426c80ab01c2 0x13fc45e88ad1046 0x23d451380e08157) (w 0x22f426380ab007e 0x11bc3ac403f8f9e 0x2e944a240ab89fe 0x110420b80aa81c3))))))) (q (q (q (q (q (q (w 0x3d62638acc8157 0x68e2d6801d11c1 0x35a065c3af0195 0x9d206bc3870c16) (w 0x24c20f3c43d009e 0x162c663424b96da 0x131c29a8038854b 0x1152155c5130a1a)) (q (w 0x8d208dc1270236 0x7da093c301070e 0xe2445f42ad820a 0x20dc11089e48563) (w 0x176438388be8567 0xae615883fb0b12 0xac441b81050566 0x3c018842e8567))) (q (q (w 0x4159827b1002 0x11dc404400f87f6 0xfec1cc86170b02 0x22fc048872a8063) (w 0x15c0f885890bb2 0x7ba048c3fb0062 0x1d7c41b86830692 0x22fc1588c5b0572)) (q (w 0x7be1fd85890bb2 0x1104134846f0461 0xd4c13e842f088a 0xfec007c00f0002) (w 0x20020f7c10503de 0x3e1fd81ef001e 0x3c3608091106d 0x24610d8588801f)))) (q (q (q (w 0x22f400081ab116d 0x31b20d5c8bd06a6 0x168445b41ef81b2 0x176c61441f18002) (w 0x221415486410c56 0x6643104231923a 0x9a609583988333 0x1edc2b285250e69)) (q (w 0x9ee41b88390426 0x6746b485010ea5 0xace237851a8563 0x19a15cc39515b5) (w 0x16042208471090a 0x1404264861707f6 0xac6158819d1ad2 0x144c1b88acb0071))) (q (q (w 0x9d403c83fb0a1a 0xaf615886f5033a 0x13d421e84ff0565 0xafe03c816b083e) (w 0x9fc06d8233014d 0x7cc1e78377192e 0x19a405284330336 0x13fc28285030c32)) (q (w 0x16c02a84bb147a 0x1ca423782b300b2 0x1af41a381e50882 0xe6411d8d690c3e) (w 0x9d415e8079015e 0xac413486f5033a 0x205c070405b87f6 0x232c3e788f311ea))))) (q (q (q (q (w 0x13f2052c6230866 0x23cc3f682b90a52 0x2940b488cb0f9e 0x6ac082819b03e6) (w 0x15401c84ff0a0a 0xe6411d848500b2 0xaf415f8079015e 0x9a437a819d04ea)) (q (w 0x11bc24c805b07f6 0x9d403c84410562 0xfec15886f5033a 0x67413a8079088a) (w 0x15615886f507f6 0x62202cc9c90eb5 0x1324033405b83b6 0x2ec30e40678996))) (q (q (w 0x2962ad8b3080f3 0x1092053c5150f9d 0xe240fb40af8246 0x754082872f11e6) (w 0x38630b80af0732 0xfec07085191479 0xe6428c8c9c81c3 0x3861fd80e100ae)) (q (w 0x64435182b911e5 0x3843e7810f00be 0x742091c0550f56 0x9dc43a8379029a) (w 0x86c1a082f70e5e 0x1eac421868d010e 0xd6a0b4c05f00aa 0x5a40cdc2670346)))) (q (q (q (w 0x2ca0b4c12300aa 0x7ac23b8a0b0daa 0x1cbc078827d098e 0x22f4540802f1086) (w 0x25f40c140b382d2 0x22f454084c701e2 0x21d2059c0b302d2 0x9d4599896f007e)) (q (w 0x2a04263802f0166 0x1eac2188169117a 0x1fb201fc0e100aa 0x4e402940b38792) (w 0x1541fd8d69005e 0x232c286803701c2 0x144c258402f807e 0xfc46583fb005e))) (q (q (w 0xbc0918252805f 0x49413a402f87f6 0x238201fca810482 0xdc02940e18cda) (w 0x3c61fd8d690a1a 0x6409b8459112d 0x200c15a81e104ee 0x28a430c84770bce)) (q (w 0xbc1fd821b0122 0x640cd88428033 0x17ac431401980aa 0xdc22240918a4e) (w 0xbc1fd88cb0a1a 0x10f426682b28247 0xacc33484328273 0xfec20e84450156)))))) (q (q (q (q (q (w 0x2ae0918561005e 0x4e20b4c08103e9 0xfec0b488bd0156 0x239c02a87ab112a) (w 0x48c2b08019005e 0x2682055c1bb11e6 0x53418383ad1796 0x2cc32e413993b2)) (q (w 0x100a059c51d0a52 0xa5c52080dd05d6 0x183c09c88750166 0xfec51e86110cd2) (w 0x2042b088e7112a 0x23cc00c80550f56 0x11f407a88bd0246 0x2ac3e7801f0a32))) (q (q (w 0x2b9c6668d608157 0x4e629983e88167 0x6447983890155 0x22f420b84408157) (w 0x28f42bb88e10122 0x23cc091802f07f6 0x146400f80ab11ea 0x14742978b08805f)) (q (w 0x38404883a3117a 0x1a0c49d8c0d10ea 0xe544a2875f0eaa 0x23d401787cf021e) (w 0x1543d583fb0156 0xbe47981230032 0x2462b289510381 0x1f62055c4af0071)))) (q (q (q (w 0x33540ad82e5145e 0x9ea070c8451072 0x1d24380891d12e6 0x210c310874b0e86) (w 0x20e441888450096 0x30fa091c5610376 0x24741ec83bd0c06 0xbac3a587430e02)) (q (w 0x20fc0da862105e2 0xe3c421832b03b2 0x5a60d988450c86 0x88c11b81c90479) (w 0x2c9c53a87050266 0x1a143fa825d04c2 0x5a441c81230f6e 0x54a099c3c913f2))) (q (q (w 0x15640ae81538246 0x20f20b4c1691072 0x1dca099c13302a2 0x1fd414e82ef144a) (w 0x2d1458283bc82a3 0x20fc0da83d9058a 0x24743a5870103b2 0xcac42286210e86)) (q (w 0x61e30f81868307 0x66e0c3899d1071 0x18843a48973023d 0x92208fc1871072) (w 0x8dc0cec1e1043a 0x20ec12d821900ae 0x4cc38289f90446 0x8c1e4868502d2))))) (q (q (q (q (w 0x53455387d9105e 0x20c43fa813b028e 0x20e2011c18509ba 0xb520b4c1871722) (w 0xff404f803b055e 0x1a140708705145e 0x1dcc4178d5703fe 0x1940308c17106a)) (q (w 0x24543a586ed007a 0x1f6428886210e82 0x48c3db81690a52 0x17c0c3883909ba) (w 0x18610f8ba68077 0x7841bc8a1f164d 0x2474422861f00c2 0xf2428e86210e86))) (q (q (w 0x20e40b485290fb2 0x8640cd8847030e 0x27e10e81e080c3 0x60c12d83790339) (w 0x54409989f91076 0x8640308bbf0e0a 0x1c04422861f0fea 0x62c082851d030a)) (q (w 0xf24310874b150a 0x14a43ec8685108e 0x66c09187b702d2 0x1860c3883909ba) (w 0x424162867110e5 0x20bc03081bf19aa 0x247438088451062 0xec39c818b0e86)))) (q (q (q (w 0x18843a58a85031e 0x4244ef8c1a80c3 0xa0c1808ab50232 0x129403840e191de) (w 0x2d344d08689081a 0xc243ea8bd1189a 0x23bc38780e10de2 0x63c01d80610506)) (q (w 0x20c441f818b0e72 0x2a143768701108a 0x1d0c48e874b0d06 0x1d244b98741122a) (w 0x47c26e81230c42 0x61c41c81690a3e 0xec0118cfa8077 0x66c42381230f6e))) (q (q (w 0x137430f8831107e 0x20e4310874912e6 0x26cc3c94023830e 0x25cc544403b8046) (w 0x61c41c86210e92 0x20e426e815280c3 0x57461540e1830e 0x14441e580e10072)) (q (w 0x137409187b70cd2 0x2a44238c330fb2 0x18843a0803b108a 0x3860c3861f1072) (w 0x12641d0858d0e09 0x7b400f8563016e 0x38412482370142 0x25cc3fa80610ee6)))))))) (q (q (q (q (q (w 0x211405488470e92 0x48c4d887b70fb2 0x30cc011879309ba 0x20e401d86210e82) (w 0x9142e84061830e 0xe94157805d03c2 0x16340be80db090a 0x2dc38283d100e6)) (q (w 0x7241388cb480e7 0x22c050807300fa 0x26c4097874b0dda 0x18428e80230f26) (w 0x211405488470492 0x18843a08c330fb2 0x1edc3fa82370076 0x61c41c84dd0246))) (q (q (w 0xeb41d3847280e7 0x1cc00f407d818e 0x92414e807d0ee6 0x1c0441887f5107e) (w 0x211c3a489730e96 0x1edc3ec88450152 0x1d0461984dd0246 0x61c41c803b0c42)) (q (w 0xf442fb8b0c80e7 0x1cc1e587690cbe 0x2a4423861f0cd2 0x26c43db87d9108a) (w 0x8c3c984dd0246 0xec31087411866 0x18428e81871072 0xe941f38a628077)))) (q (q (q (w 0xe841e8817d185e 0x32d2030c0b703fa 0xe40ae8061095e 0xe243db87930e02) (w 0x1d2c28c8773108a 0x1444011803b0c42 0x61c30f87b70cd2 0x8c17b8cd48047)) (q (w 0x10fa011c03b108a 0x211a01dc743123a 0x1f62011c0230336 0x1d244b9802300d6) (w 0x48c0c388390c42 0x8e0c3883909ba 0x26841da82c914b9 0x3064407850908ca))) (q (q (w 0x24ec4b98b1f153a 0x1d2c3a087490e02 0x20c441f86270c42 0x20dc07a8cb480c3) (w 0x1844238c570046 0x315c23e81871072 0x1592011c5110a32 0x1c044b983c70902)) (q (w 0x1884407874b0e92 0x1edc109863f0c52 0x61c41c88310046 0x352011c84500b2) (w 0x16601188430146 0x2cd43ec8215105d 0x7a428a821300fe 0x16432186270c46))))) (q (q (w 0x20f405188451072 0x16601188430002 0x1ac418e80ef0351 0x26b41d585310382) (w 0x28743b289991862 0x20fc14a89cf0c1e 0x441e8059106e 0x43c3db80231086)) (w 0x1edc59a882f02f6 0x441e85eb0c4e 0x76428a80231086 0x618f26)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(2,1491011),(5,140202162249881),(6,1805979735667294212),(7,1121522215659577430),(8,125354526957592),(9,163),(10,136904298536984),(11,14631420061),(12,1117018615159128116),(13,119860593524871),(14,127008962437172),(15,1687709),(16,562997785868541983),(17,11275280424),(23,136354811420792),(24,15369576596),(26,7674566192526900969608),(27,123709689569481),(28,14631420108),(29,207266465685557),(31,1031442525657808948),(33,56826565841011078508630176460699648004),(35,123159127523356),(37,136900472741928),(38,1148541615004565708),(40,123708480487452),(41,8449545644995540959284),(42,15369576601),(43,10537312308),(44,14429782056),(45,84627131802403763166281736),(46,59847953106111429574983815),(48,557123798429594170540318752808),(49,15101280462),(51,14161658060),(53,193520556761119),(54,328795759824764945),(58,572025875844210708),(60,1126024165750628404),(63,572025879065493535),(64,68725986926652),(66,314470321249072618537153339414),(72,3579091721651921043476),(73,4612014803742120681494),(74,8523364151432687296644),(75,66522131382280),(76,563005485268672541),(77,562984041838780436),(78,1441251945980854326),(79,8449455560357066211380),(82,9408911459111648346271),(83,136354542321692),(84,4686036011202611175479),(85,981899631423725713),(86,1711436586065633340),(87,125907571548307),(89,123622995624126565484666905),(92,571990141716307988),(93,12013690932),(94,125356607742073),(95,3800466180030908219465),(96,2213848007114865426452),(97,1148541613527695480),(98,1035949974515990728),(99,21475344401),(100,127008962584740),(101,247727118644125721),(102,314466089897960452498001223702),(105,125354795393052),(106,1121488674648490024),(107,4612240020558739382297),(108,1751958533391704108),(110,563003286044237884),(111,1387177408398270484),(113,11807303344999421419545),(117,563003285104304157),(120,125909182521396),(121,28317776298909169624835092882556359134184931999748),(122,140202162643145),(123,5030609579222663386533486058995832),(124,8523364146486898344072),(125,1148544363515273416),(126,126457260597391),(127,127008023093449),(128,14899929286),(129,548888),(133,572025878461513759),(139,309521583406448604964677025821),(140,114859760166774358537576493),(141,7563894739682481840262),(142,122060220588185),(144,1013429776416292997),(146,10000425012),(147,279253417023741974),(148,1040449724912705683),(151,10268876852),(152,454892702174257177),(154,1040449724912705671),(155,10000310324),(156,6937277362911205783907758458003481),(164,1072094159796620615155364077588),(171,1072088114281993254781722206246),(172,172884213550897369327930348304761845334040),(173,66526963752991),(175,15975159623998408925225),(183,1040449725516685447),(185,118209782145156),(186,16711360564),(189,16711606324),(191,16845930644),(192,968387732828315801),(201,194072191590460),(202,14942159957622517809158),(203,3210003707345173159944),(204,69827109330975),(208,114859759342591434587390012),(210,8523395679379461972100),(211,2150128559605231334346751075393563),(213,117658012811350),(214,53331213402172),(215,716156463525970052),(216,1153061707776221399),(218,8120664112),(219,8301967165713808564359),(220,999917328669024391),(222,1148544913740783817),(223,175930249560117),(225,37783396452440847497289753),(227,103915459944500),(229,53331683164208),(230,10537312390),(231,95119098552372),(232,270242367599198216),(233,175930383761463),(235,4828255632155160073100154074422081500387541031),(240,846774597487591476),(241,532374972757682964120619630737),(243,62871559102898836817985668),(245,129757741654180),(247,262473513798528459466831339524),(248,136903559782486),(251,562982942327250964),(253,11342651444),(257,154489772744724),(260,77077359874610465344946338),(262,12282175540),(263,7181353014),(264,8265123245199837044869),(265,92369446215720),(266,123709488029855),(267,125908511432725),(269,125905424130100),(270,125905692565556),(274,1207024624592855044),(275,136351656902709),(278,10773348923201055662084),(279,136351657033781),(280,567611759665993519833446463393925930721284),(282,279256165937201174),(287,1026875694246166568),(288,118210989957172),(289,896305396288897076),(292,77075441242078467832651828),(293,7933036810931808010375),(294,614079014723319754359357734965),(295,1396172513025081391),(297,13154541620),(303,1711436586065682485),(305,1842040974185308206),(306,7708187255893969360900892949758012),(309,81922609283096),(310,702645114753835061),(313,8321925144),(314,9798992004),(315,103365100068916),(320,1819630179841818677),(322,136903559659561),(323,126458199195721),(324,125358687707222),(326,963882483933192278),(327,9408956501156377116862),(328,11806943107062380134429),(329,10330505474288394600455),(331,53332622671920),(332,563009330606145553),(333,102266259734690),(336,2454434025279744316572234514898966),(337,9408879931166014693577),(338,15301812327),(339,299612320325492936210538364953),(340,1878069767647412269),(341,15101255881),(342,671105067981905961),(345,123159933755548),(347,14429757573),(348,1878069767647240212),(349,1040455773166428295),(350,125909182521497),(355,21475328017),(358,118210654445701),(360,122060220391571),(361,999917328266420381),(363,38085074311363111414013982),(364,4686017983607143129113),(372,2535563673064448460006931931799569),(386,36573695783999581769146393),(387,68723436609558),(390,136354878521464),(392,792320012448562785433919438901),(413,14430011540),(416,12282306612),(432,125358687854678),(433,1008916274606768169),(434,1441221703773904944),(436,1270082716897075218),(437,454893802491289629),(438,64987548150027427373047942),(441,1589839391495528468),(446,1819512527667970077),(449,940872212810493491212571754525),(453,109963377582134),(460,125908175888532),(468,1751958533391613983),(478,311992928758686608703401328670),(480,127008962560166),(483,7708187255893969360900892949757981),(496,563016477431799833),(517,436896997912944662),(519,12617996332615961337863),(521,12618036868861837647879),(533,963883583378350214),(534,1035941177416278150),(535,8486466154740724072582),(543,208915733127221),(550,792374722761754633654071697433),(552,15053020595190753755202),(564,495455338007855152),(573,66526292500535),(575,1153061707239350462),(589,1013393487498772504),(596,175930249289745),(604,67103426737414140121596054),(614,140202431144134),(628,1153061706366836926),(629,270242367599198228),(630,69827377463351),(637,1396146124611698719),(643,999917325649092740),(647,140202431144086),(656,8412152194057900466201),(662,1585320400517718047),(665,1540281106178498585),(668,421967749281364223386256700565464404918293),(672,1026938926030569593),(687,14020912673430744506413),(702,140202162643094),(703,125909249695940),(707,11437553330685045284889),(719,1540298698364862486),(722,3579060197555785949209),(728,8449613206687204286623),(733,8523395679379461947524),(734,1026943868463743017),(735,77077286110167010842427540),(742,227056332455986),(745,4612077861835095908377),(747,16711123040),(753,9408879922918737567889),(755,15906472108),(759,100617327526020),(762,15436677241),(764,131407076245678),(767,1148544913740849359),(775,1024045),(778,77380661294731186580938902),(790,69820152100722944894230553),(796,1148536115969646727),(802,124830114095222515898785879),(807,175930249445405),(813,9445881521098660233422),(821,114362699776135),(824,1787965337157812228),(826,15504023753),(827,1823994134176776196),(828,1842008532686258180),(830,137454121574547),(831,562984041973194790),(833,3547445),(834,100615985537171),(838,9150490359409638965264),(839,3318029),(840,1148544913002610895),(841,3481873),(843,767611684168060962188527058950),(846,270246217567690774),(847,871541827770187700954439139332),(852,3514649),(854,139651399532647),(856,3318043),(859,3547421),(861,136901479596056),(863,3252517),(864,16711491636),(865,3350821),(872,14942340130748496445506),(873,1783483730447679532),(874,118211594543254),(875,1819512527466643500),(876,1842030525603495980),(878,1040455223410835663),(881,51177427936563469212387987540404125700),(882,1040455223679312073),(884,631419243951253399769156255906),(886,3547447),(887,262474119257666047147497807878),(888,19949194611137382822494212),(896,3547457),(902,14610298737421724516418),(903,13909236878833134829593),(914,871541827770187700954909040644),(923,1878069768117198884),(924,153933305790469),(930,1697925787183579189),(931,3449113),(934,1540284404982276118),(936,10469482549),(939,1711436586065240109),(940,1117012568181407864),(957,1819630178432155703),(967,14942159953224739758086),(998,1860056471401062422),(1002,1540278906014343187),(1003,17047691361),(1008,871606505633623524486425272349),(1017,4686035998008270037021),(1023,7416307274094698725521),(1024,125907571605652),(1026,1396163716932083743),(1028,125907773235348),(1029,1540282755445891091),(1030,127007083225174),(1033,1396163716931960851),(1036,562984041973194774),(1037,13422788729),(1045,125356540370998),(1049,15302459513),(1062,15301836921),(1069,4686035998007800291353),(1088,125357748355193),(1092,15237433991081979469849),(1094,1000287590490664064107285938198),(1095,8301967182756440096913),(1097,270245118056202276),(1099,1116972980930379896),(1102,123708884189256),(1103,15053020599039849799746),(1117,5030552625516973389041000359534712),(1130,28317776302989068642130713966038496449290116964356),(1142,1387177408666705956),(1143,66524144853014),(1150,126456051998774),(1152,436893145997950996),(1155,69820152100728444130148407),(1158,423386198627786759),(1161,13422616643),(1162,3383639),(1163,3383607),(1166,3416445),(1167,3121505),(1168,100066833662005),(1169,13422788711),(1171,8523395679379462021252),(1172,572010482547023901),(1175,1445725305682976790),(1176,14430027926),(1178,1396149973036736534),(1179,572025878662783007),(1181,3383679),(1183,572025877991751711),(1186,1711437685778194461),(1193,175930383761439),(1194,3121473),(1196,13909236889828251287559),(1197,84120693014568),(1199,1396163716931960863),(1200,140202162249878),(1205,136897519484952),(1207,122060220211335),(1209,3514721),(1215,1441321209106374676),(1222,4612240021110173220910),(1224,23624147041),(1228,3514653),(1232,262470492037476332793191841836),(1234,7933005284632488460420),(1236,563016477431971876),(1242,112713432350856),(1243,3416373),(1244,53332622671913),(1245,7895909108658213396501),(1246,125354527105048),(1247,262463237929012188375112933380),(1249,25703202864),(1253,1261055726500126728),(1255,1927609364018274324),(1264,169882936098876),(1265,4612235490570833002516),(1267,454896551270359060),(1268,279256163923705876),(1269,208915733127228),(1270,66522131365896),(1272,125909249327237),(1273,1144052310102196423),(1277,1445688469291941908),(1279,21475328041),(1281,1040457422434017446),(1282,1040449724912951449),(1283,4612122907727444221988),(1284,127008760733831),(1285,14899929238),(1286,23623114825),(1290,1396185707164614694),(1292,9150292209824074612856),(1299,14094540948),(1300,125909249630372),(1301,1008859096713429016),(1306,125354526449688),(1308,1148541614467260563),(1309,252559716987521837668862312452),(1310,125909249654980),(1311,229256563998780),(1313,563017030140821564),(1315,1387141674270367780),(1316,125354929758238),(1317,175930383720465),(1318,1396149973036736550),(1323,1387141674538803220),(1324,1396185707164639270),(1325,563009333559427132),(1326,8120680496),(1330,68727664525341),(1331,109961632350269),(1332,279256165802983444),(1334,122060220809351),(1337,77380661294708645384437919),(1339,563017030878871612),(1340,563017030878797872),(1344,125908511432852),(1345,572025879065452597),(1346,3547417),(1347,1396163717401862163),(1352,1026930674592751688),(1353,136354743648297),(1354,16644866089),(1355,1031448573240516772),(1356,562984041838952484),(1359,16711950460),(1362,125908712800453),(1365,153941627314198),(1370,1396146124611698710),(1376,1697904891965546503),(1377,17047691488),(1379,15237402456538739040278),(1385,9150589481488032718968),(1387,563005485268672565),(1388,1144037465621381278),(1389,1878069768117198868),(1391,619042261483807790925434208406),(1394,8228216240753963761694),(1397,23623114829),(1399,9371914363979785339006),(1402,17114800353),(1407,15436906723),(1408,999917328669073543),(1411,114362699284613),(1414,13825712261),(1415,1040453574143393993),(1417,563016477566214180),(1419,66522131382292),(1420,1004420922860339230),(1421,1697926886896156725),(1422,127008962281581),(1425,175930249535519),(1426,7895945109968381460552),(1428,127008023060630),(1433,968389382095954055),(1434,572024230267813943),(1436,1711436585125765173),(1437,14899929223),(1438,127008492937417),(1439,1040449725382860936),(1442,572025878663061564),(1448,10268876934),(1450,4686036011753104908319),(1452,4685909891718528237593),(1453,15301836903),(1454,69827377422365),(1456,4611956264643680509977),(1460,126459138850857),(1461,792313664997628419433094897693),(1464,968389382498754719),(1465,15436054569),(1476,7416320781044350500996),(1481,109961364316184),(1485,1711436586065690677),(1494,30830486416546752706707495),(1495,1035911483957256216),(1496,8486470663288422318214),(1498,4612122919274128310294),(1501,129757876101284),(1509,53332421566486),(1511,563003284903239740),(1512,208928685137965),(1513,12617964804669589348377),(1519,544969643463712790),(1520,1126026915805282482),(1525,1040455773166289031),(1528,119687567288493311217205314),(1529,11437373172956055117849),(1530,37782953658532082238308398),(1532,14430118095),(1533,8523395679382683246727),(1534,136354543026296),(1538,1013420430231478408),(1542,1387141674270367764),(1543,940927525594490895379229745202),(1547,103374594950219900188172295),(1549,262474118076930293647676858374),(1550,1540282755446136851),(1558,4685968444013389733913),(1561,1860039978256883743),(1562,14647106643980540108804),(1565,193520556818505),(1566,8296352310013454361379438493581316),(1569,15436054649),(1570,208915598770235),(1572,1783483730783207455),(1574,1819512527802261548),(1577,1035953273653952553),(1578,13909236889828251312135),(1581,208915598770229),(1583,435612606965043339685143058709363996901382),(1584,1819512527668027438),(1587,208915598630972),(1591,1387164214124494893),(1592,8120623151),(1597,8449491581455825961093),(1598,9150301217023463555192),(1599,1117016416471720056),(1600,9150598493085333971064),(1601,9408956492908697215096),(1603,15906414781),(1605,463924093772226582),(1606,1031448572972007557),(1612,77077839584549018143350918),(1617,1148541614467727495),(1618,21475328045),(1621,1261055726500126740),(1622,125909249589285),(1623,1950091627557322772),(1624,136354743648329),(1625,9150490368207477612664),(1628,125359358943328),(1629,125356540223542),(1631,762601289780520574314646487046),(1632,8818480529768602697864),(1633,1071983718800367782),(1634,8523427206779433664659),(1635,15436906617),(1639,1819630178432172085),(1640,2150116177182228783602249391816713),(1641,1148544913941913775),(1642,68727597342768),(1648,1445703312832929799),(1650,224857241894961),(1651,1117015865172369504),(1652,140202833797270),(1655,125354795540508),(1657,14647043593583743614985),(1659,3813863041891659532259938387156788760100937750),(1661,15054128489496455077954),(1662,6247244631740855176926266120110086),(1668,136352864600105),(1673,15436054601),(1678,109961766969374),(1679,136354744303736),(1687,126454038732824),(1693,10773348923201055662093),(1694,2213857015963387609108),(1696,3210003715043230982169),(1697,28412966764657727445843988),(1700,3210003715043230949396),(1702,15436677161),(1706,1012738318503066872746860396548),(1708,1033125767164584837124),(1709,14499618258134516482092),(1710,1040445326866129032),(1712,15089733919008555704326),(1714,126454307168284),(1717,123158725075040),(1718,4612235510914549719069),(1719,1720444884832075831)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2735175 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2c4178a8312b5 0x8c4218001107a 0x1454109406180c2 0x210c2b080d500c2) (w 0x8c4218a9f0046 0xebc0aa812680c3 0x84c49f80d480e7 0x1843ec8515108a)) (q (w 0x20dc01188430ac2 0x12c41c405980b2 0x8e011884300b2 0x24d2025c29f148d) (w 0x68202cca4d0092 0x306a030c4810712 0xeb46ad407d80b2 0x3a434b89350d8a))) (q (q (w 0x1882003c301000e 0xec458d408b9636 0x166464c859a8147 0x22dc0078288816f) (w 0x22dc2d588a10002 0x1c04132400f8002 0x25cc3a1891d0e96 0x86c01140d58e92)) (q (w 0x3864068b8881b7 0x3a60b0816b112d 0x232a077c0551185 0xbc46b411f8b86) (w 0x1de03b80228247 0x21ba099c0d30f91 0x16ac3e041518b56 0x21b402a886682a7)))) (q (q (q (w 0x542dc802282ab 0x5761ca8640802b 0x331a0b0c5ab11c9 0x4a4070416980aa) (w 0x75c52640e189ba 0xb1437141298dda 0x1c0434183d901c6 0x2c5c0da874b0082)) (q (w 0x43c1c3862113da 0x5f60168d5882d7 0x23820c1cbdf00b2 0x8a0c3c5ab0b82) (w 0xaac458419b8692 0x155c580419d919e 0x31600080c48343 0xa8a0d1c5cf04bd))) (q (q (w 0x4c0d241b38aaa 0x726000828e834b 0x22320eac62716a9 0x407b41d78602) (w 0x76e1a9802281ef 0x8a0f2c2fb0045 0xbe401141cf839e 0x226044802283d3)) (q (w 0x8a046c08d0045 0x20c011408f811e 0x1ee03d80228107 0x8a0f6c3470045) (w 0x95401141f38682 0x84e12c802283eb 0x8a10cc2570045 0x8e4011421b8466))))) (q (q (q (q (w 0x21e0438022843f 0x8a111c2790045 0x1b0401141fb83f6 0x8e13f80228467) (w 0x8ba11bc2671241 0xa841ec422f84ce 0x36c2c2423994ba 0x8f604784408477)) (q (w 0x26a4310860b0e89 0x95e1c484ec84ab 0x35201dc03b0c41 0x12043a1891d18ce) (w 0x3563a489730ad6 0x4440c68029063d 0x86421083c0831b 0x206c621884d0b86))) (q (q (w 0x132c37489f284b3 0x28f413a84570cfa 0x3241fd821f0436 0x170c1e085770b32) (w 0x213440d88271886 0x1d2c0148cae84b7 0xe1c310816b13da 0x96412d4029821e)) (q (w 0x43c69e416b8432 0x9661c487ab0f9e 0x7261e585f30391 0x22b212dc16709e9) (w 0x117422988230972 0x97e24e852c84bb 0x782130c9fb0ef5 0xb411641e185fe)))) (q (q (q (w 0x9962868038845b 0x9d20b1c163035d 0x133c0d7c08700f6 0x2312133c4f3136a) (w 0x9c645182698b56 0x9ee46582798002 0x9f600085a11189 0x1c343688c3503ad)) (q (w 0x18fc32086290bba 0x69c0e041d78712 0x1084109859c834f 0xa0e65c88ca84ff) (w 0xa3e2bb821f13e1 0x13e20f804f1261 0x114c513826d0859 0xa56202833a84db))) (q (q (w 0x191a150c2210045 0x131c5d842a39386 0xce01982cc855f 0x446285a701dd) (w 0x23140ed836303b6 0xac667380ef8002 0xac443580a30c41 0x28e07788cb119a)) (q (w 0x228c05185c703f5 0x32e407788cb00aa 0xcc2051c0ef1196 0x7860fd824703c2) (w 0x73e0e7821d0b79 0x1f9c4af824703f5 0x1bb40f081cf0492 0x20441d686210e96)))))) (q (q (q (q (q (w 0x232c16080a3119e 0xb9c0fd40a381de 0xe3c0e7c70107ae 0x28c31087c50e96) (w 0x2334106886b075a 0x28aa051c0ef1196 0x1d2a0f0c1850656 0x21ac1d68621039e)) (q (w 0x4bc051837903c2 0x317a051c0ef1196 0xf5c543824f0252 0xeb4180815f00b2) (w 0x4a634186ed0e02 0x21aa08fc0ef023d 0xe243a581290562 0x231c44180a30c42))) (q (q (w 0x28e07788cb119a 0x138a0afc38114ad 0xf020e7c4e50906 0x180c66a41e18432) (w 0x3bc46588cd04aa 0x8760f6886a841b 0xc0406f802d0461 0x1d0c1c480a3118e)) (q (w 0x1d2c08f820d0d06 0x3bc46588cd0c42 0x170c0fd811f043a 0x2312051c0ef1196) (w 0xa2c2fc40ef8b52 0xa6c10d8a96823f 0x197c31a80390be6 0x15dc009865d08fe)))) (q (q (q (w 0x90c5138264841b 0x14342a58038843b 0x15cc28680368463 0x90c2a4804c8487) (w 0x20c13a404d8a26 0x19dc667408380ee 0x28c4594247937e 0xf240bc861484ab)) (q (w 0x339422841798ab2 0xa6e01681ee8517 0x141d781450471 0x68c47542398656) (w 0x237411c87ea8563 0x143c08d80388473 0x60431c8167049a 0xaa43a1411b8026))) (q (q (w 0x2c4c18086ed0a72 0x18843a5868301be 0xaa612280228303 0x38212ac2550f41) (w 0x1074047823d07fe 0xe215fca030426 0x23c26681b3136a 0x79407241b3883a)) (q (w 0x1a52050c1ff0142 0x1bb408a818301b2 0x36601686210e96 0x23b40af85db0459) (w 0xbac36186d9188a 0x1c040da8cfb0232 0x1d0c48e874b0d06 0xe24310874912e6))))) (q (q (q (q (w 0x1e00380d881cb 0x315460d40d98452 0x2b40ab8b390c12 0x1d2c34185db0abe) (w 0xe243108743123a 0x45618089a903de 0xf2c05a81e905c5 0x46a05ac5f303ea)) (q (w 0x71c04f411b83fa 0x227c3778d54813f 0x17d20afc49d0946 0x2aac0bf416982d2) (w 0xfd4505865b0276 0x60e07a81b10072 0x4ec0bf8105162d 0xe41fa8a0b0cb6))) (q (q (w 0x8e20bfc0f50362 0x18843a587010b52 0x9d403d843c838f 0x94c00f82b3134a) (w 0xe41fa80130482 0x5fc2ac81c683cb 0x187c3348d2f11fa 0x91a0b4c1690bea)) (q (w 0x7c6b2413d827a 0x34bc0bfcc4307c2 0x19a40d881e503da 0x5a42fa80f50c3e) (w 0xe3c06a856482d3 0x34ba06ac74912e6 0x3d4663817f00aa 0x2bfc03c41b18bea)))) (q (q (q (w 0x79401f89a50c66 0x29b427781b10482 0x131c2fa82ab01ea 0x2b465f40798026) (w 0x24d409d84f08363 0xe94263874b0dda 0x17fc334820d0c42 0x187c1c588330aee)) (q (w 0x9d20e3c079167a 0x144c1478039198a 0x71c65186dd1066 0x4c03c8b3d098e) (w 0xcfc21485ee838f 0x79610c817309ee 0x9d432b831315bd 0x5cc0f282bb0b32))) (q (q (w 0x864419828f0aee 0x1e459e84c7038e 0x1f8c0e188ae82e7 0x8720e1c00510ce) (w 0x131c65181010dba 0x84c5f541c78026 0x18cc5f080bb04ea 0x15dc2ff8585154a)) (q (w 0x5cc419828f01b6 0x1e62638079167a 0x2c4c06a800701bd 0xa7c3a586830dda) (w 0x1e9c3108b1319aa 0x1e2003c0050f2e 0x7b45c940798b86 0x161410d82088177))))))) (q (q (q (q (q (q (w 0x20cc6698577154a 0x4bc51341738026 0x97c0d3412f898e 0x273c1d987231332) (w 0x69e1c4809b15b6 0x7963d681b31035 0x2a942bb8cad1625 0x155405d88330716)) (q (w 0x15140b481e50a9e 0x7844de40bb80f2 0x2ec0d9841d000e 0x15140b4858b03ca) (w 0x24c2003c5c300f2 0xacc12540bb83ce 0x94c02b826b134a 0x1e7412083f5144e))) (q (q (w 0x15142638007025e 0x1e42aa854f0072 0x70a003c0130b82 0x155426385f502e6) (w 0x22a403c85590a9e 0x5fa097c0070b82 0x153c01c812f01fe 0x170c00380790aaa)) (q (w 0x4be2e1812e800f 0x15c15989a50175 0x9041fa8a2704a6 0x15142638007025e) (w 0x1e42aa854f0072 0x3fc07740078026 0x228c2aa854f0072 0x1e42a285c1000e)))) (q (q (q (w 0x172c6b7820e800f 0x7b43d540798b9e 0x1a0c4bf40bb8336 0x2343b6412f8e02) (w 0x14bc0a280cc82d3 0x2a14341844c819b 0x48c45641738e02 0x5fe47081870b42)) (q (w 0x1a7204ac4c70129 0x344c45741c3828a 0xbc401688d483cb 0x93c52380df074e) (w 0x1bb434181bf07be 0x79e18083890e02 0x16c20e1c3010385 0x87c64641e98aae))) (q (q (w 0x66c03f87dc83eb 0x2ee0c280ba80ff 0x14742a3810b0fd9 0x16b45b4410b870e) (w 0x8362d688c483ff 0x48a10ec28f04e9 0x28340ae88ad0bb6 0x2b6c34187230ebe)) (q (w 0x48e1ca810f181a 0x23ca114c9e11819 0x333a091c7ab0246 0x4fc0348677189a) (w 0x240409781910526 0x1cb45428701094e 0x7bc0df413f941a 0xe2456b860f140e))))) (q (q (q (q (w 0x1c0409f811111e6 0x239c4568a0d0e5a 0x2382116c8cb112a 0x1d7c01c81e701fe) (w 0x23d462d80f50a22 0x23cc1c484ed0bb6 0x2254473802f11ae 0x48c3e7822d0f56)) (q (w 0x3342091c8cb0f56 0x644162836701da 0x38c0e083df1202 0x38e1c3810f07b2) (w 0x1c8c48e843f11e5 0x3b646588ad141a 0x1fb20bcc66902f1 0x3b447a8179027a))) (q (q (w 0x4bc0c8804100d2 0x1cb43808a851202 0x232c45684a7141a 0x5fa020c8e7112a) (w 0x16dc34288d7043a 0x1940c781430fda 0x5e443a403d807a 0x31246308ca481db)) (q (w 0x23d407687ed0766 0x19dc3388281199e 0x1040888109007a 0x1adc07187cf10ea) (w 0x1cb43808a850d06 0x232c45684a7141a 0x23d201ec8e7112a 0x3e428e83110306)))) (q (q (q (w 0x2a144b9868d0aca 0x1d7425184ab0e02 0x176c62d8a5b0ebe 0x23cc33488d70712) (w 0x232c44a88e7005e 0x48c43a803d0026 0x1842b5403d8f56 0x247437f872d0aca)) (q (w 0x10635186a9150a 0xf2030c02f1525 0xf601e80611a12 0x2ccc5b88b0d04e9) (w 0xf2030c4c70d0a 0x15bc22240e38a2a 0x48e0098a7281db 0x922097c0130b75))) (q (q (w 0x4c493413d8026 0x5e600985068287 0x78a0c1c0130411 0x4c02941e38026) (w 0x4e00980f880a7 0xc034805b06d1 0x34ec4f180d7044a 0x1b4c34786b10d7e)) (q (w 0xf6417583670dae 0x7040e284a90c9e 0x183c35489990df2 0x15ec47989cf15b6) (w 0x1eac08788ad11ce 0x16a001c7cf070e 0x85467e87ed00ca 0xbac0e088750d06)))))) (q (q (q (q (q (w 0x26641148a770ebe 0x35c62d8a790d52 0x235c47985db139e 0x1f3c08783870006) (w 0x1eac01e889511ce 0x23ca001c0e3115a 0x1f3c087838703ee 0xaac07187ab0006)) (q (w 0x8440744003807a 0xf626382af01f6 0xa3c07480950b7d 0xf665884c7007a) (w 0x235a02dc12d0529 0x2d74479406580aa 0x131c0b7803c80d3 0x1f3c001806911ea))) (q (q (w 0x21d201ec30d115a 0xc01e809583da 0x21d41b588d6807b 0x14740d2811d00b6) (w 0xf7c37f89730ace 0x129c186803d05ea 0x1f3c1c38003115a 0x155412e403d9196)) (q (w 0x1fb4569825a80b7 0x6cc4da88f51252 0x35e20e8003011e 0x21d2032c36b00c9) (w 0x5fc06b8065140a 0x1f3c00188cb007a 0x4ec34e87ec807b 0x23ca005cce90016)))) (q (q (q (w 0x23d2032c87504ae 0xe1c00180650016 0xc0f688750602 0x2e11787cf007a) (w 0xc08e810b11e5 0x19600587cf007a 0x2c0b68ce90079 0x19447a400b8006)) (q (w 0x2a0c479400b8016 0xf600181ed10ea 0x19e2032c8f50b5a 0x3440678451004a) (w 0x9440a781df0a46 0x13ec199825f0ace 0x1bfc48b869312e6 0x31c25586f70dfa))) (q (q (w 0x31e1d7830105ee 0x31c3c281e304cd 0x16c287875908c6 0x21d421888e7112a) (w 0x16e001800b03da 0x16c09d881911e5 0x21d408d87ed075e 0x16b4001800b03da)) (q (w 0x2384465830d00ca 0xf601e88e080b7 0x31fc0cf81a11431 0xc005820b02ce) (w 0x6e428b801a80cb 0x6e00580031432 0x6c0cf813b1031 0x23cc03287ed075e))))) (q (q (q (q (w 0x3ec51c85450106 0x2ec43a803d11ea 0x2c001805b0416 0xaac45688e10b66) (w 0x1b5400f401b80b6 0x7a01ec4c702ce 0xa02dc8f50d22 0x16a001c00b007a)) (q (w 0x1fb426388f3126e 0x232c00d800b0006 0xc28a800a8007 0x2e2db88d08007) (w 0x281a00dc5ab0f49 0x183c08881ad03de 0x21bc471813f0712 0x66c2d5800511ba))) (q (q (w 0xf600180010af6 0x4005c5ab0015 0xf6201ec003007a 0x1c0456d87370536) (w 0x183c2b5872d0e46 0xf400d405b8712 0x353200dc0030002 0x1464136403d8002)) (q (w 0x131c498857d0072 0x6a032c00101f6 0xa00dc003007a 0x11f44c640bb8fae) (w 0xeb462d863f018a 0x70c11a875f15ca 0x4ec433830103ce 0x22a443d80650336)))) (q (q (q (w 0x1e743218001114e 0xc05d88af0712 0xc0008d4d0036 0x412b81608037) (w 0xcc01a829480cb 0x2742b8856f01fa 0x1c040808b3b04ea 0x1fc3af854705a2)) (q (w 0x21e431383890c7e 0x66c333806510de 0x400580010c46 0x2bd413d400b8bae) (w 0x2e001801b0016 0x2a0c019c19b10cd 0x445388af006b 0xd445340659162))) (q (q (w 0x2bd403240358002 0x6c001800b1146 0x6e2a180628017 0xc0008d4d0015) (w 0x18e2d088c28017 0xf400581db0005 0xe1c0e9400b8006 0x1fe561800280cb)) (q (w 0x1fa05dc08d1809 0x179a03fc00b0556 0xe942388661023e 0x49c2c484450c22) (w 0x4ec15b808703ea 0x70c58c8a0b02f2 0x2a0432180010fa2 0x3d400f875107f6)))))))) (q (q (q (q (q (q (q (w 0x147410f8178818b 0x18142ec85670b12 0x1c8c3af83df18b6 0x37c56d86830df2) (w 0x41400f8751018a 0x31607a8a8107f6 0x238a063c0f5003d 0x316a067c00116b6)) (q (w 0x1be43af83df0c06 0x34606f8adb0d06 0x33c068810f0265 0x31c3a88001018a) (w 0x4145408010818b 0x3143d287ad01a2 0x31606387510002 0x34f43f3813b12c1))) (q (q (w 0x1f143d080cb021e 0x2bd40638751018a 0x316001800b00fe 0x159a065c19b10ed) (w 0xef40d381dd0946 0xf7c0e082eb06ce 0x273c37c87231332 0x1eec087809b0572)) (q (w 0x190c0cd80c7000a 0x183c1c484dd041e 0x66c43540cb8196 0x1e5a065caf50196) (w 0x1fc06280cb0336 0x2dca062c0030016 0x2fe433540cb8002 0xfec540801f039a)))) (q (q (q (w 0x34600081fe819f 0x32a06bc5ad11a1 0x33c082875103ee 0x7c3e340cf9502) (w 0xe242dc81f7021e 0x4c400f87d081c7 0x33c07a80e311b2 0xe241568a80819f)) (q (w 0x28d406782370d76 0x2c062807f019e 0x2c02a807f8006 0x23442dc81da8017) (w 0x2c0ed85ad0002 0x5fa001c00300fe 0x5cc053400b8b16 0x1bb42c388750432))) (q (q (w 0x1d744b98a0d1196 0x22f41c489eb0ebe 0x171445688f50006 0x3204121407f915a) (w 0x191446582070a26 0xbc46b85b90432 0x61a062c003117a 0x1eac47988ad00fe)) (q (w 0x1fc062817e80ff 0xb1c2c3878510ea 0x1d543f687010dda 0x27ac332893f0ebe) (w 0x22f447a88f30712 0x7a03fc7ab0006 0x33cc0e840c58be2 0x2f3c205828b0e1a))))) (q (q (q (q (w 0xa7409140cf829a 0x147429281c91342 0x2ed452d84a30ac2 0x22b401788d70bb6) (w 0xeb43f68109019e 0x841838bcb1a7a 0x23cc33483891032 0x158403f88e7112a)) (q (w 0x22f43d58875029a 0x350a067c17f0006 0x243420584511ac2 0x235c1108b1c81c7) (w 0x129c56b8a0714b6 0x3a64798389115a 0xb943f686851175 0x25cc1ef87cf00d6))) (q (q (w 0x1d743c2870102e6 0x190424c84ab0ebe 0x16e42ed821914b6 0xe24074802f11ae) (w 0xc45e88e111e6 0x62a035c0cf0f56 0x2c03540cf8406 0x232c28a825880d7)) (q (w 0x1eac479814d00d6 0x3a600188bd10ea 0x27a4275830305ad 0x43c05340c18182) (w 0x190c47380c1014f 0x23cc1c4832b1196 0x1ac3d5807f03b2 0x8642cc40f581d2)))) (q (q (q (w 0x1bc0cb40f98aee 0x19c10d818280df 0xf0466985f101ee 0x8642bb851301f2) (w 0x3d43f6806f1962 0xc3d5807f117a 0xe24074806b1196 0x19e45688e111e6)) (q (w 0x2c421585c503c1 0x1e14103888f03f2 0xe2400187ab00da 0x3a41e488ad11e6) (w 0x1ac465807f0a9a 0x1ac46587ab014e 0x4ec0a387ed1962 0x1eac45e88ad00ce))) (q (q (w 0x2ff2033c8e10006 0xa643c2868d1aba 0x235c08285b90bb6 0x2384033802f0186) (w 0x23cc03588cb00fe 0x1040c8400b8016 0x247c61d4067821e 0x64c05f406b928a)) (q (w 0x562036c4a70ac6 0xc041d888f30712 0x23d4293800b030a 0x7b2037c003117a) (w 0x21d4005807f8b8a 0x252053c8ad00de 0x23ca04ac00b00de 0xa5a058c7ed126e)))))) (q (q (q (q (q (w 0x2fe1c3852705e6 0x1e143ff810513cd 0xe1c01788d7017e 0x29c00188bd11ea) (w 0x21d40058165012a 0x32cc0cf409580de 0x7f40b286850256 0x21d400580950f9e)) (q (w 0x23d405880a700de 0x49c6378c4c80df 0x1b4437c8c35136e 0x147c1808b6b17e2) (w 0x26402d40958a4a 0x884154405b894e 0x239c02d88f28133 0x1fc68488ad10ea))) (q (q (w 0xc3203fc8ad0016 0x1f3c037865f018a 0x1584334851d00fe 0x29a4024817c814f) (w 0xe9433f8a991032 0x6144798389014e 0x21d4180807f0016 0x291c0ca877a8093)) (q (w 0x103c479838901be 0x1c043418915183a 0x22542b4872d0e42 0x129c00188bd11ce) (w 0x7b40248875115a 0x12645685c50016 0x8ac4b98aeb0129 0xc041ef88930dfe)))) (q (q (q (w 0x44c130407f870e 0xe1c18080950da2 0x291a04ac5250a3e 0x1cb434181570132) (w 0x1fc172809515d6 0xc45e88e7112a 0x2c024808f10ea 0xb94150407f870e)) (q (w 0x55c1ef8a47048a 0x239c39687010d06 0x1240478003117a 0x1fc2b283870016) (w 0x12401788d710ea 0x197c2748cc080ff 0x31f440c83fd074a 0x19a464187590276))) (q (q (w 0x7f4288824d11e6 0x1fc3e7812b0a32 0x21d40378561011e 0x235c2dc800b0092) (w 0x23ca037c049005e 0x22f403787ed0042 0x75a010c8750006 0x1be1c483df12aa)) (q (w 0x16e400581ed0041 0x86024802f11ae 0x21d447a80690f9d 0x101410f8c7a805f) (w 0x2b6a024c19f18fa 0x183c37c806f0226 0x2243c282f70952 0x11f40db8b510092))))) (q (q (q (q (w 0xe1c473889517fa 0x22f403987ed040a 0xc3e788f30016 0x347c01088cb10ea) (w 0x9345838c7c8093 0x2ff42b781b716a2 0x814024808f009a 0x21d43e780730fda)) (q (w 0xbc4658003117a 0x232c28a800b0042 0x17c4661402f8042 0x2c0f6802e8093) (w 0x13645685c5005f 0x2c2dc82bd11ad 0x13401088cb005e 0x861ca8a428017))) (q (q (w 0x2392017c1530f91 0x1ac450404d8d5a 0x66a034c8c10f86 0x1b4458406b8b5a) (w 0xbc1ca87f311ca 0x2c000800300d2 0x22842538020805f 0x1a429386270f86)) (q (w 0x792010c8c1117e 0x2c0008527005e 0x402680030042 0x9e400540218016) (w 0x40108270805f 0x16b40ed40218016 0x1a62d587c8809b 0x237447180eb00b5)))) (q (q (q (w 0x2c2d584a70002 0x16e005800102a2 0x2c0008003050d 0x43c1b98a0c80db) (w 0x16ac00087a511c6 0x2c02d834b0016 0x16e005800100d2 0x1be4391875f078d)) (q (w 0x147c29282b90292 0x43c454887b0c86 0x714015800c80d3 0x1a0c35b86af0642) (w 0x5040a581470352 0x244396860b0c56 0x159406e8d6d176a 0x21ec3ce810f00d2))) (q (q (w 0x361ca80031142 0xae000804d114d 0x22bc3e0800d0016 0x36017802100b6) (w 0x860058003001d 0xbe1c38d4110ed 0xdac3d6805511b1 0x552026c00b12d6)) (q (w 0x25ac02687970b72 0x34218800b005e 0x66c005402f8042 0xc8c1378190809b) (w 0x1be437d89b70e8e 0x1341c3810f13fe 0x1e9402a88d0809b 0x1a62dc85ad00b7))))))) (q (q (q (q (q (q (w 0x1340cd806f8002 0x34017804d8016 0x174c5a28878805f 0x2d743cb407f872a) (w 0x200446d40898f5e 0x247439b89450442 0x16e44ff81050df2 0x2240ed839503ee)) (q (w 0x94392407f80fe 0x266443880c1038a 0x1040338cab0e46 0x43c15c89cf0ba6) (w 0x1112012c005072a 0x10624c84ab02d2 0x1d7c292838302b9 0x1c8c1d686830ace))) (q (q (w 0xe5415c809b01be 0x19c082803080cf 0x1e9400883fb0082 0x1400081db0f2e) (w 0x1bc32180250016 0x3403f8643004a 0x460058021005e 0x46008804d0019)) (q (w 0x2fd461e86090c79 0x1cb43af83ad19f6 0xc1c08881090e3a 0x33c0f388191796) (w 0x53464587d10ea2 0x1f243e587bd0f76 0x43e4806b0002 0x1e2c02a80d2804b)))) (q (q (q (w 0x9400580010f92 0xc3e1800d0016 0x1ac462400d8022 0xe1c6a4886b0002) (w 0xc12a88b3021e 0x3600687c50016 0x46001806d1141 0x960058a9f0019)) (q (w 0x21ba017c1ab0f3d 0x352443340319a92 0x401080310b56 0x8608783870016) (w 0x40108d4d0335 0x76c3d240218016 0x1062d580318002 0x8400580011a9a))) (q (q (w 0x1e7401e81da809b 0x86010800b009a 0x26ec43480751181 0x2392026c0030356) (w 0x272033c86f16ba 0x1aa437c8189029a 0x11144e78adb00be 0x14341fd80370176)) (q (w 0x21b454188da80bf 0x19c02f85a100d7 0x126a02fc395021e 0x1ac15e87971506) (w 0x13402f801500b6 0x2c006800115ea 0x2c0cd80250042 0x16c08781f6802b))))) (q (q (q (q (w 0x16b42dc83950002 0x54012800b0042 0x1eec54187d2802b 0x43e4819b15ea) (w 0x5400680250016 0x400a87c90b5a 0x4471400d8016 0x860058923002b)) (q (w 0x73448084990cd5 0x2d6c1fd8809020a 0x175c43b814d0a32 0x3c00a80210336) (w 0x3e005800d0006 0x25aa00ac1db0f39 0x2a007c00b001e 0x7a007c00f0196))) (q (q (w 0x6bc220842f0836 0x8600083fb015e 0x35243bd8ce11ac1 0x66c43740258712) (w 0x1b442288025009b 0x222c46e88a7179e 0x3c1c4800b0002 0x16e00885250a3e)) (q (w 0x1b4422880250065 0x149428f800f0016 0x16c2d5887b1152 0x3c1c480810022) (w 0x38c0a6804c8067 0x444588dd114e 0x37404080110016 0x13600783890066)))) (q (q (q (w 0x44408484130d3d 0x79c6a4871d0e5a 0x18ac0d8405b8712 0x202c16282f1077a) (w 0x6fc1ef84130272 0x2a14341891d122a 0x1cb439187210e02 0x159402d83890102)) (q (w 0x244c2d588a9006a 0x2c0088033009a 0xa2445b4011801e 0xce00580010006) (w 0x11f4368802508a1 0x2f2c28885190072 0x1446e886f029a 0x32ea01ac3890102))) (q (q (w 0x143688451004a 0x149428f83890102 0x1362d088d2804b 0x134012805b1975) (w 0x840028033006a 0x400180110336 0x46007800d0016 0x228c005800104d2)) (q (w 0x8403140258022 0xc00888c5004a 0x46005800d0002 0x9600182850015) (w 0x1bec22887470165 0x14941c489ff0102 0x446e888b0a3e 0xcc1c489b88067)))))) (q (q (q (q (q (w 0x3c00580250b5a 0x4106400f8022 0x3e0058011001e 0x3c00580410029) (w 0x16840ed87a28023 0xc00880310042 0xe005800d001e 0x4600580011a9a)) (q (w 0x400880690005 0x3428a800f0016 0x1f22005c5c10007 0x1f1a006c003060a) (w 0x17640068bbb060a 0x182c11080ad0c7a 0xc1c4831d0646 0x3e0148002801b))) (q (q (w 0x21e2008cbfb04e9 0x22da00ac869000e 0x233a010c8e5000e 0xd92012c8b3000e) (w 0x2962014c3850096 0x2cfa018c3b100fa 0x22d2019c6e5006e 0x5a01ac8db000e)) (q (w 0x233200bc5570aa2 0x3fc01c40418556 0x12e59e85570aa2 0x2c45789911679) (w 0xc310874912e6 0x104457404d91c6 0x10645f800b009a 0x1360018899054d)))) (q (q (q (w 0x16e2bb81bd003d 0x17e0de85f10149 0x134001816b10ed 0x2bba020c04111c6) (w 0x4e5948013010e 0x104026c5c30005 0x18e25a80aa8083 0x230a033c5a90005)) (q (w 0x102034c8a3042e 0xaac43f404180ce 0x1b6003819c80d7 0x8c2037c58b1885) (w 0xb4a03ac2430a26 0xec0204017802e 0x1c458407d8006 0x1c3e1407f9142))) (q (q (w 0x17c00f40818fa6 0x187c1958226803f 0x16d401a40878006 0x16e460805b006b) (w 0x5402d80070025 0x8403f8081010e 0xc02083e10016 0x11ec072400780fa)) (q (w 0x18843a1891d0346 0x2eec54840138006 0x39200ac5d9114e 0x1d0c48e81a31116) (w 0x8a010c0030c42 0x21e410c8685035e 0x39202dc7d30fe2 0x1d0c48e81a30f7a))))) (q (q (q (q (w 0xc1f080070c42 0x144401c40818082 0x1f7c072403980be 0x16c04085190072) (w 0x2ce411080150042 0xb9400983bd11da 0x4641d282c502b6 0xe240df81a3036a)) (q (w 0x1d0c3808683123a 0x1f400386210e96 0xc02083e10016 0x4840a1400780ce) (w 0x1f9c02588b28027 0x14543e44015918a 0x12e28a87ba8043 0xa3202dc66500e9))) (q (q (w 0x2c03f806d0a26 0x17e0038003004a 0x167c29b8bf51735 0x1c4004804509ce) (w 0xf6417583a90d0e 0x14cc0138cd50232 0x272c5918cab028e 0x1d0448a8683150a)) (q (w 0xb1c3a1891d0346 0xc310874b0e02 0xec00140098712 0x8640248264804f) (w 0x144c28a87d30f92 0x3201dc0510096 0x1a0c01d81bb021e 0x18843a1891d0e96)))) (q (q (q (w 0x178c023400d8006 0x1f9c4678781001e 0x3446288a31106 0x1d0c48e81a3004e) (w 0x18843a58701058e 0x16a400483890006 0x18244ac40098006 0x68c08a8a3b0eae)) (q (w 0x11ec1808743123a 0x4242d483ad0006 0x53406f8ab5031a 0x1bb4004830117e6) (w 0x18843a58683150a 0x104003800b0006 0x17f430182a28013 0x3631381d5076e))) (q (q (w 0x14415585151375 0x9e08780090016 0x5201dc06b10f5 0x94034800d0b46) (w 0x2c01388a31166 0x2400380410006 0x1f94100805a802b 0x190c30f82ab0f86)) (q (w 0x36001800d00a2 0xe2405c820f001d 0x2c004803b001a 0x21aa006c041002a) (w 0x254c06f87e700c2 0x1d2c3e287010d06 0x220c4598621001e 0x2c00688c71146))))))))) (q (q (q (q (q (q (q (w 0x1041c480070006 0x2402f80150012 0x4a003c0030b86 0x262a386e5083a) (w 0x2c00386750f39 0x34bc0018007137a 0x6a003c003000e 0x3614781a50a7a)) (q (w 0x32e445a808f0065 0xc2da80071066 0x170402a88a0801f 0x4e00780070006) (w 0x4c15f800d1145 0x1c00185c1001e 0x1c02a85f4801b 0x3400185b511a2))) (q (q (w 0x1c05e8002801b 0x4e1fe80ec801f 0xa4200ac82b0005 0x10844db805d0df2) (w 0x4145a88c0d0426 0x33bc0098163033e 0x16d4102851500ea 0xc419808f0712)) (q (w 0x14546774013800e 0x16d400987e900e6 0xc0078015109a 0x4e11180b6801f) (w 0x1c006800f0145 0x1c02a838a801f 0x95c40d401b8006 0x15400181ed0036)))) (q (q (q (w 0xa00dc007001e 0x1540f680278716 0x2272019c007001e 0xee0958b51036e) (w 0xec0cf80770025 0x4e0b182051162 0x4c3f1807300a1 0x1542bb84dd0016)) (q (w 0x28c007801b051e 0x3e019800d000e 0x1a009c003198e 0x2f44079401b83da) (w 0x20c0738a3f0c56 0x10141028163033e 0x303c01687eb020a 0x2c4c094880501be))) (q (q (w 0x247400d886f0602 0x1d0c38086ed0d06 0x4c2bd86210e96 0x23740c281030712) (w 0x28c001800f11c6 0xa006c007001a 0xff4070400f86c2 0x23c20e8135047a)) (q (w 0x6e00d80268027 0x1c00d80550029 0x60200ac00703da 0xc0038185022e) (w 0x542bd881b0037 0x18843a1891d0562 0x9e001858b001a 0x45c06f80d90035))))) (q (q (q (q (w 0x1bb400381851626 0x34310874b0d06 0x9c440801b8006 0x18843a1891d0562) (w 0x9e00a80030b16 0xc013800b00fd 0xc6c0be831c8017 0x22fa013c007030a)) (q (w 0xb3c325851d1416 0x1e4013837b0062 0x1940148a1500b2 0x1c0437686831276) (w 0x2f7c3a587410276 0xc180858b0c42 0x22c00580150762 0x5400583b10006))) (q (q (w 0x3400583b1120e 0x2e00a80030b16 0x2c0098055001d 0x40c3f0400f800e) (w 0x1d244b9874b0e02 0x24741588007030a 0x162c00686210e86 0x4e001800f002a)) (q (w 0xe94126813b17bd 0x1464095803903fa 0x23dc3f780130fa2 0x247461982b10036) (w 0x3c31087430e82 0xc2c5800d0c3e 0x2c00380150656 0xec4483800e8017)))) (q (q (q (w 0x3400180150016 0xc2fa800b8b16 0x1540058cc6801b 0x1340018007001a) (w 0x5d2003c1fb0007 0x32440d400b8006 0xc06d806f11c6 0x2824011400d8b86)) (q (w 0x1ec220400f8426 0xc1fd803f083e 0x5600181f28027 0x4200dc5a91649) (w 0x46263840503d2 0x1102011c0030465 0xfec01f841f009e 0x6418640278006))) (q (q (w 0x3600688f28053 0x32016c0030466 0x2e4a006c02d0196 0x1eac2d487a50192) (w 0xb600180db000e 0x1612018c00301e1 0xc06d8bbb190e 0xe62e180068067)) (q (w 0x1c01c80551a11 0x1eac2e1802c8073 0x9dc008402d8072 0x15dc0198d1d0476) (w 0x4c45188a705b2 0x36c2bd85a9164a 0x4c00d40118006 0x36c2bd801100fe)))))) (q (q (q (q (q (w 0x4601685c10006 0x33ec36882630ef5 0xc2426285cd039e 0x25c39c8c170de2) (w 0x3540c58c7115d6 0x1bb4380832b000a 0x1d244b9874b150a 0x18843a089150e9a)) (q (w 0x179a009c003029a 0x186402b809f0a32 0x4c006401b8006 0x3ba008c02d0022) (w 0x35ac00180db0192 0x17f459a40118022 0x189c1d88a6714ee 0xc4006807f0a2a))) (q (q (w 0x305c3c740138b82 0xe3c0c5877b012e 0xcac00288a900a2 0x2a143768701029a) (w 0x18843a089150e96 0x3400980310b82 0x225a008c02d0022 0x179c13b82b5001e)) (q (w 0xa3c019823b08ea 0x36c0c385771776 0xc0088019115a 0x3a008c5c3001f) (w 0x4400c88ad0b8a 0x3543dd400f8006 0x340f58a290036 0xe2c00180db000a)))) (q (q (q (w 0x170c007886b0c42 0x3c018838a8023 0x170c00a40118022 0x7401440118022) (w 0xc008800f10ea 0x9c01e8022801f 0x8c0074011801e 0x22dc00cc5ad0027)) (q (w 0x4600780010022 0x400c81750f49 0x8200dc003001e 0x231401888a70126) (w 0xe640828900803b 0x14c24c857f0c2e 0x46a6800307f6 0x4c00d814d001e))) (q (q (w 0x6c0a6801d0022 0x400c80130022 0x21ba006c00d001e 0x4009800d0b5a) (w 0x5ec007400d801e 0x1eb2006c003001a 0xc092400f8152 0x4e00181368023)) (q (w 0x148200cc0030de1 0xc11f401b8006 0x860018240803b 0x5ea013c0030279) (w 0xc13940298006 0xe00181c6805b 0xae3ce802b1159 0x232a018c5d711e5))))) (q (q (q (q (w 0x189c5324025804a 0x5e00b87cf11e6 0x46008801304e9 0x4e13a80211065) (w 0x1502010c00d1491 0xce0068833001a 0x840bb81710025 0x4e00681990066)) (q (w 0x2a54010c0070f55 0x357456c4033801a 0x22b4346817f167a 0x292c3c2801b0c86) (w 0x51429787cd0dee 0xe600687ed10ea 0x1fb401c84a70199 0x347a01cc8750762))) (q (q (w 0xec40198039002e 0x4e006801310ea 0x4c00bc3611179 0x4e0068283001a) (w 0x4c019ca950029 0x344194013801a 0xee01180128073 0x2c00d8baf0f45)) (q (w 0x3401d80130002 0xec009800118a6 0x2a40164013801a 0x1eaa00dc00d11ae) (w 0x4c007c007001e 0x2d640428c2c805b 0xec40098527029a 0x6c2dc802c8077)))) (q (q (q (w 0x21da00dc0130076 0x2a5200dc01b002a 0x3a00dc01b001a 0x3e00d801310b6) (w 0x4e00680070f45 0x21d200dc00d0039 0x3c00d85b5002a 0x1e8a007c00d152a)) (q (w 0x3a00ec00d0016 0x16e400e402d8046 0x7601d802d001e 0x21ba01dc5a10f49) (w 0xb400085ad0052 0x35a007c00f003a 0x3c65c401d801a 0x9f4465402d801a))) (q (q (w 0x3400788c3005a 0xdb2016c2ab001f 0xf6587812f12de 0xaac45a85b5005d) (w 0xaa017c00d001e 0xbc00680391962 0x1e8a005c00b0057 0xac000800b0076)) (q (w 0xb4419400b801a 0x24bc525402b801a 0x51401e868d0a3a 0xdc09087ed0886) (w 0x22b420e86e50012 0x3c2d085b711c2 0x21d446b800b030a 0x3454a800d0056))))))) (q (q (q (q (q (w 0x8c004c00d0066 0x2c2dc801c8017 0x5c004c0090002 0x2445a81f1001a) (w 0x18b40094009801a 0x16a400485b511a2 0x20ac2e1800d0762 0xcac00d4009801a)) (q (w 0x262e185b50012 0x2446b800101ad 0x2446b8023001a 0x8c0104001801a) (w 0x4e28a800e8017 0x4c3e7838f14ed 0x189c01188750762 0x158400480310bb6))) (q (q (w 0x42dc8001001e 0x263778ac68003 0x3454a80150001 0x3c0148000801f) (w 0x3415288d68003 0xebc2d2400f8b42 0x5e1c78b608027 0x6e00680010069)) (q (w 0x18c05a80a1004d 0x1c4de401d811a 0x73c5d64007801a 0x6426287d51026) (w 0x63c39c870f1582 0x1d2c54286ed0316 0x140a68741122a 0x2f4a00cc4310c42)))) (q (q (q (w 0x28ec19a860d0086 0x23bc39c81071582 0x53400c818b031e 0x1d2c54286ed000a) (w 0x10c43108741122a 0x1c00d800f1056 0x1e0068833001a 0x31c68f400b8016)) (q (w 0x3400388bd11ea 0x1c47940198002 0x283459e88ac8037 0x1fb43ae855912e6) (w 0x176c47a80170c82 0x343e7838f11ae 0x151400140178002 0x6400d8017004a))) (q (q (w 0x21d447a88bd0016 0x4007800711c2 0xba41d2801e8007 0x1fb447a88e711e6) (w 0x743c280010026 0x4c3f688f50a22 0x1443a80030016 0x4007800711c2)) (q (w 0x2a1448a8cf68027 0x1cb439087010dda 0xeb44444017829a 0x662b28721002e) (w 0x15ac0e582eb002d 0x1bdc67080088037 0x2f2c00d84a316d6 0x2600c8525029a))))) (q (q (q (w 0x13ac48a810d02bd 0xa2c1be86f719c2 0x2bac2b586d116d6 0x241d683a7002e) (w 0x1f3c5e580190a4a 0x3c47388ad0026 0x21d4001800b029a 0x32c2001c007000a)) (q (w 0xe0068003000e 0xbdc2ed838f08d1 0x126425b878511e6 0x1ec13f84430bd2) (w 0x30c3e780110842 0x238447a88d70a2a 0x1c00188cb001e 0x1c68f8001001a))) (w 0x60118015001a 0x3400080d11529 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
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
  intro h16 h28 h32 h44 h52 h56 h58 h59 h64 h92 h106 h108 h110 h120 h122 h123 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2735175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3990,(R u1 Z3 1),(R u1 Z3 1)⟩,Z807,(R u106 Z1755 106),(R u56 Z2869 56)⟩,⟨⟨Z180,Z4084,Z180,Z180⟩,(R u21 Z1044 21),(R u37 Z1960 37),Z3337⟩,⟨(R u65 Z450 65),(R u57 Z1239 57),(R u110 (R u101 Z2307 101) 110),Z3619⟩,⟨Z562,Z1507,(R (R Z2588 u116 116) u122 122),Z3909⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4011,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z883,Z1801,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z287,Z4104,Z287,Z287⟩,(R u21 Z1078 21),Z2022,Z3432⟩,⟨Z491,(R Z1313 u58 58),Z2385,Z3758⟩,⟨Z618,(R (R Z1550 u96 96) u126 126),(R u56 (R u52 Z2648 52) 56),Z3931⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4029,(R u1 Z90 1),(R u1 Z90 1)⟩,Z930,(R (R Z1868 u108 108) u116 116),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z352 u69 69),Z4132,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1129,Z2064,Z3495⟩,⟨Z516,(R u92 Z1422 92),Z2412,Z3858⟩,⟨(R (R Z694 u16 16) u46 46),Z1592,(R u56 (R u52 Z2664 52) 56),Z3949⟩⟩,⟨⟨⟨Z146,Z4049,Z146,Z146⟩,Z982,(R u101 (R Z1904 u69 69) 101),(R Z3263 u123 123)⟩,⟨⟨Z403,Z4151,Z403,Z403⟩,(R u85 Z1171 85),(R (R Z2191 u44 44) u59 59),Z3569⟩,⟨Z542,(R u21 Z1449 21),Z2435,Z3880⟩,⟨(R Z745 u16 16),Z1659,Z2770,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3994,(R u1 Z11 1),(R u1 Z11 1)⟩,Z814,Z1765,(R u57 Z2924 57)⟩,⟨⟨Z184,Z4088,Z184,Z184⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),Z3357⟩,⟨Z462,(R u57 Z1251 57),(R u101 Z2317 101),Z3651⟩,⟨(R (R Z586 u16 16) u28 28),(R u32 Z1513 32),(R (R Z2593 u116 116) u122 122),Z3917⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4015,(R u1 Z38 1),(R u1 Z38 1)⟩,Z901,Z1811,(R u57 Z3111 57)⟩,⟨⟨Z300,Z4108,Z300,Z300⟩,(R u21 Z1083 21),Z2029,Z3437⟩,⟨Z497,(R Z1339 u122 122),Z2389,Z3762⟩,⟨(R Z644 u5 5),(R u32 Z1556 32),(R u56 (R u52 Z2652 52) 56),Z3935⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4034,(R u1 Z102 1),(R u1 Z102 1)⟩,Z944,(R u37 Z1874 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z369,Z4136,Z369,Z369⟩,(R u21 Z1133 21),(R u121 (R u106 Z2096 106) 121),Z3505⟩,⟨Z520,(R u92 Z1429 92),Z2416,Z3863⟩,⟨Z699,Z1598,(R u37 (R u21 Z2710 21) 37),Z3954⟩⟩,⟨⟨⟨Z156,Z4055,Z156,Z156⟩,Z990,(R u37 Z1915 37),(R (R (R Z3316 u96 96) u120 120) u126 126)⟩,⟨⟨(R u1 Z408 1),Z4157,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1190 32),(R Z2196 u59 59),Z3575⟩,⟨Z546,(R u21 Z1467 21),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3885⟩,⟨Z756,(R u37 (R u1 Z1678 1) 37),Z2806,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4000,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R u1 Z836 1) 21),Z1782,(R u121 Z2939 121)⟩,⟨⟨Z188,Z4092,Z188,Z188⟩,(R u85 Z1064 85),(R u101 Z1997 101),Z3384⟩,⟨Z473,(R u121 Z1274 121),(R u110 (R u106 Z2362 106) 110),Z3670⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1517,Z2633,Z3921⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4020,(R u65 Z64 65),(R u65 Z64 65)⟩,Z921,Z1818,Z3129⟩,⟨⟨Z331,Z4113,Z331,Z331⟩,(R u85 Z1104 85),Z2046,Z3447⟩,⟨Z502,(R (R Z1363 u28 28) u59 59),Z2394,Z3820⟩,⟨Z656,(R u32 Z1560 32),(R u52 Z2656 52),Z3940⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4040,(R u65 Z117 65),(R u65 Z117 65)⟩,Z956,(R u37 (R Z1888 u5 5) 37),Z3245⟩,⟨⟨(R Z378 u16 16),Z4141,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u85 Z1156 85),(R u121 Z2109 121),Z3519⟩,⟨Z528,(R u92 Z1436 92),Z2421,Z3868⟩,⟨(R u110 Z712 110),(R Z1604 u96 96),(R u101 (R u85 Z2736 85) 101),(R Z3959 u126 126)⟩⟩,⟨⟨⟨Z164,Z4059,Z164,Z164⟩,(R Z1010 u28 28),(R u101 Z1934 101),Z3321⟩,⟨⟨(R u65 Z434 65),Z4161,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u56 (R u32 Z1197 32) 56),(R (R Z2219 u108 108) u123 123),Z3602⟩,⟨Z551,(R u85 Z1487 85),(R u110 Z2477 110),Z3899⟩,⟨Z771,(R u101 (R u65 Z1704 65) 101),Z2849,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4004,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R u65 Z862 65) 85),Z1797,(R u121 Z2943 121)⟩,⟨⟨(R Z268 u5 5),(R Z4099 u126 126),(R Z268 u5 5),(R Z268 u5 5)⟩,(R u85 Z1073 85),Z2011,Z3417⟩,⟨(R Z484 u42 42),Z1288,(R u110 (R u106 Z2373 106) 110),Z3719⟩,⟨(R u92 Z599 92),Z1525,(R (R Z2642 u116 116) u123 123),Z3926⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4025,(R u65 Z71 65),(R u65 Z71 65)⟩,Z925,Z1848,(R Z3155 u126 126)⟩,⟨⟨Z336,Z4127,Z336,Z336⟩,(R u85 Z1109 85),(R Z2058 u120 120),Z3465⟩,⟨Z506,(R u92 Z1369 92),Z2401,Z3832⟩,⟨(R Z670 u69 69),Z1566,(R u56 (R u52 Z2660 52) 56),Z3944⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4044,(R u65 Z129 65),(R u65 Z129 65)⟩,Z972,(R u101 Z1892 101),Z3257⟩,⟨⟨Z399,(R Z4146 u126 126),Z399,Z399⟩,(R u85 Z1166 85),(R u110 (R u106 Z2161 106) 110),Z3525⟩,⟨Z533,(R (R u92 Z1443 92) u96 96),Z2427,Z3875⟩,⟨Z724,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2753,Z3963⟩⟩,⟨⟨⟨Z176,Z4064,Z176,Z176⟩,(R u92 Z1023 92),(R u110 (R u101 Z1940 101) 110),Z3327⟩,⟨(R u65 Z443 65),Z1214,Z2276,Z3615⟩,⟨Z557,Z1500,Z2537,Z3904⟩,⟨Z775,Z1751,(R Z2855 u120 120),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3991,(R u1 Z5 1),(R u1 Z5 1)⟩,Z808,(R u106 Z1756 106),(R u56 (R u52 Z2872 52) 56)⟩,⟨⟨Z181,Z4085,Z181,Z181⟩,(R u21 Z1046 21),(R u37 Z1969 37),Z3339⟩,⟨Z455,(R u57 Z1242 57),(R u110 (R u101 Z2310 101) 110),Z3620⟩,⟨Z563,Z1510,(R (R Z2589 u116 116) u122 122),Z3910⟩⟩,⟨⟨⟨Z35,Z4012,Z35,Z35⟩,Z894,Z1808,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z288,Z4105,Z288,Z288⟩,(R u21 Z1079 21),(R u56 Z2025 56),Z3433⟩,⟨(R u106 Z492 106),(R (R Z1314 u28 28) u58 58),Z2386,Z3759⟩,⟨Z619,(R (R Z1552 u96 96) u126 126),(R u52 Z2649 52),Z3932⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4031,(R u1 Z91 1),(R u1 Z91 1)⟩,Z932,(R (R Z1869 u108 108) u116 116),Z3211⟩,⟨⟨Z353,Z4133,Z353,Z353⟩,(R u21 Z1130 21),(R u57 Z2076 57),Z3496⟩,⟨Z517,(R u92 Z1423 92),Z2413,Z3859⟩,⟨(R (R Z695 u16 16) u46 46),Z1595,(R u56 (R u52 Z2665 52) 56),Z3951⟩⟩,⟨⟨⟨Z149,Z4051,Z149,Z149⟩,Z983,Z1905,Z3296⟩,⟨⟨Z404,(R Z4152 u126 126),Z404,Z404⟩,Z1180,(R (R Z2193 u44 44) u59 59),Z3570⟩,⟨Z543,(R u21 Z1452 21),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3881⟩,⟨(R Z747 u16 16),(R u37 (R u1 Z1666 1) 37),Z2798,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3997,(R u1 Z16 1),(R u1 Z16 1)⟩,Z816,Z1770,(R u57 Z2925 57)⟩,⟨⟨Z185,Z4089,Z185,Z185⟩,(R u85 Z1060 85),(R u101 Z1988 101),Z3359⟩,⟨Z465,(R u121 Z1265 121),(R u101 Z2320 101),Z3654⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u32 Z1514 32),Z2594,Z3918⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4016,(R u1 Z41 1),(R u1 Z41 1)⟩,Z903,Z1813,(R u57 Z3112 57)⟩,⟨⟨Z305,Z4109,Z305,Z305⟩,(R u21 Z1085 21),(R u56 Z2031 56),Z3439⟩,⟨(R u106 Z498 106),Z1341,Z2390,Z3763⟩,⟨Z645,(R u32 Z1557 32),(R u56 (R u52 Z2653 52) 56),Z3937⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4036,(R u1 Z104 1),(R u1 Z104 1)⟩,Z945,(R u37 Z1875 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z372,Z4138,Z372,Z372⟩,(R u21 Z1140 21),(R u121 (R u106 Z2100 106) 121),Z3510⟩,⟨Z521,(R u92 Z1430 92),Z2417,Z3864⟩,⟨(R u110 Z701 110),Z1599,(R u37 (R u21 Z2716 21) 37),Z3955⟩⟩,⟨⟨⟨Z158,Z4056,Z158,Z158⟩,(R u52 Z996 52),(R Z1931 u46 46),Z3317⟩,⟨⟨(R u1 Z411 1),(R Z4158 u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u56 (R u32 Z1191 32) 56),Z2207,Z3578⟩,⟨Z547,Z1470,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3886⟩,⟨Z763,(R u101 (R u65 Z1692 65) 101),(R u56 Z2811 56),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4001,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R u1 Z842 1) 21),Z1785,(R u121 Z2940 121)⟩,⟨⟨Z191,Z4093,Z191,Z191⟩,(R u85 Z1065 85),(R u101 Z1998 101),Z3395⟩,⟨Z476,(R u121 Z1277 121),(R u110 (R u106 Z2366 106) 110),Z3675⟩,⟨Z593,Z1518,Z2636,Z3922⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4021,(R u65 Z65 65),(R u65 Z65 65)⟩,Z922,(R u52 Z1834 52),(R u121 Z3143 121)⟩,⟨⟨Z333,Z4124,Z333,Z333⟩,(R u85 Z1105 85),Z2048,Z3452⟩,⟨(R u106 Z503 106),(R (R Z1364 u28 28) u59 59),Z2395,Z3823⟩,⟨Z657,(R u32 Z1561 32),(R u52 Z2657 52),Z3941⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4041,(R u65 Z118 65),(R u65 Z118 65)⟩,Z959,(R u101 Z1889 101),Z3246⟩,⟨⟨Z383,Z4142,Z383,Z383⟩,(R u85 Z1157 85),(R u110 (R u106 Z2148 106) 110),Z3521⟩,⟨Z529,(R u92 Z1440 92),Z2424,Z3870⟩,⟨(R u110 Z713 110),(R u32 Z1608 32),(R u101 (R u85 Z2742 85) 101),Z3960⟩⟩,⟨⟨⟨Z172,Z4060,Z172,Z172⟩,(R u92 Z1017 92),(R u110 (R u101 Z1936 101) 110),Z3322⟩,⟨⟨(R u65 Z437 65),(R Z4165 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1199 32),(R (R Z2220 u108 108) u123 123),Z3610⟩,⟨Z554,(R u85 Z1490 85),(R Z2486 u108 108),Z3900⟩,⟨Z772,Z1712,Z2850,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4006,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R u65 Z868 65) 85),Z1798,(R u121 Z2944 121)⟩,⟨⟨(R Z270 u5 5),(R Z4100 u126 126),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 (R Z1075 u69 69) 85),Z2016,Z3418⟩,⟨Z486,(R (R Z1310 u28 28) u58 58),(R (R u110 Z2379 110) u126 126),Z3722⟩,⟨(R u92 Z603 92),Z1532,(R (R Z2644 u116 116) u123 123),Z3927⟩⟩,⟨⟨⟨Z87,Z4026,Z87,Z87⟩,Z926,(R (R Z1865 u108 108) u116 116),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z344,Z4128,Z344,Z344⟩,(R u85 Z1111 85),(R Z2061 u120 120),Z3467⟩,⟨Z512,(R u92 Z1372 92),Z2402,Z3833⟩,⟨Z671,Z1572,(R u52 Z2661 52),Z3945⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4045,(R u65 Z130 65),(R u65 Z130 65)⟩,Z979,(R u101 Z1894 101),(R Z3258 u123 123)⟩,⟨⟨Z400,Z4147,Z400,Z400⟩,(R u85 Z1167 85),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3563⟩,⟨Z534,(R (R u92 Z1445 92) u96 96),Z2428,Z3876⟩,⟨Z736,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u56 Z2764 56),Z3964⟩⟩,⟨⟨⟨Z177,Z4079,Z177,Z177⟩,(R u92 Z1026 92),(R u101 Z1941 101),Z3328⟩,⟨(R u65 Z446 65),Z1220,(R u37 Z2291 37),Z3616⟩,⟨Z558,(R u32 Z1501 32),Z2541,Z3905⟩,⟨Z776,(R u106 Z1752 106),(R Z2856 u120 120),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3992,(R u1 Z7 1),(R u1 Z7 1)⟩,Z810,(R u106 Z1758 106),(R u56 Z2875 56)⟩,⟨⟨Z182,Z4086,Z182,Z182⟩,(R u21 Z1052 21),(R u101 Z1985 101),Z3341⟩,⟨Z459,(R u57 Z1245 57),(R u110 (R u101 Z2311 101) 110),Z3645⟩,⟨Z565,(R u32 Z1511 32),(R (R Z2591 u116 116) u122 122),Z3915⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4013 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,Z897,Z1809,Z3105⟩,⟨⟨Z292,Z4106,Z292,Z292⟩,(R u21 Z1080 21),Z2026,Z3434⟩,⟨(R u106 Z495 106),(R u92 Z1316 92),Z2387,Z3760⟩,⟨Z621,Z1553,(R u52 Z2650 52),Z3933⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4032 u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,Z936,(R (R Z1870 u108 108) u116 116),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z359,Z4134,Z359,Z359⟩,(R u21 Z1131 21),(R u57 Z2080 57),Z3500⟩,⟨Z518,(R u92 Z1424 92),Z2414,Z3860⟩,⟨(R (R Z697 u16 16) u46 46),Z1596,(R u56 (R u52 Z2666 52) 56),Z3952⟩⟩,⟨⟨⟨Z150,Z4052,Z150,Z150⟩,Z988,(R u37 Z1908 37),(R (R (R Z3312 u96 96) u120 120) u126 126)⟩,⟨⟨Z405,Z4153,Z405,Z405⟩,Z1182,(R (R Z2194 u44 44) u59 59),Z3572⟩,⟨Z544,(R u21 Z1456 21),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3882⟩,⟨(R Z748 u16 16),(R u37 (R u1 Z1672 1) 37),(R (R Z2800 u120 120) u126 126),Z3971⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3998,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z829 u96 96),Z1773,(R u57 Z2928 57)⟩,⟨⟨Z186,Z4090,Z186,Z186⟩,(R u85 Z1061 85),(R u101 Z1995 101),Z3372⟩,⟨Z470,(R u121 Z1268 121),(R u110 (R u106 Z2356 106) 110),Z3665⟩,⟨(R (R Z589 u28 28) u44 44),(R u32 Z1515 32),(R u52 Z2601 52),Z3919⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4017,(R u1 Z43 1),(R u1 Z43 1)⟩,Z906,Z1814,(R u57 Z3117 57)⟩,⟨⟨Z308,Z4111,Z308,Z308⟩,(R u21 Z1086 21),Z2042,Z3441⟩,⟨(R u106 Z500 106),Z1353,Z2391,Z3764⟩,⟨Z647,(R u32 Z1558 32),(R u56 (R u52 Z2654 52) 56),(R Z3938 u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4037,(R u65 Z115 65),(R u65 Z115 65)⟩,Z953,(R u37 Z1878 37),Z3239⟩,⟨⟨(R Z374 u16 16),(R Z4139 u126 126),(R Z374 u16 16),(R Z374 u16 16)⟩,(R u21 Z1141 21),(R u121 Z2102 121),Z3512⟩,⟨Z522,(R u92 Z1434 92),Z2418,Z3865⟩,⟨(R u110 Z706 110),(R Z1601 u96 96),(R u37 (R u21 Z2719 21) 37),Z3956⟩⟩,⟨⟨⟨Z159,Z4057,Z159,Z159⟩,(R u52 Z999 52),(R u101 Z1932 101),Z3318⟩,⟨⟨(R u1 Z417 1),(R Z4159 u126 126),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1193 32),Z2214,Z3579⟩,⟨Z548,(R u85 Z1475 85),(R u110 Z2464 110),Z3895⟩,⟨Z767,(R u101 (R u65 Z1698 65) 101),(R u56 Z2815 56),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4002,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R u1 Z847 1) 21),Z1788,(R u121 Z2941 121)⟩,⟨⟨Z247,Z4097,Z247,Z247⟩,(R u85 Z1066 85),(R u101 Z2000 101),Z3412⟩,⟨(R Z481 u42 42),(R u121 Z1280 121),(R u110 (R u106 Z2368 106) 110),Z3716⟩,⟨(R u92 Z594 92),Z1519,Z2639,Z3923⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4022,(R u65 Z66 65),(R u65 Z66 65)⟩,Z923,(R Z1840 u44 44),(R u121 Z3144 121)⟩,⟨⟨Z334,Z4125,Z334,Z334⟩,(R u85 Z1106 85),Z2050,Z3456⟩,⟨(R u106 Z504 106),(R (R Z1365 u28 28) u59 59),Z2398,Z3829⟩,⟨(R Z666 u69 69),(R u32 Z1562 32),(R u56 (R u52 Z2658 52) 56),Z3942⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4042,(R u65 Z127 65),(R u65 Z127 65)⟩,Z969,(R u101 Z1890 101),Z3247⟩,⟨⟨Z391,Z4143,Z391,Z391⟩,(R u85 Z1158 85),(R u110 (R u106 Z2150 106) 110),Z3522⟩,⟨Z531,(R (R u92 Z1441 92) u96 96),Z2425,Z3873⟩,⟨(R u110 Z715 110),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u101 (R u85 Z2745 85) 101),Z3961⟩⟩,⟨⟨⟨Z174,Z4062,Z174,Z174⟩,Z1018,(R u101 Z1937 101),Z3323⟩,⟨⟨(R u65 Z440 65),Z4166,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u56 (R u32 Z1200 32) 56),(R (R Z2221 u108 108) u123 123),Z3613⟩,⟨Z555,(R u85 Z1493 85),Z2488,Z3901⟩,⟨Z773,(R u106 Z1749 106),Z2851,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4007,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R u65 Z873 65) 85),Z1799,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z272 u5 5),Z4101,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1076,(R u56 Z2019 56),Z3424⟩,⟨Z488,(R (R Z1311 u28 28) u58 58),Z2382,Z3724⟩,⟨(R u92 Z605 92),Z1543,(R (R Z2645 u116 116) u123 123),Z3928⟩⟩,⟨⟨⟨Z88,Z4027,Z88,Z88⟩,Z927,(R Z1866 u108 108),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z346,Z4130,Z346,Z346⟩,(R u85 Z1112 85),(R Z2062 u120 120),Z3488⟩,⟨Z513,(R u92 Z1375 92),Z2409,Z3835⟩,⟨(R Z692 u16 16),Z1579,(R u52 Z2662 52),Z3947⟩⟩,⟨⟨⟨Z139,Z4047,Z139,Z139⟩,Z980,(R u101 Z1895 101),(R Z3260 u123 123)⟩,⟨⟨Z401,Z4148,Z401,Z401⟩,(R u85 Z1168 85),Z2170,Z3564⟩,⟨Z539,(R (R u92 Z1446 92) u96 96),Z2429,Z3878⟩,⟨Z740,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u56 Z2767 56),Z3965⟩⟩,⟨⟨⟨Z178,Z4080,Z178,Z178⟩,(R u92 Z1029 92),Z1958,Z3331⟩,⟨(R u65 Z447 65),(R (R Z1230 u96 96) u120 120),(R u37 Z2296 37),Z3617⟩,⟨Z559,(R u32 Z1503 32),(R Z2566 u58 58),Z3906⟩,⟨Z804,(R u106 Z1753 106),(R u56 (R u52 Z2860 52) 56),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3993,(R u1 Z9 1),(R u1 Z9 1)⟩,Z812,Z1761,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z183,Z4087,Z183,Z183⟩,(R u21 Z1057 21),(R u101 Z1986 101),Z3351⟩,⟨Z460,(R u57 Z1248 57),(R u101 Z2316 101),Z3649⟩,⟨Z567,(R u32 Z1512 32),(R Z2592 u122 122),(R Z3916 u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4014 u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,Z898,Z1810,(R u57 Z3106 57)⟩,⟨⟨(R Z298 u69 69),Z4107,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1081 21),(R u56 Z2028 56),Z3436⟩,⟨Z496,(R u92 Z1328 92),Z2388,Z3761⟩,⟨Z622,(R u32 Z1554 32),(R u52 Z2651 52),Z3934⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4033,(R u1 Z100 1),(R u1 Z100 1)⟩,Z941,(R u37 Z1873 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z363,Z4135,Z363,Z363⟩,(R u21 Z1132 21),(R u121 (R u106 Z2093 106) 121),Z3501⟩,⟨Z519,(R u92 Z1428 92),Z2415,Z3861⟩,⟨Z698,Z1597,(R u52 Z2667 52),Z3953⟩⟩,⟨⟨⟨Z155,Z4053,Z155,Z155⟩,Z989,(R u37 Z1909 37),(R (R (R Z3314 u96 96) u120 120) u126 126)⟩,⟨⟨Z406,Z4156,Z406,Z406⟩,(R u32 Z1187 32),(R (R Z2195 u44 44) u59 59),Z3574⟩,⟨Z545,(R u21 Z1461 21),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3883⟩,⟨(R Z749 u16 16),(R u37 (R u1 Z1677 1) 37),(R (R Z2803 u120 120) u126 126),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3999,(R u65 Z19 65),(R u65 Z19 65)⟩,Z830,Z1774,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z187,Z4091,Z187,Z187⟩,(R u85 Z1062 85),(R u101 Z1996 101),Z3378⟩,⟨Z471,(R u121 Z1271 121),(R u110 Z2359 110),Z3668⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u32 Z1516 32),Z2632,Z3920⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4018,(R u65 Z63 65),(R u65 Z63 65)⟩,Z920,Z1817,(R u57 Z3118 57)⟩,⟨⟨(R Z323 u5 5),(R Z4112 u126 126),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1103 85),Z2044,Z3446⟩,⟨(R u106 Z501 106),(R Z1362 u28 28),Z2392,Z3776⟩,⟨Z648,(R u32 Z1559 32),(R u52 Z2655 52),Z3939⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4038,(R u65 Z116 65),(R u65 Z116 65)⟩,Z954,(R u37 Z1882 37),Z3240⟩,⟨⟨(R Z377 u16 16),Z4140,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u21 Z1142 21),(R u121 Z2106 121),Z3517⟩,⟨Z524,(R u92 Z1435 92),Z2420,Z3866⟩,⟨(R u110 Z707 110),(R Z1602 u96 96),(R u37 (R u21 Z2720 21) 37),Z3958⟩⟩,⟨⟨⟨Z161,Z4058,Z161,Z161⟩,(R u52 Z1005 52),(R u110 (R u101 Z1933 101) 110),Z3319⟩,⟨⟨(R u1 Z423 1),Z4160,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u32 Z1196 32),(R (R Z2217 u108 108) u123 123),Z3591⟩,⟨Z550,(R u85 Z1484 85),(R u110 Z2475 110),Z3897⟩,⟨Z769,(R u101 (R u65 Z1703 65) 101),Z2832,(R Z3979 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4003,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R u1 Z849 1) 21),Z1796,(R u121 Z2942 121)⟩,⟨⟨Z261,Z4098,Z261,Z261⟩,(R u85 Z1068 85),Z2009,Z3415⟩,⟨(R Z483 u42 42),Z1282,(R u110 Z2370 110),Z3718⟩,⟨(R u92 Z597 92),Z1520,(R (R Z2641 u116 116) u123 123),Z3924⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4024,(R u65 Z69 65),(R u65 Z69 65)⟩,Z924,Z1845,(R u121 Z3150 121)⟩,⟨⟨Z335,Z4126,Z335,Z335⟩,(R u85 Z1108 85),Z2055,Z3458⟩,⟨(R u106 Z505 106),(R (R Z1366 u28 28) u59 59),Z2400,Z3830⟩,⟨(R Z669 u69 69),(R u32 Z1563 32),(R u56 (R u52 Z2659 52) 56),Z3943⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4043,(R u65 Z128 65),(R u65 Z128 65)⟩,Z971,(R u101 Z1891 101),Z3252⟩,⟨⟨Z394,Z4145,Z394,Z394⟩,(R u85 Z1159 85),(R u106 Z2152 106),Z3524⟩,⟨Z532,(R (R u92 Z1442 92) u96 96),Z2426,Z3874⟩,⟨Z718,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u101 (R u85 Z2746 85) 101),Z3962⟩⟩,⟨⟨⟨Z175,(R Z4063 u126 126),Z175,Z175⟩,(R u92 Z1020 92),(R u110 (R u101 Z1939 101) 110),Z3325⟩,⟨⟨(R u65 Z441 65),(R Z4167 u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u56 (R u32 Z1202 32) 56),(R Z2222 u123 123),Z3614⟩,⟨Z556,Z1496,(R u121 Z2516 121),Z3902⟩,⟨Z774,Z1750,Z2852,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4008,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R u65 Z875 65) 85),Z1800,Z3052⟩,⟨⟨Z284,Z4102,Z284,Z284⟩,(R u21 Z1077 21),(R u56 Z2021 56),Z3425⟩,⟨(R u106 Z489 106),(R (R Z1312 u28 28) u58 58),Z2383,Z3756⟩,⟨(R Z613 u108 108),(R (R Z1549 u96 96) u126 126),(R Z2646 u123 123),Z3930⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4028,(R u1 Z89 1),(R u1 Z89 1)⟩,Z929,(R Z1867 u116 116),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z349 u69 69),(R Z4131 u126 126),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1128,(R Z2063 u120 120),Z3491⟩,⟨Z515,(R Z1393 u123 123),Z2411,Z3854⟩,⟨(R (R Z693 u16 16) u46 46),Z1591,(R u52 Z2663 52),Z3948⟩⟩,⟨⟨⟨Z141,(R Z4048 u126 126),Z141,Z141⟩,Z981,(R u101 Z1898 101),(R Z3262 u123 123)⟩,⟨⟨Z402,Z4149,Z402,Z402⟩,(R u85 Z1170 85),Z2183,Z3566⟩,⟨Z541,Z1447,Z2432,Z3879⟩,⟨Z742,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u56 Z2768 56),Z3967⟩⟩,⟨⟨⟨Z179,Z4083,Z179,Z179⟩,(R Z1038 u116 116),(R u37 Z1959 37),Z3333⟩,⟨(R u65 Z449 65),Z1235,(R u110 (R u101 Z2304 101) 110),Z3618⟩,⟨Z561,(R u32 Z1504 32),Z2586,Z3908⟩,⟨Z805,Z1754,(R u56 Z2863 56),Z3989⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
