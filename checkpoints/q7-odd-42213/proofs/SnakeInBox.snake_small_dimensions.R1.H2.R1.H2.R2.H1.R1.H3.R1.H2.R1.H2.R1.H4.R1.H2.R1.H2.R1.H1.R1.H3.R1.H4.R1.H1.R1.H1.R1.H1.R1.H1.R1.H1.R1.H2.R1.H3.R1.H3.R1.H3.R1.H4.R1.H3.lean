import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s2744146 : Store4 := (node (node (node (node (node (lf 286725) (lf 12349489302) (lf 69825364451415) (lf 15771762704)) (node (lf 900812293645844612) (lf 98530627489893313900199942) (lf 57731273498665) (lf 15435874371)) (node (lf 1270064576834265106) (lf 6375989319) (lf 811091) (lf 1270064576834265106)) (node (lf 101716168335497) (lf 47834326425623) (lf 3178789) (lf 101716168335497))) (node (node (lf 872488965) (lf 16845856923) (lf 17114587351) (lf 14362632278)) (node (lf 936836693155233928) (lf 40136939708425) (lf 136904835915945) (lf 136352864600136)) (node (lf 417827) (lf 53331750363153) (lf 16712114389) (lf 417827)) (node (lf 1532067) (lf 136903762043093) (lf 3227955) (lf 1532067))) (node (node (lf 1105927) (lf 1613893) (lf 1876069) (lf 11274838056)) (node (lf 7748434236364146507923) (lf 8560262142083443769480) (lf 876643) (lf 139652339056726)) (node (lf 99517413531813) (lf 5839167571) (lf 17114816731) (lf 99517413531813)) (node (lf 335889) (lf 6376087579) (lf 3293515) (lf 335889))) (node (node (lf 1122313) (lf 125908377247941) (lf 1892455) (lf 125356405981236)) (node (lf 1237015) (lf 7315529805) (lf 1648386740300103758) (lf 16644923512)) (node (lf 11745435815) (lf 46734747664404) (lf 2089209) (lf 11745435815)) (node (lf 29140413874196) (lf 6510321749) (lf 3244399) (lf 29140413874196)))) (node (node (node (lf 9518817198302440767492) (lf 12416622761) (lf 123710025195735) (lf 11275624488)) (node (lf 112709673787525) (lf 127007486189767) (lf 66527500738633) (lf 1597547)) (node (lf 1744994316) (lf 7449731087) (lf 2056437) (lf 1744994316)) (node (lf 1044928033423917192) (lf 47834259308566) (lf 3211559) (lf 1044928033423917192))) (node (node (lf 2483200005) (lf 12685050028) (lf 6510329948) (lf 15302156388)) (node (lf 3422724115) (lf 468414498119122952) (lf 15638241449) (lf 125358553464916)) (node (lf 1466531) (lf 14027448521) (lf 16443416757) (lf 1466531)) (node (lf 892973) (lf 136904298930389) (lf 3350935) (lf 892973))) (node (node (lf 2617434119) (lf 46734143692805) (lf 486445941139456068) (lf 117659019165736)) (node (lf 5704425491) (lf 12175328519692063703106) (lf 1925347) (lf 15772418144)) (node (lf 125906229469349) (lf 5839151123) (lf 8255283293) (lf 125906229469349)) (node (lf 3557187603) (lf 16846151899) (lf 3293521) (lf 3557187603))) (node (node (lf 1140924421) (lf 7822338331541218279556) (lf 495453140528185382) (lf 136351522422836)) (node (lf 1237139) (lf 7315628109) (lf 17114718415) (lf 1237139)) (node (lf 127004935774343) (lf 121510599237829) (lf 3162371) (lf 127004935774343)) (node (lf 103916265447589) (lf 6241820749) (lf 3252619) (lf 103916265447589)))) (node (node (node (lf 1597573) (lf 136351858458792) (lf 15101321431) (lf 1597475)) (node (lf 9731956871) (lf 127007083520135) (lf 15638257893) (lf 17047249022)) (node (lf 999887088542466190) (lf 14966972615) (lf 2056419) (lf 999887088542466190)) (node (lf 483373) (lf 122609976533143) (lf 3326247) (lf 483373))) (node (node (lf 10000343173) (lf 565315) (lf 15101305041) (lf 1925155)) (node (lf 10134659219) (lf 119310502125765) (lf 16712016073) (lf 136353669906516)) (node (lf 29139809902597) (lf 14027432137) (lf 16712114361) (lf 29139809902597)) (node (lf 15906218149) (lf 1117015867454570708) (lf 3293509) (lf 15906218149))) (node (node (lf 11208302727) (lf 97926681079912863791333380) (lf 130307497681061) (lf 15771959336)) (node (lf 3556941829) (lf 1925325) (lf 7315693613) (lf 15772450916)) (node (lf 125906229436549) (lf 14295916691) (lf 884828) (lf 125906229436549)) (node (lf 12550840499) (lf 1810525) (lf 3318163) (lf 12550840499))) (node (node (lf 4899086345) (lf 1630279) (lf 131407143297191) (lf 14227767363)) (node (lf 14429642887) (lf 15906480325) (lf 1958125) (lf 14429642887)) (node (lf 8486285992611741450374) (lf 9003002018649834406084) (lf 3252619) (lf 8486285992611741450374)) (node (lf 9002857885867424759956) (lf 123709890928845) (lf 10939924496) (lf 9002857885867424759956)))) (node (node (node (lf 1335443) (lf 1007675) (lf 14967070935) (lf 13423108168)) (node (lf 13892968591) (lf 7896134315035445444742) (lf 16712016103) (lf 125357748158536)) (node (lf 15033704592) (lf 1712209) (lf 1859763) (lf 15033704592)) (node (lf 1532077) (lf 999917878962077846) (lf 3260715) (lf 1532077))) (node (node (lf 13221601413) (lf 1614019) (lf 1859683) (lf 16644333688)) (node (lf 10403111059) (lf 8560262142083443769540) (lf 9150634525732254580904) (lf 126458199326806)) (node (lf 55528894275589) (lf 123709085524113) (lf 1040507) (lf 55528894275589)) (node (lf 11745419407) (lf 6376104027) (lf 3293511) (lf 11745419407))) (node (node (lf 11208417415) (lf 112713432342661) (lf 9003074085041039229092) (lf 109963242962996)) (node (lf 46732801122309) (lf 1053962173398220994) (lf 1067481769849749676) (lf 15772467302)) (node (lf 1368103) (lf 8043744303020015894674) (lf 69827176546398) (lf 1368103)) (node (lf 12550824083) (lf 6241869909) (lf 3309933) (lf 12550824083))) (node (node (lf 92918464454789) (lf 47833655336967) (lf 1071984270166769830) (lf 15033172035)) (node (lf 180244) (lf 1695823) (lf 130857723298000) (lf 180244)) (node (lf 468396903785332744) (lf 9003002017000365523092) (lf 3350935) (lf 468396903785332744)) (node (lf 12416606375) (lf 69825498701915) (lf 13087408144) (lf 12416606375))))) (node (node (node (node (lf 286727) (lf 101167016493206) (lf 69825364418639) (lf 136349106503696)) (node (lf 1155085) (lf 98531217785703672605851654) (lf 66527500755017) (lf 15436636262)) (node (lf 12550627475) (lf 7449731143) (lf 811059) (lf 12550627475)) (node (lf 128105521160359) (lf 52232641372183) (lf 3227941) (lf 128105521160359))) (node (node (lf 1409359877) (lf 1126003273486450842) (lf 17114587343) (lf 15033172003)) (node (lf 936836693155217544) (lf 44535120453641) (lf 128108608430249) (lf 139651399532616)) (node (lf 811043) (lf 12396576851988690042896) (lf 16712114357) (lf 811043)) (node (lf 1053944579064430754) (lf 123709622509769) (lf 3277107) (lf 1053944579064430754))) (node (node (lf 1543577607) (lf 46734412161093) (lf 59930162520133) (lf 13087604776)) (node (lf 1220629) (lf 8560262142083443753096) (lf 1007723) (lf 125359358771296)) (node (lf 95119098552453) (lf 6107603027) (lf 17114816699) (lf 95119098552453)) (node (lf 167128720539664) (lf 14967087323) (lf 3342667) (lf 167128720539664))) (node (node (lf 1140924423) (lf 117111747289221) (lf 495453140528414790) (lf 126455917625396)) (node (lf 5838659603) (lf 5436448781) (lf 17114718439) (lf 17046683755)) (node (lf 127005338443943) (lf 50583239688212) (lf 2089185) (lf 127005338443943)) (node (lf 3557064724) (lf 6510321741) (lf 3285391) (lf 3557064724)))) (node (node (node (lf 1106053) (lf 16711622837) (lf 15101321435) (lf 12080021539)) (node (lf 112711552868493) (lf 113812943986823) (lf 66527500738601) (lf 16643981379)) (node (lf 6174228500) (lf 4058707078566841466894) (lf 2007267) (lf 6174228500)) (node (lf 8560118005452542083208) (lf 51682885550102) (lf 3227943) (lf 8560118005452542083208))) (node (node (lf 4630683653) (lf 1040443) (lf 6510329936) (lf 15435874339)) (node (lf 1812127763) (lf 468418346611163144) (lf 136904835899593) (lf 126458065109076)) (node (lf 1859747) (lf 15101206735) (lf 2039929) (lf 1859747)) (node (lf 7315234853) (lf 136903762026697) (lf 3178821) (lf 7315234853))) (node (node (lf 4764917767) (lf 55530236715013) (lf 486445941139456036) (lf 123156577386536)) (node (lf 172037) (lf 1695949) (lf 2056427) (lf 136354475212896)) (node (lf 125905424130181) (lf 102157552558725185994768402) (lf 8188166236) (lf 125905424130181)) (node (lf 3959840787) (lf 14967070875) (lf 3227987) (lf 3959840787))) (node (node (lf 2751537157) (lf 8412634141899923931268) (lf 495452590436827174) (lf 139650057355316)) (node (lf 14429642899) (lf 14027432133) (lf 17114718383) (lf 14429642899)) (node (lf 11745419399) (lf 121510599237781) (lf 3187075) (lf 11745419399)) (node (lf 101716973625493) (lf 761941) (lf 3187075) (lf 101716973625493)))) (node (node (node (lf 1204359) (lf 1531963) (lf 15101321423) (lf 1335363)) (node (lf 11745239183) (lf 127008023109831) (lf 136904835916005) (lf 116561655005256)) (node (lf 122056529363094) (lf 16040714439) (lf 2056403) (lf 122056529363094)) (node (lf 1342130966965354530) (lf 999917878962176198) (lf 3162411) (lf 1342130966965354530))) (node (node (lf 11074084997) (lf 581699) (lf 15101304993) (lf 1335403)) (node (lf 10403094675) (lf 128106595147973) (lf 16712016041) (lf 139652204838996)) (node (lf 55528894308389) (lf 15101206733) (lf 16711884985) (lf 55528894308389)) (node (lf 12684992653) (lf 1117015867454570696) (lf 3342661) (lf 12684992653))) (node (node (lf 13355786375) (lf 97926681115943859833552900) (lf 128108474179749) (lf 139649252048936)) (node (lf 5704425477) (lf 1794255) (lf 13429720636300764741676) (lf 136354743648356)) (node (lf 6641602578041397330052) (lf 14698602707) (lf 2089087) (lf 6641602578041397330052)) (node (lf 12148170899) (lf 53332555817045) (lf 3178861) (lf 12148170899))) (node (node (lf 4899282953) (lf 47834058006599) (lf 1071984270166999238) (lf 14228676692)) (node (lf 1761431) (lf 13758931085) (lf 16040960209) (lf 1761431)) (node (lf 1384489) (lf 8117540287063797563540) (lf 3260675) (lf 1384489)) (node (lf 9002839869819446395028) (lf 123160135155916) (lf 92368640737296) (lf 9002839869819446395028)))) (node (node (node (lf 1597587) (lf 12685107355) (lf 17114587355) (lf 14227767331)) (node (lf 1140957193) (lf 8486430125394151096454) (lf 15638257865) (lf 126457259802696)) (node (lf 1335331) (lf 53331750412361) (lf 1728691) (lf 1335331)) (node (lf 1925293) (lf 999917328870719638) (lf 3309867) (lf 1925293))) (node (node (lf 11074183301) (lf 1630403) (lf 6913040483) (lf 17046683683)) (node (lf 12013723795) (lf 7969930299079227113608) (lf 1925227) (lf 14362173526)) (node (lf 88253503491431971867082756) (lf 14027399313) (lf 1007707) (lf 88253503491431971867082756)) (node (lf 16040452263) (lf 6241869907) (lf 3162443) (lf 16040452263))) (node (node (lf 13355901063) (lf 125908377215173) (lf 8707908163813707907236) (lf 116560312827956)) (node (lf 117110136283283) (lf 1679437) (lf 1957999) (lf 136354877866086)) (node (lf 56627600613383) (lf 1744981) (lf 17114816735) (lf 56627600613383)) (node (lf 1482805) (lf 761947) (lf 3342701) (lf 1482805))) (node (node (lf 110510650499205) (lf 56629748359175) (lf 1908841) (lf 15033983072)) (node (lf 1476558856) (lf 5436465223) (lf 1007715) (lf 1476558856)) (node (lf 101716168335525) (lf 9003002018649834291348) (lf 3244301) (lf 101716168335525)) (node (lf 12416508055) (lf 53332690001999) (lf 116557896908816) (lf 12416508055))))) (node (node (node (node (lf 548871) (lf 12349390998) (lf 12913153249393756520526) (lf 139647641436176)) (node (lf 1140957189) (lf 98531217821735768159698950) (lf 66527500754985) (lf 876611)) (node (lf 14698111123) (lf 5302181903) (lf 679987) (lf 14698111123)) (node (lf 828755251310133384) (lf 51682885648454) (lf 3309861) (lf 828755251310133384))) (node (node (lf 2483101701) (lf 12685099188) (lf 1843297) (lf 15033720928)) (node (lf 1204243) (lf 44535120437257) (lf 16712016101) (lf 117661971955796)) (node (lf 1351843) (lf 12396644407632502292496) (lf 16443547861) (lf 1351843)) (node (lf 1417261) (lf 136903762043081) (lf 3309875) (lf 1417261))) (node (node (lf 2617319431) (lf 55530505183301) (lf 59930162520101) (lf 109962437656616)) (node (lf 172051) (lf 647235) (lf 1941739) (lf 126458870415456)) (node (lf 125905692598437) (lf 5704933395) (lf 16846119099) (lf 125905692598437)) (node (lf 1466419) (lf 16846135515) (lf 3178833) (lf 1466419))) (node (node (lf 2751537159) (lf 125907840311429) (lf 495453140528414758) (lf 12080472116)) (node (lf 5838659591) (lf 6241755205) (lf 16040911055) (lf 17047576702)) (node (lf 11342766215) (lf 121510599237843) (lf 2040033) (lf 11342766215)) (node (lf 101716973740197) (lf 6510321741) (lf 3309935) (lf 101716973740197)))) (node (node (node (lf 1204357) (lf 16711622825) (lf 123710025162959) (lf 12080930868)) (node (lf 112159850864772) (lf 127008023060679) (lf 57731139051561) (lf 16644595832)) (node (lf 6174179340) (lf 14027448519) (lf 2007251) (lf 6174179340)) (node (lf 1044936279962468488) (lf 122610110881991) (lf 3260711) (lf 1044936279962468488))) (node (node (lf 4630814725) (lf 21341651002) (lf 6510313552) (lf 15436374118)) (node (lf 5570224147) (lf 468418346611146760) (lf 136904835899561) (lf 14227955796)) (node (lf 1351717) (lf 123709085573265) (lf 16712114409) (lf 1351717)) (node (lf 12684992677) (lf 136904298930377) (lf 3195205) (lf 12684992677))) (node (node (lf 4765048839) (lf 55531042086981) (lf 468429893160960036) (lf 125355600674856)) (node (lf 434197) (lf 1679555) (lf 1941613) (lf 139653010145376)) (node (lf 125906229502117) (lf 14430150867) (lf 999532) (lf 125906229502117)) (node (lf 11289668610479358230546) (lf 14698569883) (lf 3211615) (lf 11289668610479358230546))) (node (node (lf 4899020805) (lf 8412670170696942895236) (lf 128108608413863) (lf 13422362691)) (node (lf 14429642899) (lf 14832771277) (lf 140203773452463) (lf 14429642899)) (node (lf 15503581351) (lf 119311307415701) (lf 3195139) (lf 15503581351)) (node (lf 6936804533563976614036) (lf 761933) (lf 3219847) (lf 6936804533563976614036)))) (node (node (node (lf 1335431) (lf 483379) (lf 17114603743) (lf 1597603)) (node (lf 13892722831) (lf 118211393151111) (lf 128108608659657) (lf 117661166649416)) (node (lf 122056529330318) (lf 13893165199) (lf 2056371) (lf 122056529330318)) (node (lf 1433773) (lf 999917878962176150) (lf 3195179) (lf 1433773))) (node (node (lf 13221568645) (lf 680003) (lf 15101272273) (lf 1925283)) (node (lf 12013707411) (lf 119310502125705) (lf 15638012073) (lf 123159664394326)) (node (lf 55528088969221) (lf 123709085556881) (lf 1121530463204868280) (lf 55528088969221)) (node (lf 15906349229) (lf 1117015867454554312) (lf 3162439) (lf 15906349229))) (node (node (lf 11208351879) (lf 117111747322053) (lf 130307497435301) (lf 12080144436)) (node (lf 5704687637) (lf 1925327) (lf 15906676941) (lf 139653278580836)) (node (lf 8412490009117514285188) (lf 14430134419) (lf 69827243663455) (lf 8412490009117514285188)) (node (lf 1532083) (lf 6510321755) (lf 3195245) (lf 1532083))) (node (node (lf 110510650499207) (lf 56630151028807) (lf 1071984270166999206) (lf 14362001475)) (node (lf 14429642887) (lf 15906611405) (lf 1958097) (lf 14429642887)) (node (lf 2751782921) (lf 9003002018649834406036) (lf 3293443) (lf 2751782921)) (node (lf 9002857884217955877012) (lf 1826911) (lf 98965710602256) (lf 9002857884217955877012)))) (node (node (node (lf 873787397950718084) (lf 16845873339) (lf 140202699579599) (lf 14228414548)) (node (lf 936828446616682632) (lf 8486466157489704943750) (lf 15638257833) (lf 13422649416)) (node (lf 303139) (lf 53331750395977) (lf 1126034062429536434) (lf 303139)) (node (lf 1532079) (lf 123709622509781) (lf 3326251) (lf 1532079))) (node (node (lf 13221666949) (lf 1728707) (lf 15504023779) (lf 17046986878)) (node (lf 14161207443) (lf 8560226109437932765320) (lf 893035) (lf 15772336214)) (node (lf 88255274378863047984037892) (lf 15101206673) (lf 1007675) (lf 88255274378863047984037892)) (node (lf 368681) (lf 6241869851) (lf 3195211) (lf 368681))) (node (node (lf 13356032135) (lf 117111478853765) (lf 9003056068993060733092) (lf 117659824472116)) (node (lf 117110136283269) (lf 5436448837) (lf 69826438291535) (lf 139653412798566)) (node (lf 1324080283297005574) (lf 50583239802948) (lf 17114718431) (lf 1324080283297005574)) (node (lf 3557179428) (lf 53332555767885) (lf 3162479) (lf 3557179428))) (node (node (lf 110512261111941) (lf 56630687948871) (lf 66527500755045) (lf 15301640259)) (node (lf 180232) (lf 6376005711) (lf 1007699) (lf 180232)) (node (lf 92919941079177) (lf 1761367) (lf 3277079) (lf 92919941079177)) (node (lf 12013854871) (lf 69825498701911) (lf 117657408552976) (lf 12013854871))))) (node (node (node (node (lf 548883) (lf 11946737814) (lf 12913288357382577635406) (lf 11274616867)) (node (lf 9887797121270329483268) (lf 118211393167559) (lf 57731273269289) (lf 1925187)) (node (lf 14698373275) (lf 7449862223) (lf 67076786634802) (lf 14698373275)) (node (lf 1044936279962468516) (lf 51682885648406) (lf 3326245) (lf 1044936279962468516))) (node (node (lf 4630585349) (lf 12685099180) (lf 53332690051153) (lf 15301640227)) (node (lf 1543675923) (lf 468418346611163204) (lf 15638241481) (lf 123159530176596)) (node (lf 1368227) (lf 123709085573321) (lf 16443547829) (lf 1368227)) (node (lf 368677) (lf 123709622493385) (lf 3277119) (lf 368677))) (node (node (lf 4764803079) (lf 55531042054213) (lf 59930162274341) (lf 116559507521576)) (node (lf 3556941843) (lf 745539) (lf 1958123) (lf 15033262176)) (node (lf 99517145063557) (lf 6107619411) (lf 1144052309766652090) (lf 99517145063557)) (node (lf 3959857203) (lf 14832853147) (lf 3211601) (lf 3959857203))) (node (node (lf 4899020807) (lf 125908377182341) (lf 468430992672604198) (lf 15772057652)) (node (lf 1252047976952643590) (lf 7315497029) (lf 16040911023) (lf 139654620758136)) (node (lf 15503532199) (lf 119311307530389) (lf 17047683296) (lf 15503532199)) (node (lf 99517816152213) (lf 794717) (lf 3342703) (lf 99517816152213)))) (node (node (node (lf 1335429) (lf 136901614280873) (lf 140202833862871) (lf 548899)) (node (lf 112161729912964) (lf 118210990497927) (lf 66527500509225) (lf 17046683715)) (node (lf 14966595727) (lf 14966989007) (lf 2007219) (lf 14966595727)) (node (lf 1044936279962452104) (lf 119311441649815) (lf 3309863) (lf 1044936279962452104))) (node (node (lf 9463472261) (lf 1597507) (lf 15101321425) (lf 876579)) (node (lf 3025491222364862709779) (lf 114912455614661) (lf 128108474212521) (lf 15772319828)) (node (lf 29140078370853) (lf 123709085556937) (lf 16712114393) (lf 29140078370853)) (node (lf 11611185293) (lf 1008925627905638600) (lf 3227973) (lf 11611185293))) (node (node (lf 10134560903) (lf 97926090784102505085681668) (lf 486444291670442020) (lf 11275165736)) (node (lf 696341) (lf 1794253) (lf 7315693645) (lf 126459138850916)) (node (lf 125905692565637) (lf 14698586323) (lf 999516) (lf 125905692565637)) (node (lf 1482931) (lf 9224371956933029675162) (lf 3293535) (lf 1482931))) (node (node (lf 2751602697) (lf 8412670172895966150788) (lf 127008828350631) (lf 13423370312)) (node (lf 1237127) (lf 14832738501) (lf 9372022478413690945710) (lf 1237127)) (node (lf 15503515783) (lf 134704470204565) (lf 3227907) (lf 15503515783)) (node (lf 9002857885867424759972) (lf 123709890978005) (lf 9663963152) (lf 9002857885867424759972)))) (node (node (node (lf 1597575) (lf 483355) (lf 140202699612375) (lf 13422362659)) (node (lf 11745222791) (lf 127008023044231) (lf 128108608659625) (lf 123158724870216)) (node (lf 15100813457) (lf 8781650092566125265038) (lf 1859795) (lf 15100813457)) (node (lf 1417379) (lf 972895731106496662) (lf 3244331) (lf 1417379))) (node (node (lf 11074117765) (lf 811075) (lf 8302034753247350751392) (lf 16643981347)) (node (lf 14161191059) (lf 119311039013001) (lf 136904835670185) (lf 125358687682646)) (node (lf 55528894341157) (lf 15101206729) (lf 2056315) (lf 55528894341157)) (node (lf 1062952877763625100) (lf 1794139) (lf 3227975) (lf 1062952877763625100))) (node (node (lf 13355835527) (lf 125907840344261) (lf 9003074085041039229124) (lf 13087703092)) (node (lf 5704687637) (lf 1794243) (lf 15906676909) (lf 15435915366)) (node (lf 8412526037914533249156) (lf 14698569875) (lf 8523735135) (lf 8412526037914533249156)) (node (lf 1466515) (lf 6510321755) (lf 3244397) (lf 1466515))) (node (node (lf 110512261111943) (lf 56630687899719) (lf 1044962122311188646) (lf 14362894422)) (node (lf 1543675913) (lf 8707854109071898083468) (lf 1941713) (lf 1543675913)) (node (lf 7046766601) (lf 9002984002601856041108) (lf 3326211) (lf 7046766601)) (node (lf 9002857885867424645268) (lf 53332690034775) (lf 9664225296) (lf 9002857885867424645268)))) (node (node (node (lf 1089541) (lf 12550824091) (lf 14967038159) (lf 14362001443)) (node (lf 936836693155233932) (lf 1646665) (lf 136904835915977) (lf 15772221512)) (node (lf 319523) (lf 53331750395921) (lf 16712114405) (lf 319523)) (node (lf 1925295) (lf 119311441764553) (lf 3211569) (lf 1925295))) (node (node (lf 13221798021) (lf 1859779) (lf 8634112179769926238370) (lf 98967321215016)) (node (lf 14161240211) (lf 8560262138234951729288) (lf 909419) (lf 136353804124246)) (node (lf 88255274414894044026257412) (lf 1728595) (lf 8523833435) (lf 88255274414894044026257412)) (node (lf 368657) (lf 6376087635) (lf 3244363) (lf 368657))) (node (node (lf 7305658333200028598407) (lf 125907571875973) (lf 9003074085041038983332) (lf 123157382692916)) (node (lf 98966046916740) (lf 6241787981) (lf 1648378493627318350) (lf 16643981419)) (node (lf 1324114368157466630) (lf 50583239802900) (lf 140204511707358) (lf 1324114368157466630)) (node (lf 3557179412) (lf 6510321749) (lf 3211631) (lf 3557179412))) (node (node (lf 756683911430455428) (lf 56630687883271) (lf 57731273498697) (lf 15302418532)) (node (lf 163848) (lf 7449747535) (lf 1007667) (lf 163848)) (node (lf 128104447402149) (lf 52232641470535) (lf 3293467) (lf 128104447402149)) (node (lf 12349489318) (lf 69825498701903) (lf 123154966773776) (lf 12349489318))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7da374c2770709 0x8020f6c1ed0a1e 0xd041c346eb839e 0x152c27e835c8ddb) (w 0x149c294826e8ddf 0x1bce06a81de8de3 0x10a237ac2770715 0x1ac00446f787c6)) (q (w 0x142c22f46f980ca 0x146423a445b88b6 0x1bee03880fc88bf 0xdca37ec505070d) (w 0xd7a1b9c37b0a1a 0xa1c1cc437b8682 0x9741bb46ff881a 0x3340ef470181ba))) (q (q (w 0x16362f1858c8e07 0x196a382c43b08c5 0x1c1e33486590756 0xe5a384c5ed0b79) (w 0x10441ca470b851a 0xe1427e85588e1b 0x1c4612a83708e1f 0x1b0a389c28f0731)) (q (w 0x5040d1471588fa 0x1c6612a83728e2f 0xb242cd85d10b81 0x13ac0d1471b8326) (w 0x594101471d898e 0x36c0e981f08e3f 0x1c8e06d801c8e43 0xc1618283090e1d)))) (q (q (q (w 0x1672184c28f0039 0x11322cec1930af2 0x1a3400e470f8a06 0xa3c1cb468d8c72) (w 0x1c9e1fe842a8e4b 0xc22394c16708f1 0xd041b043098476 0x1cb628283608e57)) (q (w 0xb622cdc59b0325 0x1a52397c3c305de 0xe52398c2930512 0x148429a834d03f6) (w 0x1cd61f3854e8e67 0x1cd429c84210d45 0x1ce609981e28e6f 0x1cca391c0dd0e45))) (q (q (w 0x8ec14c86930e6e 0x1922399c46d00ba 0xb6239bc1670e72 0xddc1b9834f05ea) (w 0x5ec0d881530076 0x1adc12d845708ba 0x49c32e80cd0e6e 0xbd629085350d7a)) (q (w 0x13e239bc3c50a39 0x133427c44d989b2 0xddc39783748e73 0xf242ad85468e5f) (w 0x153a2adc19f033a 0x96c22e473b8a72 0x1cfe2a2851c8e7b 0xb0a3a0c0c303c5))))) (q (q (q (q (w 0x153a3a1c2550662 0x82c29a474589fe 0x1d2629083ab0e8f 0xe123a5c50503bd) (w 0x17a42b7474d87fa 0x1d4600485970e9f 0x243a7c74f0b7d 0x13342a647538592)) (q (w 0x1d5e28a855e8eab 0x16fa38bc71703e5 0x1d3c16447598bd2 0x1d6e27d844a8e9f) (w 0x68a3aec1cf03e5 0x4cc22641d183a2 0x15de2bc85768ebf 0x152a2bcc1d30181))) (q (q (w 0x14042244761899a 0x75428e476386ba 0x68a3b3c5450ecb 0xf7c214476983aa) (w 0x1db62a181a28ed7 0x1cd23b7c0cd01fd 0x10641ca47358a72 0x1dce07080fc8ee3)) (q (w 0x10b23bac48d02f1 0x14e42a547778632 0x1dee3b084588ef3 0x14e43bec3df0a9d) (w 0x15c42b780088eff 0x15c628f877a8adf 0xaa23bdc51f08ad 0x19aa3c0c073091a)))) (q (q (q (w 0x91c15447838416 0x1e1e039848d0f0b 0x9a23c4c44702f1 0x116427c803f05d6) (w 0x1cfe1a9873e8f17 0x1e3632c82470cc1 0x16742f3478f8f02 0x1e4e07080f88f23)) (q (w 0x13e23cac2e70a95 0x1da410047978eee 0x1dea3ccc12702da 0x1e5a3c5c51f0f16) (w 0x73c0f7479787be 0x1e760e9801c8f37 0x64a3cfc1630345 0x82c3ae47518ea2))) (q (q (w 0x35427f81de8ebb 0x76428e47a18a9e 0xf7c3d041d98a86 0x1e962b0866a8f47) (w 0x11222cbc5970325 0x1cc15447a789f6 0x16fe2df82c88f53 0x7dc0f881470f39)) (q (w 0x1e762b086e483ef 0x132c28a821d0e2d 0x1eae27e854e8e2f 0x18407f47ad86ba) (w 0x1ec601d81f08f5f 0x1e6a3d9c1ad03e1 0x82c37547b58416 0x1ee603680fe8f6f)))))) (q (q (q (q (q (w 0x15a62b585690011 0x14722b5c0d501fd 0x3841c547bb817a 0x1efe1fa855e8f7b) (w 0xd7a3b6c4cb0ed9 0xd041ef87c1819e 0x150420d855e8f87 0x1f1e1fa84288f8b)) (q (w 0xf7c3d5c7ab06bd 0x30c07c47c9819e 0x33c07c47cb81c2 0x1f3e1a083888f9b) (w 0x156426f822b0f21 0x1dd609987748f23 0x1d223e8c06101f9 0xeac29a474988da))) (q (q (w 0xde401a801c8fa7 0x7cc0c7851b03a6 0x723eac7230282 0x7cc28e814706a2) (w 0xfcc3ea81d10e46 0xa6416582d305aa 0x14d438b83a10756 0x11b40b1820f03ee)) (q (w 0x174391852308de 0x194a0b1c23b024e 0x14742af833f0e9a 0x7c40d681a3043a) (w 0x49c13881cf0eba 0x1944291846f08e2 0x192414c831102da 0x148c23685350742)))) (q (q (q (w 0x8ec093805d0e46 0x82c21281630e92 0x7de133845c83a3 0x1f560e9801d09b2) (w 0x7426cc15109b1 0x6740ca82268faf 0x1f6e03987728fb3 0xd343978733072a)) (q (w 0x148c3e482930742 0x8ec093805d0e46 0x7460cf874903a2 0x7c40f681d30fad) (w 0x7943ea472f8a46 0xddc22a84f883cb 0x136400e815506a2 0x1cbc29981e503ea))) (q (q (w 0x148c237847108da 0x10940b181270e46 0xc3416587d9032a 0x1d2411d81d10532) (w 0x3f20b1c05d033e 0xd443eb41d180e6 0xc340d1821d0a3a 0xeac14c82cb05aa)) (q (w 0x14d40f881ad0742 0x58c10581cf0eba 0x174093823b0e46 0x148c237847108da) (w 0x6b61fe842882c7 0xf9c2b0873b0d65 0x3fa0b1c7c902c6 0xbfc21541e581a2))))) (q (q (q (q (w 0x11842ac81bd0f22 0x1acc29c86ad0c36 0x158435983fd0ac2 0x11563e481670c8e) (w 0x8ec3c587750d51 0x14e43aa44d98d26 0x13642b086b30e47 0x11c4236815900e6)) (q (w 0x1a4c0b1865b08de 0x1f2422a86a5051a 0x11540b3864688ab 0x1d140ef44558f92) (w 0x14740e281de89b3 0x1dba397c34f0a82 0x1cc07f473380e6 0x1e2e1f384288e93))) (q (q (w 0x1f561ca87c987ea 0x194c3ebc7330d45 0x14e43aa84f88fbb 0x11c418682890fba) (w 0x194a3eec56108da 0x14723efc64907fa 0x6b23f0c35103ae 0x158433587e387ce)) (q (w 0x58c3ee87e58cba 0xe523eec1670526 0xe841a681fb0f8e 0xf9c02e823b0532) (w 0x8ec14c83a10a6a 0x11b422a87dd0a42 0x58c3f247e780ba 0x1be23f2c7e7051a)))) (q (q (q (w 0x1b8c31d868f0e9e 0x95416c872f0fbe 0xb8c18c83fb0586 0x10a403080e30782) (w 0x3e4085810d085a 0xf9c17a873501fe 0x58c237823b019a 0x14d43ee820d051a)) (q (w 0x148423687e70756 0x1e720b1c7e508aa 0x1af428e833f0e9a 0x11bc13881630996) (w 0xeac29a81f9051a 0x1154290846d0fce 0xb8e1a6839482c7 0x87e110821f0a39))) (q (q (w 0x88616487090b99 0x150c2af42f5880e 0x115607083888783 0x8a2236c4cd0aa1) (w 0x78a112c2250332 0x78a114c13301aa 0x104421b446f825a 0x117417884588b9b)) (q (w 0x1c2612083728df3 0x1cbe0b185650d99 0x1cba3a7c34d06ed 0xfac2a7472f8ac2) (w 0x1f4e29087d28f3b 0x35c1bdc3eb06f5 0x14841d0853481af 0x1f9625885348fbb))))))) (q (q (q (q (q (q (w 0x2821bdc0cf06f5 0xcdc15d47e78126 0x10f423b47e98746 0x10341c947eb8926) (w 0x73c3d887b48fdb 0xd4c20483928f63 0x3b41aa83968fdf 0x171c2f685ac8fe3)) (q (w 0x171e29c879c8b5b 0x1e7602d805d0405 0x119a3f9c4dd0e35 0xcdc16147f58a02) (w 0x1fe621e84748fef 0x1a7a3fdc49f0a69 0x38410147fd8962 0x147c29a47ff82b2))) (q (q (w 0xb8e1ce82e29003 0x1a6a401c2410899 0xe22402c48f090a 0x14c23b480784ee) (w 0x15de2bb80089013 0x202e21e849108ed 0x7ca406c16f0405 0x7fa407c52702a2)) (q (w 0x10ec23248118376 0x1ece3d981f29027 0x147240ac5630dcd 0x10ec2334817843a) (w 0x7fa40dc2771033 0x95c22b481d80b2 0x10f4239481f89aa 0xb243ac85ae9043)))) (q (q (q (w 0x6bc0aa475984a2 0x151a01bc125006e 0x131c27741558996 0xa7611d829c835f) (w 0x10fa14dc23b0535 0x8ec14c443f847e 0xd6611e83588533 0x1bc2137c23904dd)) (q (w 0x8e413444ef8472 0x9ae11c826a84d3 0x1bfa136c23904d9 0x49c0b845478746) (w 0x54e092815282e3 0x1ed20abc12502ad 0x148c3ae46f18a46 0x134e25e84d28dff))) (q (q (w 0x57a0aec11f02b9 0x4840e6415f823e 0xd2e11a834a839b 0x942129c23104a5) (w 0x8cc14042518462 0xa1611982848503 0x4ea141c2330505 0x12fc270413b823a)) (q (w 0x93e118824e89c3 0x4f226fc4bf09bd 0x47409f413d823a 0x1cf6292873c827f) (w 0x7da3aec20b0f61 0x11fc40d41f78a4a 0x1c5e28487168f63 0x1fca182c4030609))))) (q (q (q (q (w 0x15d400447b5897e 0x15b62b680088aeb 0x64a004c5730011 0x16540c945738b26) (w 0x64e2cc81928b27 0x7322cac5a10399 0x16940e645998b46 0x16862dd82c8839b)) (q (w 0xb222d1c5bd0591 0x170c16445a58b82 0xd2e2e5834a8593 0x17722dac5eb0b69) (w 0x17ac2b945bb8bd6 0x16862f585a08ae7 0x15b22dec5ed0ba9 0x17b42c9456d8bda))) (q (q (w 0x168e2f685a28b27 0x162a2c1c5e90b05 0x17a42d7458b8bd2 0x16de2f485b68b5f) (w 0xd2a2cac5e90b29 0x178c004434b8bd2 0x64e2f181928013 0x16c22bfc5d10afd)) (q (w 0x17442dc45b18ba2 0x17062e885c88b73 0x15d22e1c5d10b9d 0x17442d245758ba2) (w 0x161e2d485868b4b 0x722c8c5a90b21 0x8e400e423d847a 0x16a6308801c8473)))) (q (q (q (w 0x722e4c6890039 0x8ec00e422f845e 0x8fe11f801c8477 0x72166c2cd0039) (w 0x190c00e42d785ae 0x173e33f801c8b97 0x722e8c66f0039 0x1a4400e45d58ce6)) (q (w 0x178e33b801c8bbb 0x722f4c6830039 0x195c00e45eb8cf6 0x762fc801c8bdb) (w 0xb6200dc01b05b1 0x4416c45f98c2a 0x5e00b82d88023 0x10fa16cc6350bf1))) (q (q (w 0x46c2d4443f8256 0x172631985c88b53 0x8fa117c613045d 0x148c3ae423f8256) (w 0x172e30485ca8bf3 0x17422e7c6290b9d 0x18742ea45d18c32 0x177631e85dc8bab)) (q (w 0x17a22f1c6210bc5 0x18942f545e98c5a 0x17b630685ec8bd7 0x81200ec5f10039) (w 0x1c3c0ee45f18f32 0x122c34c46098266 0x71c3a84611891e 0x77c09886158392)))))) (q (q (q (q (q (w 0x96c161413183c6 0x1a32319c337094e 0x1b8400880170036 0x190e0b384768c6b) (w 0x150c3d9822703e1 0xb9c38d46578a2a 0x112c22684bd0352 0x196413b86628cdf)) (q (w 0xd2413c856e8ce7 0x7ca33bc3870716 0x122436a467b828e 0x142432b467f8d46) (w 0x196424486608a13 0x138c24e845e8caf 0x1a260b384748d07 0xec0f7469189c6))) (q (q (w 0xd141a187528e1f 0x1d761f087ac8ea3 0x77a3ccc0cf01fd 0x3cc375472d8e5a) (w 0x206e06580fe8fe7 0xd54411c0eb0181 0x39c004857c904b 0x39e06480f88013)) (q (w 0xd72221c4430a0d 0xfe4214457d87a6 0x10a21e9c3d3104f 0xf5c413482987a2) (w 0x20ae179808e904f 0xab2416c0c50ae9 0x1772417c073048e 0x20c63728011002e)))) (q (q (q (w 0x189a419c0890145 0x20d608e81230896 0x1c4a41bc0f50bb9 0xf7c216471381e2) (w 0x12f4261854c9073 0x20f6261854a9077 0xbd241fc39f06e9 0x1cec420c54f0a76)) (q (w 0x3c607887249087 0x1c02392c53d0a9d 0x8c41ae47018a52 0x30c07f4845846a) (w 0x3f40248178908f 0x16842e2484980ca 0xe4a425c3230b8b 0x15dc2d9484d851a))) (q (q (w 0x213e118802b049e 0x21461a6839f0729 0x1e02429c02b01fd 0x112a42ac2330462) (w 0x16542cb48578982 0x12f441e4859842a 0x47c08e8178907b 0x2176268855090b7)) (q (w 0x1d8e267824d0ec5 0x211417e883d1085 0x126c27c4843885a 0x1d8c421484589c6) (w 0xb743d3854a8ec7 0x14ec2a74843899e 0xc8c42a871b10bf 0xbf441e859b0b82))))) (q (q (q (q (w 0x2156392842d1086 0x1cc12785ad0645 0x474091885b089a 0xbf442e88550002) (w 0x141a191c42d1086 0x21242cc8445888a 0xefc2a580cb0ade 0x170c20382c70a76)) (q (w 0x1c942cd81930b2e 0x216c053883d03b6 0xc8c03780ff01fa 0x10b417e873b0ec6) (w 0x119a191c42910ba 0x34c07f43bf8096 0x10ec225440780d6 0xc0418384628b5b))) (q (q (w 0x170e0358852860f 0x11321dfc049077d 0x11223b1c1350056 0xc6c2df48538876) (w 0x2186079820690bb 0x130e26184bf0ab1 0x138c24d833b09f1 0x2196146847290c7)) (q (w 0xefa433c4e30936 0xd341bc48698876 0x21b619d82bc90d7 0x1562437c0730555) (w 0x21c61ff842b05fe 0x153242bc4bd10ad 0x1524222487389a2 0x15263d3854c888b)))) (q (q (q (w 0xab23d3c03f0471 0x1d6c43948758642 0xf9c191475b89a2 0xa3c06d85ce8647) (w 0xe7c1cb870106ea 0x20fc34c4877869a 0x3f407c80730186 0x170c129483f869a)) (q (w 0x9c4039831d0552 0xd34428839b0d32 0xe7c38048798d52 0x3f42e780730d32) (w 0xd3407080f501da 0x4fc424857690f7 0x3f407f85c3014e 0x16cc03982a90b0e))) (q (q (w 0xe6c43c869904e2 0x189c0ed887b10a2 0x2126354834d0cfa 0x2122014c02902f1) (w 0x2b41af4849837a 0x1943cc48798192 0x19f431388790012 0xfd442487cd080e)) (q (w 0xc8c1f38429085a 0x1f360d485508647 0x1c2a424c4e30abd 0x11e243dc34d073e) (w 0x4943d3487d89c6 0x3841fa83988f4f 0x22062c5815e90ff 0x220e1bb82ef07e5)))))))) (q (q (q (q (q (q (q (w 0x14a441f80e110ed 0x21de0ac8206907f 0x1bba442c01b0475 0x134a443c2dd05c2) (w 0x22444c5a50bb2 0x3fc07c806510f2 0x1aa420383e1019e 0x184433e8627107e)) (q (w 0xe4a203c3230916 0x20fe1a6839f0f8e 0xe6c43cc33f0f81 0x1aa421480f307ea) (w 0xa3420383d1107e 0x184424584850d9e 0xf5c42f43238646 0x20fe2718474880f))) (q (q (w 0x10a40e081bd10a9 0x215630f83e70916 0x11d242fc1bd0b35 0x1ada445c4e702da) (w 0x1542191c32310aa 0xbf44208855899e 0x1b4c34586df085a 0x169c116488d8646)) (q (w 0x169e4468428845b 0x10b442584cf0a95 0x212e29c868b0dbe 0x1c6c446c31d0859) (w 0x18dc0e081bd1096 0xffc392868b0dbe 0xf9c2d3842907f2 0xab2191c3230da6)))) (q (q (q (w 0x14442af45a780e6 0xa3427184731097 0x22461a6839a911f 0xd72449c22b0e35) (w 0x92c15448958686 0x226621d844c912f 0x2132447c49b111d 0x1562426c39f069a)) (q (w 0xa34160489b89b6 0x3cc3db489d8936 0x228616983f2913f 0x20ba44fc89f0645) (w 0x44135482f891a 0x228e1ba837705de 0x22961ff83f90b49 0xfe61ff83f90b7d))) (q (q (w 0x11e2453c31b0855 0x10b2398c4e50e62 0xd0c2be48a987a2 0xf761ee888c8afb) (w 0x20c6372801b1061 0x22361a683a106e9 0x157a455c0f30401 0xc7c21648ad8626)) (q (w 0x4a409281ee863f 0x384138839a83df 0xe6c28b8476915f 0xa1c14788849163) (w 0x22ce06d823a910b 0xe4a45ac34d0e01 0x10fa45bc287083e 0xd415c443f8992))))) (q (q (q (q (w 0x36c1bb48b98582 0x1c3e38781f09177 0xa3c15988bb0475 0x8f245ec8b5069a) (w 0x14e42ac48bf86aa 0x230e2b083229183 0x227c46187350d81 0x230e25887d2913f)) (q (w 0x3f243ac07110e9 0x133c22448c580ce 0x622464c245118f 0x9d415348cb825a) (w 0xc1e183842a919b 0x1762467c04d0501 0x134c12888d18b62 0x133c12686ee84a3))) (q (q (w 0xbfc17d8462849b 0x1382183c30711a7 0x6ac09d48d58bbe 0x1a4624e869091af) (w 0x154c239872f08e9 0xc441c882988e5f 0xbc04748d980b6 0xa72017c09f0142)) (q (w 0x14841bb48db8622 0x237e1fa838491bb 0x5c2404c0511011 0x238602e81bb08e2) (w 0x238e1ca83110535 0x8140ac87f50dd1 0x11623fac6f501c2 0x11d2472c4d7029a)))) (q (q (q (w 0x1162473c47302c6 0x10f43bd48e9887a 0xd341cb48eb8926 0x1fae0b787ea91db) (w 0x20760e7881d0f6d 0x812477c05902e1 0x10f447348f182b2 0x3942bb48f38926)) (q (w 0x16fc164867701c6 0xc16182830a8cef 0xc2e09d85830b7d 0x23d61d2828d0571) (w 0x1fea47bc34d06e1 0x91c22647fb874a 0xe9c12d837091f3 0x23f607a88ec91f7))) (q (q (w 0xf5447fc3f70851 0x240e06a83609203 0xd82482c231046a 0x10f428e4907819e) (w 0x14e428349098a3e 0xdc401e83749217 0x1d22487c521121b 0xff43b54911819e)) (q (w 0x24563a686789227 0x113248bc28908e5 0x8cc3a649198916 0x8cc1c4491b846a) (w 0x44117491d846a 0x123c154491f8036 0x248e11882331243 0x8dc11881331231)))))) (q (q (q (q (q (w 0x24960d881529233 0xde2491c0731245 0x96c1bb492784ce 0x8dc118875e9253) (w 0x24b603880fe9257 0x24be1ca8311072d 0xdda498c3a10729 0xdd2177c37505de)) (q (w 0x136c23148839106 0x24d61f883729267 0x24de1c9805b0729 0x62214ac2950731) (w 0x9a422e493980c2 0x1cbe271872e9277 0xdd2494c5251251 0x1c4a1e3c3cd078e))) (q (q (w 0x1bc07f493d8822 0x2506491866c927f 0x247e3438017123d 0x10da4a1c3511251) (w 0x8cc15449458826 0x8d448549478462 0x96c15c4949846e 0xa1c19484a71297)) (q (w 0x23de12d88f6929b 0xe523b8c3530ee1 0x249422b494f86a6 0x2496286851708ba) (w 0x116a2f8c6870be1 0x59c101495189ae 0x73c29381f292a7 0xa440eb822e92ab)))) (q (q (q (w 0x5ec321814b040e 0x115c0d885f10422 0x17c621e849508ba 0x8424abc1c503b9) (w 0x255c100820702f6 0x25660ed845d025a 0x81c26d815908d5 0x8cc28885190abe)) (q (w 0x844478446b846e 0x256423d84af08ce 0x96c2f8868108d6 0x10943a683b30d1e) (w 0xfd407081db046e 0x8cc11a8389070a 0x119a235c5250cea 0x5640b386810906))) (q (q (w 0x118a2f8c2370466 0x71438148f18906 0x17c633685f1040e 0x11624acc5c10b1d) (w 0x17c4320495b89ae 0x19e41d3866d1246 0x2414338852b08d6 0x8cc11a838901c2)) (q (w 0x12740c4446b8cea 0x1134030812d02ce 0x8c411984890552 0x17c648c8641046e) (w 0x1d343478683040d 0x17c433683a70cf2 0x384482867102ce 0x190411982350712))))) (q (q (q (q (w 0x86428345f19232 0x5742c48593038e 0x11f440c844d026e 0x19f448c85f10d02) (w 0x183c11a823308d6 0x8dc11880050d0a 0x157c34742198cea 0x136c1fa85370aaa)) (q (w 0x1a14307885888d7 0x6f40ae4555800e 0x15540c885990b1a 0x11ac2838007000a) (w 0x8d4119846308ce 0x8241004191846e 0x3840c884850c82 0x8d41198389070a))) (q (q (w 0x86432a81cf0cea 0x19c4067872a8323 0x19e433683a708d7 0x824320891b1246) (w 0x73c33a82310406 0x155607082190caa 0x11ae33a823108d5 0x19b423583a71229)) (q (w 0x15540b386411246 0x1a0433a82350466 0x40c11145558322 0x7a40d1876d045e) (w 0x125439e814d02a2 0x73c3438613087a 0x70443185f68b1b 0x19f42458449099a)))) (q (q (q (w 0x248c235866d0b1a 0x8240b6816f0c82 0x15543478201040e 0x73c11b823101c2) (w 0x64434082190caa 0x19d411a82330712 0x86610481f08323 0x68c48f85450fc1)) (q (w 0x115c0a282610f4e 0x1494343861308b2 0x68c3b3891e88d7 0x139c23584d709aa) (w 0x202c23a8293052e 0x1a1c309843d0a4a 0x11ae0b3849d069a 0x251c03088cb0899))) (q (q (w 0x59c235867d0912 0x190411b8231093a 0x14ac2b3446b9246 0x16362a985668aab) (w 0x5742c885e709c2 0x1a04241846308ce 0xe7c336892308d6 0x141628233073a)) (q (w 0x6460c8852b046e 0x11ae104814912a9 0x8d40c889070ce1 0x1d5c10341918462) (w 0x119c231815909b6 0x17de03d82ba8be3 0x5c008801b0ba9 0xa5c45f46138d5e))))))) (q (q (q (q (q (q (w 0xb22341c399072a 0x54a395c2e90772 0x5742334153807e 0xd4406d85788eaf) (w 0x185630a81de8ecf 0x622431c52511ed 0x1c4245fc0790286 0x158431d471187e2)) (q (w 0x181c23586269197 0x232a47bc48508fa 0x1cc42d48cb8fc6 0x119a482c60710b7) (w 0x73c0ff490784ee 0x10fc3dd49158416 0x5840b385a90e2e 0x11ac0a3891500b2))) (q (q (w 0x7c408d87db0c0e 0x82c3e586ff0a46 0x232c30f4059839e 0x185c2588535074a) (w 0x148c2b2862300b2 0x3cc30f40598416 0x1eee06187488e2f 0x241a02cc0590f6d)) (q (w 0x181a3edc123023e 0x129c30b885b0952 0x9043f448cb88f6 0x5e4138862300c2) (w 0x181c3158467113e 0x91c30b84b50936 0x187c4658627089a 0x48408f85070682)))) (q (q (q (w 0x14e423d8123023a 0x16841a382808fd3 0x18ac232846709ba 0x93c2d5849b0b6a) (w 0x189c41a844d099e 0x48408f88cb0a0e 0x48c08e80030002 0x14e423d862f0c1e)) (q (w 0x19ea2d0c7e9053e 0x1baa2dac52901ba 0x1c7a307c20901da 0x183c2d4862f81ea) (w 0x18ac3ed861f0b6a 0x216c3038209093a 0x1fa430d85a10c2e 0x7fa2d0c47b039e))) (q (q (w 0x8240e781f302fe 0x594077820282ff 0x8240bf80db0b52 0x1382307c529039e) (w 0x93c13e85ab0b76 0x113426788191026 0x126c31388350c56 0x47c42d8617094e)) (q (w 0x11ec091811d0002 0xe7c45e87f08003 0x3c42d445bb8a52 0xd3430b839f0b76) (w 0x181c000861f10b6 0x168423d811b0c1e 0xe7c45a45bb8c36 0x5fc00086068c1f))))) (q (q (q (q (w 0x183c30f85290b42 0x62dd861b01ba 0x433dc85b0c2d 0x16ec06e817f0c0e) (w 0x623d861b0a52 0x188c1d8837d0645 0x90413882bb0ac6 0x189c315844d08ce)) (q (w 0x17bc253849b0676 0x5fe0bc81c100c2 0x824303885b0c2e 0x11ec091811d023e) (w 0xd6c2d0863b00b2 0x47c0bf43238002 0xd6c23d8123023a 0x16400085a10c76))) (q (q (w 0x5fc25a860682ff 0x48c08e88f882ff 0x1f6c455861e8b43 0x168431384970c56) (w 0x185c191847b039e 0x185c482800102fe 0x62a000c47b02fe 0x8120bfc1470062)) (q (w 0xdec30d418b82c2 0x3a407785a90b6a 0x1c5c10481cf0402 0x1fe2191c2090dd6) (w 0x9c402f449782da 0x17ba02fc46700c2 0x185c120827110da 0x25c02f80fe8b43)))) (q (q (q (w 0x48c08f80f901c2 0x37406d85a902d6 0x16431b84850186 0x168202fc3230c0e) (w 0xd8423381c100c2 0x186c1a0817910b6 0x47408f848500be 0xc8c30380010246)) (q (w 0x17e02c86370186 0x13e431384cd0895 0x17bc273833b092e 0x47442d81c10c2e) (w 0x139c24b40978246 0x18ac04b848b0c4e 0x16431b805f012f 0x17e19186070002))) (q (q (w 0x189c0b5c28d1015 0x1686247848b0c2e 0x423c828d0cf5 0x181c30f816d0b42) (w 0x139c02c86370646 0xa042db85e08b43 0x119c232830309c2 0xc08f855310b6)) (q (w 0x16431b84850246 0x159a001c3230c0e 0xcec16082818746 0x18430b82710bde) (w 0x5e442d84670382 0x1214091811d023e 0x16400080030c6e 0x18ac30f83230c0e)))))) (q (q (q (q (q (w 0x17e02f85a18b42 0x18ea001c0030c55 0xd042b185070a72 0x189c12d861b0762) (w 0xaf416084cd0b5a 0x136c2f7833b09f2 0x11940e0806104e2 0x48408f817908ce)) (q (w 0xec61be8123023a 0x447b885b0c2e 0x168402f83230c0e 0x18dc04b80590c6e) (w 0xc8c303800100b2 0x25e079839a80bf 0x141c2ac833f07ea 0x11cc31d84db0a72))) (q (q (w 0x48c090828d10ce 0x18ac2458627087a 0x16862478617090a 0x16d622b83d10ec1) (w 0x186c311825b11f6 0x156419f834107fa 0x138c31d85390a0e 0x10f4091812109b6)) (q (w 0x68c2a2801a8b77 0x5440a684d50b52 0x186c12d873d08ae 0x48429b85070682) (w 0x17c09186310236 0xa2423a816f0a4e 0x122c313843d08e6 0x18ac24786170002)))) (q (q (q (w 0x181c02c8637090a 0x157c31d42898646 0x141c1c2853907ea 0x9c4144851d067e) (w 0x48c09085bb08e6 0x185c242862b087a 0x149c2d0861f091e 0xc8c303848b0c4e)) (q (w 0x73c02c86370002 0x96c22686268513 0x186c1d382c30482 0x1686091811d0682) (w 0xcec27c84e30acd 0x47c0bc806f0bde 0x185c1d8862b023a 0xc8c303828910b6))) (q (q (w 0x242a2d4c0590002 0x138c31d85a90b42 0xec4315833b09f2 0x18400081230242) (w 0x1bc2f7885b0c2e 0xa2408e811f02f2 0x16a602c83230c0e 0x168428e876d0acd)) (q (w 0x18ea2d0c11b067e 0xe1429c83f50782 0x11cc13885a10a0e 0x135c21e81a30b76) (w 0x18ac19d88350a4e 0x4842d484cd0762 0x73c09186310236 0x185c030805f0002))))) (q (q (q (q (w 0x5e403785ef10b6 0xa2408e811f00b2 0x219a02fc3230c0e 0x14e431d8003087a) (w 0xc8c303885b0c2e 0x133441a805f0c3e 0xe266854d0512 0x10f444e88670501)) (q (w 0x46c232862a8237 0x47c19d84f909b6 0xa2400080590246 0xce41d182c280b3) (w 0x227c22686230482 0x187c00180590c4e 0x1bc30b85ef00be 0x47c0bc806110b6))) (q (q (w 0x181c0008123023a 0x24a2000c2890646 0x1cf2001c34d073e 0x10f443240598a2e) (w 0x46e178826880bf 0x47e29c83fd0ab1 0x48e23a83130531 0x182c08e80cd03c1)) (q (w 0xde2000c1210002 0x190a08ec52504b6 0x83429a41218246 0xa06061870883c3) (w 0x21c417d84fd0e99 0xc8e18c842a8513 0x22321d8c4990e5d 0x82c40e45a18a42)))) (q (q (q (w 0x16ee1a689308b53 0x218a2f7c3a31279 0xe9c3194607873e 0x185e23e88188c17) (w 0x23ea30dc47d10d1 0xe7c4a6461f8a4a 0x189e25e872a8c47 0x9322d6c47d0b59)) (q (w 0x120444c424d87d2 0x18c60d3875a8c57 0x210a319c2cb1141 0xfa444342df85be) (w 0x18ee21d875e8c6f 0x19ee00080cb1059 0x1c260ad806502f1 0x1c5e1a480e30711))) (q (q (w 0x12b40c3471f84ee 0x1cbe13b84628e57 0x29c427475b8876 0x1d7e00080ff01fa) (w 0x194a3edc0e3070d 0x9f43a947e98916 0x4376838501c6 0x1d4e06e88b28ddb)) (q (w 0x1d4c1bc82b106e9 0xfa43ca835c8ff3 0x204e0d3813e9017 0x86237ac3fd0de9) (w 0xa343f74219839e 0x17de12e85f68fdf 0x14fe29f84010ab1 0x420084030e35))))))))) (q (q (q (q (q (q (q (q (w 0x207624482a69033 0xde2379c1c70de5 0x1e42416c50b0a2e 0x43da47918002) (w 0x4c600081308f6b 0x15a2337c0010cdd 0x42b645698002 0x1d4600087508adb)) (q (w 0x15ba2bbc0010aed 0x42ba456f8002 0x166e000859a8aeb 0x165a2cec0010b39) (w 0x42b945978002 0x164e00085928ae7 0x220c9c0010325 0x444940098002))) (q (q (w 0x1c6e000871a906b 0x217a421c00110b1 0x442748598002 0x19de0008676909f) (w 0x782000c0010c29 0x125402f4615895a 0x216e253873c80bf 0x57225bc4b703c1)) (q (w 0x29c1df85750b1e 0x137c2b785e090bf 0x1ba43a6830304f2 0x1adc099864884f3) (w 0x6be0d784f890c7 0x5720d8c1b109f1 0x17aa0aec5970b16 0x1b2400d8011002e)))) (q (q (q (w 0x219e2bb82c890cb 0x21a61aa80ed0729 0x21b60c68033030d 0x8b23cfc1270f3d) (w 0x8243cd422d8326 0x5a414b84768f37 0xfec1fb85be82d3 0x8040b08768910f)) (q (w 0x1e823b4c20d040a 0x3741bc488d87d6 0x146411148938a52 0x124423a48a18a22) (w 0x22d60ac81fe9167 0x22f60ff88ef0401 0x1324265834d0a39 0x1ef2465c529039e))) (q (q (w 0x115a3dec20704e2 0x66c0a9c45902a6 0x1b22477c4c9098a 0x132c3df48f78aca) (w 0x1e1c35747bf898e 0x131c3444787873a 0x200c1bc46898992 0x23e607982049007)) (q (w 0x84247dc52508b1 0x24161038205039e 0x384103490781e6 0x24562c185969217) (w 0x247e29d83d90a95 0x24c60b8805d11f9 0x23da49ec1cf0a39 0x15324a6c6af0f46))))) (q (q (q (q (w 0x15d42c7495d8a72 0xff4191495f8eae 0x1f7436486bd09f2 0x1b9426284c70752) (w 0x131426387968647 0x158429a83230d5e 0x2534333432391ee 0xc8e19185230a42)) (q (w 0x1c9c37247978416 0x131c2b084f90632 0x4cc0ee494d898a 0x714106865112c3) (w 0x253435e834d0a3a 0x1e5c33387a30d5e 0x132419185310996 0x1e5c10688ee929b))) (q (q (w 0xc8c298894d0da2 0xd041ae432391ee 0x1e5e06a872c8a63 0x23be19184b30ca1) (w 0x23de09a824b0899 0x10a41ea85bf0ade 0x3f437b80e501c6 0x137434384bb00e6)) (q (w 0x23bc23d83fd023e 0x126436c843b0ffa 0x158437285650d92 0x1ff619184a50da2) (w 0x1abc1a689570a39 0x227c33381330f46 0x14b447784c90996 0x129436885650d92)))) (q (q (q (w 0xc8e3fe86bd0646 0xd82264c0570535 0xf9c21644cb848e 0x1ff61cc86bc8a5b) (w 0x72407d80ad0a0d 0xab4125856f018e 0x113446b8448815b 0x23be0e381dc91af)) (q (w 0xffe1ff84dd0ab1 0x1e2a4a6c8cb0d5d 0xc8c21285670f7e 0x9c413b87fc8f7f) (w 0xc8c37084830556 0x1ff434486d88ffb 0x180403880fd01c2 0xc642178435067a))) (q (q (w 0x10be26284c709f2 0x1c407e861b0159 0x165c2c9859f0386 0x10ec34384bb0456) (w 0xc8c370854d09a2 0x91c39640ad8a72 0x186c2ba443581aa 0x72403880fd03ca)) (q (w 0xeec2e08507064a 0x12ec115871b0b36 0x1534268843b0d0e 0x234c29c83230dc2) (w 0x10ec464873b015a 0xab4123894c815b 0x9d4268830a8777 0xf641538449089a)))))) (q (q (q (q (q (w 0x232c35782470f5a 0x1a1c25d83bb00da 0x199c21d88c902e6 0x1b4033895e84eb) (w 0x1af413b871f0556 0x10ec0b9868704ea 0x13442c2813a84eb 0x34c224844d0aea)) (q (w 0x186c46586af048e 0x1a1c07e80ff014e 0x1b4421d83230dc2 0x25643ab430b8cce) (w 0x1c403382a3064a 0xeee21d88d31192 0x1ec4154824b10bd 0x3fc18586bd04ee))) (q (q (w 0x10ec34383bb01fa 0xf6444a430b8da2 0xe12344c2470777 0x1eb613b83470802) (w 0x1b44056830b04e9 0x11ec24e84a90db2 0x158c3728173085e 0x70430040ad8d92)) (q (w 0x15cc2e94275867a 0xba40d4830b89a6 0x14e425d873b0a9a 0x22217c4410456) (w 0x10bc25c47fd8392 0x13e4191829f08c2 0x1b24372865104ea 0x2162217c4c5098e)))) (q (q (q (w 0x79402484b98aea 0x29c34384bb0eea 0x79603980ff01fa 0xab4025824b0971) (w 0x123c34384bb10de 0x29c03983230dc2 0xa142dc885890bf 0x1af244ac4bb06fa)) (q (w 0xbec44a87910706 0x1d3a1c1c4bb0096 0x39425c47878f0e 0x1abc29487870d7a) (w 0x1e0412082470496 0x794333885f0706 0x3f407f80a70186 0x14e434384bb0456))) (q (q (w 0x1b6424886d1037a 0x1314263827509f2 0x171419241e580e6 0x194421781e484eb) (w 0x1b242b186e5015a 0x14b436440ad8f7e 0x12d427c8319066e 0x79634f84c5098e)) (q (w 0x1d8c34384bb0971 0x3f407f861b014e 0xe0e21d83230dc2 0x24c4465821111f1) (w 0x81a191c323033e 0x67c2f780f302e2 0x1abc1148667039e 0x67e32883a30646))))) (q (q (q (q (w 0x66c1d385f7011d 0xf641af408f85a2 0x12ec37e86ed01ee 0x39a0cdc3410d0e) (w 0x100c2d281cd01c6 0x8a4283819b0802 0x23c357824d0682 0x28c0508091053a)) (q (w 0x18040cf86bd022e 0x184035806500de 0x12ec16a822b0706 0x10ec29c86510d0e) (w 0x9fc30b406f8db2 0x1bc364408f82b6 0x11ec253849b0da2 0xcdc2b184f90dca))) (q (q (w 0x1a7c0f287bf0d92 0x1be26284c7015a 0xc7415682e50859 0x2b61d185cc8143) (w 0x39e07180e50aed 0x166a0adc53d0a99 0xd04405419b8456 0x7960ac8468833f)) (q (w 0x9a2114c3e3063d 0xc6415d42d1806a 0xc7e07280fa85ab 0x9fc1c4432380ca) (w 0x141a1c1c0e70aee 0xc0c460442f8b32 0x12e620183850607 0x5e225dc5630ca5)))) (q (q (q (w 0x1340bc44c582be 0x13607280650712 0x15d4263c22b10b1 0x171616e842c8b33) (w 0x197a2e6c81302f1 0x158c33545f78ac6 0x19462ba81cc8c03 0xae209bc13703c5)) (q (w 0x1a1e24d8667866e 0x11da34fc8810b2d 0x8c01446af82de 0x1af624d887c8053) (w 0x2082364c5890989 0x2162368c49109c6 0xb9c26946d9838e 0x10f427188b28dc3))) (q (q (w 0x21e04381088dcb 0x1bb621e849108ad 0x420d1c06f0345 0x1bc00b401180de) (w 0x6e037801a802f 0x221237ec06f1145 0x1bc3b4476380de 0x1be037879e8ed3)) (q (w 0x18a431e86e50c59 0x442f64787824e 0x1efe07782048f3f 0x141a328c6510a0d) (w 0xd043e040a98152 0x6c00b879e8f83 0x202e0a2895a8f3f 0x5144a848138952))))))) (q (q (q (q (q (q (w 0x10c155485f8952 0x4400d85ca90fb 0xefe1df87568b97 0x197a440c4ff03b9) (w 0x22042a7488581aa 0x225627087049103 0x622031c06301f9 0x10ec3ab48a3896a)) (q (w 0x10ac03082d49167 0x38437542d581fe 0x106c21188649197 0x23e63d782be8837) (w 0x254a2e5c0170b95 0x5943df4931839e 0x3a407785ea929b 0x324069857692a3))) (q (q (w 0x240e1a0890292b3 0x1a324b1c90b01f1 0x11da4b2c0ef01d2 0x259e25081238246) (w 0x18d2273c4e708e9 0xf408d49698826 0x116a08dc45d08b2 0x3ea4b5c4d504ae)) (q (w 0x81207dc0e500ce 0x59c4b3496d82ce 0x25be016872c92cf 0x20024b8c79d0475) (w 0x3bc4b34801895a 0x259c404818c92e7 0x2026285820d02ce 0x259e0928127030d)))) (q (q (q (w 0x59c32182b50319 0x9fc13e886692eb 0x245648a813c92ef 0x7544bcc4e70345) (w 0x78a4bdc2070a32 0xc841554025804a 0x25b6106896c92fb 0x81244dc89b11cd)) (q (w 0x9c415441bb8376 0x97c0a8845c92ff 0x1fa63f486d49303 0x18fa4c1c4ed08e9) (w 0x55a4c2c6610916 0x1bc4c149878076 0x139448b406f8346 0x260e0d6866a922f))) (q (q (w 0x26262ac822b0f69 0x23a24c5c88b0345 0x14dc44d48e98922 0x19407e489b8a22) (w 0x13b6276849680cb 0x88c05f83cd06b1 0x20aa05fc1d50eca 0xe8c3f740398072)) (q (w 0x1fbe1048930879b 0x18ea415c4a712d5 0x149c4c0463b8902 0x245e24d89169263) (w 0x1fe211ac2350ea1 0x8c43ac47518a52 0x1fe625189748eb3 0x20224b5c23312ed))))) (q (q (q (q (w 0x130c3c848098942 0x1d6e23f875a8f23 0x81a3f5c79d0fd5 0x102c4b449758a2a) (w 0x25de02882bc92d3 0x260632584850d89 0x263632984850db9 0x8024a2c3271289)) (q (w 0x11f436e498f8a32 0x11f433149918daa 0x1c5436249938cc2 0x11dc28c82068e2b) (w 0x1d341c3827101c2 0x3bc2ee499587fa 0x18a423e862c932f 0x122423e869a8c5b))) (q (q (w 0x1a6424186ce9333 0x20fc31e49999332 0x1ba41fc1270256 0x19824cdc51903aa) (w 0x3e24cec63f091a 0x4e4000499f81c6 0x10da09bc13703c6 0xec1b9432d865a)) (q (w 0x268e13381f71343 0x269620980950229 0x269e21e84950e79 0x258a090c1670241) (w 0x7da4b1c1df038a 0x1ef24d4c43d0296 0x156426d847908be 0x13f61fe899509fa)))) (q (q (q (w 0x78a3dec1c703bd 0x127c3e94995834e 0x5c00d82389357 0x26b6133826105b2) (w 0x24724d7c16709f9 0x9e429f49b181ee 0xff418d8677068e 0x1b262b686c884f3)) (q (w 0x2312032c0e500c9 0xd1c1c348c581ca 0x10ac413885c9367 0xa040f1485d8dee) (w 0xe12140c1330c12 0x140440149b58a02 0x33407c4803867e 0x26e624688f6936f))) (q (q (w 0x9dc1c587ff0f61 0x1ffe05880de8f63 0x15d24ddc2d90479 0x7240158859009a) (w 0x18240f18505038e 0x122c099885712c2 0x26f60ca802e90af 0xf9618e83e50859)) (q (w 0xba4dfc25d1125 0x1ea2017c09f0366 0x133422b409f84ee 0x7be0f7860c8f53) (w 0x32c07f80210211 0x71407082008043 0x270603580e6838b 0x10aa40dc06b1035)))))) (q (q (q (q (q (w 0x24c4de42898512 0xa261fe82888127 0x15624dec4db09f1 0x1b640ee44df89be) (w 0xf5e1eb84288ab3 0x1b5a36cc01f0bd9 0x23524e1c4bf0eb6 0x23564e1875b0b46)) (q (w 0x270e06880c70aed 0x2716257825b0579 0x1384280837f08c5 0x271e06d85dc86ff) (w 0x265a4e4c4af0e79 0x3344b1499781d2 0x198c241865892c7 0x27360bd82069397))) (q (q (w 0x15ca4e7c519131e 0x4f42c085690d0a 0x78c0e381c901ca 0x3340ef80f9132a) (w 0x9601280fe93a3 0x15d24e8c0cd13a2 0x8ac42c867b133e 0x94c07385b293a7)) (q (w 0xae24eac81b01fa 0x81a4ebc2c300a6 0x1b444b49d981de 0x39413f838a912f) (w 0x1f6e1a487da93b7 0x257e13b871f12bd 0x1ee24eec94d0bb9 0x16242c7856d0cf6)))) (q (q (q (w 0x19ec3dc85748b1f 0x27660b789d88f73 0x18a631484890c31 0xb224efc31d0555) (w 0x278606580e707ae 0x11da13cc8f704f1 0x203a47bc28d0946 0xe741c9480f81ba)) (q (w 0x33c49649e3869a 0x2086272882093cb 0x23c24f3c0f305c5 0xd7a260c4c1097e) (w 0xfbc21b474b8e96 0x104c196440b8816 0x234c17e89b4865b 0x23c625981e08827))) (q (q (w 0x13941c7879d0531 0x1e7623a84770406 0x22be07e88af0555 0x77c021806d0ff9) (w 0x3fa3fec0f901fe 0x58410849b58086 0x14724f4c2070402 0x81a4f5c1290256)) (q (w 0xccc3cf49ed80ba 0x3d407682388667 0x3f401180f893df 0x1f3439285968047) (w 0x1b4402e86e493e3 0x27d61f8837093e7 0x146c17749f7935a 0x40c11342ef8a1e))))) (q (q (q (q (w 0x86e10d82268207 0xd7c02180270469 0x27e607c80ff06c6 0x3f4022804708cd) (w 0x75c41140458c36 0x136c08f404786aa 0x10ec13c461b91ce 0x38c23f842b063a)) (q (w 0x9e61fe807301fa 0x1acc35486ad0ce2 0xebc47886470ac2 0x208e1be829f084a) (w 0x1ec410682790c8d 0x143c1fe86ad0ce2 0x158435986a91046 0xc6c2d2855884f3))) (q (q (w 0x1bdc214872707aa 0x196c40486470266 0xa7c35686710a46 0x156635583fd06fa) (w 0x6f4393831b0f21 0x782393c3fd0a72 0x1c9c32347b18942 0x1aac35985590f62)) (q (w 0xdf414f8425075e 0x9e62b086a904f2 0x1a9a2acc3f51181 0x9e613c87278aca) (w 0x4cc3d8c0cd03c5 0x208e46580fc9013 0x4b427f875508b5 0x6ba465c1e303be)))) (q (q (q (w 0x11da0d7c2cb05d6 0xa344fdc1270256 0x105c3cf49fd8c42 0x5409149ff883a) (w 0x1012091c12b024e 0x126c4fe42218442 0x28061e88550880b 0x49447d4a0386e6)) (q (w 0x111c50148fb8256 0x234c4664a038482 0x120c39e8618919b 0x2816095812508f6) (w 0xb624f5c53713d5 0x186220bc417083a 0x494241862d1056 0xc0438d441d88c2))) (q (q (w 0x1184502862c940f 0x4ac092885a940b 0x2826186829a90b7 0x4ae09581250df1) (w 0x118e23288cf08c5 0x7ba207c40f05c5 0x7be0d08197044e 0xb62232c32d05b1)) (q (w 0x2b237cc3f107de 0x34c2ba40ad8672 0xe8446e43398192 0x282e1ce8370919f) (w 0xdc2506c52906e1 0x1d144b04a0f8756 0x1b4033895e92c3 0x18f44cb876892bf)))))))) (q (q (q (q (q (q (q (w 0x284e44384289423 0x19ac0a381411421 0x1cc4114a118dce 0x14d42588a158d46) (w 0x285e0f486530a42 0x194c50b83ab1429 0x177250ac6e703d2 0x17e62fc87210b52)) (q (w 0x208250bc9970405 0x18ac36e48218526 0x28543c185f88c57 0x1b9c290866b1422) (w 0x114c0ab45f98d66 0x96c0ab4453807e 0x11be066846e8f07 0x1e0e1b8890d0f05))) (q (q (w 0x114c255898706e5 0x243601f89a088a7 0x114c4c3c25b1249 0x24340ab85210f06) (w 0x27e243809e88a7 0xe2a3c1c9871251 0x3ac41b498787f6 0xfc01d88ce906f)) (q (w 0x11bc2fc48cf869a 0x20c441b85468bf3 0xe7c1a6871107de 0x26b44fa88309343) (w 0x14941a6840d0812 0xb5443f80f893eb 0x19ac06d85dd051e 0x4b44d086cd0e82)))) (q (q (q (w 0x181c12d839f0a4a 0x1acc001803b0186 0xa3c3a486a2851f 0xa3e06181490ca6) (w 0x4b414781e30cd5 0xc444d6428f8186 0xd3434183970786 0xddc01f883685ab)) (q (w 0x1acc292828f069a 0x14ac2128566851f 0x27d4171487f8bf2 0x1acc147887f0d9a) (w 0xe742aa85f8851f 0x302147c28f0d66 0x12407e45558a2a 0x1cc457487f80ce))) (q (q (w 0x1fb614987ec9343 0x24341f883ef0021 0x28461be889e93eb 0x1b7250ac89f02ad) (w 0xdf450a4a199132 0x220250ac28f0ca6 0x2436096890d07a2 0x19ac486839f0fad)) (q (w 0xa3c3298a151422 0x10341ca490d8d66 0x27d61ce834d13ea 0x20c42ee840d0529) (w 0xddc1f883ef01b6 0x27d40ab8529141a 0x18aa14ac39d069a 0x4b4208863d0d06))))) (q (q (q (q (w 0x9041ce86530daa 0x24343668295007e 0xa56359828f01e6 0x2262315c34d0e19) (w 0x1b32486c6dd1322 0x20dc1a6862b0faa 0x43c051462b807e 0x258c335410f813a)) (q (w 0x28640b387ef13eb 0x20dc12086d5025a 0xfc315839f0cfe 0x243648686d48c57) (w 0x17e4147862b0529 0x2c4416462b8d66 0x20c42ee88f70786 0xcc4019804f02fa))) (q (q (w 0x213415c82bf0652 0x26441cf887b051a 0x22ea0bec47b0cfe 0x18bc2ee467f8a52) (w 0x19ac06d81eb03ce 0xa54096803b0e82 0x220433541e78d66 0xdcc1bb83d10a52)) (q (w 0x18ac1a6812d03ce 0x164431341e78d66 0xa84216842b0eae 0x22150c307054a) (w 0xa8407f80fd014e 0x10ec2d680450496 0x1b5434786dd121a 0x51c41b87ee8543)))) (q (q (q (w 0x4b4150816713ea 0xe7c351817306fa 0x5f40f3839d0d9a 0x17e414782950c56) (w 0xd4433f417d8d66 0xa3e2ce862683cf 0xa5610480db13b9 0x19ac10489970dd5)) (q (w 0x70a150c66b028e 0x15d42cf80e500c6 0x344031c59b0b26 0xa840e481c703c6) (w 0x4b434786e30ca6 0x72c2b442a18d82 0x170c12785ab0ae6 0x1b04026868f0dc6))) (q (q (w 0x72e282812d02fa 0x1cc42180e301f9 0x140c22686e30396 0x5f4360848b10ae) (w 0xa84347812d0bf2 0x72e0be84d1099e 0x123c351825b0dd9 0xa860b98525131a)) (q (w 0x134c2e982150ae5 0x153a0e5c1cb0dc6 0x6a427f81cb05d2 0x1fa20e5c4ff0a9a) (w 0x132150c6530542 0x16f42b684d31006 0x10ec03084c4809b 0x200c01b85070146)))))) (q (q (q (q (q (w 0x19ec2ec84d30882 0x4b4061804d0b12 0xde2b7857b010e 0x38c1a480c5015d) (w 0x45c19e8065006e 0xf9c26686cd0542 0x56c10b83d105d2 0x181411687250a7a)) (q (w 0x194c0e081bd1036 0x19ac294868f0dc6 0x1d9a01bc12d03ba 0x265c2ee82190436) (w 0x5040a3894d052a 0x19ac29480370412 0x1b0409681cb03ba 0xde2fc86b302fa))) (q (q (w 0x1e2c39282fd0e35 0xf9c21683e51202 0x21e16e8252809b 0x26b2057c409129d) (w 0xa3434341418832 0xd4406d837482fb 0x18dc21641cb8a52 0x22942cd421787be)) (q (w 0x86e255894a8433 0xa1e3b182870021 0x1e7a14ac2611269 0x2c06f42a187de) (w 0xcae1958332854b 0xcce07a80ed0bd9 0xaa2226c8b90bd9 0xa5c47e44ab84f6)))) (q (q (q (w 0x19743e0865a898b 0xa343c786588adb 0x1e7a2b9c66104e2 0x1fb40be83cd04aa) (w 0x1c44150457b869a 0x264c29286070c46 0xa861ce834d0af6 0x15ee29289f70f3d)) (q (w 0xfbc05780b106e9 0x5a44d485ed0af6 0x10f43f685250c7e 0x19644e58657091e) (w 0x11ec1a6839d0542 0xe541e4851c8543 0x147205ac0b1016a 0xddc1e282d50176))) (q (q (w 0x14941a680b506ea 0x135437640bb887a 0x20843cf82d5935a 0x5a44d485ed0176) (w 0x272c247843d0c7e 0x149423d860d0cb2 0xc6445486068177 0xdd43d782c286eb)) (q (w 0x2ec12d80030186 0x1f4444e40bb88f6 0xdd61a6870b01c2 0xcc418784190f3d) (w 0x195c4c9884d06ea 0x15541e740bb8176 0xda44d68419020a 0x152a187c34d06da))))) (q (q (q (q (w 0x115c266853907ce 0x3ac410830f0a4a 0x11ec0b489a90bda 0x10f432c848f0c7e) (w 0x2ec1cf86571396 0x7660ec806e81d7 0x202c0ec80eb0cd5 0x18fc0b489a90bda)) (q (w 0x195c247843d0a4a 0x2ec1cf86591396 0x2ee23d834d0c1a 0x2ee05d82a10cbd) (w 0x1b4075c0670add 0x272a0ecc8af02d3 0x52c4e442a1866e 0xc3e1e887768297))) (q (q (w 0xc3e18784310cbd 0xda636889f30531 0xc9e19383cd0f3d 0x153a176c2ed07e5) (w 0x1bb21bac53907a2 0x9043ae43cd89ae 0x106420f879e879f 0x155619f80968863)) (q (w 0xd741af802b0eb1 0x146c0fe839a8af7 0x16ae248882083fb 0xd722d6c04b01f9) (w 0x80a11ac0d3046a 0x27122dec1d701da 0x15ea2e1c0770516 0xe5a2bdc34107ee)))) (q (q (q (w 0xd341b9824112fe 0x159439a865e8ba7 0x17e61fa88288bb3 0x1034311c3f10f3d) (w 0x17e61e185f90cbe 0xccc2e98061021d 0x95432c88750bea 0x90417582f304c6)) (q (w 0x10c405d865f06e6 0x176433485f90822 0xd34079839485d7 0xd343ea42eb85d6) (w 0x1f2c1a6870d0cbe 0x4c15242eb85d6 0xe74296865e854b 0x22fc4bd42f385d6))) (q (q (w 0xa6c2e9c167093a 0x183404880950bda 0x27404181088bb3 0x29405580970bb2) (w 0x10c030806d0ade 0x3fc2df863f01c2 0x1954413874901f2 0xc7418c834d0cca)) (q (w 0xbcc19085f50636 0xe7c32c839d0cbe 0x3ac2df408385d6 0xc6c062882701fa) (w 0x7c3328655063a 0x10ac0ec83f881d7 0x195407580c507ca 0xccc070834d0cca))))))) (q (q (q (q (q (q (w 0xe7432f80bb0106 0xe84334839f0cb2 0xfe442e40eb85d6 0x3141f2856f03b3) (w 0x195401180fd00ce 0x20c1cf86590cca 0x8e175839d0cbe 0x4160eb81051049)) (q (w 0x18fc0bc84470ef1 0x1e7c08285ed0ba6 0x21c30b86630526 0xaac1548097084e) (w 0x15bc020887f0096 0x199432a83f90b5e 0x30c1a6835b0c1a 0x3dc05080a701d6))) (q (q (w 0xe7432f80830046 0x19641d086690176 0x197a075c2eb073e 0xbac1ce81058f16) (w 0x17d4025897c85e7 0xbcc1fc80eb0ade 0x29c33286550196 0x20c01180f70142)) (q (w 0x19a405d839d0cbe 0xbac1cf86590742 0x1de40e684428047 0x109c12985390e4a) (w 0x12c45282ab0552 0x15bc03380fd05e6 0x209c0ec85af0696 0x199432a80c50196)))) (q (q (q (w 0xe7c32c835b06fa 0x19a41ce865f0176 0x8c16d82eb0742 0xfe40b480fe8107) (w 0xe7c32c86650caa 0xb6c175839d0cbe 0x5a442e40eb8046 0x1964332865501d6)) (q (w 0xe7432f80ff073e 0x762075c08305d6 0xe7c32c86650caa 0xe7432f802305b6) (w 0xdd443541cd85d6 0xa94330852504c2 0xe7c331829b1166 0xbac1d086690176))) (q (q (w 0x17b20ecc2710596 0x25c0ec82970ba6 0x7342c580f901c2 0x3fc03380eb014a) (w 0xd3430687490c7e 0x8c175839f0cb2 0xc8445740238106 0xd3401185f500e2)) (q (w 0x197c05d839f0cb2 0xbac1d08669073a 0x1c60d4895c8047 0xb6c18d8083906a) (w 0x8c1cf86590862 0x1994175839d0cbe 0xe7432f88270caa 0x8c1fa842b05d6))))) (q (q (q (q (w 0x8e175839d0cbe 0x1c6a052c521141d 0x8c30040eb8c62 0x7664e68200839b) (w 0x197a129c71d0abd 0x19ac2b182eb87ce 0xfbc31142f38046 0x19a401187a48643)) (q (w 0xe361c6855e8697 0xfe612e89ef10f5 0x1bfa209c2fb0825 0x59c10484a102fe) (w 0x2364103417f828e 0x12740b3845f08f2 0x1b844688086884f 0xb601681ab088e))) (q (q (w 0x254a218c46111a9 0x9c127444381e6 0xe1428083be849f 0xc4445645af8716) (w 0x22417b43118532 0xa44357408984c6 0xbde1ab873684c7 0x73c0f881fb0af1)) (q (w 0x15e60b6820683e3 0x174e00d881f0531 0x9a42ecc9170035 0x7a422e845905e2) (w 0x149c21e80bf0dd6 0xd541a88513001a 0x174a006c357017a 0x11d4103831301da)))) (q (q (q (w 0x14742a2801308ee 0x149c21e81cf001a 0x116417885d88027 0x1bac0f5811b08ba) (w 0x4c0f880db0162 0x147410f821d0a8a 0x149c0e7843d001a 0x5b447281a2801b)) (q (w 0x3400c8527087a 0x68c0f5895a8027 0x73c05885790406 0x4c00680190a4e) (w 0x6d40fa40bd887a 0x2fe293814d08b2 0x3400980bd12f2 0x360e7843d0032))) (q (q (w 0x7d40d18359102d 0xa6408d84d705a6 0x2c0a8893108b2 0x47c2f540138a4e) (w 0x5bc009823a817b 0x11d42398497024e 0x4e00681cf087a 0xf408d82630471)) (q (w 0x10f40a680bf08ba 0xf60068527039e 0x81a05fc4f108ad 0x5bc23b811b80b6) (w 0x2fa0dac1cf087a 0x149c21e81b50472 0x11620dac013001a 0x10f40da815109e2)))))) (q (q (q (q (q (w 0x1f3a009c0130a4e 0x18744fd82711216 0x73c00981270c42 0x48e42d81228027) (w 0x73c238811b0531 0x7dc11c411b89ca 0x1e9c05f41b588ba 0x46c23b816f036a)) (q (w 0x48c0068527087a 0x5440da411b8026 0x11d4239816f0476 0x48c0068527087a) (w 0xe9c05e41f18026 0x178c22b84f30572 0x96c4d380370476 0x46c27182631262))) (q (q (w 0xd6c09181f109b6 0x34293843d0026 0x115c27884728027 0x6d40a887a70476) (w 0x2f6293843d001a 0x11d208dc0731241 0x2f409388fb09e2 0xa5c35740bd887a)) (q (w 0x9942728010836b 0x68c39f80bf0472 0x11cc4fd816d007a 0x3429381cf08ee) (w 0x10f400981b5017a 0x4439f898a817f 0x8ec0a8845d04ca 0x3429381cf007a)))) (q (q (q (w 0xa4c21e81b5017a 0x24ea006c013017e 0x3400781250256 0x6d405e80bf051a) (w 0x1244293843d0026 0x4e4d68456801b 0xf632d837b0cb9 0xdda009c5250025)) (q (w 0x172a05ec34f054a 0x237205fc3ef07e2 0x1fc01888e70a2e 0xae415f833b09ea) (w 0xf3203fc3ab0936 0x1c6a0f8c52504b6 0x1f34392855105c2 0x206c032856e83ef))) (q (q (w 0x14442a1806e843f 0x224c4e3837880df 0x98e359866b0a52 0x15a419c83450995) (w 0x19c03685810b0a 0x8d611a836284cb 0x14dc27d89330abd 0x134c12582a68527)) (q (w 0xa5e25f85a505fe 0xa5c17f887d0add 0xe141a383490e36 0x20642ed88c10716) (w 0xa5e2cd859d0b2e 0xa661f783f10c69 0x1c82169c4150835 0x10444f343138a52))))) (q (q (q (q (w 0xd5e08b89a4868b 0x86a056c1170159 0xe8c0be421b8756 0xd66244878482fb) (w 0xc9a1bbc3ab08a5 0xbc40d74327865e 0xbc61398986835f 0x27c2197c07312bd)) (q (w 0x11f402243cd907a 0x105611889d4808b 0x19620fbc83d03ed 0x3431f441b801a) (w 0x153a20dc41b091e 0x112a1dcc53b0772 0xc04181444b834e 0xbfc17e88c08607))) (q (q (w 0x75440981a285ff 0x21c15444538a32 0xfbc30f40878556 0x1fe43ce43ef869e) (w 0x25dc0b8449782ce 0x106404b44bf91c2 0xff43fa44e586a6 0x73c10144f384ee)) (q (w 0x13ee23e88528407 0x10a41fa81fd0401 0x198c0b5828d07be 0x123c242865b0cb2) (w 0x2ee0b980bb130a 0xe5433588e10719 0x1f341fa821903fa 0xf7c3b582170e4a)))) (q (q (q (w 0x145432a866502e6 0x5cc10882010a36 0x5e4016855082d7 0x9c432c811b00e6) (w 0x10a41fa839b10a2 0x196c1a682f3085a 0x84405d815902d6 0x844102866902e6)) (q (w 0x158407081730177 0x5ae32d80230cd6 0xd041ae82dd1071 0x284a0fec65b0cba) (w 0x195433280650ade 0xd7c06980c903fa 0x7f632e865b0682 0x86607c89c101fd))) (q (q (w 0x25721afc5610cd1 0x16742f3438d89a2 0x152c29b855e89a3 0xf8c18e82a705ce) (w 0x195433285df0b46 0x19ac1fb83fb07ea 0x114c10842a787fa 0x198410382050a4a)) (q (w 0x13ac234875b02b2 0x14ac01e860d09b6 0x9dc40380e10906 0xb9e1fe866b06fa) (w 0x157c27081e512e9 0x201c07082e7054e 0xfec1fa82770906 0x277a0f2c3fd0cd6)))))))))) (w 0x177c2f085a302d2 0xfec1fb81e506fe 0x120c32a866507fa 0xf2c71f04ee))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,32038969428720373639200772),(1,1031442526463664276),(4,3173137230899041058820),(6,15504023733),(8,119860593524869),(9,71335183677961896652873934),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(16,212997),(17,968391029953650740),(18,3556933637),(20,468396903785209861),(22,490938544308133925),(23,7674764372901744484494),(27,139649050722388),(28,13221855373),(30,117661972725812),(34,544992186539458567),(35,118207835963539),(38,3911146640623935176748),(44,8560320691628049768612),(47,1071983720276877513),(49,262469584900308687163152809988),(50,5838807047),(55,77078282310919730769502370),(56,1040429),(63,5050891983990132158666993392730209),(65,4685950425765985747010),(67,802216581217963555740656402436),(68,71334740884036637108084869),(71,4464575992130506661895),(73,936860884424458385),(75,122060220809414),(79,463918595274473513),(80,468427692728459272),(82,9187469457737461080260),(84,549493036112060435),(86,1013430876867469457),(87,1013430327178879126),(90,604183051560720600715033223315),(93,614083245889937456410824966185),(94,73752555643291295095881863),(95,8302030245798761267240),(107,5839167541),(115,1842020080779714564),(117,262474724126458268379003764794),(120,972895731106521223),(125,47833654919175),(129,103915392819347),(130,123157382676532),(135,1004417075844841608),(141,544975691784421417),(142,8449599694789079015572),(143,69826371133527),(144,70126220951341722898866310),(145,8560329707623598956707),(149,1099005867796832419),(152,32038969428720375048601606),(155,3911164643476230012934),(157,10773132750418941878276),(158,10773348923201055662084),(159,10773348927599370608644),(160,8449613206687674122437),(165,8449626716386238996613),(169,604186074354943536044875022504),(170,139654822838458),(171,1026919682362613892),(173,884795),(174,3910970976596752916486),(175,161635054706694),(177,1121523314164293729),(180,1787969188669833225),(181,64986404069048200412340247),(184,1035923583082487942),(190,1040455223410761924),(191,1121523312956350597),(197,101166815191190),(200,14563614787),(201,220459195383852),(205,222109872504876),(207,67076048461901),(209,102266259734690),(214,69825498677335),(215,9371990951015598301358),(216,1071984268623061157),(218,1044962122311327879),(221,131403988983958),(226,12348448791),(229,990910679572979859),(230,1013428127954010164),(232,4899282966),(236,97867877621910),(240,1121530463204868265),(242,445694987949246422076883542068),(243,972894630655205523),(246,846777897163456660),(247,134152767954996),(248,1040457422299799725),(251,414380649177792578),(254,64685353579571179111743529),(257,101167217819798),(267,6510256205),(268,1842020080779862036),(269,9187509990133973196998),(271,1787976885251416082),(272,262472306053458114634320543810),(274,1548468),(276,6510190609),(278,69276346564652),(279,80273342496835),(282,32039928803546090068017158),(284,887298196832829572),(285,896305396087570564),(286,950348591616016516),(287,124804368744580),(294,6778691661),(295,11953868503918762827785),(296,32946918275626545650696196),(297,9408965499556988289186),(305,628940038625567274414075707444),(306,10810246937490305335305),(308,954875284611965060),(309,1026932878649892996),(310,1026937276696404100),(311,1026937276964839556),(314,262472305868950137102397882384),(316,9187505485976468881481),(320,66498890031568349148127273),(321,12027736546106405347334),(322,12027736550504854511622),(323,8043748802220925706402),(324,69825498636367),(327,269902968603732939256682201132),(329,9408839344336092848198),(330,8449622214436684669076),(331,172881555277472244730351849500770761654316),(332,9150598491986426708088),(333,1035941177416278150),(334,1035945575865442438),(336,69521536604025633131798580),(338,12080816263),(356,15053020595190753755202),(358,923326993851793540),(360,954875284611965065),(361,140202699489376),(362,73752998423698609201070285),(363,986377388634980484),(364,119860593524899),(367,57181383303245),(369,1013431976379195542),(373,123157382668340),(374,123160135155921),(375,972894631259168916),(376,436896997912944662),(377,968391029953372212),(378,311992929939422362203222278210),(379,9003029042996780089491),(383,8523489359),(385,8523472967),(386,38387453479846891496267846),(387,468430992672825423),(388,7933005284632488460420),(389,4021867644609865662508),(391,121510062096436),(392,9408965495159881523334),(393,959370087072440467),(399,47830098051079),(400,8302030245798761365556),(401,47831507435527),(403,69823768085966836477624372),(405,1013429776953016372),(406,8302025743848468381841),(407,31435871780660139847598089),(409,968372886065676340),(412,1824004582758588422),(418,15101255893),(421,968391029953593396),(427,123708950888593),(428,4464566976134219612168),(431,140199813120052),(436,9408879935014238273736),(441,990910679573102740),(442,1810559),(443,75263749797780331957649573),(445,712789),(449,123616465476733269268643844),(454,8523653165),(472,140204444541154),(476,778331),(477,6107603012),(479,88859885128367218314510359),(480,140203706269883),(483,9002997515050206584980),(486,3244124),(487,13221240917),(489,69825498669141),(491,6510329947),(494,53332018831433),(498,6510190665),(503,1031448024424554697),(508,8523364153085176357026),(511,572024229798355023),(514,127007083225174),(515,794715),(517,8302021240249244057760),(519,1148541614467752086),(521,468430991934496847),(522,30226355602178709601460232),(523,1148540514956050595),(525,69823915592342886385786932),(526,923327541929648231),(531,1071983719874101417),(535,120897083408414749952999442),(536,2555838656236901012812690897838146),(538,55531042054197),(543,15436906723),(545,1040449723772059817),(546,4021845122763840700453),(549,486445941139456045),(550,4706053881015717925524559109341236),(553,9003042530702898045090),(554,83018967040070),(557,1062977070777794724),(559,1071984270166614182),(561,807170154911494033511581073480),(562,557139516642253234127217361041),(565,125906229469332),(566,1941596),(567,1351733),(587,70126220951343371092639913),(597,3837386678229943779335),(603,1121530462131003561),(604,69824827506767),(605,123706333446184),(607,4848070368971887026478075889385639),(608,544994385696727110),(609,8523702366),(610,1040450275608535175),(611,222109872504873),(612,1035941177416278159),(613,454910297112125460),(616,201767497711660),(617,1639370194458083372),(620,6174449684),(623,13503588686185123004494),(624,201219084509262),(626,14698602694),(627,1044962122311000230),(630,1148545463832322223),(631,1103494072113733764),(633,55615273643698656868229193),(637,544994935452770372),(638,8560329672983143260247),(644,1148555906038276244),(662,794704),(664,50583374045252),(671,69826371084375),(675,1013428127551529110),(676,59380608049220),(682,122060220710995),(684,14966317166),(685,16846151855),(692,1751936540138848260),(693,5704687624),(694,963886880570179636),(695,1787965337157812228),(696,75264192591709437846044764),(697,571997214854559987849058746409),(698,1823994134176776196),(699,1842008532686258180),(701,17614299425299583487190228511790563400),(702,53332421550148),(703,3318043),(705,3252517),(707,3350821),(709,3252519),(710,16644833407),(711,1328602026678042630),(712,3350823),(713,216061148872748),(714,1787960941393371154),(715,217710416314412),(716,38387305779768219324694532),(717,222108462825516),(718,224857241894956),(720,1121517267924459668),(721,14499618272979467206722),(722,14942340130748496445506),(723,468418346611146793),(724,16711590023),(725,127008962699471),(726,4764794887),(727,88859885128365020432351272),(728,3318085),(730,73753035317191155203473530),(731,3252551),(732,3318087),(733,1121518367436087446),(734,118209849376915),(735,14610298737421724516418),(736,3318097),(737,69218862422775455957721223),(738,53332488593477),(739,1040469),(740,80273342496875),(741,981897982156013608),(742,722988418703555085364703068164),(743,1026900988382969956),(744,900800198816596040),(746,954843394345042004),(750,1143994578694602878),(753,963850593599782998),(756,1035908187637710950),(757,1008886589873487968),(758,810728206269186100),(759,123709488177287),(760,77077212030398462551670854),(763,140199812923444),(768,123707138752564),(771,1031445275377049801),(772,468429891147571241),(773,1031448024021803144),(775,968391031363379333),(776,1026930674324283433),(777,981901280825409620),(778,1121530463003541673),(779,544992186539229222),(781,75264192600716634617552983),(783,8449622216635707965641),(787,15053034108739421585474),(788,1026930677142986857),(790,1035953269560516713),(793,15034196175),(794,1117012568181407864),(797,463926291520200745),(801,1044962122311188649),(808,2474696632678618259810439525351428),(811,8412616116501197168692),(819,8560302678878136615108),(823,257522057164271571864597774372),(825,8486403092793753395252),(827,2150168177918503742550628840783876),(829,222655533981702),(833,69823657410009289765077124),(835,8523409190730717511876),(836,55531444805705),(838,1116972980930379896),(840,140203236540585),(847,3911169142677207048198),(862,1148544912062988454),(868,2109623158496576760461501847879684),(872,140203236565190),(876,810728206268530693),(882,140203236565158),(884,463922444504809545),(885,12349513878),(887,59379802611780),(888,136901815607460),(889,5704736821),(890,4685936918815998287894),(891,6510329933),(892,1013431426489106595),(893,4899127313),(894,4949472509843348838667799039115412),(895,136901345706132),(896,7969952822025367494789),(897,434226),(898,495453140528439366),(899,8006697641899207491636),(900,468430988847120391),(901,8523368657784919367830),(903,9002857885867424759941),(905,999917878962102407),(906,8486529217774857560160),(907,5839044627),(908,8117540287063462060180),(909,32039854985043497655418924),(911,56630687899667),(913,1941631),(914,753723),(915,136903425523796),(916,1071984270166769833),(917,9187509974188437061796),(918,46733808017428),(919,4058752127208774099017),(920,8560329695525748785224),(921,4899381289),(922,1040481),(924,130857454665837),(925,1040476),(926,8560320698775009566884),(927,9003029041897000100018),(928,9999654948),(929,8560262144832491298952),(930,753715),(931,1121530463204868277),(932,4899282964),(933,50583239565332),(934,572010484829143110),(935,9002984003701568995476),(936,544758000333999643855835906182),(937,7859209291242790887558),(938,1941626),(939,88859885128367218314510342),(942,6510256196),(943,3099395317541934006278),(944,15905800284),(946,1126034062429536443),(947,959366236768223379),(948,1121490876557967510),(949,6510329941),(950,1148555905367113890),(951,434184),(952,120411020517526),(953,1237000),(954,3726571094801937383432),(956,8523710556),(957,9187541525778134745284),(958,8188076117),(959,8523620437),(960,454903699237011497),(961,4706086069875033720009534223843460),(963,89618654216292),(964,32947065962167474864832520),(965,794718),(966,8412616116498780954676),(968,4686022489958167199788),(969,1237012),(970,67076383940677),(971,5704810549),(972,696328),(973,1098981675319500964),(975,981897982156111924),(976,6174711861),(977,6510256181),(978,136901278285876),(979,108312969494662),(980,9003056068993060733037),(981,6174711828),(982,572013783632502857),(984,434212),(985,9002839869819446468756),(986,314470321470415540720478142508),(987,16711590038),(988,1823997985688797190),(989,9999818793),(990,3959857172),(991,12349390983),(993,6510272597),(994,17114710235),(995,14966071388),(996,1826913),(998,753709),(1001,1121523864859910328),(1003,1144024264971034665),(1004,1548463),(1005,6308945939),(1006,1121523864994226360),(1007,9371909852130196578344),(1008,1126034062429560979),(1009,8523620439),(1010,1121530462131003576),(1011,936844940499099784),(1013,9187519006127710158983),(1015,127005741097110),(1016,118761685827731),(1017,14429913269),(1019,8560302678878136598664),(1021,9187577554024458166456),(1022,387349704557895700),(1023,98966181159044),(1024,1121522215793655977),(1026,1035937873579024425),(1028,6778429481),(1030,1040432680938946695),(1031,8449568153646822473861),(1032,131403989008559),(1034,136354542370936),(1036,314468810017979606455774822444),(1037,335877),(1038,4464566973385440542788),(1041,12349513736),(1043,8523620443),(1044,14831853662),(1045,125907840344228),(1046,1022438075987951764),(1047,454910296977907753),(1049,7674768860557446545541),(1050,38387305887874955239505964),(1052,6510256208),(1053,107),(1054,876636),(1055,127558852305022),(1056,311992929939431369402477019202),(1057,477410151226507282),(1058,1148547662855405769),(1059,1220616),(1060,140204511650014),(1061,140203706310878),(1062,1040453574143418569),(1063,25390246441303524251942918),(1064,999917329072070806),(1065,486445941273698372),(1066,6778749005),(1068,222108462825513),(1069,125908377215139),(1071,125907236135081),(1072,14429864102),(1073,8412679160296561352741),(1074,1008926177124515936),(1075,262470492037476332790507159556),(1076,122060287959187),(1077,9003002018100078477460),(1078,1044936279962468485),(1079,468418346611163177),(1080,69827176439887),(1081,8188108845),(1082,468427692459982865),(1083,11946606631),(1084,14160724053),(1087,4899266567),(1088,6174449700),(1089,73752740119740881854677140),(1090,1008905279020638229),(1091,119687567288493311217205314),(1092,269902968788186869195566759980),(1093,127558852821167),(1094,696373),(1095,1148544913472413897),(1096,999917329072046230),(1097,8117526774614708363397),(1098,110621361542676137166618694),(1099,468429891483254789),(1100,468430992873914404),(1101,75869282704328803736100958),(1103,1026920227353051177),(1104,124807187751066),(1105,905316444975431816),(1106,122408425186410819356295234),(1107,53332622827593),(1109,14429913266),(1112,70126220933327874010955926),(1114,12349489191),(1115,972895731106570441),(1116,8560262142083443769477),(1118,1035929081311772840),(1120,8523726942),(1121,136903493492920),(1122,5839069191),(1123,468429893161033796),(1124,468429893161033801),(1125,1044961020785106964),(1126,3837386691974577856580),(1127,1121514519010779269),(1129,468430992672694351),(1131,722988418740655753939327975428),(1133,1035950524204638342),(1135,122601385640006),(1137,569517707998579934010404946054),(1139,9187550532977523703905),(1140,1099008066954502308),(1141,1121526065091354820),(1142,972895731307823254),(1143,3959857188),(1144,136905573990569),(1145,1121527164602982497),(1146,75264192600710592740270276),(1147,8523413693780588830886),(1148,8560262138234951729172),(1149,1062977070777933987),(1150,972895731307823239),(1151,53332488708183),(1152,6510305367),(1153,47834460618805),(1154,136350717493398),(1155,136353871626406),(1156,9224493560170953719986),(1157,11946737687),(1159,9187469459386929922181),(1160,5704851497),(1161,69825498636373),(1162,32040223829835385367994372),(1163,127008761307337),(1164,544991084745760809),(1165,69825498636355),(1166,5839020054),(1167,7248502869),(1169,66525352976425),(1170,70126147096801536703266948),(1171,73752924596187168735658117),(1172,8449581680390569533588),(1173,468429891080462377),(1174,4899110929),(1175,972895731106570390),(1176,8560320698774204096645),(1179,999917878962176135),(1180,1044928033423917065),(1182,1126034062429536437),(1183,2751627281),(1184,109959283499049),(1185,8449581680389965119635),(1186,8302025743848468717728),(1187,57179504140296),(1188,8523374642),(1192,123155436830816),(1194,1031425481885646996),(1195,12012920868),(1196,1842018981268070406),(1198,1040492),(1200,55531511652393),(1201,1359925),(1202,136349576364152),(1203,127555698237603),(1204,1117016417612955768),(1205,262474421489161483201370275844),(1206,136904701190294),(1207,382835107867820037),(1208,7342632901535245418628),(1209,75264155684703896891367575),(1213,8560329676284295921814),(1216,8486511172590022500448),(1217,9371756690709867585588),(1220,314473646016437503046470615084),(1223,15235219606),(1225,8486529193585601749044),(1226,3557138452),(1227,139648111247486),(1228,1035953272043544681),(1229,77077581330112742876848290),(1230,8412526037910505988148),(1231,5838635027),(1232,67103316034376716025143337),(1233,70126147164368727669645445),(1235,1040457422299799716),(1237,1121523315104096440),(1238,1031444175731146949),(1239,8560329674632410701911),(1240,47833252274185),(1241,51683154124822),(1242,1543667719),(1243,434198),(1244,454917443333464069),(1245,65894242622850078675615876),(1246,129757943038063),(1247,8117526774615043907717),(1249,1842008535035191302),(1253,8486403092796035375156),(1255,124805912502422),(1256,54981420294184),(1257,38387305874357556938326020),(1259,8560262142083443753095),(1260,15503605895),(1261,56631157776391),(1264,2150175606767665274446906940121109),(1265,1013431976379195590),(1266,5704851473),(1268,1116991675581194390),(1269,134154512785531),(1270,109413353570439),(1271,968382232652865668),(1273,140203236565127),(1276,3911124121526622322708),(1278,1044962120633180246),(1279,9408843898519966613556),(1280,1810540),(1281,7969952787933795229733),(1282,959356338948612199),(1283,262472003637472711598005501996),(1284,1035942826683719814),(1285,73752777022235678772707524),(1286,8117540287063797563573),(1291,9371774749643564417150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2744146,get4 s2744146 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2744146 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x162c01587490b5d 0xcbc2df86770552 0xd1c2158413063a 0x19940f286e90a02) (w 0x79613b84830caa 0x7f2153c49f11e9 0x93a0fec35b07be 0x213c3af82190b66)) (q (w 0xbcc32d424f80ca 0xb7c15642e787be 0x204445e42df848a 0x97c03e82c286ff) (w 0x1594173865e84bf 0x104e28f861485cf 0x159432f82e70851 0x21a42f6446987ea))) (q (q (w 0x3cc43c8394893f 0xb9c234834b0cb6 0x87c443434b8a56 0x3fc0e889e101c6) (w 0x159432f86550cca 0x10b418e831b00e6 0x159432f834b0cba 0x150e423837288d3)) (q (w 0x904039846907a2 0x197c1a581fd0cb6 0x267c12744698aca 0x30c1f1865d0caa) (w 0x7f432d824106e6 0x11a42b2865f0696 0xddc02c424f87a2 0xcc39e4059814a)))) (q (q (q (w 0x260a052c517124a 0x159432f824f0ac2 0x12da127c34b0cba 0xdde127863f0a42) (w 0xddc32d83df0ad9 0xdde1a585650cbe 0x148428f878d0cb5 0x93c31f837711e2)) (q (w 0x196c1ef8530849f 0x159432f88f10a42 0x93e127834b0cba 0x6b41ea88711069) (w 0xff437b86550cca 0x159432f853910e6 0x11a61a5865d06ef 0x14ac234835f0cd5))) (q (q (w 0xc740de871a86bf 0x1d341a383fd0856 0x96c414805888d3 0x195433284690cb2) (w 0x23cc33183ff0456 0x19741fe88c109b6 0x12942b0866b0a72 0x7f432d835f0cc2)) (q (w 0x197c1a5824f0c7e 0xc3c02c44698aca 0x9c4339821b04b6 0x230426d88f308d2) (w 0x12942b0866b07fa 0x7f432d835f0cc2 0x159432f824f0c7e 0x186a02cc34b0cba))))) (q (q (q (q (w 0x19741d8866b0932 0x197a0fec5650cbe 0x196c2b2821b8ed6 0x16f443685ec849f) (w 0xc3e24c820d02ce 0xab418e88a50335 0x18fc4ce8073037a 0x91c24c81b5061e)) (q (w 0x196c32a86650882 0x197c02c83a1049e 0x229426342ad8aca 0x159432f86550cca) (w 0xf7432f434b8c7e 0x1641d0865b0aca 0x1641d0824f0696 0x198424981b5061e))) (q (q (w 0x7f432c866b055a 0xddc3d241fd8762 0x1cea127c65d0cc2 0x93c2b0866b05ce) (w 0x10b20fec1fd087a 0x225c46b424f8636 0x161c23f843b013e 0x199412788c70592)) (q (w 0x23fc23f843b0caa 0x10a2156c5650cbe 0x5a407e430f87f6 0xb242df80e70e3e) (w 0xab4122824b061e 0x197c32a866511fe 0xfec453424b8aca 0x8d403384aa855b)))) (q (q (q (w 0x11fc127824d0cca 0x196c3c685650cbe 0x198402c83a105ce 0x8d60fe86630cb2) (w 0x19cc125856505d5 0x7f433182350cba 0x41211ac6590cc2 0x159432f83fd0aca)) (q (w 0x63a125c5610cd6 0x51442f81af05a2 0x834079818b0ed2 0x8d40fe860d095a) (w 0x164125865d0742 0xd2c21441458ac2 0x10b418e85610cd6 0x159432f8659028a))) (q (q (w 0x516125865d05ce 0x176c16484d3123d 0x197448987a48317 0x51414f8707074a) (w 0x14ac2b2865f00b2 0xff429c84de80b3 0x199443885a50bca 0xf5429c84610caa)) (q (w 0x19ac1fe842907c6 0x6be247886e828b 0x8042ba81d70db1 0x2414108819b02de) (w 0x196430f8661071a 0x1954332863f035e 0x81a0fec0590cd2 0x7f424e816708be)))))) (q (q (q (q (q (w 0xe2c19f80e101ca 0xc0c17f84b909b6 0xc8420187db1182 0x7f61bd865b05f2) (w 0x66c2d284cf12b9 0x114c29f81a50cc2 0x117c27384db0346 0x1834287851903aa)) (q (w 0x12740fe86550cca 0xcfc1b8423582ce 0x17b41c483a704ba 0x276407080e90242) (w 0xdf43218271040e 0x59c24e837b0cb6 0x4ec172844e8243 0x160c267801f0a96))) (q (q (w 0x165c40c80e90bda 0x1994115820713b2 0x4ee29c88730caa 0x59c0b981210872) (w 0x19844398791046a 0x92e29c846103fa 0x4ec103850108a9 0x92c285864304e2)) (q (w 0x118433088730f22 0x12740b981fd0a72 0x48209dc23502ce 0x196c09d8525087a) (w 0x274a090c23506f6 0x199409dc81b00ca 0x197c090863f0caa 0x486335814506ea)))) (q (q (q (w 0x207418c87390891 0x9c40b384750872 0x16433486570cb2 0x1274394828d0f1a) (w 0x516011865b0882 0x145c20883b5072d 0xd6413884771162 0x196c02c86690cb2)) (q (w 0xa342ac88b083fb 0x132c19c819a846b 0x1e3446b424b8a02 0x19c132824b0cae) (w 0x8d432c81fd00da 0x136c079897b034a 0x19943068441028a 0x5cc011865b0caa))) (q (q (w 0x164334849d02ce 0x7f62878452828b 0x198421e84e710c2 0x18340b3849d028a) (w 0x51633581210cba 0x23a211ac059120d 0x13542f68153029e 0x25c3cf850d06aa)) (q (w 0x12440da85ab09ca 0x11c446083f5087a 0x197426d8661046a 0x53e0a2866b0242) (w 0x4fc2c382ff0315 0xaa40d382430492 0x5641388179035e 0x1cc248847508e6))))) (q (q (q (q (w 0x53c02f86590836 0x19543328661087a 0x48432e80230cb6 0x51431f86690cd6) (w 0x16b4142405f80b2 0x1e0417d85bf0b6e 0x91c039882f0d12 0x1df432f414f849a)) (q (w 0x196c29c824102fa 0x15541ae41a78046 0x6be011865b07be 0xc9c3f887130899) (w 0x6be0d7865f0746 0xe8c19387f10899 0x136c23c816f0436 0x69c0d783f51182))) (q (q (w 0x19940a786590936 0x196c2b984610caa 0x17c220865d0046 0x19ac09081450c7e) (w 0x75c074820680bf 0xa4435e412182ce 0x228a0a2c16700be 0x5142f6814300fa)) (q (w 0x1972090c1670242 0xfd41c882710716 0x384037855f0e52 0x59c251899b040e) (w 0x138c02f860d0242 0x109c2af406f80be 0x1bc34884e30a22 0x13432f406f80be)))) (q (q (q (w 0x195433281bd0ac6 0xfd4082404d8cba 0x11cc288855f0ac6 0x13432c849b09c6) (w 0x416037863f00be 0xcec27c84cd02b5 0x15d40e085f510b2 0x126c27186550cca)) (q (w 0x18fc02f804d0cb2 0x75c45a412180de 0x1ac09a85ed02f2 0x1c5c0328121003e) (w 0x196408282710522 0x122c02f8211009a 0x164334865d0c7e 0x237c2af404d80de))) (q (q (w 0x1d92035c513067e 0x14940f881a30eda 0x41624a84ed087a 0x157c2bd8537033d) (w 0xf7c1c283f507f6 0x1ac082865b0682 0x1b442b182710cbe 0x1994306829f09c6)) (q (w 0x134330865d00be 0x135c0d88458820b 0x5b4188830d0eda 0x27cc24886d106d2) (w 0x17c306843d0dca 0x1984082803d0a4a 0x13602f84e3009a 0x73432f816b03a1))))))) (q (q (q (q (q (q (w 0xcc445c410586b6 0x126c1cf828d13fe 0x18fc0828659111e 0x17c210888e820b) (w 0x157a0a2c6590243 0xe520a7c39b08e2 0x514289829f076a 0x134082856300b2)) (q (w 0x17c271855f00de 0x17c210804d01e6 0x158c1da4105809a 0x183409084210d06) (w 0x134082833300be 0x197a090c05906b6 0x48432d840f0176 0x16402681050666))) (q (q (w 0x136037863f00be 0x85c3e688890ef1 0x14e41ef83d307fe 0x17bc12f849e80bf) (w 0x197c20882a10746 0x19941bd865d00be 0x11f44c9847b0caa 0x272c33184850c7e)) (q (w 0x1be02680590cd2 0xbd448f82510af9 0xbf44fc857b01a6 0x20e41ef82170f9a) (w 0x19ac2b1865f0ed6 0x1994241847d00de 0x19a402686630caa 0x143c22b406f80b2)))) (q (q (q (w 0x12a422d89cf03b2 0x10ec02286508177 0x19a402686630caa 0x4fc384410580b2) (w 0x2ec2c389590c7e 0x90408286610316 0xd0c48f857d099a 0xbd406980c90a76)) (q (w 0x1f3417e872513f2 0x1dac41c83df042e 0x13433186550cca 0x1bc01e80f306f6) (w 0x2ee33585f706b6 0x5c40c081830fed 0x81c4f4820104b2 0x21a43cf851b0bda))) (q (q (w 0x151c2f78771072a 0x3cc02680590746 0x20cc3cf40c98822 0x27942fa8357022e) (w 0x8440b281810bda 0xd4c10382010656 0x1964079851b06aa 0x1641ad803d0192)) (q (w 0x4164f285f481a7 0x45c082412186ae 0x48414d8057022a 0x32432c80d30736) (w 0xf420880f3009a 0x3aa01ec65f06b6 0x17c126822b07fe 0x195433283d30a72))))) (q (q (q (q (w 0xf4037804d0cc6 0x20644c4403d8176 0x1954332822b0352 0x25741ed83ed0a72) (w 0x197402686630e76 0x8e01e865b0046 0x15e079842110a1 0x195402fc1f70859)) (q (w 0x15c32e83f707f6 0xf432d866b0cb2 0x197c01183e70cbe 0x17a037c65f0f16) (w 0x79432e405f87ce 0x164334842905e6 0x195433288408177 0xc6c18e80bb0046))) (q (q (w 0x196c32e82f3085a 0x197c0268663007a 0x197c03781e500de 0x13433180590cd2) (w 0xf40118600807b 0xf61a8811c8047 0x1e52026c3150991 0x33c3d5405985ca)) (q (w 0x644345406f87d6 0x32628480228177 0xae2069c3f10e31 0xbf421640eb8516) (w 0x1c0c1f38744820b 0x126c14688b88243 0x516237882a827f 0x3b44f7823b0571)))) (q (q (q (w 0xe9c069416b81ea 0x1ae41bd86aa81a7 0x25740d581e28303 0x62e1e8811c8307) (w 0x1d2406880c70b31 0x7f424b4191918a 0x124c445820d12ce 0x255c011419f887a)) (q (w 0x8020d3c12d001a 0x69c3f5823901d2 0x14cc3bd8459007e 0x10f4473851f09e2) (w 0xe8409141a78926 0x124c3d181a70c3a 0x1a52091c00d0046 0x1a94324825b0e66))) (q (q (w 0x6be1e48154834f 0x75c1aa8909072a 0x69c0da89ef0f4e 0x6643d18037023e) (w 0x11640a98125007e 0x48c20984f10ef6 0x34011851f0762 0x124c21e88e709b6)) (q (w 0x48e4b9896c823f 0x1e9c0eb83551211 0x69e249843d036a 0xe5a0cfc19f0825) (w 0x13fc2a641b183f6 0x1cc3b78022839b 0x341d5864b0d2e 0x257436641d98752)))))) (q (q (q (q (q (w 0x7c6446802283cb 0x7c432387330d25 0x23ac26681e5075a 0x10f41d8800d0046) (w 0x221439641e583b2 0x79412085650d4e 0x766006802303b2 0x69c4f781af0d05)) (q (w 0x135c3bd8459007e 0xec4249851f0332 0x1cfc432403f887a 0x54c0d184d503aa) (w 0x222c00685ab007e 0x1594312843d0926 0x54a01fc51f03b2 0x54e006843d0eaa))) (q (q (w 0x1a9c12d87330d2d 0x135c3bd82411206 0x1ad429c864b02a6 0x10f41d886cd007e) (w 0x159400680230926 0xfe0cf811f0a3e 0x1464321838f0245 0x59c10681ff040a)) (q (w 0x1a4a08fc4a103c2 0x3ec09b412384f2 0x54e0e681de81f7 0x73c10580ef1019) (w 0xa041e889608333 0x16fa0bbc177033f 0x31c07b816905e2 0x6be44f8022834f)))) (q (q (q (w 0xfc0e6c8090d85 0x1fec28588f683b3 0x1f7435384350d2e 0x79610681670932) (w 0x1a9c0ed888501f1 0x38410686971356 0x7c60ec864b12da 0xa7c4b9850b023d)) (q (w 0x1b0c0f2896d03e2 0x7660ec864b007e 0x7960bf89510fdd 0x1a9c3e981d10d2d) (w 0x12640708793019e 0x8c10581e50c96 0x171c35341d183b2 0x8c0e887b683cb))) (q (q (w 0x48c35241d183b2 0x7462b281d08247 0x6c20ecc48d0c11 0x1b220d8c1d102c6) (w 0x1cc246877510fe 0x3fc06380d103e3 0x1e44139829683ef 0x6d4436823a83fb)) (q (w 0x8342de84990c86 0x86e12c82a6842f 0x5be24c816f09f9 0x74211ac7a3035d) (w 0x146410b42438efe 0x1d0437e42178886 0x1cc409980f30ee2 0x8340d880230c8a))))) (q (q (q (q (w 0x14843ee83a10416 0x1a6434a8693069a 0x6c61218499007e 0x31c068892b03e1) (w 0x1cc246813301fe 0x24bc3dd86fc83e3 0xe841a680f30ee2 0x8c0f886a90a42)) (q (w 0x90c01f8461113e 0x1f242dd424b83a2 0x744125864701e6 0x6ba125c1b10486) (w 0x92c35b864903e2 0x6c40e8803f08c2 0x48c290811e8363 0x187410b411f807e))) (q (q (w 0x8340b3811f0fba 0x47e0d882430932 0x47e08f87e303a1 0x8d42f1817f0c91) (w 0xff435280e901de 0x26ac0e8803f0f16 0x1a92074c11f0416 0x1e2c1fe87df046a)) (q (w 0x74401f80e912da 0x47c10589ab0ac2 0x3a608f820b0ff6 0x31c2ba806500c5) (w 0x10c09b40ef81a2 0x66c07780ff01f2 0x19c435488730456 0x1df429c86a50d5a)))) (q (q (q (w 0x86c11e40ef8a72 0x239c0da861309ea 0x1dc41cc8517083e 0x1fc412180f30e16) (w 0xdf41d2828d080a 0x74424c803f01de 0x6c60748023023e 0x131420283f900fd)) (q (w 0xeac0e8837d051a 0x6d624c87d3041a 0x8c01f88630f61 0x12643e9820d01d2) (w 0x6d608f81b1036a 0x13f20b7c1d102de 0x7c60e881b50932 0x23411181b70345))) (q (q (w 0x302046c0b3044a 0x13dc00d808d078e 0x2361a883290676 0x109406083c71105) (w 0x1fc12e823906a2 0x7ec0fc816f041a 0x7c40b181270fa6 0x6c41d5849903a2)) (q (w 0xb040308847023e 0x55c11c889b011a 0x7e403f825d04aa 0x49c0b6816303f6) (w 0x3a401f816f03e2 0x6c43e9820d0756 0x7441fe811f0932 0x10140b5407f836a)))))))) (q (q (q (q (q (q (q (w 0x3bc1be870b027e 0x14bc473802309ea 0x142c28685230a42 0x126401f811f00fe) (w 0x5dc07f407f83a2 0x82c01181e10ca6 0x1b5424c85210a6a 0x33403f8561007e)) (q (w 0x148429a820b0046 0x148c3a3408d8932 0x1e8c04686b28183 0x1264060802303a2) (w 0x8d2046c56100fe 0x3a60e8803f0f86 0xdb41b5836704c5 0xdc0ed86ff0332))) (q (q (w 0x158403f80e90d66 0x4cc0fb40ef811a 0x1a8c03980ef0046 0x118407486b30756) (w 0x23401f86d50d1e 0x61a01fc56100fe 0x2342998499006e 0x1fc01f865302ce)) (q (w 0x5fc50b40e98ac2 0x3a43d18023039e 0x14cc01f865302ce 0x7442b0807f011a) (w 0x1fe1dc805e807f 0xdc2046c3f71365 0x3a6290834d0742 0x26ea077c0290ae9)))) (q (q (q (w 0x219208fc0170022 0x83c01141338832 0x55e12088ca827f 0xdc20b1c21d02a9) (w 0x14dc3b0416b935a 0x5be387802282db 0x1d741f085c513f1 0x19220bbc64f019e)) (q (w 0x66a0bfc64706f6 0x26f4382407180e2 0x66613882b3055e 0x8a0d8c5c70ca5) (w 0x74c01141b58f6e 0x3e40d380fc836f 0x74615682c8834f 0x26520e9c52505a9))) (q (q (w 0x7ac0c641e1819a 0x7cc011418d8312 0x7ce375802283e3 0x8a0fbc20b0045) (w 0x7b401141f583ea 0x37e0ed80de83db 0x8a0fcc4ef0045 0x37401140db81b6)) (q (w 0x7ae0f5802281bb 0x8a0fdc5230045 0x149c011420b8a52 0x51e0a38022841f) (w 0x8a104c2090045 0x52401141cf839e 0x5360a680228293 0x8420a8c1510045))))) (q (q (q (q (w 0x7a4011421183b6 0x85e378802283d3 0x8a10dc6ff0045 0x1c04011421d8f66) (w 0x8962d480228447 0x8a11ac7f30045 0x76c49242438ece 0x93630780228497)) (q (w 0x8a127c46b0045 0x1d44011425192aa 0x97e3a9802284b3 0x8a131c8930045) (w 0x24c401142658f36 0x9e6411802284e7 0x8a140c1db0ffd 0x283401141cb8396))) (q (q (w 0xa2e49e8022850b 0x8a0f3c1e70045 0x34011428d8626 0x2f60ed80bc801b) (w 0x8a148c1db0549 0x80c01142a1901e 0x2960ed80a48407 0x8a060c0c10045)) (q (w 0x76c3c142a5937e 0x8e0c6802283b7 0x63617f83030555 0x36606c896f03c5) (w 0xe741a6852502d5 0xa9e062899e82d7 0x21404d831f0add 0x4341de8100810b)))) (q (q (q (w 0x7242bf80850212 0x6fc0ef859b0b2e 0x2b42fd4085819a 0x26e39d81c107a2) (w 0x115a056c1a90895 0x42612b84d5094e 0x131c24387090ae9 0x1cc07f80d1018e)) (q (w 0x153417484d2821b 0x16742ed82af8a9e 0x14e4086812f0456 0x4be1108988821b) (w 0x886257814908b5 0x1fa123c2470eb9 0x192c03fc42907f6 0x1843b742b38c92))) (q (q (w 0xafe253825b057e 0x18cc14e846f134d 0x10cc08842c1857e 0xcc00d823a8223) (w 0x216c21e89a7122e 0x2cc05881108067 0x236c42d823b1286 0xfc4019829d062a)) (q (w 0xafc160860b07de 0xc405289288067 0xcc052c25b00fa 0xce25382c10c16) (w 0x21441e1814507e5 0xc25380a50502 0x2142052c033068a 0x116a058c0030162)))))) (q (q (q (q (q (w 0x2c416b803b09ee 0x29416182ed0786 0x216c0198003068a 0xfca001c4a704b6) (w 0x145c03b81090c16 0xa4405e892903b6 0x96c29280030016 0x268c06f4003894e)) (q (w 0xdc41b9851706a2 0x129c12d85250006 0x8f419485c28007 0x216c1a8811f0496) (w 0x3aa005c4a704b6 0xfca019c0170652 0x8f415c8285066e 0x129c42d823b059a))) (q (q (w 0xee12d800303ce 0xce019833113ad 0x29613985170445 0x29412d80330075) (w 0x192a019c4a70006 0xc6421685ff127e 0xf4449480c307de 0x29416b89d70676)) (q (w 0xa140f3885b094e 0xcc1a7825b0006 0xb5c029805d0046 0x24a40f3885b014a) (w 0x129c0018033069e 0x24a406188f904b6 0x96c2538033069e 0xce18c852c8007)))) (q (q (q (w 0x78c44080c30315 0xd441a7811e8077 0x96c06688ca80a7 0x8240c740a5894e) (w 0xadc25380a50292 0x7042ff40b18006 0xe9c019864b0676 0x2c605880338006)) (q (w 0x1dc15e805d0045 0x47413180db0bd6 0xc1d384a704b6 0x88426680b11402) (w 0x522011c0a504b6 0x1cf4084814b0016 0x14940118517069e 0x13c103400b894e))) (q (q (w 0x68a011c2bd00a2 0x108c18b83c10132 0x424432404f89d2 0x13e2028c5110a82) (w 0x129c2af82d309aa 0x12fc3b9820680ef 0x13c028807709d6 0x96c2928061056a)) (q (w 0x3400183a7094e 0x27b2027c85b039e 0x14442da405180b6 0xa4c035855f04b2) (w 0x14414e88db09d2 0x260402782bd04e2 0x216c00681cf0d8a 0x2c4253825b0a4a))))) (q (q (q (q (w 0xe9c005839f0d6a 0x116a005c0a50006 0x2c027c4d7029a 0x2e12d84a7014a) (w 0x2c02dc3ab0acd 0x116a005c003074e 0xf141f9406b88da 0x266090800a80ef)) (q (w 0x16e00183a700b5 0x136c23185b70799 0xa2a052c4391096 0xfd4052845702da) (w 0x1214216842905fa 0x29600686490d72 0x222203bc0770515 0x1f3417e82e107ee))) (q (q (w 0xf4441e842d0852 0x149422080a51402 0x96c253836507a2 0x2ec1b5824f073e) (w 0x16c0058099053e 0x8a005c0030756 0x16e11f802380a2 0x9cc1a880230479)) (q (w 0x2c442d882d023a 0x73c12d84a70016 0x1e4c0f9400b8132 0x26400580c303d6) (w 0x29402d873c814b 0x73c00580db01ba 0x129c12d80b10132 0x1b2c1f3806a8017)))) (q (q (q (w 0xc1d383ab0016 0xca02dc4a704b6 0x1da019c05b0292 0x1a3203bc3a706ca) (w 0x7cc01181eb007a 0x54412d84a712ca 0xc1d5800b039e 0x16c019810900ee)) (q (w 0x13e201ec0030a4a 0x1f1c2af407786fe 0x14441d386cb0ace 0x26600580030756) (w 0x5c448280b91141 0x159c2ae84eb04a6 0x1a3403b81e90132 0x2c365802307ce))) (q (q (w 0x13c00183a70756 0x73c006815104b6 0xcc01e84510a22 0x216c253805b0292) (w 0x129c12d806a8007 0x4b4440400b87a2 0x2e00183d10016 0x13fc28b87a90a99)) (q (w 0x96c29281dd0076 0x8e0968003094e 0x116c26681530005 0x8c39e882d0186) (w 0xe005825b094e 0x2e10f80c50431 0x10941f386410565 0x8c2b1864a8047))))))) (q (q (q (q (q (q (w 0x6a44c44023868a 0x153c4ae82e90c82 0x153c1de80338a72 0x66c2ba85390042) (w 0x5fc001864d10e6 0x190432785570fb6 0x191413f853906fa 0x6a4147403b84ee)) (q (w 0x1904327854f12ba 0x100c01ec22b0a72 0xca035c8c100b7 0x155c01d8385068e) (w 0x8c329403380d6 0x193c46287b900e2 0x1e2c32587db0c82 0x1cec25d40238c8a))) (q (q (w 0xee08b832d07a2 0x14e4019803d0f21 0x192417c81bf0976 0xce01d85f3068a) (w 0x8ac03181010041 0xa9c038857f037e 0xedc20581170be6 0xd1432486410c9e)) (q (w 0xcfc0ef82848043 0xf6c2d284b90a0a 0x30c29c854f00e2 0x172c16d80d304aa) (w 0x2fc320864f0042 0xcdc1a286490066 0x8402d80228043 0x8625d83450c92)))) (q (q (q (w 0xe9c011805b0975 0x861a286490042 0x1e2a011c53903f9 0x14ec216805f05fa) (w 0xee1f380338a9e 0x86010864b0c82 0xf606a81570f2d 0x191c0bb83e10209)) (q (w 0x6c202dc76b0042 0x17e01086470ac6 0x191c02f805b0c95 0x100c18240218042) (w 0x2202dc2ff09ba 0x209c041404b8096 0x63c010405f8452 0x1ae0a4802080c7))) (q (q (w 0x82038c37b0ba9 0x12cc01040779002 0x2661f385508107 0x2052c41f0265) (w 0x3fc07c804303c2 0x16427d40b1819a 0x2c1644059899e 0x10a417083fb110e)) (q (w 0x10b42a7853b0aa2 0xb62059c3e70042 0x6ba05cc409081a 0xc0c38240bd8c76) (w 0x14e4115812f0f6a 0x6ac1dd85630bba 0x8bc2e488990892 0x173c21d84250482))))) (q (q (q (q (w 0x17542f4826f05b6 0xdf4202862d068a 0x159431c40bf8472 0x116205fc239017e) (w 0x1e8426680d383f2 0x158c2ee83eb0ef2 0x175405f8257094e 0x2fe3d3823f068a)) (q (w 0x9a4075c72311f5 0x83a080c0bf0472 0x98409585d5007a 0x158c11c85dd0202) (w 0x46c13889e2807b 0x8412082610172 0x1a3411c803d0952 0x2e605f85d10aca))) (q (q (w 0x24b41b0834304e9 0x169c15482fb019e 0x2e42ea826905b6 0x11ec254802100e6) (w 0x90411785c9007a 0xf605f85d1084a 0x2fc01e834504d9 0xa5c13b8022807b)) (q (w 0x8ac40c40238456 0x14e4439895d0046 0x27c01040238912 0x14841d488f10bd2) (w 0x17240118639007e 0x173c16d8241045e 0x178c12a82610ba2 0x18f2011c239007a)))) (q (q (q (w 0x8e401180b98ac6 0x17a413b811a8047 0x12a4248868d0042 0x119205fc241094a) (w 0x70400e81170816 0x8e4010873b07a2 0x8c13583a7066e 0x2140fc8264819f)) (q (w 0x45c115801d044e 0x65c3d3822f0b92 0x8c01e85e30342 0x251416c401d8472) (w 0xf4400e83a70816 0x9ac19b80cf0e76 0x158c2ee80230472 0x174405f80ea803b))) (q (q (w 0xf42f1823910b6 0x1c411c80b9003a 0x17aa00ec03d0bc6 0x8e2ea801d079e) (w 0x11ec31489fd0c59 0x8449c82a8807b 0x8fc23b82710236 0x8e409387a70482)) (q (w 0x840ec81ae80e3 0x10142e88071093a 0x742f585cf0482 0x168a042c239007a) (w 0x2e60e1859f080e 0x22640d5822f0b92 0x10ec4668853099e 0x17a412085d110ea)))))) (q (q (q (q (q (w 0x2fe00e85eb0b9e 0x66431e84170725 0xe7c18380b900be 0x133426780bf04aa) (w 0x226405e88530356 0xf404285e90876 0x8e4120822f0b92 0xd342e7801d0bd6)) (q (w 0x23c201ec0230bc6 0x8202fc5210742 0x17ac120805f017a 0xfc2f485cf003a) (w 0x178c01e86390046 0x17c010403d8472 0x21c4413883480bf 0x172405940858a72))) (q (q (w 0x17ac0b9803d045e 0x4a448540b3803a 0x233421840b9824e 0x12d42f485d10876) (w 0x3f40308189093a 0x133c04280b9011a 0x8bc2e485490352 0x8e409387a70482)) (q (w 0xf400e85eb0b9e 0x12da042c0b30042 0x158431c408d8756 0x11ec31e883f0c5a) (w 0x23604680208167 0x17a423f84810c32 0x2142e7803f0a42 0x8205cc2390046)))) (q (q (q (w 0x1a34316848b135e 0x21423d80b30172 0x17ac11c85cf007a 0x3ac11c403d803a) (w 0x1caa042c47b007a 0x14e42b840b3841a 0x742f585d507be 0x2e611f87a7007a)) (q (w 0x11641b180d5041d 0x17541ef8779099a 0x742f58241010a 0x8fc3d3803d08f6) (w 0x133406a80d2810b 0x17541ef86ef06c6 0x17ac1208a05083a 0x1e1c11f87a7003a))) (q (q (w 0x11ec042803d0882 0x158431e40bd8472 0x2f431c8085017f 0x49c05940858472) (w 0x2ce3d3803d0472 0x8bc2e4810d017d 0x174401f85e90882 0x8401e823910b6)) (q (w 0x7dc0f740b38166 0x8e401e851f0166 0x2cc05c80be8167 0x2ce01e8239094a) (w 0x1744042849100e1 0xf411c802310b6 0x262038c0b30d1a 0x21600e85eb099a))))) (q (q (q (q (w 0x7600e83e70bd5 0x149400e89eb0a9d 0x8c1a6803d0472 0x12a4010809f0bc6) (w 0x1c42f4808511f6 0x8c42d85d10482 0x8200ec239007a 0x6bc2f54023896a)) (q (w 0x1c620880a4807b 0x74a042c20b03dd 0x45c19640998596 0x2ce25e830a814b) (w 0x225205ac0b70169 0x9f402d40b788fa 0x2e624482de80b7 0x82022c43b0089))) (q (q (w 0x12a401040bd8286 0x33e24e8020817f 0x82069c20d0041 0x51c010407980f2) (w 0x406104802081d7 0x82082c1610041 0x1f4010410982ce 0x4360bd802080fb)) (q (w 0x82088c1650041 0x61c010411d827e 0x860c28020823f 0x202093c17302e1) (w 0x5cc108408182e6 0x4ae21088908253 0x25c1fa878b00e1 0x1c6166823d0476)))) (q (q (q (w 0x4be107806b08b9 0x1772099c10908ed 0x15942b085eb0fc6 0x20c08687dd0bc6) (w 0x8bc03f410d8d1a 0x174203fc5eb07ce 0x122c24785cf0006 0x4be05f812e827f)) (q (w 0xdcc06683d109b1 0xe740a1c01d01be 0x22342ea81210bd6 0x71c07d80b2828b) (w 0x77c0f181ab05d2 0x172411784d902a6 0xe9c2e881450bc6 0x17aa07dc0cd0286))) (q (q (w 0x67a07dc0fb0242 0xdec2f141438756 0x3ec2ea8145028f 0x158448985dc81f7) (w 0x4320a2c5650bd6 0x7fc0ce8217024e 0xb5c28e815502c6 0x7dc2b08085047a)) (q (w 0x8fc0a285d5039e 0x3ec34681fb007e 0x175412385d0821b 0x1f742e785eb074a) (w 0x47409785650a6a 0x7ec11f801d0106 0x1a3408685e301f6 0x1294092845c823b))))))))) (q (q (q (q (q (q (q (q (w 0x7ec11f801d00e2 0x4342f180fb0d1a 0x3ec2b2803c80e3 0x1a34038811d021a) (w 0xd143cc85d4807b 0x73c08088aa80e3 0x436038807301f6 0x173c21d817508cd)) (q (w 0x9c423d8023094e 0xe8c15d85e90586 0x4342e8817d066e 0x1c60388061003a) (w 0x17ac1f3822f0065 0x1c60a3803380e2 0x40409980850475 0x4fc23e85e9021b))) (q (q (w 0xf407d823f08f6 0x43208ec0710baa 0x1c42ea80fb047e 0xe0c2f3410d819e) (w 0x9dc21880b7068e 0x39c37d41258e3e 0x13cc3d682750592 0x40415588d3024a)) (q (w 0x9dc4648897065e 0x10ec07d85c9045e 0x178c08e810d0bd2 0x199a086c03d0066) (w 0x21411d807f074e 0x4342e880230202 0xcc2f180fb003a 0x1fa042c0710baa)))) (q (q (q (w 0x177401985e30ac6 0xd1c3ed842e80ff 0x16c02c85a51032 0x64c2cd85390876) (w 0x18437c8542821b 0xe9c34387f70476 0x126c03885d5003a 0xff414484de824b)) (q (w 0x17a448b81250bd6 0x21cc2ce85e7021a 0x172411785d10456 0xcc2f180fb047e) (w 0x166a086c539007a 0x8ac439869f01de 0x1943a480fd01c6 0x178c08e85c9045e))) (q (q (w 0x43403985390066 0x219a077c461010a 0x1c7c02d87ad1372 0x3bc2f4843b011e) (w 0x1fc08680730172 0xcc2f185c9045e 0x1fe2e78085007a 0xaac16e80730829)) (q (w 0x342f48277013e 0xc2e880730882 0x4bc03885d5027e 0x7411f80fb00fe) (w 0x7601e80330bc6 0x2c2019c20b03e9 0x72012c0cd004a 0x263c10287e10222))))) (q (q (q (q (w 0xe52038c52101a6 0x1c1203fc39b0562 0x98422d408589ba 0xd34505408f89aa) (w 0x30c23d88ca8163 0x2014009806b105a 0xb2c047809909aa 0xe9c1f88261059e)) (q (w 0x30c46540b988f6 0x13540358013105a 0xb3c04c408f811e 0x1b6c243808e8133) (w 0x11ec05c86a10132 0xfc413082cf0596 0x21a047c3a9074e 0x3142bb80b98b66))) (q (q (w 0x8f402080ff0196 0xd6c3dd837906a2 0x1a2c31c808f0882 0xe9c350807304ee) (w 0x149405886bf0db6 0x2241d483f104c2 0x10626a833507e2 0xea402081c10c05)) (q (w 0x4b43a0806a8083 0x2fc009845b105a 0x98416782cb09aa 0x4e04c804107e2) (w 0x10612681e70bd5 0xf2c28e836f008d 0x10fc0eb82870792 0xfe403f85eb11da)))) (q (q (q (w 0x189412e825513de 0x23b2023c34d01e2 0x99c3a7407f91c6 0x10602380408113) (w 0xf64b888fd0079 0x11e06e88cf0435 0xd3407880030081 0x1fe1a6807e8083)) (q (w 0x23e0eb80ed0401 0x68a04cc0030d2d 0x1ac12840b1820a 0xe24180838681df) (w 0x43617480b281f7 0x18a08ec1110409 0x1484046407980f2 0x1c1450388c0811b))) (q (q (w 0x120c04c41258f6a 0x2da04cc6c50e2a 0x4400e40b789a2 0xbba008c01b002e) (w 0x7c200bc1d701be 0x3d4101401b81d6 0x175a096c1010222 0xea097c13d0b06)) (q (w 0x4bc15741338ce2 0x19c43568024825f 0x4fe09788ee827b 0x51607f806100c5) (w 0x51e0ef81c501f1 0x138c084845f10c1 0x4240ff40cf819e 0x157a0a4c1cf0202)))))) (q (q (q (q (q (w 0x6e4093414b8376 0x81428d814e82a3 0x53e45580f30a2a 0x87a02ac05502a1) (w 0x343614151818a 0x556242848b0d8a 0x158c03781330d4d 0xa8c3b988908267)) (q (w 0x5400e415784e2 0x82007c019001e 0xbdc441401580c2 0xc2412f8259036e) (w 0x93449b8393087e 0x48404c40198006 0x10ec09f40218266 0x78414985f1045a))) (q (q (w 0x1b1434b87fd01a2 0xe5413880bb0242 0x154c29580f3012e 0xdf441d8133069a) (w 0x15e067813300ae 0x212c23a40218042 0x11ec01084e30212 0x37400d402180ae)) (q (w 0x4b40f980ed003a 0x8410581cf0202 0x6e09983450266 0x49a010c5250111) (w 0x81428a805d0296 0xd3407980971156 0x4cc00d852b0252 0x14ac00d8129029e)))) (q (q (q (w 0xe7c426801880af 0x66007820b069a 0x6400d89410075 0xea00cc0570266) (w 0xb40bc405d8cda 0x8b408d804902b6 0x206c05381570012 0x6f43a489a101fa)) (q (w 0x1b1c1a6835b0aa6 0x4cc03981550cf2 0x641be801b00ae 0x1a5c1cf80408037) (w 0x4cc02b80190036 0x641a281328033 0x75405840198842 0x6e1008205034a))) (q (q (w 0xb6008843f0169 0x6e007801b0335 0x3c0d181d50401 0x22620f814080af) (w 0xb204cc249025d 0x1fc497860704aa 0x1484148828101be 0x3a41d085a1121e)) (q (w 0xfac393803f069a 0x1ac2016c3e707a2 0xf9c36583eb068a 0x10340b5402d805a) (w 0x2ac085407f8812 0x1a2c016837d0012 0x3e407f804300da 0x2142021c6a1019a))))) (q (q (q (q (w 0x1ac2055c0f30f92 0x33401680ab0e96 0x81a021c6cb0086 0x13404b851b00aa) (w 0x15600781a2809b 0xf2055c00f04bd 0x1e9c3fb400f801e 0x8c00e807d00c6)) (q (w 0xf63d086b08047 0xb401e83450085 0x3cc0268114807b 0x1de06980768087) (w 0x103403f83f10021 0x1fe3d186b280fb 0x1fa058c73b0d99 0x17e02f807f8e76))) (q (q (w 0x17c058c5650161 0x1f5c016873a80bf 0x17e016803d00be 0x1bf205ac3450d89) (w 0x1e8c35540bb925e 0xf42b0805e819f 0x3a6046807e80bf 0x2c2085c7a10e4d)) (q (w 0x49c10340b181d2 0x37c00b87e10ab6 0x4444187430062 0x3cc45b85bb0ee2) (w 0xfc001843f0a42 0xd341d284b101e2 0x1fc21280b1002f 0x5e1a280168063)))) (q (q (q (w 0x42a03fc7a10d4d 0xb40588031002e 0xf42b0803d00be 0x4e0098294802f) (w 0xb240b489c301fd 0xf9448083fb110e 0xc609086ca805b 0xc7416489c30e91)) (q (w 0xff4462842b0f5a 0x6ac04c403d855a 0x54c396843503c6 0x15d44ca819a80bf) (w 0x1b7c34580cd054e 0x1a843b7806d00ce 0xc440a80170d7e 0x39c01383608063))) (q (q (w 0xd0406a856b01f2 0x9e3d083e90592 0x1ac400181370da5 0xc436f868b111a) (w 0x1afc06680f901ca 0x1a42ba4031802e 0x2664b5838a80d3 0x1de1d780770245)) (q (w 0x1ad2058c0cf0d89 0x5c01881210aca 0x74206bc0d7019f 0x31c04c40df9386) (w 0x35402f409981a2 0x145400f807080bf 0x31e00d82010aea 0xf8c0d380e101c6))))))) (q (q (q (q (q (q (w 0xff40d683d7118a 0xfc34086d70d8a 0xd403140d581a6 0x1c41bc8055017a) (w 0x145428d81d5020a 0x1bd40708201040a 0x6b41e881470186 0x35429080d30106)) (q (w 0xd606780310aca 0x1b405ec5750035 0x34405e40d581fe 0x38407180e501aa) (w 0xd433c86c7136e 0xc406980cf0aca 0xd402f8076806b 0xc42b28017053e))) (q (q (w 0x23405840178a72 0x3e201ac03f0d36 0x6b41f183d70132 0x1de34e805f87fa) (w 0x38407180e5018d 0x23434e866d00ee 0x159400b803501a6 0x7203bc0cf0062)) (q (w 0x8042ba81d7003e 0x38c072811d0036 0x1ab4338805f01c2 0x33c06987a300ee) (w 0xc42b28017006a 0xf6402d80268037 0x1a5c04686a700fe 0xd400d86790d8e)))) (q (q (q (w 0x33c0188565002e 0x1e437d8604802f 0x80428a80710037 0x1a8c01b80d30106) (w 0x1b343d186b3011a 0xc42b080170aca 0x1e8c01b801a803f 0x6c4cb801e8037)) (q (w 0x1e8c359808d0d46 0x159406980170d9a 0x6e01880830ac2 0x37c3d180370289) (w 0x394016842907c6 0x1a8c480801b01c6 0x1b8c3d186b3011a 0x34c00b868f0d9a))) (q (q (w 0xc404185610aca 0xc36a4017819e 0x1ccc00b401b8d46 0xc40486ce803f) (w 0x5c01f801f0d36 0x130c01e40278062 0x5a016c3fd1236 0x27a01ac0cf0322)) (q (w 0xf600b80cf0462 0xf401a85650d8d 0x33c0188017005a 0x4ec00b402d804e) (w 0x246c2618035819e 0x1a5a01ec0cf07fa 0x1c6001805f8aca 0x1c603885650d85))))) (q (q (q (q (w 0x5c240814300bd 0xf4013802d00e2 0x1ab401a40278062 0x9e2e380270ce2) (w 0x1b72016c0e70171 0x67a01ac03f0ac2 0x1a8c00d83ab0902 0x7c01a80170d66)) (q (w 0xc42b08031004e 0x19c155401781ae 0x1b4000401f84f6 0x78a013c0ff00ce) (w 0x251a018c6f3122a 0x3dc01640359362 0x3f402582a8805b 0x12e0848962807b))) (q (q (w 0x1a0202fc83b0049 0x17a025c05f0096 0x5c14f804b1282 0x1ad400c86cc80db) (w 0x265441d802680e3 0x119c115815c804f 0x19c0138233046e 0x20ec24180ff132a)) (q (w 0xd143384027802e 0x9c03640778cea 0x9ec0228086804f 0x165c2d8857502d2) (w 0x914042832480f3 0x9ec00f82a9010e 0x7e2d885c10aea 0x1e624180790b35)))) (q (q (q (w 0x1a3a013c0cd004d 0x9c02f86750032 0x13040124027802e 0x21a03fc01704ee) (w 0x16142b485b100ce 0x60c27040678b02 0x1ef42c8815d0bce 0xd43978467077e)) (q (w 0xb140028237123a 0x9c13b84c100fe 0x1ccc00b806d0906 0x206424481fc804f) (w 0x8ac17485390166 0x3e201ac95d0e76 0x19e4012406d936a 0x1b4071806880ff))) (q (q (w 0x1aca034c0f901fe 0x2d4355406d8266 0x276c00040858d72 0x1d5a000c2c70802) (w 0x438d896b000a 0x72409c858908fa 0x78c2c980b30a06 0x20ec3de899503be)) (q (w 0x1cec4ae82e900b6 0x2da000c0cd002e 0x944e88233058a 0x20ec06687bd132a) (w 0x60258001002e 0x1cb40f184470061 0x3644ca883b02a6 0xc603b805e800b)))))) (q (q (q (q (q (w 0x60668001000a 0x48400086c700fd 0x161a286948003 0x732018c88d0061) (w 0x1a9a025c0030242 0x4090804b111a 0x48434b404b8062 0xc601380310096)) (q (w 0x5c48c80030cf9 0x4c200bc83b004a 0x4f2012c323132a 0x9200bc01706f6) (w 0x33400b866d0d3a 0x601380010062 0x1ada00bc37b0d4d 0xb2012c6950912))) (q (q (w 0x1d2413b80fd0056 0x462013c073013e 0x28240408039013a 0x25c021804d00a2) (w 0x3cc1a682670112 0x82015c001039e 0xdb4027402181ba 0x1cc13c402d80ae)) (q (w 0x6dc06d81f08063 0x8600080208073 0x1f201cc0010071 0x10e1ce82e3015e) (w 0x2ca025c5850b99 0x1cec4ae83ed0352 0x13e0a88748809b 0x40888101023d)))) (q (q (q (w 0x40400a80fe80af 0x2fc02b40158002 0x83c01c801d00bf 0x1ac0e781010542) (w 0xc00240778002 0xc336803b0d2e 0xe7c1a28040800b 0x19c2e640418002)) (q (w 0x214004887f04f6 0x3f4053803b1036 0xa7c4a080730e92 0x3d400e40098002) (w 0xe74021802101da 0x110400480048043 0x403b800d06b6 0x1cec086895c800b))) (q (q (w 0x10e001805c8013 0x206c4e985630035 0xc336869d0d2e 0x1dc02180650882) (w 0x57c025401b800a 0x38c2c7881b0cf6 0x1d2403280fd004e 0x9e000892300e6)) (q (w 0x13c1f2883d110d 0x12e49183e70f16 0x110400280270035 0x2012002c07706b6) (w 0x3403b80050006 0x17c34640058002 0x1ac08080390542 0x400281cf041e))))) (q (q (q (q (w 0x1afc010858c8037 0xac4354027800a 0x2ac0938633032a 0x218409580510536) (w 0x34001820f01e6 0x1b9c0008021039e 0x1435f801b004e 0xb2400585be801b)) (q (w 0x1b7c34583e51202 0x1a84006801b055a 0x18d2005c0050006 0x45c0898357020e) (w 0x202006c05512d2 0x28c14c8053124e 0xbc0d98091012a 0x24c006814d0066))) (q (q (w 0x73c001820f0026 0x408b833d000a 0x180c07e80e1108e 0x1a8400d80730382) (w 0x1400586cb0006 0xf942d284c6800b 0x2e29c83ff1202 0x1ac01c80570039)) (q (w 0x7dc0e782a1041e 0x1a52006c001000a 0x2a009c0010062 0x2e1fe891b0986) (w 0x86c4cb87d90059 0x10c0058037042e 0x304006801306b6 0xc2b084a50fba)))) (q (q (q (w 0x140fb81cf0542 0xc434d400b8002 0x7dc001803f0016 0x400284a5001a) (w 0x15944a881b48007 0x140fb81cf0542 0x72001c0010006 0x7c2002c07500f6)) (q (w 0x40f9400b8002 0x4e00081ec801b 0x37200dc00101b5 0x40fd40218002) (w 0xae000820a804f 0x6d2016c001039d 0x410d402f8002 0xce000821c8063))) (q (q (w 0x165201cc0010191 0x442140438002 0x14600081ae809f 0x5ba029c0010449) (w 0x411a40578002 0x19e000824280bf 0xa3203ac0010395 0x415240778002)) (q (w 0x1f600081f680f7 0x3aa035c00100d5 0x4080407f8002 0x21600080ee8103) (w 0x11a043c0010259 0x40aa40478002 0x600081488113 0x1b2046c5c70d61)))))))) (q (q (q (q (q (q (w 0xe001809180de 0x3fc03080bf00c5 0x20404280c300d6 0x11040de800880c3) (w 0x8dc23340098456 0x244434b40638466 0xc004806080d7 0x263ec81268007)) (q (w 0xac03b80570039 0x6c010801c80af 0x144040800c8037 0x2a030c00301e6) (w 0x216015802100fe 0x18603086750075 0x21c042808f0039 0x1e42043c02d0102))) (q (q (w 0x1cec4ae80938c4e 0x16740e0881b003e 0x14e4115818d0b36 0x1cc07e81bd014e) (w 0x1a5c24480870e92 0x1b2c35a86790082 0x20ec03086c30d4e 0x4a00fc06f0006)) (q (w 0x1dc00e802100fe 0x20c3ee81e48027 0x1cd400f86b501a6 0xb4023800e8043) (w 0x82007c3a10a56 0x11e001804180a2 0x9e01383a50fc9 0x3c013806b0d4d)))) (q (q (q (w 0x11c010807d011e 0x10435a400f803e 0x1efa007c003001e 0x3a00fc0810222) (w 0x14c00d40218fc6 0x2144a8800c804f 0x840168081001b 0x141c1a3866e8083)) (q (w 0x11e2ba8043026a 0x38c1a480a901f1 0x19e421d805b008e 0x165c2cd80650112) (w 0x1b1c361853910e6 0xc00780210456 0x3ec0398282808f 0x38c1a4871701fa))) (q (q (w 0x16e4023821f00ca 0x8ac020859b0b2e 0x1b1c33c86c310e6 0xc00780210a72) (w 0xb4010800c8083 0x384017400d80fa 0x230c34b807301fa 0x104365807d001a)) (q (w 0x8400780170042 0x3e115804c801b 0x26a00bc08100bd 0x86037800d068a) (w 0x1cec4ae80790125 0x1d240c6881b018a 0xd14349867100e6 0x21cc006822b0b3a))))) (q (q (q (q (w 0x1bc41d800f0a72 0x5a010c0170042 0x5e00780210916 0xf4403a801f0039) (w 0x1a9439d83a7010a 0xb4006808100de 0x1424d87428043 0x1d420580110d72)) (q (w 0xe9c08b80a5024a 0x17f41e883ed07b6 0x1bc0e0873b0d4a 0x3c11588730042) (w 0x5c29c86bb0cea 0x1ae2010c00d066e 0x8423e848b0002 0x1cea010c017001e))) (q (q (w 0x1ae402c812507b6 0x8ac35d86750002 0x2572017c53910e6 0x19ec024803d0f12) (w 0x3f42cd80cb018a 0x21cc01780730e92 0x8401286950456 0x1aec33a800f0a72)) (q (w 0x23200bc003002e 0x342b2800d068a 0x159435f4021802e 0x5e010800d002e) (w 0x167c33d80690385 0x8ac05685930b36 0x141a010c00f002e 0x165c1a387db0086)))) (q (q (q (w 0x57403140259032 0x10ec022883b0042 0x3c115853910e6 0xe9c03a801c8043) (w 0xd41e8869b003e 0x8436b86810e76 0x340168001010a 0x3c00b853910e6)) (q (w 0x1d400f80228043 0x26641d3873b07a2 0xc00680210002 0x16401281248043) (w 0x8ac0c0843b08fa 0x8435686710002 0xdec1be853910e6 0x86040800f002e))) (q (q (w 0x74019810300cd 0x21401580130036 0xb40428965003e 0x8404680210102) (w 0x1c02789488027 0x19440d883b13a6 0x5c007853910e6 0x1e00685650026)) (q (w 0x14c0ff800900ad 0x2603e802d007e 0x1f82006c3fb0f15 0x3e00d801d0072) (w 0x30c00d81110029 0x20401680370016 0x2e003802b06b6 0x7fa007c02b001d)))))) (q (q (q (q (w 0x2c007c00f0222 0xb4230843f010a 0x1c04880030102 0xb4042800e8017) (w 0x10fc36e81330102 0x2c0008003000e 0x2e01380308003 0x3e003868f0075)) (q (w 0x43c3f3808b00a9 0x251421b80050022 0x1c9420583d100ea 0x181411681170426) (w 0xe9c37181bd0382 0x400386a3066e 0x16003800f0d9a 0x8b2007c5610d95))) (q (q (w 0x1a140de83e70e4a 0x4600080070076 0x25ac4a888770c2d 0x141c19f834900f6) (w 0x133442286c50876 0x56c1e883db07da 0x8b429e82150e4a 0x206c0e085ff0676)) (q (w 0x1b0c3638071037a 0x1c01680050022 0x16fa008c0030002 0x24041f3800d10aa) (w 0x1b7c071800d843e 0x158402886d30d16 0x32009c0030002 0x1b7c00980f9018a)))) (q (q (q (w 0x158402886d30d16 0x4400280030002 0x360028011001e 0x36006805d0d2d) (w 0x1b400685630009 0x12c0284005800e 0x1b9a006c0030002 0x1b34003800d0016)) (q (w 0x2e0038005006e 0x3646489010861 0x28407389010591 0x3f44a08051055a) (w 0x18443a4802900e6 0x3e0018001053e 0x1c9408d83810889 0x1b0c0388a0302b6))) (q (w 0x20ec116804f001e 0x81c0ac8179037a 0x30c07e80e1014e 0x6430883b30e92) (w 0x1cc005829f0a56 0x1c000802d000a 0xf8006 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,40),(1,229),(2,688200),(3,127),(4,16711852073),(5,139653010858068),(6,20937450559257381857691393174348046402),(7,123159597490260),(13,14295408774),(21,2007253),(22,179),(39,58277539184658),(40,125350835830825),(54,14228111444),(55,85),(87,1013430327178879126),(93,40546078800636713760167099021177045140),(141,544975691784421417),(173,884795),(278,69276346564652),(342,53332153065545),(546,4021845122763840700453),(914,753723),(994,17114710235),(996,1826913),(1060,140204511650014),(1089,73752740119740881854677140),(1260,15503605895)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2744146 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (w 0x1a2c36d843b0019 0x4369848d055a 0x2122006c003000e 0x6c44185130f92) (w 0x3427189d90f8a 0xb4015829f0766 0xc000805106fa 0x1b2a006c0010012)) (q (w 0x14007800d0012 0x1c03680010016 0xe7405780ba8013 0x2e001802b069a) (w 0x111422383810235 0x1c94103815902f2 0x2c360822d02b6 0x6f407080a7009e))) (q (w 0xa7c07f80c301fa 0x1b5424686e300e6 0xc0038001005a 0x42b286e68003) (w 0x1c00480050d66 0x3780090ac6 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h14 h15 h28 h32 h44 h58 h59 h62 h64 h76 h78 h79 h91 h120 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u32 (R u14 (R u12 Z789 12) 14) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u30 := (R u62 (R u32 (R u14 Z1516 14) 32) 62)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u31 := (R (R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64) u160 160)
  have u24 := (R (R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64) u160 160)
  have u23 := (R u31 (R u24 (R u21 Z1131 21) 24) 31)
  have u88 := (R u24 Z1182 24)
  have u95 := (R u31 Z1553 31)
  have good : Claims4 f s2744146 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R u91 Z1390 91) u95 95) u123 123),Z2394,Z3913⟩,⟨(R Z191 u76 76),Z1787,Z2651,Z4089⟩,⟨(R (R Z644 u5 5) u15 15),(R u37 Z1969 37),(R u57 Z2926 57),(R (R Z644 u5 5) u15 15)⟩,⟨Z1023,Z2185,Z3488,Z1023⟩⟩,⟨⟨(R u1 Z36 1),(R u85 Z1493 85),(R u79 Z2427 79),Z3998⟩,⟨(R Z404 u88 88),Z1822,Z2682,Z4111⟩,⟨(R u21 (R u1 Z847 1) 21),Z2029,(R u121 Z2975 121),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1069 85),Z2252,Z3557,(R u85 Z1069 85)⟩⟩,⟨⟨Z88,Z1712,Z2541,Z4020⟩,⟨Z455,Z1869,(R u37 (R u21 Z2719 21) 37),Z4132⟩,⟨Z920,(R u57 Z2067 57),(R u121 Z3143 121),Z920⟩,⟨(R u32 (R u24 Z1199 24) 32),(R u37 Z2291 37),Z3668,(R u32 (R u24 Z1199 24) 32)⟩⟩,⟨⟨Z141,Z1755,Z2594,Z4042⟩,⟨Z512,(R u37 Z1908 37),(R (R Z2830 u23 23) u56 56),Z4157⟩,⟨(R u91 Z967 91),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u128 (R u120 Z3295 120) 128),(R u91 Z967 91)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u14 Z2342 14),Z3821,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u91 Z1422 91),Z2409,Z3982⟩,⟨Z286,Z1797,Z2661,Z4093⟩,⟨(R (R (R (R u14 Z692 14) u16 16) u30 30) u142 142),(R u37 Z1974 37),(R u121 Z2931 121),(R (R (R (R u14 Z692 14) u16 16) u30 30) u142 142)⟩,⟨(R Z1038 u88 88),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3500,(R Z1038 u88 88)⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z4002⟩,⟨(R u1 Z414 1),(R (R Z1842 u44 44) u164 164),(R u120 Z2686 120),Z4116⟩,⟨(R u85 (R u65 Z873 65) 85),(R u120 Z2043 120),(R u121 Z2982 121),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u24 (R u21 Z1080 21) 24),Z2261,Z3613,(R u24 (R u21 Z1080 21) 24)⟩⟩,⟨⟨(R u1 Z102 1),Z1727,(R (R Z2562 u58 58) u178 178),Z4024⟩,⟨(R u12 Z463 12),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101),Z4136⟩,⟨Z924,(R u57 Z2080 57),(R u62 Z3166 62),Z924⟩,⟨(R u57 Z1245 57),(R u101 Z2316 101),Z3694,(R u57 Z1245 57)⟩⟩,⟨⟨(R u12 Z152 12),Z1760,(R (R Z2619 u59 59) u179 179),Z4047⟩,⟨(R u91 (R u79 Z550 79) 91),(R u37 Z1913 37),(R u120 Z2840 120),(R u91 (R u79 Z550 79) 91)⟩,⟨Z972,Z2154,Z3317,Z972⟩,⟨Z1325,(R u62 Z2346 62),Z3854,Z1325⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1446 u76 76) u96 96),(R u79 Z2415 79),Z3990⟩,⟨(R u79 Z331 79),Z1801,(R u120 Z2674 120),Z4102⟩,⟨(R u79 Z772 79),(R u101 Z1995 101),(R u121 Z2939 121),(R u79 Z772 79)⟩,⟨(R u21 Z1046 21),Z2214,Z3506,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z63 65),(R u37 (R u1 Z1666 1) 37),(R u128 Z2475 128),Z4006⟩,⟨(R u65 Z434 65),Z1846,(R u120 Z2690 120),Z4121⟩,⟨Z897,(R u120 Z2049 120),(R u128 Z3091 128),Z897⟩,⟨(R u85 Z1109 85),(R Z2272 u76 76),Z3639,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1735,Z2574,Z4029⟩,⟨(R u12 Z473 12),(R u101 Z1892 101),(R u62 Z2771 62),Z4143⟩,⟨Z929,(R u121 Z2100 121),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),Z929⟩,⟨(R u121 Z1268 121),Z2329,Z3756,(R u121 Z1268 121)⟩⟩,⟨⟨(R u12 Z159 12),Z1765,Z2639,Z4081⟩,⟨(R u79 Z556 79),(R u101 Z1937 101),(R u128 (R u120 Z2887 120) 128),(R u79 Z556 79)⟩,⟨Z985,Z2164,Z3322,Z985⟩,⟨Z1337,Z2366,Z3899,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u31 (R u21 Z1462 21) 31),(R u79 Z2421 79),Z3994⟩,⟨(R u79 Z346 79),Z1813,(R u120 Z2678 120),Z4106⟩,⟨(R (R (R Z829 u76 76) u78 78) u96 96),Z2011,(R u121 Z2943 121),(R (R (R Z829 u76 76) u78 78) u96 96)⟩,⟨(R u85 Z1062 85),(R Z2221 u123 123),Z3522,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u101 (R u65 Z1692 65) 101),Z2488,Z4012⟩,⟨(R u65 Z443 65),Z1865,Z2697,Z4126⟩,⟨Z903,Z2055,(R u62 (R u57 Z3106 57) 62),Z903⟩,⟨(R u85 Z1167 85),(R u37 Z2278 37),Z3649,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1751,Z2589,Z4038⟩,⟨Z479,(R u101 (R Z1904 u69 69) 101),(R Z2804 u126 126),Z4149⟩,⟨Z936,Z2112,(R (R (R Z3232 u59 59) u64 64) u191 191),Z936⟩,⟨(R u121 Z1280 121),(R u62 Z2335 62),Z3816,(R u121 Z1280 121)⟩⟩,⟨⟨Z179,Z1774,(R Z2645 u123 123),Z4085⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z1958,(R u120 (R Z2908 u88 88) 120),(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2168,Z3328,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u91 Z1369 91),Z2385,Z3905,(R u91 Z1369 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R u91 Z1391 91) u123 123),Z2399,Z3915⟩,⟨Z247,Z1788,Z2655,Z4090⟩,⟨(R u79 Z656 79),(R u37 Z1970 37),(R u57 Z2927 57),(R u79 Z656 79)⟩,⟨Z1024,Z2188,Z3491,Z1024⟩⟩,⟨⟨(R u1 Z37 1),(R Z1496 u95 95),(R u79 Z2428 79),Z3999⟩,⟨(R Z405 u88 88),Z1825,Z2683,Z4113⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z2034 u56 56),(R u121 Z2976 121),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2254,Z3559,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1723,Z2547,Z4021⟩,⟨Z459,Z1870,(R u37 (R u21 Z2720 21) 37),Z4133⟩,⟨Z921,(R u57 Z2070 57),(R u121 Z3144 121),Z921⟩,⟨(R (R u24 (R Z1205 u23 23) 24) u56 56),(R u101 Z2304 101),Z3670,(R (R u24 (R Z1205 u23 23) 24) u56 56)⟩⟩,⟨⟨(R u12 Z146 12),Z1756,(R (R Z2615 u59 59) u179 179),Z4043⟩,⟨(R u12 Z516 12),(R u37 Z1909 37),(R u120 Z2837 120),Z4160⟩,⟨Z969,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u128 (R u120 Z3298 120) 128),Z969⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u62 Z2343 62),Z3823,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u91 Z1424 91),(R u79 Z2412 79),Z3983⟩,⟨Z289,Z1798,Z2662,Z4097⟩,⟨(R (R (R (R u14 Z694 14) u16 16) u30 30) u142 142),(R Z1983 u167 167),(R u121 Z2932 121),(R (R (R (R u14 Z694 14) u16 16) u30 30) u142 142)⟩,⟨Z1039,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3501,Z1039⟩⟩,⟨⟨(R u1 Z44 1),(R u32 (R u31 Z1557 31) 32),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z4003⟩,⟨(R u1 Z417 1),(R (R Z1843 u44 44) u164 164),Z2687,Z4117⟩,⟨(R u85 (R u65 Z875 65) 85),(R u120 Z2045 120),Z3052,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1083 21),Z2263,Z3632,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1728,(R (R Z2563 u58 58) u178 178),Z4025⟩,⟨(R u14 (R u12 Z470 12) 14),(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101),Z4138⟩,⟨Z925,Z2086,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z925⟩,⟨(R u57 Z1254 57),(R u101 Z2317 101),Z3701,(R u57 Z1254 57)⟩⟩,⟨⟨(R u12 Z155 12),Z1761,(R (R Z2620 u59 59) u179 179),Z4049⟩,⟨(R u79 Z551 79),(R u101 Z1932 101),(R u120 Z2841 120),(R u79 Z551 79)⟩,⟨(R u91 Z979 91),Z2156,Z3318,(R u91 Z979 91)⟩,⟨Z1328,(R u62 (R u14 Z2348 14) 62),Z3866,Z1328⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1447,(R u79 Z2417 79),Z3991⟩,⟨(R u79 Z334 79),Z1808,Z2675,Z4103⟩,⟨(R (R u79 Z773 79) u95 95),(R u101 Z1996 101),(R u121 Z2940 121),(R (R u79 Z773 79) u95 95)⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u23 23),(R Z2217 u123 123),Z3517,(R (R u21 (R Z1059 u5 5) 21) u23 23)⟩⟩,⟨⟨(R u65 Z64 65),(R u37 (R u1 Z1672 1) 37),(R u128 Z2477 128),Z4007⟩,⟨(R u65 Z437 65),Z1847,(R u120 Z2691 120),Z4123⟩,⟨Z898,(R u120 Z2051 120),(R u128 Z3097 128),Z898⟩,⟨(R u85 Z1110 85),(R Z2274 u76 76),Z3641,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1737,Z2583,Z4033⟩,⟨(R u12 Z474 12),(R u101 Z1895 101),(R Z2776 u56 56),Z4145⟩,⟨Z930,(R u121 Z2102 121),Z3211,Z930⟩,⟨(R u121 Z1271 121),Z2330,Z3810,(R u121 Z1271 121)⟩⟩,⟨⟨(R u12 Z161 12),Z1770,(R Z2641 u123 123),Z4082⟩,⟨(R u91 (R u79 Z557 79) 91),(R u101 Z1938 101),(R u120 Z2888 120),(R u91 (R u79 Z557 79) 91)⟩,⟨Z989,Z2165,Z3323,Z989⟩,⟨Z1338,(R (R Z2379 u78 78) u126 126),Z3900,Z1338⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1481 85),(R u79 Z2424 79),Z3995⟩,⟨(R u24 Z365 24),Z1814,(R u120 Z2679 120),Z4107⟩,⟨Z830,Z2016,(R u121 Z2944 121),Z830⟩,⟨(R u85 Z1064 85),(R Z2222 u123 123),Z3524,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u101 (R u65 Z1698 65) 101),(R u57 Z2490 57),Z4015⟩,⟨(R u65 Z446 65),Z1866,Z2700,Z4127⟩,⟨Z904,(R u120 Z2056 120),(R u62 (R u57 Z3111 57) 62),Z904⟩,⟨(R u85 Z1168 85),(R u37 Z2281 37),Z3661,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1752,Z2590,Z4039⟩,⟨Z495,Z1905,Z2806,Z4151⟩,⟨Z946,Z2117,(R u128 Z3240 128),Z946⟩,⟨Z1288,(R u62 (R u14 Z2339 14) 62),Z3817,Z1288⟩⟩,⟨⟨Z180,Z1775,Z2647,Z4086⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u37 Z1959 37),(R u57 Z2923 57),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z1017,Z2169,Z3375,Z1017⟩,⟨(R u91 Z1375 91),Z2387,Z3907,(R u91 Z1375 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R u91 Z1392 91) u95 95) u123 123),(R Z2404 u15 15),Z3917⟩,⟨(R u14 Z258 14),Z1791,Z2656,Z4091⟩,⟨(R u79 Z657 79),(R u37 Z1971 37),(R u57 Z2928 57),(R u79 Z657 79)⟩,⟨(R Z1036 u88 88),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3495,(R Z1036 u88 88)⟩⟩,⟨⟨(R u1 Z38 1),(R (R (R Z1549 u78 78) u96 96) u126 126),Z2435,Z4000⟩,⟨Z406,Z1831,(R u120 Z2684 120),Z4114⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2035 u56 56),(R u121 Z2980 121),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1076,Z2257,Z3560,Z1076⟩⟩,⟨⟨(R u1 Z91 1),Z1724,Z2548,Z4022⟩,⟨(R u14 (R u12 Z460 12) 14),(R u37 Z1878 37),(R u101 (R u85 Z2736 85) 101),Z4134⟩,⟨Z922,(R u57 Z2074 57),(R u121 Z3150 121),Z922⟩,⟨Z1235,(R u101 Z2310 101),Z3689,Z1235⟩⟩,⟨⟨(R u12 Z149 12),Z1757,(R (R Z2616 u59 59) u179 179),Z4044⟩,⟨(R u12 Z521 12),(R u37 Z1910 37),(R u120 Z2838 120),Z4161⟩,⟨(R u91 Z970 91),Z2144,(R u128 (R u120 Z3307 120) 128),(R u91 Z970 91)⟩,⟨Z1316,(R u14 Z2344 14),Z3824,Z1316⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u91 Z1429 91),Z2413,Z3984⟩,⟨(R (R Z295 u69 69) u78 78),Z1799,Z2663,Z4098⟩,⟨(R (R (R (R u14 Z697 14) u16 16) u30 30) u142 142),(R u101 Z1985 101),(R u121 Z2933 121),(R (R (R (R u14 Z697 14) u16 16) u30 30) u142 142)⟩,⟨(R Z1040 u88 88),Z2201,Z3503,(R Z1040 u88 88)⟩⟩,⟨⟨(R u1 Z45 1),(R u31 (R (R (R Z1579 u15 15) u23 23) u27 27) 31),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z4004⟩,⟨(R u1 Z421 1),(R (R Z1844 u44 44) u164 164),Z2688,Z4118⟩,⟨Z883,Z2046,(R u128 Z3089 128),Z883⟩,⟨(R u85 Z1107 85),Z2266,Z3633,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1729,(R (R Z2565 u58 58) u178 178),Z4026⟩,⟨(R u14 (R u12 Z471 12) 14),(R u101 Z1890 101),Z2753,Z4140⟩,⟨Z927,(R u121 Z2093 121),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z927⟩,⟨(R Z1256 u27 27),(R u101 Z2320 101),Z3752,(R Z1256 u27 27)⟩⟩,⟨⟨(R u12 Z156 12),Z1762,Z2630,Z4079⟩,⟨(R u91 Z554 91),(R u101 Z1933 101),Z2850,(R u91 Z554 91)⟩,⟨(R u91 Z980 91),Z2158,Z3319,(R u91 Z980 91)⟩,⟨Z1335,(R u62 (R u14 Z2349 14) 62),Z3868,Z1335⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u31 (R u21 Z1458 21) 31),(R u79 Z2418 79),Z3992⟩,⟨(R u79 Z335 79),Z1809,Z2676,Z4104⟩,⟨(R (R u79 Z775 79) u95 95),(R u101 Z1997 101),(R u121 Z2941 121),(R (R u79 Z775 79) u95 95)⟩,⟨(R u85 Z1060 85),(R Z2219 u123 123),Z3519,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u37 (R u1 Z1677 1) 37),(R u128 Z2478 128),Z4008⟩,⟨(R u65 Z440 65),Z1853,(R u120 Z2692 120),Z4124⟩,⟨Z899,Z2052,(R Z3102 u123 123),Z899⟩,⟨(R u85 Z1111 85),(R Z2275 u76 76),Z3642,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1749,Z2586,Z4036⟩,⟨(R u12 Z475 12),(R u101 Z1896 101),(R u120 Z2791 120),Z4147⟩,⟨Z932,(R u121 Z2106 121),Z3225,Z932⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u62 Z2332 62),Z3811,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z174,Z1771,(R Z2642 u123 123),Z4083⟩,⟨(R u91 Z558 91),(R u101 Z1939 101),(R u128 (R u120 Z2893 120) 128),(R u91 Z558 91)⟩,⟨(R u24 Z995 24),Z2166,Z3325,(R u24 Z995 24)⟩,⟨Z1339,Z2382,Z3901,Z1339⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1482 85),Z2425,Z3996⟩,⟨(R Z402 u88 88),Z1817,(R u120 Z2680 120),Z4108⟩,⟨(R u21 (R u1 Z836 1) 21),Z2022,(R (R u121 Z2945 121) u123 123),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1066 85),Z2250,Z3525,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u101 (R u65 Z1703 65) 101),(R u121 Z2516 121),Z4016⟩,⟨(R u65 Z447 65),Z1867,(R u37 (R u21 Z2710 21) 37),Z4128⟩,⟨Z906,(R u120 Z2057 120),(R u62 (R u57 Z3112 57) 62),Z906⟩,⟨(R u32 (R u24 Z1193 24) 32),(R u37 Z2285 37),Z3663,(R u32 (R u24 Z1193 24) 32)⟩⟩,⟨⟨(R u65 Z130 65),Z1753,Z2591,Z4040⟩,⟨Z505,(R u37 Z1906 37),Z2823,Z4153⟩,⟨(R (R Z957 u23 23) u27 27),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u128 Z3245 128),(R (R Z957 u23 23) u27 27)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2340,Z3818,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨Z183,Z1782,Z2649,Z4087⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u37 Z1960 37),(R u57 Z2924 57),(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1018,Z2170,Z3427,Z1018⟩,⟨(R u91 Z1381 91),Z2388,Z3908,(R u91 Z1381 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R u91 Z1393 91) u95 95) u123 123),(R Z2408 u15 15),Z3981⟩,⟨(R Z270 u5 5),Z1796,Z2657,Z4092⟩,⟨(R u79 Z660 79),(R u37 Z1972 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u79 Z660 79)⟩,⟨(R Z1037 u88 88),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3496,(R Z1037 u88 88)⟩⟩,⟨⟨(R u1 Z39 1),(R (R (R Z1550 u78 78) u96 96) u126 126),Z2437,Z4001⟩,⟨(R u1 Z408 1),(R (R Z1839 u44 44) u164 164),(R u120 Z2685 120),Z4115⟩,⟨(R u85 (R u65 Z868 65) 85),Z2042,(R u121 Z2981 121),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u24 (R u21 Z1077 21) 24),Z2260,Z3610,(R u24 (R u21 Z1077 21) 24)⟩⟩,⟨⟨(R u1 Z92 1),Z1726,Z2560,Z4023⟩,⟨(R u12 Z462 12),(R u37 Z1882 37),(R u101 (R u85 Z2742 85) 101),Z4135⟩,⟨Z923,(R u57 Z2076 57),(R Z3155 u126 126),Z923⟩,⟨(R u57 Z1242 57),(R u101 Z2311 101),Z3690,(R u57 Z1242 57)⟩⟩,⟨⟨(R u12 Z150 12),Z1758,(R (R Z2618 u59 59) u179 179),Z4045⟩,⟨(R (R Z538 u15 15) u27 27),(R u37 Z1911 37),(R u120 Z2839 120),Z4166⟩,⟨(R u91 Z971 91),Z2147,(R u128 (R (R Z3313 u96 96) u126 126) 128),(R u91 Z971 91)⟩,⟨Z1322,(R u62 (R u14 Z2345 14) 62),Z3825,Z1322⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1435,Z2414,Z3989⟩,⟨(R (R Z298 u69 69) u78 78),Z1800,Z2667,Z4101⟩,⟨(R u79 Z759 79),(R u101 Z1986 101),(R u121 Z2934 121),(R u79 Z759 79)⟩,⟨(R Z1041 u88 88),Z2205,Z3505,(R Z1041 u88 88)⟩⟩,⟨⟨(R u65 Z62 65),Z1659,(R u128 Z2469 128),Z4005⟩,⟨(R Z429 u137 137),Z1845,Z2689,Z4119⟩,⟨Z894,Z2048,(R u128 Z3090 128),Z894⟩,⟨(R u85 Z1108 85),(R Z2271 u76 76),Z3635,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1734,(R (R Z2566 u58 58) u178 178),Z4028⟩,⟨(R u14 (R u12 Z472 12) 14),(R u101 Z1891 101),(R u62 Z2770 62),Z4141⟩,⟨Z928,(R u121 Z2096 121),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z928⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2325,Z3755,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R u12 Z158 12),Z1763,Z2636,Z4080⟩,⟨(R u91 (R u79 Z555 79) 91),(R u101 Z1936 101),Z2858,(R u91 (R u79 Z555 79) 91)⟩,⟨(R u91 Z982 91),Z2163,Z3321,(R u91 Z982 91)⟩,⟨Z1336,Z2356,Z3898,Z1336⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u31 (R u21 Z1461 21) 31),Z2420,Z3993⟩,⟨(R u79 Z343 79),Z1811,Z2677,Z4105⟩,⟨(R u79 Z812 79),Z2009,(R u121 Z2942 121),(R u79 Z812 79)⟩,⟨(R u85 Z1061 85),(R Z2220 u123 123),Z3521,(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z67 65),(R u37 (R u1 Z1678 1) 37),Z2483,Z4011⟩,⟨(R u65 Z441 65),Z1862,Z2693,Z4125⟩,⟨Z901,(R u120 Z2054 120),Z3105,Z901⟩,⟨(R Z1128 u88 88),Z2276,Z3645,(R Z1128 u88 88)⟩⟩,⟨⟨(R u65 Z127 65),Z1750,Z2588,Z4037⟩,⟨(R u14 Z478 14),(R u101 Z1898 101),(R u120 Z2792 120),Z4148⟩,⟨Z933,(R u121 Z2109 121),(R u31 Z3231 31),Z933⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u14 Z2333 14),Z3813,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨Z177,Z1773,(R Z2644 u123 123),Z4084⟩,⟨(R u12 Z567 12),Z1957,(R u128 (R u120 Z2899 120) 128),(R u12 Z567 12)⟩,⟨(R u24 Z1008 24),Z2167,Z3327,(R u24 Z1008 24)⟩,⟨Z1340,Z2383,Z3904,Z1340⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1490 85),(R u79 Z2426 79),Z3997⟩,⟨(R Z403 u88 88),Z1818,Z2681,Z4109⟩,⟨(R u21 (R u1 Z842 1) 21),Z2026,(R u121 Z2974 121),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1068 85),Z2251,Z3546,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u101 (R u65 Z1704 65) 101),Z2537,Z4017⟩,⟨(R u65 Z450 65),Z1868,(R u37 (R u21 Z2716 21) 37),Z4130⟩,⟨Z908,Z2064,(R u57 Z3117 57),Z908⟩,⟨(R u32 (R u24 Z1196 24) 32),(R u37 Z2287 37),Z3665,(R u32 (R u24 Z1196 24) 32)⟩⟩,⟨⟨Z139,Z1754,Z2593,Z4041⟩,⟨(R (R Z506 u76 76) u78 78),(R u37 Z1907 37),(R (R Z2829 u23 23) u56 56),Z4156⟩,⟨(R (R Z962 u23 23) u27 27),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3263 u95 95) u123 123),(R (R Z962 u23 23) u27 27)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u62 Z2341 62),Z3820,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R Z188 u76 76),Z1785,Z2650,Z4088⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u37 Z1961 37),(R u57 Z2925 57),(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1019,Z2181,Z3447,Z1019⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),Z2390,Z3909,(R (R (R u91 Z1389 91) u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
