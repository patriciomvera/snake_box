import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s2730338 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15301640259) (lf 57349) (lf 57349)) (lf 127005875314855) (lf 1679437) (lf 3187075)) (node (lf 92919001391241) (lf 16040468655) (lf 16644776088) (lf 3440961)) (node (lf 47832447000599) (lf 855785096552530070) (lf 130857387704486) (lf 3506553)) (node (lf 14966595739) (lf 17114325179) (lf 140753461969072) (lf 12080930868))) (node (node (node (lf 1089541) (lf 14362173526) (lf 1089541) (lf 1089541)) (lf 97318121824421) (lf 16040730831) (lf 3277079)) (node (lf 1187857) (lf 11879702673) (lf 8389402653) (lf 3490133)) (node (lf 14429642899) (lf 1116994424628740248) (lf 909419) (lf 3506559)) (node (lf 53328528744465) (lf 811075) (lf 3080313) (lf 1335403))) (node (node (node (lf 1105927) (lf 139653278580836) (lf 1105927) (lf 1105927)) (lf 1532077) (lf 14027432081) (lf 3162407)) (node (lf 14161207443) (lf 12550824083) (lf 140202699579599) (lf 3539297)) (node (lf 119307280490633) (lf 1548349) (lf 15906480301) (lf 92369177608216)) (node (lf 1859747) (lf 5839052807) (lf 17114816699) (lf 11275165736))) (node (node (lf 1122313) (lf 12684992677) (lf 1540282755446358038) (lf 3391797)) (node (lf 3556941829) (lf 846777897163456660) (lf 6778560549) (lf 3211631)) (node (lf 120407060603027) (lf 103915996946589) (lf 17114718383) (lf 92369446043676)) (node (lf 125905692565637) (lf 663561) (lf 1720444884831944766) (lf 139650057355316)))) (node (node (node (node (lf 548883) (lf 876611) (lf 548883) (lf 548883)) (lf 127005338427527) (lf 15906513101) (lf 3260675)) (node (lf 112710479126669) (lf 12819226767) (lf 14698569883) (lf 3375433)) (node (lf 10256777027746147745798) (lf 101717107974313) (lf 8121016421) (lf 3277179)) (node (lf 14966841487) (lf 17114325167) (lf 811091) (lf 1597475))) (node (node (node (lf 2483200005) (lf 15301640288) (lf 2483200005) (lf 2483200005)) (lf 101716168319113) (lf 13893165199) (lf 3424537)) (node (lf 114910844559501) (lf 11879653521) (lf 53332690034775) (lf 3424599)) (node (lf 14429905047) (lf 4228358203) (lf 1958123) (lf 92368640737296)) (node (lf 10805813401) (lf 1859779) (lf 140754200232120) (lf 16912449571))) (node (node (node (lf 4764917767) (lf 138553901154406) (lf 4764917767) (lf 4764917767)) (lf 1053944579064430754) (lf 679955) (lf 3375401)) (node (lf 1220629) (lf 1387141674136125476) (lf 6510338129) (lf 3342691)) (node (lf 119309428007049) (lf 68723570860085) (lf 139104127393965) (lf 13087473688)) (node (lf 55528894308389) (lf 127007486173319) (lf 8389615725) (lf 139649252048936))) (node (node (lf 13745036271621) (lf 15906349229) (lf 122610110881991) (lf 3359031)) (node (lf 99516339626131) (lf 34638307581975) (lf 125909249589412) (lf 3309935)) (node (lf 1286173) (lf 1135011022429913260) (lf 131407143362735) (lf 13087506460)) (node (lf 8412490009117514285188) (lf 647235) (lf 141304358756543) (lf 12214599734)))) (node (node (node (node (lf 1335429) (lf 16644595832) (lf 1335429) (lf 1335429)) (lf 8486322024707295297670) (lf 1062963875027648652) (lf 3416479)) (node (lf 918828891648401540) (lf 3288719401) (lf 6510305309) (lf 3162443)) (node (lf 118207768879251) (lf 136901614297257) (lf 8121016361) (lf 3416479)) (node (lf 999903581619568782) (lf 175926021685296) (lf 2056419) (lf 14362632278))) (node (node (node (lf 11074084997) (lf 16643981408) (lf 11074084997) (lf 11074084997)) (lf 828755251310133384) (lf 8781650092566125265038) (lf 3244315)) (node (lf 7674638256168252850316) (lf 3557187603) (lf 69825498701903) (lf 3211615)) (node (lf 13745439023113) (lf 12819341499) (lf 68726792429645) (lf 9664462864)) (node (lf 1335331) (lf 565253) (lf 8389615675) (lf 98967321215016))) (node (node (node (lf 11208302727) (lf 16912449643) (lf 11208302727) (lf 11208302727)) (lf 3288702989) (lf 14698569875) (lf 3244331)) (node (lf 3556941843) (lf 103916265447603) (lf 106993846205060452603936802) (lf 3211625)) (node (lf 7969822186296669536392) (lf 4094009373) (lf 69826438291503) (lf 126454038577176)) (node (lf 99517413531813) (lf 1035945575395639430) (lf 140754468946156) (lf 117659824472116))) (node (node (lf 1677860873) (lf 3288719399) (lf 999917878962176198) (lf 3522871)) (node (lf 99516339626117) (lf 1396149973036613654) (lf 7449927751) (lf 3391859)) (node (lf 103914386186381) (lf 8523341883) (lf 16040960177) (lf 126454307012636)) (node (lf 56628540153895) (lf 1679555) (lf 1153061708313116862) (lf 15772074038)))) (node (node (node (node (lf 1597575) (lf 17047249022) (lf 1597575) (lf 1597575)) (lf 26940786663433) (lf 6375989319) (lf 3383707)) (node (lf 11745222791) (lf 3288670225) (lf 1024097) (lf 3342667)) (node (lf 100615582834823) (lf 136901614280857) (lf 827433) (lf 3359103)) (node (lf 2214830105) (lf 1597507) (lf 1859763) (lf 15302156388))) (node (node (node (lf 11074183301) (lf 15301697636) (lf 11074183301) (lf 11074183301)) (lf 483373) (lf 6510223437) (lf 3244321)) (node (lf 1543675923) (lf 12550840499) (lf 12913288357932669026382) (lf 3408225)) (node (lf 1261025489527668744) (lf 16845889723) (lf 15906676941) (lf 139647641436176)) (node (lf 811043) (lf 125357547602052) (lf 17114833147) (lf 117659019165736))) (node (node (node (lf 11208417415) (lf 138555109113976) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 186922480205844) (lf 3178801)) (node (lf 29138736029701) (lf 846777897163571364) (lf 7315693667) (lf 3178861)) (node (lf 1270064576834265106) (lf 95509714816837451367415836) (lf 17114718439) (lf 138548666662936)) (node (lf 125906229469349) (lf 581641) (lf 140754468831420) (lf 12080472116))) (node (node (lf 92919001325703) (lf 7449468967) (lf 999917328870719638) (lf 3277117)) (node (lf 30238247673875) (lf 101717107859607) (lf 13208364209366475784230) (lf 3375481)) (node (lf 846764701413228684) (lf 69823216705591) (lf 17248919729) (lf 139648446742556)) (node (lf 100617059377319) (lf 1794255) (lf 17249067257) (lf 14362001475))))) (node (node (node (node (node (lf 155653) (lf 15302418532) (lf 155653) (lf 155653)) (lf 127004935774343) (lf 7315497029) (lf 3195139)) (node (lf 756688309476966532) (lf 12819226791) (lf 778331) (lf 3506497)) (node (lf 47832446984211) (lf 828762948696850582) (lf 127008761233574) (lf 3539321)) (node (lf 10805764239) (lf 12819292335) (lf 140753327751344) (lf 12214255651))) (node (node (node (lf 1409359877) (lf 136353804124246) (lf 1409359877) (lf 1409359877)) (lf 101716168335525) (lf 14027448463) (lf 3326231)) (node (lf 26940249612297) (lf 97318390276241) (lf 1024077) (lf 3539285)) (node (lf 118209782145171) (lf 1116994424628641944) (lf 876643) (lf 3539327)) (node (lf 6509830169) (lf 1614019) (lf 141303956054201) (lf 1925283))) (node (node (node (lf 1543577607) (lf 15435915366) (lf 1543577607) (lf 1543577607)) (lf 1925293) (lf 114912791199888) (lf 3211559)) (node (lf 12013756563) (lf 6863008549520194945170) (lf 14967038159) (lf 3195235)) (node (lf 119309428007061) (lf 4094124085) (lf 139104127590605) (lf 98966247473176)) (node (lf 1351717) (lf 56630687948871) (lf 16846119099) (lf 15771959336))) (node (node (lf 13745036271623) (lf 11611185293) (lf 1540278906820018198) (lf 3424565)) (node (lf 83417800140907063963435012) (lf 1499191) (lf 13134568224772871192612) (lf 3244399)) (node (lf 12550627475) (lf 139100905971885) (lf 16040714415) (lf 98966515908636)) (node (lf 125906229436549) (lf 1477224662940811272) (lf 1720444884026638398) (lf 12214362166)))) (node (node (node (node (lf 9518817198302440767492) (lf 1925187) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875298439) (lf 15906480325) (lf 3293443)) (node (lf 95118293049477) (lf 16040583343) (lf 1126021967331868826) (lf 3408201)) (node (lf 10256777044238822162438) (lf 101717107974297) (lf 843877) (lf 3342715)) (node (lf 855771900466610318) (lf 1144019321196298414) (lf 811059) (lf 1335363))) (node (node (node (lf 4630814725) (lf 15435874400) (lf 4630814725) (lf 4630814725)) (lf 6789194545579406164104) (lf 16040845519) (lf 3490073)) (node (lf 6493974569610265067656) (lf 1466419) (lf 69825498701915) (lf 3473751)) (node (lf 118209782145159) (lf 4094124083) (lf 1925347) (lf 98965710602256)) (node (lf 10805813393) (lf 1613893) (lf 16711876792) (lf 16912769148))) (node (node (node (lf 4765048839) (lf 139653412798566) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 5839151123) (lf 3506473)) (node (lf 15944596496403) (lf 1387141674136125460) (lf 6510338081) (lf 3391845)) (node (lf 6789122479188201341064) (lf 4094074925) (lf 9298226494919463764140) (lf 117657945423896)) (node (lf 55528894341157) (lf 127008023044231) (lf 8389615677) (lf 100067638165556))) (node (node (lf 22541666164741) (lf 15906218125) (lf 119311441649815) (lf 3408183)) (node (lf 86321931657349) (lf 1396149973036711974) (lf 1062975421309026468) (lf 3342703)) (node (lf 2214830101) (lf 1135011022429847708) (lf 140203773255855) (lf 117658213859356)) (node (lf 1368103) (lf 745539) (lf 1153061709118554334) (lf 125356540198966)))) (node (node (node (node (lf 1597573) (lf 16912449603) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 1695823) (lf 3449251)) (node (lf 9731956871) (lf 3288719377) (lf 1024091) (lf 3195211)) (node (lf 10268893319) (lf 136901614297241) (lf 843817) (lf 3441021)) (node (lf 999903581619536014) (lf 175926021685280) (lf 2056403) (lf 786467))) (node (node (node (lf 13221568645) (lf 16912449632) (lf 13221568645) (lf 13221568645)) (lf 828759099802173576) (lf 1712209) (lf 3490077)) (node (lf 7674638256168252850312) (lf 3959873587) (lf 69825364451415) (lf 3293535)) (node (lf 1261025489527685140) (lf 12685107355) (lf 68726792429613) (lf 15771762704)) (node (lf 303139) (lf 125907840311429) (lf 8523833435) (lf 100066832859176))) (node (node (node (lf 13355786375) (lf 16913358972) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 981902380672499858) (lf 3260715)) (node (lf 15944596496389) (lf 101716973740197) (lf 15504023779) (lf 3228009)) (node (lf 7969822190145161576584) (lf 8389107757) (lf 69826438094895) (lf 10201423896)) (node (lf 95119098552453) (lf 581701) (lf 1153060609606910140) (lf 12080382004))) (node (node (lf 2751668233) (lf 4228259887) (lf 999917878962176150) (lf 3359035)) (node (lf 702645114753925252) (lf 101717107957927) (lf 7449927719) (lf 3506547)) (node (lf 6936696433977169445004) (lf 4228309039) (lf 17248936145) (lf 10469859356)) (node (lf 56628540203047) (lf 1794253) (lf 1148555359906676926) (lf 136351656640566)))) (node (node (node (node (lf 1335443) (lf 14362083414) (lf 1335443) (lf 1335443)) (lf 3288670247) (lf 7449731143) (lf 3178773)) (node (lf 13892706439) (lf 11215841098488869093392) (lf 794653) (lf 3375445)) (node (lf 118207768879239) (lf 136901614182553) (lf 991273) (lf 3383707)) (node (lf 2214830097) (lf 565315) (lf 1728691) (lf 15435874339))) (node (node (node (lf 13221666949) (lf 15772450916) (lf 13221666949) (lf 13221666949)) (lf 483375) (lf 5436448785) (lf 3178789)) (node (lf 10134659219) (lf 12148170899) (lf 140202699612375) (lf 3440993)) (node (lf 119307817394327) (lf 12550824091) (lf 15906676909) (lf 85772107743256)) (node (lf 1351843) (lf 1630279) (lf 16980599003) (lf 11275075624))) (node (node (node (lf 13355901063) (lf 139654620758136) (lf 13355901063) (lf 13355901063)) (lf 11879686309) (lf 1761367) (lf 3211569)) (node (lf 1677893637) (lf 846777897163571348) (lf 6778806309) (lf 3244397)) (node (lf 10537361555) (lf 103916399665309) (lf 16040911055) (lf 139648178307096)) (node (lf 125905424130181) (lf 663621) (lf 2089087) (lf 15772057652))) (node (node (lf 84122371432581) (lf 7449600047) (lf 136903762043033) (lf 3309885)) (node (lf 47830433718291) (lf 105015642841255) (lf 127008828350631) (lf 3408249)) (node (lf 846763051944411276) (lf 69823216672815) (lf 140753462198480) (lf 11274616867)) (node (lf 96218610196615) (lf 1925327) (lf 17249050873) (lf 14362894422))))) (node (node (node (node (node (lf 155655) (lf 15435874371) (lf 155655) (lf 155655)) (lf 100617059360903) (lf 893005) (lf 3227907)) (node (lf 86321394720901) (lf 11745419407) (lf 1007707) (lf 3522881)) (node (lf 47832446984199) (lf 855785096552431766) (lf 130857387475110) (lf 3187075)) (node (lf 14966595727) (lf 140200551833775) (lf 1007699) (lf 12215148598))) (node (node (node (lf 2483101701) (lf 138552827412566) (lf 2483101701) (lf 2483101701)) (lf 92919941079177) (lf 14966972615) (lf 3375385)) (node (lf 114908697059469) (lf 11879686313) (lf 1024029) (lf 3359063)) (node (lf 12282159239) (lf 1116994424494424216) (lf 1007723) (lf 83572547584016)) (node (lf 6509830161) (lf 1630403) (lf 17181909208) (lf 16643981347))) (node (node (node (lf 2617319431) (lf 15772467302) (lf 2617319431) (lf 2617319431)) (lf 1532079) (lf 1728595) (lf 3227943)) (node (lf 14161240211) (lf 1482805) (lf 17114587351) (lf 3228003)) (node (lf 119307817394313) (lf 4094124061) (lf 139104127590573) (lf 100065759117336)) (node (lf 29140078370853) (lf 56630687883271) (lf 9372081034554964132026) (lf 136350717116456))) (node (node (lf 22541666164743) (lf 15906218149) (lf 1540282755446259734) (lf 3506485)) (node (lf 86321931657363) (lf 34638307680295) (lf 129757741859012) (lf 3260783)) (node (lf 14698111123) (lf 139100905971869) (lf 140203773452495) (lf 100066027552796)) (node (lf 6641602578041397330052) (lf 647245) (lf 141304358985967) (lf 13087719478)))) (node (node (node (node (lf 1106053) (lf 1597547) (lf 1106053) (lf 1106053)) (lf 6715398561535624495238) (lf 13758931085) (lf 3326211)) (node (lf 112710479093893) (lf 8781505959783715618958) (lf 794715) (lf 3457353)) (node (lf 10268893331) (lf 136901614297269) (lf 6913040425) (lf 3375485)) (node (lf 999887088542466190) (lf 4228358177) (lf 679987) (lf 1597603))) (node (node (node (lf 9463472261) (lf 876640) (lf 9463472261) (lf 9463472261)) (lf 828759099802173604) (lf 14966972559) (lf 3522841)) (node (lf 7674566190327676371080) (lf 3691421747) (lf 53332690001999) (lf 3490135)) (node (lf 1253401) (lf 8254890043) (lf 2056427) (lf 9664225296)) (node (lf 10805780625) (lf 630853) (lf 2056315) (lf 17046683683))) (node (node (node (lf 9597689991) (lf 16643981419) (lf 9597689991) (lf 9597689991)) (lf 3288703013) (lf 14698602707) (lf 3162411)) (node (lf 29138736029715) (lf 1387137825643986964) (lf 1585320401457250336) (lf 3359079)) (node (lf 7969714099905612644488) (lf 4094074909) (lf 1957999) (lf 10201333784)) (node (lf 55528894275589) (lf 963883583311200390) (lf 1711436586065690684) (lf 12080144436))) (node (node (lf 1677795333) (lf 8707709976289488437388) (lf 122609976631495) (lf 3424567)) (node (lf 99516339658901) (lf 1396149973036711958) (lf 129757741613220) (lf 3482023)) (node (lf 85835946946058649289785356) (lf 1564735) (lf 9372022478413690945710) (lf 10469769244)) (node (lf 30239724216359) (lf 12175328519692063703106) (lf 1153061709118554302) (lf 126456051843126)))) (node (node (node (node (lf 1204359) (lf 16913031292) (lf 1204359) (lf 1204359)) (lf 26940786663461) (lf 5436465223) (lf 3514795)) (node (lf 11745239183) (lf 3288703017) (lf 745501) (lf 3244363)) (node (lf 12282175639) (lf 101716973658265) (lf 991333) (lf 3506557)) (node (lf 999903581216882830) (lf 175926021586976) (lf 2056371) (lf 1335392))) (node (node (node (lf 11074117765) (lf 17046683744) (lf 11074117765) (lf 11074117765)) (lf 828759099802157192) (lf 6510223439) (lf 3178785)) (node (lf 7674638256168252833928) (lf 3691405331) (lf 69825364418639) (lf 3318163)) (node (lf 1261021641035644936) (lf 16845873339) (lf 13429720636300764741676) (lf 136349106503696)) (node (lf 319523) (lf 125358017388738) (lf 8523833403) (lf 11274838056))) (node (node (node (lf 11208351879) (lf 17046683755) (lf 11208351879) (lf 11208351879)) (lf 4094009381) (lf 679957) (lf 3309867)) (node (lf 29139004497941) (lf 103916265447589) (lf 8634112179769926238370) (lf 3309929)) (node (lf 7969822190145161560200) (lf 8389107741) (lf 13503516619794991923246) (lf 15771828248)) (node (lf 125905692598437) (lf 4765294601) (lf 140754468946108) (lf 125356405981236))) (node (node (lf 84122371432583) (lf 7449485359) (lf 972895731106496662) (lf 3391803)) (node (lf 810731505810817156) (lf 105015777091751) (lf 6912794663) (lf 3539315)) (node (lf 720662262378037388) (lf 8523341879) (lf 17248936113) (lf 136349911810076)) (node (lf 56628540137479) (lf 1925325) (lf 141304359002361) (lf 138550679928886)))) (node (node (node (node (lf 1597587) (lf 125358687682646) (lf 1597587) (lf 1597587)) (lf 3288670245) (lf 7449862223) (lf 3211543)) (node (lf 13892968591) (lf 97318524493969) (lf 8389402701) (lf 3391829)) (node (lf 118209782161559) (lf 833265998702641304) (lf 1621361843396968488) (lf 3408255)) (node (lf 6509830173) (lf 581699) (lf 137454121795762) (lf 15436374118))) (node (node (node (lf 13221798021) (lf 136354743648356) (lf 13221798021) (lf 13221798021)) (lf 10994736881380318609442) (lf 6510223377) (lf 3227941)) (node (lf 10403094675) (lf 12550856883) (lf 14967070935) (lf 3490145)) (node (lf 119307280507017) (lf 16845856923) (lf 16980484301) (lf 10200834072)) (node (lf 1368227) (lf 5839118407) (lf 16980598971) (lf 125355600674856))) (node (node (node (lf 13356032135) (lf 139654889193596) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 52232641372183) (lf 3309873)) (node (lf 3556974613) (lf 828761849185206420) (lf 59930162520101) (lf 3309933)) (node (lf 12550643867) (lf 139100906021045) (lf 16040911023) (lf 10469269532)) (node (lf 99517413499013) (lf 5436383241) (lf 1720444884832075870) (lf 136351522422836))) (node (node (lf 92918464454789) (lf 11879702695) (lf 16644776150) (lf 3375425)) (node (lf 30238247673863) (lf 105015642742935) (lf 131407143297191) (lf 3424633)) (node (lf 846764701413179532) (lf 12819325111) (lf 140753462198448) (lf 11275624488)) (node (lf 127005338443943) (lf 1794243) (lf 141304291885304) (lf 786499))))) (node (node (node (node (node (lf 548871) (lf 15436636262) (lf 548871) (lf 548871)) (lf 127005875364007) (lf 14027432133) (lf 3252619)) (node (lf 95118293082253) (lf 16040452263) (lf 6376087579) (lf 3547567)) (node (lf 10256632912558071889926) (lf 855784546461073558) (lf 1071983720075411622) (lf 3219847)) (node (lf 12819062927) (lf 17114325175) (lf 1007667) (lf 548899))) (node (node (node (lf 4630585349) (lf 139652339056726) (lf 4630585349) (lf 4630585349)) (lf 101716705222823) (lf 16040714439) (lf 3408153)) (node (lf 114908697043081) (lf 11879686289) (lf 1826911) (lf 3408215)) (node (lf 14429642887) (lf 1531963) (lf 1941739) (lf 85771570872336)) (node (lf 10625756950164750401552) (lf 1728707) (lf 17181909176) (lf 16644333688))) (node (node (node (lf 2617434119) (lf 136354877866086) (lf 2617434119) (lf 2617434119)) (lf 1925295) (lf 712787) (lf 3309863)) (node (lf 7748434236364146507923) (lf 33538661720085) (lf 17114587343) (lf 3309923)) (node (lf 119309428072601) (lf 8389107771) (lf 130307497500845) (lf 10201096216)) (node (lf 29139809902597) (lf 127008023109831) (lf 2072701) (lf 138549740404776))) (node (node (lf 1677795335) (lf 12684992653) (lf 119311441748167) (lf 3522869)) (node (lf 99516071190675) (lf 34638307680279) (lf 129757741858980) (lf 3285391)) (node (lf 981886983818403986) (lf 139100905906333) (lf 140203773452463) (lf 10469531676)) (node (lf 8412526040113757855906) (lf 745549) (lf 141304358887615) (lf 117659958689846)))) (node (node (node (node (lf 1204357) (lf 16643981379) (lf 1204357) (lf 1204357)) (lf 8486285992611741450374) (lf 15906480269) (lf 3350935)) (node (lf 112711552966797) (lf 1450033) (lf 8389402715) (lf 3539273)) (node (lf 100615582834835) (lf 101717107875993) (lf 991335) (lf 3391869)) (node (lf 999903581619568790) (lf 1441185969645944864) (lf 1666398938913718322) (lf 14362001443))) (node (node (node (lf 10000343173) (lf 1925216) (lf 10000343173) (lf 10000343173)) (lf 792726454291169416) (lf 16040714383) (lf 3195163)) (node (lf 7674638247921714299016) (lf 3959857203) (lf 69825498701911) (lf 3539287)) (node (lf 18143619768341) (lf 94905178124558541550665754) (lf 1941613) (lf 117657408552976)) (node (lf 88521223381137) (lf 827461) (lf 8523849851) (lf 17046986878))) (node (node (node (lf 10134560903) (lf 16644923512) (lf 10134560903) (lf 10134560903)) (lf 4094042157) (lf 14430134419) (lf 3195179)) (node (lf 1677893651) (lf 1387141674136010772) (lf 6913040483) (lf 3457383)) (node (lf 7969822190145161576596) (lf 8389107765) (lf 69826438291535) (lf 125354526933016)) (node (lf 88255274378863047984037892) (lf 1035941177349128326) (lf 141304224768189) (lf 13087703092))) (node (node (lf 22541666230281) (lf 1433647) (lf 122609976533143) (lf 3506487)) (node (lf 99516071190661) (lf 1396146124410372118) (lf 1892455) (lf 3359091)) (node (lf 103914654638235) (lf 4228341815) (lf 17248936173) (lf 125354795368476)) (node (lf 30239321546759) (lf 1695949) (lf 1153061709118423230) (lf 12214689846)))) (node (node (node (node (lf 1335431) (lf 17046683715) (lf 1335431) (lf 1335431)) (lf 22542605918217) (lf 7449747535) (lf 3547567)) (node (lf 13892722831) (lf 3288702993) (lf 794701) (lf 3293515)) (node (lf 14429659287) (lf 136901614280873) (lf 8120999977) (lf 3539325)) (node (lf 1318945) (lf 175925887369248) (lf 1859795) (lf 15301640227))) (node (node (node (lf 13221601413) (lf 126459138850916) (lf 13221601413) (lf 13221601413)) (lf 385069) (lf 53331750412305) (lf 3211553)) (node (lf 1204243) (lf 12282405043) (lf 12913153249393756520526) (lf 3375457)) (node (lf 1261025489527685128) (lf 12819325083) (lf 16980484325) (lf 138548129792016)) (node (lf 417827) (lf 112163408068740) (lf 114248139091603012690067514) (lf 13087604776))) (node (node (node (lf 13355835527) (lf 17047576702) (lf 13355835527) (lf 13355835527)) (lf 7315234853) (lf 565269) (lf 3326251)) (node (lf 1946361877) (lf 101716973625493) (lf 1876069) (lf 3342697)) (node (lf 1270064574820999186) (lf 68723570810925) (lf 13503584176538449985582) (lf 136349643374616)) (node (lf 99517145063557) (lf 5436399625) (lf 139105000063164) (lf 126455917625396))) (node (node (lf 92918464454791) (lf 4228243495) (lf 999917878962077846) (lf 3178813)) (node (lf 1237015) (lf 105015777091735) (lf 61029808136231) (lf 3252619)) (node (lf 846764701413228692) (lf 8523341871) (lf 17248919761) (lf 138548935098396)) (node (lf 88859811084653856798556166) (lf 1695939) (lf 17249067261) (lf 139650191573046)))) (node (node (node (node (lf 873787397950718084) (lf 126458199326806) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920688686960707141640) (lf 14027448519) (lf 3227927)) (node (lf 927837190414786694) (lf 11879702697) (lf 6510190621) (lf 3424597)) (node (lf 12282159251) (lf 1116994424628740264) (lf 893035) (lf 3441023)) (node (lf 2214797329) (lf 680003) (lf 2039929) (lf 1925155))) (node (node (node (lf 7231862348606289805445) (lf 138553766936676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433773) (lf 14027448465) (lf 3309861)) (node (lf 14161191059) (lf 12282388627) (lf 17114587355) (lf 3514795)) (node (lf 119309428007063) (lf 9224227824150620029082) (lf 16980484269) (lf 10939990040)) (node (lf 1466531) (lf 6912925767) (lf 17114816731) (lf 126455112319016))) (node (node (lf 7305658333200028598407) (lf 15906250925) (lf 1540282755446358086) (lf 3375413)) (node (lf 3557007381) (lf 846776247694688404) (lf 55531981545509) (lf 3162479)) (node (lf 14698127515) (lf 139100906021021) (lf 17114718415) (lf 10940022812)) (node (lf 125906229502117) (lf 565257) (lf 1720444884832075838) (lf 138550545711156))) (node (node (lf 92919001325701) (lf 12819243183) (lf 14564376728) (lf 3408193)) (node (lf 47830433718279) (lf 855785096552530086) (lf 130857387704518) (lf 3449251)) (node (lf 10805797015) (lf 140200551866551) (lf 130857723101360) (lf 12080021539)) (node (lf 100616656707719) (lf 1053962173398220994) (lf 3162371) (lf 1597536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x117a2dbc5250b6d 0x12b422f485f877e 0x1ec00f48618786 0x1bfc35d486380ea) (w 0xd8417048658c52 0xc020eec0f103ba 0x75c1704867856e 0x16bc2f0486981e2)) (q (w 0x21b6223846090d7 0x5ce130826302e5 0x1b2a437c5850bc1 0x1a9423246cb8e22) (w 0x21c609b86250c32 0xb2a048c40d0121 0x21d6156887381ba 0x19a243bc71b0d49))) (q (q (w 0x21ee31288798e36 0x21f6156813305da 0x1c44387487f81ba 0x220e206817a9103) (w 0x8f41bd81ed05d5 0x181c31d8651039e 0x2c2ff86050c02 0x221e2cc8500910b)) (q (w 0x1892444c1010265 0x161c176488b90ee 0x1c7c337888d8bc2 0x1aa435686130c2a) (w 0x22462c68460911f 0x1742449c2ad05d9 0xafc1c548958b72 0x3bc00f48978582)))) (q (q (q (w 0x1c6c38c489981ce 0xb7c11482da9137 0x227e2fa8894913b 0x1f52450c7df0fc2) (w 0x16aa451c7df0a6e 0x1c6c37c48a5862e 0x1a6a453c5a10e32 0x19fa454c6a50e36)) (q (w 0x1c1c34948ab8e22 0x22be2dc85d4915b 0x1c64458c71b0d6d 0x22a422c48b3899a) (w 0x1864377858e9153 0xc5418c87c48ddf 0x198e37f8662916b 0xc0245bc8790cbd))) (q (q (w 0x1c4434e48b9870e 0x22f629b84e49177 0x1af2458c8b10d49 0x22ac33046bd8d7e) (w 0x1a7a460c38f117f 0x16142ee469f8dfe 0x23162dc85d29187 0x17a463c3750bc1)) (q (w 0x1c6c33e48c98406 0x233628488289197 0x41a317c7070c5d 0x21e433e41078c3a) (w 0x23460d4818a919f 0xb32469c1a90319 0x14dc2ec48d5855a 0x18ce30a863291af))))) (q (q (q (q (w 0x133246cc1d90469 0x1ad434b48db8d6e 0x237611e83ed0caa 0xb6a46fc1ff0605) (w 0xd042ea48e18576 0x8f4307865691c7 0x198438886fa8caf 0x2354473c5a111cb)) (q (w 0x23ae437845e91d3 0x1752476c1ff0609 0x1bdc30f48ef86ca 0x188e30786228c3f) (w 0x1982478c25b0491 0x204400f48f38e22 0xc3c3f748118f4e 0xc6c3f948f58f82))) (q (q (w 0x14f42ec48f7861e 0x23ee35f866491f3 0x116416688fd8d42 0x1332480c2ad11ff) (w 0x8042824903895e 0x241e1b282da920b 0x922484c1f90609 0x21bc22c437f86fe)) (q (w 0x243646587189217 0x1162350c6bf0d41 0x17d42d3490f91fa 0x244e24c87589223) (w 0x8c248ac3170b4d 0x1bf248bc1bb037a 0x246634086fd8dfe 0x168422c88bb0df5)))) (q (q (q (w 0x1b3248ec4471237 0x166c18146cd8e36 0x24862c68458923f 0x8ca32ac6550479) (w 0x58424549238406 0x21bc230416188a2 0x6fc1818784924b 0xadc4834927837a)) (q (w 0x24a64678392920f 0x24ae30c866905dd 0x218a331c6630e25 0xc343a2486382b6) (w 0xc643e5492d8e86 0xbaa496c92d0626 0x39400f492f86ea 0x24a4175493181d6))) (q (q (w 0x22ac387493386ea 0x55607581548e1f 0x24ca455c5c30b39 0x169249ac34d033a) (w 0xbcc18e49378bf6 0xfb445686e09273 0x1ab4475493b8aaa 0x19bc30986150e3e)) (q (w 0xdd425782eb0cda 0x24f62fc85a491d7 0x1c7c354c6ff0d51 0x231c4a0c45f127f) (w 0x12bc47585870b1a 0x250e2dc85ea91d7 0x251638f86ff0cd9 0x19444a3c6f70c09)))))) (q (q (q (q (q (w 0xd8c12449498016 0x251c34a494b86ba 0x17124a3c3ed0016 0xafc2ce83010672) (w 0x31c19e85c4929b 0x17ca4a7c2bb0b3a 0xab416449518b2a 0x255615b82dc92a7)) (q (w 0x8d24abc4af08bd 0x57c245495980fa 0x25761ba839492b7 0xbaa4afc54309cd) (w 0xd9c1244961855a 0x25960be896386be 0x64c0c683370715 0x1836307860c866f))) (q (q (w 0x8d2307c2bb018d 0xc5c0ec84e70af2 0xdf4130824892cf 0xadc43382dd05b6) (w 0x25ae15e859c92d3 0x1ab24b6c5fb1225 0x25c6337896f8d7e 0x238249cc2d31271)) (q (w 0x21a400f88e181d2 0x25d615e824892e7 0x25824bbc0f1120d 0x1524124497986ea) (w 0x17542dd85bd07fe 0xc724bdc9630bb2 0x6f44bd81fd040e 0x16924bec2c50eaa)))) (q (q (q (w 0x116c4b6897f88fe 0x16ec29e83fe9303 0x1cec1b288ef0bb2 0x1d643aa83a50936) (w 0x1d2c1e387430932 0xb324c1c96d1302 0x25f43ac49858386 0xe9424d84990e76)) (q (w 0x25b42d383c71306 0x21d24b6c9810e96 0xd3c165497d869e 0x260e223845e9303) (w 0xb2c4c3c8bf0725 0x107c2a083fe9313 0x262e1d285810afa 0x15ea4c6c45b08fd))) (q (q (w 0x17aa12fc58104be 0x11a42d2498f88d2 0x262c12449918be2 0x265621283cc9327) (w 0x265e13e82270419 0x9224ccc9950be1 0x1c3c2e6499b8b82 0x26764b882ee8e1f)) (q (w 0x267e08082ad08ca 0x268639681ab0ecd 0x11ca316c6170c59 0x35c3b149a3897a) (w 0x181c302800a934b 0x26a628c87d4934f 0x10242a549ab8f62 0x4e22a5c57d0b02))))) (q (q (q (q (w 0x63a4d6c0730346 0x1bc09b49af82ba 0xf420383b69363 0x26d6273857f1367) (w 0xffc4dbc44d1155 0x149c29d85390492 0x26d64da84e49373 0x1baa4ddc3af0fa9)) (q (w 0x1c1c30149bd8cae 0x14842aa800b0dc2 0x177c0db80fd0962 0x26fe17582f1118e) (w 0xc024e0c4330afd 0x270e0de820712ea 0x81c4e182fb1371 0xbee293853b037a))) (q (q (w 0xedc1f983f51299 0x1394273803d003e 0xadc16c42fb85f6 0x271619c859c929b) (w 0x6f412489c3057a 0x185c33849c7840e 0x272615d801e8ce3 0x23524e5c1fd0491)) (q (w 0x185c33349cd81ba 0x199e4a4823c8c2f 0xeda4a4c1df1299 0x139c27480330816) (w 0x25524e7c1d912ce 0xeac27449d1861a 0x194411e49d38386 0x27560cb81388ca3)))) (q (q (q (w 0x9224ebc69507d9 0x27224ecc36106b6 0x272617082db03ae 0x21044edc5190f91) (w 0x17e42fd885c93bb 0x16e44c785a493bf 0x8342de896a931f 0x97c13e82270492)) (q (w 0x276a12fc1bd0b02 0x21043bc897b03fa 0x6f41d2885d10ae 0x12fc4ad49db8936) (w 0x152c4c5844d0b7e 0x214c3bb820d044e 0x26444c7828305ea 0x1740de89db0b4e))) (q (q (w 0x152e24d83c709fa 0x1cc3ef83170f8d 0x276e099813701ba 0x152a4e4c3171391) (w 0x151c273454b93be 0x170411183ff0492 0xbd42f5820d0b7e 0x169c4c884690506)) (q (w 0x1740de83a50b4a 0x13f4429885d13be 0x139a4f0c3c709f6 0x1c4431349e38a6e) (w 0x26cc27249e58cc2 0x215c4f1825f0a6e 0x16942d3898f08ce 0xe942a589e113be))))))) (q (q (q (q (q (q (w 0x97e27d84fd00ba 0x176416a826103c9 0x24e22a5c4e5007a 0x150c2a549398446) (w 0xb5413081e68a97 0xffc2a5853d0bb2 0x24e42ce85bb0a5a 0x169c11181bd074a)) (q (w 0xf1c27d85a508ce 0x1a7449082cc83cf 0x1986308854b8cc2 0x20a49cc03905b5) (w 0x98416d498f8062 0x79e2fd81e69367 0x11ca4f0c0dd0599 0x129c2ea89e78b46))) (q (q (w 0x27a62cd8595099a 0x11cc1ee84a71215 0x27a421985810b46 0x16f44c943dd8b36) (w 0x119c2ce852d0b76 0x8d41ee85fb0b4a 0x4e41ca8061051e 0x19f434d86b70e3e)) (q (w 0x3dc30c86130c4a 0x21fc1a086690cda 0xdd41568933125e 0x1d921eec1a301ba) (w 0x17ec4bd890b8936 0x6f41d283dd0fe2 0x8040fe81e703d6 0x25b41e3849904be)))) (q (q (q (w 0x1d8a0f3c4fd09f6 0x17ec4bd83dd8936 0x6f41d281e70fb6 0x24520f3c1fd078e) (w 0x79e0f387db8bf6 0x2692346c6ed0d19 0x30c161493381ba 0x24bc2c388c68187)) (q (w 0x1864161c6690e32 0x68c26686b712f7 0x2696042817c9327 0xe524f4c30d1299) (w 0x57419f49eb8d02 0x1cc038872893db 0x27c6186886693df 0x11624f9c54509cd))) (q (q (w 0x9742ec49f58756 0xffc12485491316 0x167429685bb0b7a 0x6f41d285a305e6) (w 0x27de2fd85a68a93 0x13ec27e84730a92 0x24da2a4c207078e 0x11ac2a449f988ce)) (q (w 0x15264fc893708d2 0x3744b0887b0271 0xc7416885d493f7 0x14f41ff85bb0b3a) (w 0x13f41d285a30afa 0x83413e8247078e 0x15244fb805d037a 0x17820f3c4fb03ce))))) (q (q (q (q (w 0xb4649782478b0e 0x36c07e848d128d 0x189409c8137019e 0x10e421a82c30c32) (w 0x4da2a4c1a31326 0x24da4a3c2f110f6 0x253a0f3c9f903ce 0x7c2278165017a)) (q (w 0xa0c4df81950042 0x176c0de826f050a 0x3dc49782b50b0e 0x2f61ba81eb05e2) (w 0x11640b2c8bb0c4d 0x36c0368139129f 0x1a5424b83ec937f 0x26fc00586050c0e))) (q (q (w 0x8344e7883f075e 0xad43ef80fd017a 0x129c25584b10b1a 0xb0c497896105e2) (w 0x6f427786690e32 0x1ea4429885103d6 0x1fd41ba81a31026 0x18042ff800a8c0b)) (q (w 0x276c33b80fd0bff 0x32406b82db06b2 0xaac1a088130f52 0xab43ef82b50566) (w 0x1f1c4e7883e8c03 0x4e422c8073075e 0x163415687df0c02 0x1cc22b81388c03)))) (q (q (q (w 0x27843ef89cf0f8e 0xebc41f84e90386 0x57c0ca44578756 0x152409b84a701ee) (w 0xffc03982850506 0x273c29c87c7041a 0x21440f581bd136a 0x68c40987a910a6)) (q (w 0x27243e345498fea 0x1ddc2a4883f0a32 0x6f41d280c901ae 0xc5c4b9454980ba) (w 0x1cc24d87c70eee 0x6f41d285490272 0x8d22a4c1a300ba 0x21bc3e384a713ce))) (q (q (w 0x1cc07b81c3088a 0x21fc4f0845900c2 0x15243ef80dd13f6 0x19b4309871f08ae) (w 0x68c0f583a5125e 0x26fa22bc7f506ea 0x115c2c686010762 0xe4c147824f0682)) (q (w 0x197c33e869b072a 0xe9430286190c4a 0xf1c27d84fd00ba 0x97c3fa83750346) (w 0x1694235818c88af 0x6ac0af8179014a 0xffc253849b0eee 0x10cc20489930886)))))) (q (q (q (q (q (w 0xa3c1a0857d0b02 0xe9433e83950726 0x2961ba81a310a6 0x1f7c48a80bd0419) (w 0x1c641618961094e 0x115c05286190cd2 0x13bc1d287f506ea 0x13f402e81eb037a)) (q (w 0x204c42983c709f6 0x26e427340a584be 0x14642a5883f0386 0x139205ec0dd074a) (w 0xeac1d7883f1372 0x4e43138611017a 0xc3417987df01ba 0x2f603981bd074a))) (q (q (w 0x20fa161c1bd05f5 0x119c16182f38a32 0x1f1c05e85ab08d6 0x68c0528201040e) (w 0xf1c27d805d074a 0x12640f3825f0bb6 0x68c09b40a592da 0x1a9430c8625017b)) (q (w 0x277a0f3c10108c6 0x97e3fa85a706ea 0x97c18b80730f8d 0x1ab430a866f05e2) (w 0xeec3fa810108c6 0x16aa12fc44703d6 0x29418682c388fe 0x1fd412f81e685f7)))) (q (q (q (w 0x111c4b683bb05f6 0x197a0f3c0a5104a 0x2734231825f90ee 0x17c217dc4470202) (w 0x255c253885d13be 0x110e27e83bb08be 0x189422bc0730271 0x68c22186a50c32)) (q (w 0x1fd410082f50f8e 0x37422383bb05f6 0x2224445846285f7 0x115a221c4470202) (w 0x116434e86110c4e 0x72441f84e90756 0x110c3fa82010f8e 0x111c27d83bb0346))) (q (q (w 0x1f7c17d81c301ba 0x25b4052882503ce 0x118a0f3c0a50586 0x40415682fb933a) (w 0x152e07b84648a93 0x266a300c3870be5 0x6dc4f046058a5a 0x12640f346078366)) (q (w 0x184637f862883cf 0x17ec0f346138d02 0x18562dc85ec83cf 0x255a30cc1bd132d) (w 0xdb41784629888e 0x2940f3897e8cdb 0x79e1d283cc814b 0x9ec2aa83711379))))) (q (q (q (q (w 0x4e233bc5dd0bc2 0x232c352469580da 0x1ab615682ee8d3b 0x4da37fc58d08c5) (w 0x184c09b471980e6 0xd3c2e648cb872e 0x25ce06c813892db 0xb2a4cbc0870161)) (q (w 0x23ee099862b11f6 0x20724cdc2a70161 0x12bc3e449b58a32 0x56c06349b98f72) (w 0x26fe1c085f2937b 0x1f7a4e4c5870595 0x29418c89cf8bf6 0x1fd447589de93b7))) (q (q (w 0x114a4f3c3bb03d6 0xcd4433859d021e 0xb6c13082490662 0x279c15b820713a2) (w 0x273c44c85fb104a 0x11ec1e683fb07f2 0xe940de89db0b56 0x226605284fb00ba)) (q (w 0x10944a188eb0fc1 0xc641e687df0fa2 0x16942d3847b125a 0xe941dd81eb1132) (w 0x29409684fd00ba 0x24b624d87769133 0x16f419a833d02ee 0x276e17987c6939f)))) (q (q (q (w 0xc4c4f3c47b0b55 0x52a4fdc0a513f3 0x1840648197022a 0x1adc1f18459099a) (w 0x1a9438d86890d36 0xc4c4ef8629095e 0x4ec4e74689888e 0xe4229859d138e)) (q (w 0x9240f282bd001e 0xeac27284e90a76 0x6f428c883f0d12 0xb1427d83a50776) (w 0xc4c2d582071132 0x8043e38825014a 0x2cc03d81e48277 0x139427485790a76))) (q (q (w 0xdc03d80ac8d13 0x146441f8689076e 0x1cdc24d8777035e 0x6f43e3813b087a) (w 0x107c1fc83ef058a 0x1741d283cd0852 0x29410084fb13f6 0xc4c2d385fb1132)) (q (w 0x6a43bb413b814a 0x279c1e644fb8936 0xe94189813b07f6 0x24da09dc0a500ba) (w 0x1a96052868988f6 0x2944e3c31b13ed 0x27ee2fd8580939f 0x6f44e7820d04fa)))))))) (q (q (q (q (q (q (q (w 0xf3420f813b09fa 0x1a9602e83a50d4a 0x45c0c588630299 0x273e0d288638e6e) (w 0x273c1ca829910c5 0x1741d281bd1262 0xeec475882506ea 0x25e4334871b0cfa)) (q (w 0xab449a486383d6 0xe5414c87369263 0x1ddc4318197035e 0x1f1c14282831262) (w 0x16ac33e831b041a 0x2094334847b0e36 0x7ac475837512f2 0x1fd402e83bb037a))) (q (q (w 0x1a9444c80a513be 0x10940c946698276 0x8341e682850506 0xc6c23d8147027e) (w 0x6f433485a70b4a 0x4ec052805d074a 0x4ee28c87c6814b 0x29209fc9870591)) (q (w 0xcec2ce40a58932 0x11bc4ca4147867a 0x22b4358433d874a 0xccc1b443cd87da) (w 0xda62e089be8667 0xe5a237c285013d 0x25c423146698532 0xe1c4a888b88d4b)))) (q (q (q (w 0xc642d54863822a 0x22b618d85a69133 0x231a498c1150601 0x11ec2d249358b5e) (w 0x261e4c8899892a3 0xc6c1064991874a 0x264414185a70626 0x264602e81bd106a)) (q (w 0x6f41068283130d 0x18124cac05d074a 0x16fe29685bf1316 0x22dc1654999837a) (w 0x206c4cf87d2937f 0x17ac253874d0fd2 0x18641dd81eb1332 0x26540fe891500ba))) (q (q (w 0x17aa4ccc4fd014a 0x26640de84c50b7e 0x17430c899503fa 0xbd44c345bf89fa) (w 0x13f402e83a50b7e 0xc342d345bf8b4e 0x26442df8834930f 0x139a2dfc0a509fa)) (q (w 0x265627489918816 0x16fc2fc80a51069 0x24c618989308b7f 0x26662c084090af9) (w 0x1d924cfc3c708fd 0x134c28149cf81ae 0xadc49c89e893fb 0x16c02e83029273))))) (q (q (q (q (w 0x2806131817c93ff 0x280e2a7855111b9 0x1b3a502c4d30a01 0xbc0a746cf8dda) (w 0x3b417046ed82a6 0x282610382fe940f 0xb82505c8770df1 0x5da506c02f0062)) (q (w 0x1641064a0f82ba 0x174a508c28305fa 0x9fc4784a138a6e 0x2856029850291e3) (w 0xb6250bc5910bd9 0x166416e4a198b32 0x1836306800a9437 0x64a50ec20b0605))) (q (q (w 0xe141bf4a1f812a 0xe16122836a86ff 0xc0a510c1e305b9 0x288e15b88670506) (w 0xb72486c90d0bc5 0xcd42ce49b39366 0x1a163438684944b 0x25a2343c5ad0bad)) (q (w 0x15405549699446 0x340794a2780a2 0x134c27f4a29802a 0x141e2a685069457) (w 0xe52516c5af0bbd 0x1812517c5a11232 0x28c62f885ef0ac2 0x22e2519c6850729)))) (q (q (q (w 0x13aa51ac2b7022a 0xe042f74a378b22 0x7a251cc6050492 0x24251dc03504c6) (w 0x1542374091806e 0x28460de8a1088df 0x171251dc1bb1475 0x14a42b645c58a5a)) (q (w 0xf3e1d283ce8adb 0xed226ac3a909a9 0xe9c22943b58746 0xede1d183b688a7) (w 0x8321dcc3a30771 0x6f4108420d837a 0x83e0de820e8423 0x7a21e8c3a507a1))) (q (q (w 0x6ec0f241e98376 0x30e19d80c283cb 0x23c251ac30b1469 0x147c29a48f18376) (w 0x7de0da81f68a6b 0x15522abc5210aad 0x148c26845558a42 0x73e0d981ce89a3)) (q (w 0x262a49cc30d1271 0x148450142438486 0x22160d988849317 0x2a305c60b0015) (w 0x182400546038c06 0x1826326823c8017 0x8f2326c64f0479 0x19cc197423d8ca6)))))) (q (q (q (q (q (w 0xcbe33a832e8c9f 0xfb2329c69107d9 0x1a5c1f646738d26 0xfb634c83ec8ceb) (w 0x1342348c6c509a1 0x1b0c26846938d92 0x134636384d08d2f 0x163a34cc6f10b1d)) (q (w 0x1bcc2c746c38dea 0x1b1638485b68b1f 0x193a2dbc70b0b6d 0x1c44197464f8e36) (w 0x1a663888698865f 0x1902315c6bf0c55 0x1c1436f46418e0a 0x182638286088d7f))) (q (q (w 0x180a329c7050ca5 0x1c1c32646038e0e 0x19ce38386728c9b 0x18f234bc7070d2d) (w 0x1bdc322463d8dee 0x1b1e37b86d28c8b 0x1b92348c6f70d21 0x1b9c00546c98dce)) (q (w 0x8f6373823c8017 0x182a359c6b50d65 0x1ad433a460b8d6a 0xfde1fb801e8ceb) (w 0x7a1d3c3a7003d 0x1e2400f43a38746 0x1b4e406801e8d6b 0x7a1ccc399003d)))) (q (q (q (w 0xea400f43a5874a 0xfc61f8801e8753 0x7a1fec3fd003d 0x200c00f46df8f6e) (w 0x1b9e40a801e8dcb 0x7a378c819003d 0x1f9400f46f38ff6 0x1bde403801e8deb)) (q (w 0x7a382c749003d 0x1f3c00f47078ffe 0x7e3b4801e8e13 0xffa00ec01d07fd) (w 0x4c1ff470b8f1a 0x6600c83fe8027 0x13521ffc7a30e15 0x6fc06144d58382))) (q (q (w 0x1ad60d886b48187 0xe62369c7a10da5 0x7041d443998f16 0x1a4e0dc86928753) (w 0x1a5a268c1b909a1 0x6e434846978372 0x1b7e3be86de8d23 0x1b9a372c7990dc9)) (q (w 0x1ebc37846e78f56 0x1bce3c886f28de3 0x1bda37ac7850de9 0x1cfc38246f78f3a) (w 0x1c1e3ca87068e0b 0x7a384c7810e11 0x270c182401f8ebe 0xac415786668e17))))) (q (q (q (q (w 0x6400e88108ccf 0xe8a388c84f0026 0x140a38dc119021e 0x19c417647498402) (w 0xdaa3b4c7230ebf 0xb7427382b90a76 0xdae0ec8a1b05c2 0x1e260ec82bb05b9)) (q (w 0x15f23c6c37f0601 0xf044d347a38ab2 0x1ede23084650896 0x1f3e15b81d705b9) (w 0x1faa3f2c5151081 0x14543ea47fb8a2a 0x200e28a883e8fff 0x1682403c88f10d9))) (q (q (w 0x804280480d9232 0x134c40cc559102b 0x4ac51383029233 0x280e2da88c69387) (w 0x28f613f82890155 0xb6251fc4c51285 0x28ec0be4a418072 0x24841654a4385c2)) (q (w 0x17ba522c8f31176 0x3e44d34a478b72 0x292e2ca85d69493 0x42a526c21905e1) (w 0x27b2527c00b0c42 0x11344ad4a518572 0x31a4adc5bb097a 0xaec529c44f0242)))) (q (q (q (w 0x183252ac0e902b6 0x4dc06d80cf01fa 0x33c0994a578272 0x1943064a5981f2) (w 0x19652c8a5700d6 0x3e452bc2b505d9 0x296e2c682ec94b3 0x8f61ac823d0cf1)) (q (w 0x182a0f4c25b03d1 0x161c17540cb8196 0x4c00c86f08cf3 0x21c05546f190ae) (w 0x3f45244a5d8126 0x293652681369493 0x223252fc89b0c49 0x1734428488d9136))) (q (q (w 0x1a62530c51f0a4a 0x130c23b4a638566 0x9cc13a85de94cb 0xb7c15b832294cf) (w 0x19e45334a6985c2 0x196233cc27304e2 0x17dc4a14a6b8c12 0x29be1c38a4694db)) (q (w 0x291a311c62307d9 0x9c41784a718bee 0x36c09c4a7384e6 0x18b43814a7580d6) (w 0x29e6262885c94ef 0x269a53dc43513ad 0x177253ec9d7019e 0x178253fc5250a42))))))) (q (q (q (q (q (q (w 0x1772540c3710b6a 0x2a0e25884cd082e 0x1bba542c3710725 0x1fda2e4c5c909ba) (w 0xf41d14a87898a 0x7400c86e49513 0x15642f94a8b8026 0x2a3e2ac8504951b)) (q (w 0x2a22548c36d0bc1 0x4a41834a898376 0x1b8e37185549527 0x177a54ac4b10bc1) (w 0xf1c2184a978b6a 0x130c04b843f0ab6 0x22be2fb88ae9533 0x2a6e33a86dd0a69))) (q (q (w 0x1b9254ec6eb0aa9 0x284423c4a9f8026 0xd1c5424a118be6 0xa4414a8654950b) (w 0x2a8e1bb83949543 0x2a962ae82070a01 0x13fa553c1ab0e69 0x17ca554c4790b2e)) (q (w 0x146441e4aab8b22 0xe4a557c51b155b 0x2a0446e4ab18d0a 0x184434083929567) (w 0x2ade3098138956b 0xe5255cc89b0bc5 0x16f42eb490d921a 0x223643c888c9577)))) (q (q (q (w 0x60e05a8183015d 0x140c27f82870491 0x175429f85910b7a 0x16f42e94abd8bb2) (w 0x19443d8a58957f 0x1964eb83ed134e 0x174a560c55d0a09 0x2b0e124894b0a7e)) (q (w 0x1b94562c44f08f1 0x144c41b820b014a 0x1a041c983411272 0x25a406481390c22) (w 0xc0c1b685191076 0xc3409489f1124e 0x14643f54939856e 0x2abc0398939158f))) (q (q (w 0x2b262fc89869273 0x105c14884391565 0x178c1ca84cd091a 0x184444d86810d76) (w 0x32412581390c4a 0x200442089690492 0x146441d88390f2e 0x249c511836d06fa)) (q (w 0xc34253812913e2 0x2abc49c8ac71592 0x1644280441780e6 0x10e62fc85590bd6) (w 0x2942f5859109fd 0x10e62fc84390ab2 0xe4a493c3891461 0x12ac33a470f8e1e))))) (q (q (q (q (w 0x12ac4eb49398962 0x743784ab38962 0xf1c28246f190ae 0x6454f4ac98ab6) (w 0xf1c5544a9f9076 0xd9447c8a9f0ab6 0x126441f85fb12b6 0x3dc24d876f14aa)) (q (w 0x10e44208375128e 0x2a7a554c513106e 0xd944ad88f91592 0x295424c883f0bf6) (w 0x184409c80d70ede 0xdd410d83950d02 0x7c441b84391082 0x2abc28c8aa903d6))) (q (q (w 0xb4254fc41700e6 0x2aa643c82d19136 0x178a557c4c51081 0x131440b4acb8e46) (w 0x2abe28c8aae959b 0x20e43cb880100c9 0x29d424b84350a32 0x251c55480fd0c4a)) (q (w 0x129c1ba848d1326 0x125c21a80649327 0x184435e8a75099a 0x86c1ca86810d06) (w 0x7bc28c88391002 0xdd42468993036a 0x23e2032c4a7155e 0x2a7a4c9c5fb06ca)))) (q (q (q (w 0x196039841700ca 0xb6220bc5f51189 0xb7253ac1bf0376 0xeec23c4a9f8b2a) (w 0x4e443284cc9553 0x11e42cb8502955f 0x2b4624c87f4959f 0xbb2032c1a300c9)) (q (w 0x2232569c67d10f2 0xa1c1064ad586ea 0x27aa56bc50309fe 0x14ac26a49eb8c22) (w 0x290652082da95b3 0x177256dc44f074d 0x2240be4add8b5e 0xa8404a80b095bf))) (q (q (w 0x15841c485ec95c3 0x28261c18a0895c7 0x2aa572c0651369 0xeec1f14ae78126) (w 0x29ae535829a95d3 0x2bae1b981f305d5 0x2c2576c5150f79 0x4e2016c0b3005a)) (q (w 0x14543b74aef87be 0x16fe2df850095e3 0xcf2579c5db09fe 0x11ec2d4433d80b6) (w 0x2bd621e84cc8b53 0x3b416d4af78342 0x2bee34c871c95f3 0x1b7a57ec5370ba1)))))) (q (q (q (q (q (w 0x14450a4aff82b6 0x2c0629c84ec942b 0x11d2283c5070bc5 0xf3a48fc11d123e) (w 0x113c23a8473084a 0x6b408981529607 0x143c3df4b0580ea 0x2c262a285d6960f)) (q (w 0x2c2e29d81df09cd 0x1b7a586c87710d9 0x1402587c0e501d6 0x17ba052c4ff014a) (w 0x134c2734b118712 0x2c562fc85a69627 0x2aa58bc4d309c9 0x27f258cc09504fa))) (q (q (w 0x134c0524b1b8416 0xd861b08948963b 0x177a4a4c0f11441 0x2c862d78b1f914e) (w 0x2c8e0da81b705d5 0x1682592c10108c5 0x37448d4b279416 0x1be248dc39b073e)) (q (w 0x2cae2d08b2990f2 0x2cbe1568b2d85da 0xb2a598c4d30b39 0xdd440b4b33855a) (w 0x2cde24d87fc966b 0x2cee0af8b398ece 0x55259ec15f0ecd 0x35459e415580fe)))) (q (q (q (w 0x2cfe0d18132967b 0xc5c09b80730f69 0x12bc1ba888e9683 0x4042fa88171687) (w 0x2d161ce839f164a 0x2c725a3c5f9102d 0x2d262f188010a9a 0x2c925a5c5fb1025)) (q (w 0x17c25a6c39f073a 0x1be42d04b4f8ac2 0x20025a9c6ef16a3 0x2cd41c94b558a2a) (w 0x175c2e883410bee 0x2d5e29b8b54966b 0x155c27c8a8d1009 0x205c1d083e9073a))) (q (q (w 0x21404a89648aaf 0x118a4b2c80b0f16 0x2c9c22f4b59964e 0x1b14364855696b7) (w 0x129c17382e90d32 0x21dc366898308c6 0x204c37d86f90b72 0xdbc40b84990b42)) (q (w 0xe741b6837306ea 0xb9e1f583a1073e 0x4c1c4809d0325 0x5f4045808d0492) (w 0x6a40ad83410732 0x3dc3b3839302ba 0x126c2658817094e 0x21dc4ab898308c6))))) (q (q (q (q (w 0x32438186f90d0a 0x1e2c1ce891d0b42 0xb9c1cd839f1016 0xc540ec82e085cf) (w 0x155e2ac85ea87d7 0xe7c1ce8b2712ad 0x2c9e28d87b48d8b 0x2d404b84410025)) (q (w 0x1cb403d80850156 0x6a4147880b0532 0x1f8c59d82e696bb 0x2d7e38185a085cf) (w 0x1a141c98341115d 0x2d8640985a10e06 0xd0c084861f0ca1 0x1c4048787165e))) (q (q (w 0x126c11e4b2f8012 0x19e459788090f0e 0x93c37c889b0ce2 0x1c0c3428393145e) (w 0x298a5b1c12d0b42 0x298e1d0839f065a 0xe4c531849916c5 0x168437d87030d0a)) (q (w 0x205c24c8b6096c7 0xa840554b6196c6 0x204c0be896512c6 0x3ac042807b0932) (w 0x1d9c396815b0732 0x1e2c0cb819d034a 0x29c440942a19016 0xdd440b8acd0932)))) (q (q (q (w 0x1ff41508b6106da 0x1f8c3fe82e70ff2 0x7400983988543 0x29c606f82ca85cf) (w 0xe62132c26503c9 0xb8416d81e30576 0x157c26385f096c3 0x204c24c87fc96c7)) (q (w 0x1d7e3af86ae96cb 0x22ba487c90f0595 0x1f3424d876706ca 0x8f25b3c7471236) (w 0xe4c33c8a63049e 0x205c1ba8a2f16d3 0x226c24d8b6716d7 0x1bec37c86850ce2))) (q (q (w 0x1e1c48d85a10e06 0x1d1c0d185c71012 0x1f8c1508b650ffa 0x2d9e24d87668543) (w 0x1a9c29786cb09c5 0x2b945a28b4d0bb2 0x78c3da87471002 0xb7c18b83190386)) (q (w 0xe6c1b28a4101e2 0x16b437744e38742 0x1ed2365c3a1073e 0x7ac10b828f045e) (w 0x205c1ba8979072a 0xd0436585d50bea 0x185c09c887500c2 0x70c34286710c5a))))))))) (q (q (q (q (q (q (q (q (w 0x116448086a30d36 0xe6c1cf81a301ba 0x17ec4074217855a 0x2143964b6d8542) (w 0x2dbe0cb81a502fa 0x18a418d85a90ff1 0x1a645ae86a70f6a 0x205c33e8375072a)) (q (w 0x17542d685b90d96 0xe7c1ce8b6f16da 0x3ac1568b3b0742 0xa8440782170e8e) (w 0x2b8a5aec3990fc6 0x1a741c94b6d8b72 0x4a34ec3750c52 0x159c2b584d50a86))) (q (q (w 0xe242e8859d0c2a 0x114c34e88170b72 0x202c1ce89510ff2 0x13562fd82170e8e) (w 0x3dc3fc847b0299 0x19f443b888d0c52 0x1a761ce83750722 0x1a7440b85f50c29)) (q (w 0x28f4055828f0502 0x132c396807b12ca 0x5c40b784d5034a 0x3ac5ae834112c6) (w 0x138c3e682170e8e 0xe64405878b16ce 0x1f8c59d82a1101e 0xc642d3416f8ffa)))) (q (q (q (w 0x1943da42818e8e 0x1fe40788b6110d2 0x5f40bf847280cb 0x13a400980370986) (w 0xc5c3da8ae50a86 0x1fe403282d30b46 0x3c42cc880b168a 0x175c2cd88ef0ffa)) (q (w 0x290a032c59506ca 0xc640d48b6110d2 0xd9407880650e8e 0x5bc061833b02ce) (w 0xa844078b3b0fc6 0xc6416d40658732 0x5be0ad8b388187 0x5fe377865f0595))) (q (q (w 0xa860d680810295 0x192169c5f5148d 0xa3c11a406582de 0x70c147822e82df) (w 0x1524164839703d6 0x185c34282ad069e 0x1abc316813700c2 0x4041ce839f164a)) (q (w 0x13560d18b408677 0x138e1a78ad30725 0x2662032c06516c9 0xa641ca469d854a) (w 0x1ed418d8b14911b 0x10e440249658a26 0x16bc57d8934947b 0x2ce61ba85de9487))))) (q (q (q (q (w 0xe841cf82ad0b1d 0x16c2394b3b8b5e 0x25e43e64b4188e2 0x1ff410b8746968b) (w 0x169448a847b0f9a 0x1ed25b0c5fb16bb 0x1f8c5b28b610a26 0x258c47c83b696c3)) (q (w 0x14dc3b3820909ca 0x200424d89fd09a6 0x1e2c5ae87b50a32 0x1ff41e5800d1016) (w 0x204a5aecb650bf6 0x20125b3c7cd0fb6 0x1943f18b6116ba 0x11d602c847496bb))) (q (q (w 0x25bc39089351695 0xe7c1ce8957095e 0x169440b87fd1697 0x2d743fc87e3127a) (w 0xdd428c8b4896c3 0x169c390831b0f6a 0x12bc314847f12de 0xbb25a4c7f9073a)) (q (w 0x2d243fe4b6f86ea 0x2dc61568b6e9693 0xe6c1cf80dd08b1 0x1ff426a85a696e7) (w 0x40459286af0c5a 0xa043fc839f073a 0x2dd62ac8b1c8503 0xc6c3da85191002)))) (q (q (q (w 0x2bca5bbc7fd0b4e 0x2de62ac85ed0b22 0x19c41768b7b86da 0x1d1c0808b250d5e) (w 0xa043e682ad16ee 0xe7c1ce8b49102e 0x2d2c5a342818ff2 0x2d7414087f9168f)) (q (w 0xa063fe8b610fc6 0x1a625a4c2d509cd 0x1c409b4b4b8b5a 0x23ae0f888ea96c3) (w 0x2df65a688ad0e8d 0x1d1c0d18101026d 0x13e40f582330636 0xaa403b85810a9a))) (q (q (w 0x10cc1f0843d0e5a 0x1abc31683a1073a 0xf865be86ab0d9e 0x1f343a381a30675) (w 0x7ac11983170636 0x153429b84f91026 0xe841ce85810b06 0x259448188168677)) (q (w 0x1cb40d280710e8e 0x7645a245818552 0x8cc11a881703d6 0x142c400831b12ca) (w 0x1f3426a88d89207 0x10fc00c8b3f167a 0x404038872d0882 0x160419d89030e8e)))))) (q (q (q (q (q (w 0x20041f083e300c2 0x1a3436786b70a16 0x1aac43b86710c5a 0x144c3da8b7d0d5e) (w 0x1941cd880b073a 0x20143f18b5d0ff2 0x1ff45a387fd0502 0xa063f18b5d0ff2)) (q (w 0x20042ac82031409 0x143c28a87b5100a 0x1b1440b433b8a36 0xa0440780650676) (w 0xcee2c38b2c80cb 0xf8624c85f71025 0x19c444d849b16d6 0x1c0c37d86f90d0a))) (q (q (w 0x1e1c24c891b0b42 0xa0440781a31012 0x8f226ac7470fc6 0x298c127849b165e) (w 0x19c444d83930cf2 0x1c0c37d86f90d0a 0x20243c385a1145e 0x16062e38375025a)) (q (w 0x1b2413c84f30aa9 0x4242c3862105d6 0x132c56a85e10bc6 0x1c0c37c86711136) (w 0xdd42fe85810b42 0x203c004800707d2 0x2d4a003c817025a 0x261d0839f055a)))) (q (q (q (w 0x19426a83e1000d 0x1742003c7e30502 0xd943e682ad0d96 0x126c3b38b570bb2) (w 0x12642d088130df2 0x1c3f18281101e 0x1e1c5b48394800f 0x2d02032c3751012)) (q (w 0xab434c42818b26 0xfa60cc839287c3 0x13561e5820313f9 0xb22003c0070ff9) (w 0x17440e186cb0cbe 0x235c29b834109ce 0x229c46344f3855a 0x1c042d045818b5e))) (q (q (w 0x1a360f183b68bfb 0xe5a173c01905cd 0x14dc55f46ab901a 0xb9e40582e68d8b) (w 0x2002364c4d309d1 0xe7c48746cf9426 0xdd41c8480d8736 0x240e34c866a91b3)) (q (w 0x2dc24b2c5131009 0x4045b74a638202 0x16a255fc31b0e8e 0x19c45654b2d8636) (w 0x22ce45985e29597 0xe841cf84af1485 0x290e3f182ad0ffa 0x2cbe2d285fb16c9))))) (q (q (q (q (w 0x290c40b8b7712c9 0x1ff423d87f9168e 0xc643e687e3165e 0x17442c884f292cb) (w 0x20044b288130a6e 0x169c18c87cd0a32 0x1ff423d87f9168e 0x1ed2279c7e3165e)) (q (w 0x1fe45a384f3115a 0x1f8c59787fd08f6 0x1ff45a385a689e7 0x22405a49658fc6) (w 0x12fc1738a438882 0x8bc0b98a31098e 0x1d9c39689a10552 0x32406a806100e2))) (q (q (w 0x205c0d18b3f026e 0x7ac1b68965157e 0x1f34156854905da 0xe7c3c5839d122a) (w 0x19c40808b47000e 0x1d1c5a686af0c5a 0x5ce3f187fd09e6 0x5cc3da80730179)) (q (w 0x2d3408086af0c5a 0x1ff427987470fc6 0x14643678812817b 0xd043778b3b0b5a) (w 0x2dcc406869b0d42 0xe841cf82ad01ba 0x204c1b288d682e7 0x5cc3e68ae50932)))) (q (q (q (w 0x1f8c05e849b0ece 0x5ce27987470ffa 0x205c56685131479 0x2f43fc87fd02e6) (w 0x5ce24c8812817b 0x1ff405e82e78bf6 0x12645b98b66817b 0xb9e17389148a93)) (q (w 0x21d41a782171025 0x1a8c30b82e70f9a 0x1d1c05e87b50a92 0x2f63fe87e309e6) (w 0x85e2c184210af9 0x29aa173c5f716d9 0x203a210c8090f0e 0x15f2279c0bd16aa))) (q (q (w 0x6741c945498ac6 0x1e403f83988d9f 0x2d942fb88948e5b 0x108612684208f0f) (w 0x22bc0cb8065102d 0x1d9c064836502ee 0xe7c1628b3708b2 0x2d942e380070736)) (q (w 0x22ec38186710d0a 0x168437c889b0df6 0x1e3f180bd101e 0xe4413882150841) (w 0x2cd41ba8979034a 0x175c2da83410592 0x1e1c00486cb102e 0x185c00387cd055a))))))) (q (q (q (q (q (q (w 0x1c0c37c86850ce2 0x2f440787fd0b42 0x2d9427985370fc6 0x2622689a2800f) (w 0x11ca032c3130b55 0xaf447840bd889a 0x8c41198303060a 0x20143da8201061e)) (q (w 0x1c405850f0a36 0x194407811d0843 0xc41cc44f3800e 0x166415f805109d2) (w 0xe660038301060a 0xc0a365c30f164d 0x8043968767857e 0x143c28d88050f6a))) (q (q (w 0x13cc08e872d800e 0x1b2c0038065101e 0x13ce0038065101e 0x996274826509c9) (w 0x1b2e18986cb101d 0x3244c24787800e 0xaac2cc815109d2 0x205c1c388b90732)) (q (w 0x21dc231895701ee 0x168438186f90c2e 0x1e1c003839f073a 0x205a1ccc4f30ff2) (w 0x2d6c00384af146a 0xe7c1ce83990f9a 0xe663fe84f30ff2 0x76c279c2010461)))) (q (q (q (w 0x146c28787b5100a 0x16ac40747e3800e 0xc1a1ccc7870732 0x4540034787870e) (w 0x1cb639684209013 0x20241cc84210292 0x14dc2fb85d08293 0x27dc0b943998b72)) (q (w 0xc4c210c7fd02e7 0x5260038149101e 0x12bc40b855910c5 0x20145ad8007094e) (w 0xe7e284839f073a 0x20041cf8173101d 0x145c3da41738292 0xe7e189830f101e))) (q (q (w 0x524400800702e6 0xe7e1cf800682e7 0xf3a402c14916a9 0x279c407480980ba) (w 0x524400839f100a 0x5263fe81730ff2 0x247a0b9c2010605 0x203a1cfc05100a6)) (q (w 0x15bc273472d8e5a 0x1c6c210872c8ff3 0x1c6e0a4878b000e 0x52438d80330fc5) (w 0xb720a4c421101e 0x2d5238dc1d901ce 0x526210880f0292 0x522210c26303c9))))) (q (q (q (q (w 0x139a0a4c0070d96 0x1cb626986cb8a76 0x1e2e18481d912a9 0x29423f1c0dd1111) (w 0xf2c56d48058702 0x232223bc47708e6 0xb62405c3cb0126 0x15f2406c1d90572)) (q (w 0x17644b1855d053e 0x7f414f823290c7 0x23262238b58912b 0x247e202848307d9) (w 0x25961bc837b11b9 0x9844c2c03d03c9 0x164427389a189ca 0x17ec29b88d70ba2))) (q (q (w 0x279e26987489347 0x28d612489631575 0x28f606880e10c19 0x4c00c801d0e09) (w 0xdfc30a47558eaa 0x29ae198824894a3 0x2afe2ea85d104d2 0x1734014860d123d)) (q (w 0xb2a566c2c90596 0x3bc4d946678cce 0x2c9e23e814e95b7 0x1f40e982a3045d) (w 0xbbc0258462965f 0x1c0c37c867110ee 0x17ec3d44b35820a 0x27da59bc7930932)))) (q (q (q (w 0x12643d44b3b861a 0x288259dcb3b167b 0x46408786b501de 0x49435a4b41856e) (w 0x2ad655a8132968b 0x1e4a5a3c5130f35 0x4ac46f4b3b9676 0x3bc0ff86b491bf)) (q (w 0x2d043c5871b0606 0xdb45174b41856e 0x804284879a969b 0x1e5c15b81150606) (w 0x2cec3d283091682 0x92456c89c49683 0x1e7c0d881d103b2 0x168453b8138938b))) (q (q (w 0x8d40cc806114ef 0xdf412482d904ba 0x2fc074875d138a 0x2d0439e879f0362) (w 0x8044338a230192 0x1e9418482b70606 0x97452049c59676 0xbc11a837d0492)) (q (w 0x7fc4e286b503ae 0x6c41818a2310ce 0x271618482b70f3e 0x29060eb802f0461) (w 0x2ec18482fd168a 0x17f631585fc85fb 0x1d740cc8ad98266 0xbfc02c86b501e2)))))) (q (q (q (q (q (w 0x271407b80bb05fa 0xc2459d87a5056e 0xbf60648b410e7a 0xbf43c585150f2d) (w 0x281217ecb3b0f4a 0x146c3bd49c5840e 0x2cec3d282fd140b 0x230e461846085fb)) (q (w 0x1e9259dc06f0271 0x14dc5894b41940a 0x1e6c5a9c1d9168b 0x281428a850f0f2e) (w 0x4041774b558f4a 0x24545a3877a96af 0x139400983b6968f 0x14dc4c9855b12b6))) (q (q (w 0x18ac09c80d70eba 0x2c74269879f0cde 0x27ca5acc0730f26 0x159c51c8b5b83be) (w 0x2d6449787ad098a 0x1e3c57284d3163a 0x1e7c0d881b7036a 0x169c18c873d0346)) (q (w 0x1e0c3c989150ef6 0x1c620d8cb4705fa 0x404177866f0c56 0xc6439e81a30362) (w 0x1e0c0db81b50b4e 0x24543bd879305fa 0x1e7e10983228363 0x1852595cb2b05dd)))) (q (q (q (w 0x16843d24b478ab2 0x6c60d88b5496b3 0x2d62405c0771015 0x24bc43c86f90bf6) (w 0x1e0c0d881b7036a 0x6c42fb87ad05fa 0xbf64a285de8363 0x102c1db4b5586ea)) (q (w 0x17cc2c9847896b3 0x1e4c0d88b3c96bb 0x6dc0da8b568363 0x16bc25785dc967b) (w 0x2d962fc891496af 0x15342c98aa909f1 0x6e40da85f10bde 0x2aa624c879289f3))) (q (q (w 0x7f45604b678f52 0x2da607b84789583 0x14045b5c42703cd 0x46403c814a96db) (w 0x1fc15f86b496e7 0x8045b9814b0606 0x2dcc22d83d1022a 0x1ad62ac8af287a3)) (q (w 0x16aa579c2bd05fd 0x22dc59e4b738622 0x6c43bf81b3139a 0x2cf626986b4916f) (w 0x6c43bf88e70c0d 0x168447282cc96ef 0x1e6c4f3879691cb 0xf46287851507a2))))) (q (q (q (q (w 0x1e0c17780f7164d 0x116c0db81b507a2 0xf463d28a050f4a 0x284c3cd85090f2d) (w 0xdb43d685f7168e 0xc3c3c18b2312f2 0x185c16483411682 0x6d41e885a10e06)) (q (w 0x21e455487a90366 0x6e40db86ef0b5a 0x1dfc3d28b770e7a 0x23921e8c4470362) (w 0x6c43bf81b3036e 0x6a41e880c911cb 0x1cf43c9849b0eba 0x1e945a887a516ee))) (q (q (w 0xdb45a387ac87a3 0x1dfc0da8b2312f2 0x238c164475d8362 0x6dc3ae866b11e6) (w 0x1d760d8877f0366 0x1a643d6866b12f1 0x6dc0da85ad0b72 0x238e0d8877f0372)) (q (w 0x238c289875d0f35 0x1dec55487a9088e 0x22dc39e83d10636 0x169a3aec3d10b4e) (w 0x14dc3cb48b78622 0x16b422c85d1075e 0x197c33286ef0d42 0xc4c39e80dd0c0e)))) (q (q (q (w 0x111c0dc81b70b4e 0x2aa43d4875d0f06 0x1d760d8877f07a2 0x1d72471c47f16e5) (w 0x2aa43d483d10bf6 0x1d7647382c887a3 0x13e23d4c2bd13d9 0x10e43cd896106da)) (q (w 0x4cc3d680f7098a 0x21e4366862b12f2 0x68c3c1865f0cca 0x1cf418880dd0c0e) (w 0x1e4c59b8b2d0b4e 0x1e3c0d8877f036a 0x3744d641b587a2 0x1e3c23d87930e7a))) (q (q (w 0x16940d8877f07a2 0x6d43bd86650c56 0x181c4a8873c836b 0x1dfc1e8878f036a) (w 0xeda0dacb370362 0x14fc2ec43d1807a 0x181e2a689c089f3 0x6dc22a8b4b0bad)) (q (w 0x14dc16483410372 0x1c0c37d87970c2e 0x6dc2d088e50a2a 0x1dfc0da87a50366) (w 0x1d1a0d8cb670362 0xe8426841498292 0x6d61d086908367 0x1a5a0dbc3a10d25)))))))) (q (q (q (q (q (q (q (w 0x17dc5a341b98742 0x134618487ce8743 0x202a348c91b0291 0x147c48f4693824e) (w 0x1a5e18a871a8a3f 0x1a5a366c0151605 0x145c41b46978576 0x10340bc471b8a22)) (q (w 0x1d1e24b83ec8e7b 0x34c065477b891a 0x146c58340cb8362 0x1dfe0e682cc81a7) (w 0x2923c1c8fd059d 0x16ec477478f8ab6 0x1e5e20585d88f27 0x6c422c8a3d0ef5))) (q (q (w 0x4cc445886c8f37 0xca419582ea8f4b 0x1eb608081348657 0x2be23e7c83b1515) (w 0x7fc118480b862a 0x1ac425c488b80f2 0x6a40b346b18ce6 0xbba0b3c193032a)) (q (w 0x38a472c103056a 0x38e0d885ff0c36 0x167230dc315164d 0x128439b45e58bca) (w 0x43438344a18e4e 0x17d44a148fd8226 0xab456983909237 0x99c535491f86ea)))) (q (q (q (w 0x234c0ba81770512 0x11c0844267831e 0x177a144c2ed05d6 0xabc439433b8676) (w 0x19de0d8867691a7 0x17fa4a8c1b11315 0x6c400545ff8362 0x180e0d886028017)) (q (w 0x269a306c1b10c19 0x6c4305498b8362 0x19560d886548c17 0x194232bc1b10cad) (w 0x6c430446518362 0x19360d8864c8c13 0x293a3dbc1b10f6d 0x6c446e49a78362))) (q (q (w 0x26b60d88aa091bb 0x29f211ec1b10479 0x6c452449c18362 0x25960d88964940b) (w 0x2b32333c1b10ccd 0x6c451e4a498362 0x1e40ff82328363 0x293e2fd88b6947b)) (q (w 0x29ae07280eb1021 0x29f6305864703ed 0x2a2e3ac830f0fe9 0x2622550c60b0ca9) (w 0x134c40a4aa981ba 0x2b4e21e8736959b 0x1c8a57cc56d0afd 0x182c31f4ab19562))))) (q (q (q (q (w 0x2040a94b03839e 0x12bc2f14b07835e 0x2cb608087a49647 0x7400980190e0d) (w 0x18341f64b37905e 0xdec17e89609683 0x5f217ec1f30aa2 0x8b20bdc17b0302)) (q (w 0x5f20c0c2330062 0x272a135c26b04d2 0x2d1e28289cb837a 0x2c0a5a5c30b1445) (w 0x2c0e16482cb0052 0x2532083c603020d 0xf2c2814b518612 0x2e40714b678406))) (q (q (w 0x12b425489d681c7 0x2df613a855496ef 0xc044bac1f912e9 0x1e325bfc311060a) (w 0x28824bac30512ea 0x29c25c0c0ef0616 0xeb45a04a71869a 0xab408082ec9707)) (q (w 0x13941e884e6970b 0xfd6295852707ea 0x13fa5c3c05303cd 0xc0a5c4c50100ba) (w 0x7c44b04b8b823a 0x2e3e06e8134971b 0x152a5c8c3bb0a09 0x2c922a5c3070776)))) (q (q (q (w 0x13925c9c2ef0b1a 0x52a5cac4e7130a 0x40c2304b9781d6 0x2e6e08c81e69733) (w 0x5402d805702cd 0x14a4052882e973b 0x146c3e14b9f8a56 0x28ba3e1cb9f109e)) (q (w 0x140410087f106ea 0x29442787c3051e 0x17ca5cfc52b0a52 0x14b45cf8857169a) (w 0x14a4052884f051e 0xaa4399452d8a56 0x20bc3e1852d034a 0x14ac29488148a5b))) (q (q (w 0x1cce43b89828be7 0x1c0c37c867105a1 0x2c9240ac5a105a3 0x1c0c338810114b6) (w 0x1fc252dc6f910ee 0x17428045f38be6 0x14b23f8c52b0a52 0xdd440a4b4d898a)) (q (w 0x14b42538b4d10ae 0x14a4295850103d6 0x20542d5884e902b 0x14ac2948501044e) (w 0x17cc29684690f86 0x1f0c1fd87f103ce 0x14ac29484fe87f7 0x45418243fb87f6)))))) (q (q (q (q (q (w 0xbfa296c30f0a57 0x142c42245f3856e 0xfd441d43fb87f6 0x195a1fdc3fb07eb) (w 0xe423e1c3430696 0x6c428f47f1917e 0xb2c2e681f50a9e 0x22044b085df118e)) (q (w 0x19fc43c889b11e6 0xdd415683910cfa 0xc0a40ac34f0b5e 0xc6c2d5483b822a) (w 0xdb407b8306908b 0x22fe0d1839490af 0xa86072810d0541 0x41a5a6c63d0ca1))) (q (q (w 0x17423a4b9f81a2 0x14a41fd857c88eb 0x24a45c243fb8a4e 0x14a62d785cc8a4f) (w 0x214a1fdc5fb07f5 0xfee41783fb0932 0x1da2417c36d0a55 0x40449a888f1122)) (q (w 0x724164476986ea 0x15e02b83ce90a7 0x1942447c3af08b1 0x3e40994891940a) (w 0x3741d78a449253 0x19c301865a9743 0xfd25d1c29b00da 0xfd61fd884f0a2a)))) (q (q (q (w 0xfee32881ef1315 0x3ee07d80ff0c19 0x190a427c49711b9 0xdb41c94ba58c9a) (w 0x2e965d281f6974f 0x2ea61bb83710ca9 0x186a5d5c1eb05e1 0x1fc5cb461b81da)) (q (w 0x2eb6082898a972f 0x8561c8821512c1 0x2e144800b0c41 0x26f2144c033076d) (w 0x6944464621857e 0x2ebe0f58960911b 0x2b725d8c0e11315 0x2b7625a845f0836))) (q (q (w 0xe82063c0e9018d 0x14cc2e64bb3870e 0x2ed645d888e8a67 0x2ede2eb85ad0bb9) (w 0x4d25dcc5b10b99 0x2eee22c846307aa 0x13dc1784bbd888e 0xd2c0e582ce977f)) (q (w 0x14ce1a985329783 0x2f0e2b383890c29 0x2f16076830b120d 0x2d025dcc3471771) (w 0x1bba5a0c3b1077a 0x18343bd4bc7865a 0x2f2e10585029793 0x2a462d68a910601))))) (q (q (q (q (w 0x2f363ac830b0fe9 0x1bbe29285230ddd 0x2f3e0e2834b059d 0x2e7e0a480e1173d) (w 0x106c5e8c5b307d9 0x41a5e9c5e30bc2 0x2212083c0490292 0x7160e482ad038a)) (q (w 0x7262da83290bc1 0x6ca194c5591455 0xd3c42841b38cea 0x124c4eb488594c2) (w 0xcb42db4bd58946 0xe643ef4485890a 0x2d022dbc7e10faa 0x10821d6c3ad0782))) (q (q (w 0x15642804421806a 0x1b9a5ebc4d31683 0x16442724bd98232 0x295e0818a5697b7) (w 0x9225eec54503c9 0xfd4385424987ea 0x25a61fa89688e17 0x27624b1c3f512c5)) (q (w 0xfd447849d987ea 0xdfe1fa837e91e3 0x28e24a5c3f51295 0xfd43c64a3987ea) (w 0x4e1fa80128f1b 0x7200cc3f50031 0xfd455e401d87ea 0x2b0e1fa8ac2957b)))) (q (q (q (w 0x294255fc3f5157d 0xfd44314a5187ea 0x28d61fa8a3490c7 0x2dfa133c3f504cd) (w 0xfd45a34b7f87ea 0x272e1fa89ca968f 0x2f1a1fac3f512e9 0x2f5c3ce49758566)) (q (w 0x2f1e0de87990f5e 0x1c225efc10d0dcd 0xdcc32a47098026 0x25964b286b097c3) (w 0x2f8e009801d0de9 0x1bda5f2c01d0dcd 0x2f9e009801d0032 0x6c459ac2ad1669))) (q (q (w 0x7400c870897d3 0x2fae0ea86ca8e13 0x2fb60df81bb05b9 0x2fbe0ea853b09d9) (w 0x12e21fac38707e9 0x1b7a1f2c3e507ce 0x2d3a1f3c013003a 0xe2412444b98712)) (q (w 0x2fa62238be8969f 0x6da5f8c5870591 0x645f24bf38cae 0x9341c84be58026) (w 0x19525fac2c91606 0x1f4a5fbc3430696 0x13b25fcc74d01ba 0xf042314bfb8a6e))))))) (q (q (q (q (q (q (w 0x37c3a14bfd820a 0x1d82499c9330e76 0x6a43b64bff8936 0x6a40d687269803) (w 0x30160d48b269807 0x1b22603c1a90ec1 0x18c09b4c0983b2 0x46608c88ec80c7)) (q (w 0x23b607280eb0e0d 0x302e14f82a50491 0x5dc043815d0491 0x1162606c96302fa) (w 0x7645a84c0f8362 0xe0c1be824896a3 0x186e0d4861a9823 0x99a4e7c9cf0e89))) (q (q (w 0x252c2ea426782b6 0x3a407887049827 0x131c59b4c158e76 0x2f643fa4c17897e) (w 0xd2c0e582c897b3 0x2e7e06e8b9e9833 0xf9a60dc2bf02e5 0x645f143e78032)) (q (w 0x307624d877897c7 0x7da60fc2b702e5 0x239452b8c2184ee 0x3ec20a83ec9847) (w 0x36c266848d092e 0x4be1ce84af025e 0xe7603c81130295 0x7da133c10d04cd)))) (q (q (q (w 0xec45c14c2584f2 0x47c09287069707 0x33c06d860c984f 0xe6e1cd8b829853) (w 0x14b2133c01b04cd 0xb225c1c1f91822 0x26bc1244c2b84ae 0x299c1c849af9822)) (q (w 0x6fc0b9879c985b 0x2bf429b8bda985f 0x28f41be88f09863 0x1b9a619c1191116) (w 0x12341d64c3581ca 0x30e612a81ce986f 0x178a61dc2cd0596 0x2ce2612c961184a))) (q (q (w 0x3dc3c34c3d9136 0x2db65b68502987f 0x31063ba80d70ead 0x310e3bc80d70eb5) (w 0x31163b680d70e99 0x1af4436812f08bd 0x1672097c44712de 0x602623c3a9074e)) (q (w 0x2e1c1194c49853e 0xa2c2138249054a 0x166418288870e92 0x27ca625c303057a) (w 0x44c4084c4d83aa 0x15742804c4f821a 0x924302880498a3 0x11640b28888900b))))) (q (q (q (q (w 0xa7c11a4165888e 0xa7c0fd82329113 0x3156285884698a7 0x1c4262bc0791021) (w 0x2d0c4364c59897e 0x23bc3ba4c5b895e 0x25bc5de48ef8936 0x19ac33788bb0c56)) (q (w 0x297603b8a5c98bb 0x922503c365140d 0x252c4068a1913e6 0x2036118823504fa) (w 0x1b9a402c9d91009 0x1b924f9c07f00f2 0x2d642734c5f821a 0xb82631c4e918c3))) (q (q (w 0x2032632c0ed13b2 0xfb2406c1d9122e 0xec5ac49179852 0x2a5a5acc4e909ce) (w 0x16d62da82b315f6 0x226c17685870bbd 0x7441244afb8ce2 0x319e16d82e10572)) (q (w 0xa8c52e4c6993b2 0x3c407486e694bb 0x31b60808c5a98d7 0x4da637c2790bbd) (w 0x249c51c49eb93d6 0x1fc03c83a8924f 0x76434b880d13c6 0x31c62538556901b)))) (q (q (q (w 0x314262cc4c718b1 0x16f4639c2491396 0x8046254c758b22 0x24d449f898298ef) (w 0x30b249fc4b5077a 0x44c5ef4c2d86ee 0x31e62a6850497bf 0x31ee342861717e9)) (q (w 0x21dc31586a11779 0x21d45dec65f0cca 0x31fe1008b6c98fb 0x29125bfcc1116fd) (w 0x40463e4c818056 0x80462a4c7d81ba 0xc142f388869907 0xe922f3c20102e6))) (q (q (w 0x22a442f4c8593fe 0x2e5a454c447075e 0x9f41084c878352 0x322e11a82311913) (w 0x1b9a646cc7b0e45 0x2e12647c11f024a 0x124c46e4c918ce2 0x137c22c4c938946)) (q (w 0x32561c1830689bf 0x2c255bcab70725 0x49463f40b18312 0x1a8c1c68c908313) (w 0xebc63e845902ca 0x213a0b2c0dd088e 0x12a41a5834306e6 0x2cb463e887f0832)))))) (q (q (q (q (q (w 0x2dda427c1010886 0x6f41164c7d8c8a 0xeec63c4c7f8376 0x324624d877498f3) (w 0x20420aacc4f02aa 0x2c9c5cb80e51866 0x9225cbc1150352 0x2f4a14ec2a3053a)) (q (w 0x25bc3918629092e 0x21b2151c66f0ce2 0x13dc612475f8ebe 0x21dc44d86290bc6) (w 0x1adc338897917a7 0x190c5e94c258d82 0x734338860312f2 0x116448086a30d36))) (q (q (w 0x40c0828375088e 0x2d340e7490198b6 0x30ce5da862697a7 0x313e06e81a30f49) (w 0x4e431483d70999 0x22ec31688770d72 0xc1a1ebc6a30d36 0x304451a859903f2)) (q (w 0x11641d58bef09ca 0x17dc29b885b07ae 0x3740d187a7088e 0x3dc41e849b0eea) (w 0x2fbe62781010fe6 0xf160fa83c505f5 0xdb40b985990a0d 0xeec1df8305108e)))) (q (q (q (w 0x21dc44d845f1906 0x111c1d784590d36 0x6a43ba450790b6 0xebc4804c4f8936) (w 0x2f861b78be09203 0xd042ab88f918b1 0xebc454890f108e 0x278a454c5b9088e)) (q (w 0x2c444b14c838b22 0x2c462dc87a70baa 0x16b41a08c8d118d 0xdd41568afd11ae) (w 0x258c6058548991b 0x302c10b435f86be 0x85e29b835f0d8a 0x2c442e8854318b1))) (q (q (w 0x3144124435f8b72 0x30441838599057a 0x12bc537885a8a93 0xf5c4fa46c5894e) (w 0xd7c42d84471862 0x1b1441e81a301ba 0x1abc30b887486bf 0x2cb4436875f071a)) (q (w 0x1b1608082ad01ba 0x66453889e50fc5 0xd2c43a475f855a 0xdbc1b988f30cae) (w 0x12b443f86270ef6 0x31da3f1c1a3167e 0x258c55e4a6f8622 0x18340db4b119582))))) (q (q (q (q (w 0x5fc1d883af18ef 0x12bc480417f921e 0x22c6458885e9203 0x1f8a456c8ad0eb5) (w 0x1b1406e82e3000e 0x6ec4f147e38202 0x2db400683b6992f 0x70c0f586c912be)) (q (w 0x71264cc9cd05de 0x267423041c5838e 0xf1608283c4933b 0x16cc43b83ad12ad) (w 0xb2c487817f0cbe 0x30dc22c417f888e 0x199443b86a112ae 0x7121d6c4470cbe))) (q (q (w 0x1a8c34d867112ea 0xb2c16681c718ee 0x71615686a30c2e 0x71e0f783c105f5) (w 0xbee12485690ea9 0x16e42f6842b148d 0x17b60d089b08b67 0xb3a4bac1eb13f9)) (q (w 0x16ec2ea49b18c2e 0x31745de8c98986f 0xab406e84d308b6 0x317604c8248977b) (w 0x7be08281ef1339 0x26762728bdd09d1 0x20a25eec0590a05 0x1e6263bc7bb0a2e)))) (q (q (q (w 0x7043be851713c6 0x159c2804c998376 0x327628b874e9937 0x4042d08a0b10d9) (w 0x273461c88749417 0x327e4f282ce9873 0x326e12489cb1935 0x1c02650c53d0b05)) (q (w 0xffc1244ca3825e 0x16f4052855d0ab6 0x14f429f85910b76 0x329e29f8248994b) (w 0x2f0c29f83810491 0x15f2654c4170742 0x15f2655c53f04ba 0x1ea41244cad84fa))) (q (q (w 0x29462b08a508f53 0x169c2d2831308fd 0x258c1b38a50995f 0xa1e1438cac94a3) (w 0x258a656c1990ed9 0x14dc2dc88c515c6 0x2e5412d84e69963 0x32d62dd85d69967)) (q (w 0x32ba65bc1eb18f1 0x1752657c5fb08b6 0x126c3b78ae312c6 0x14643cc88410b72) (w 0xe045a74ae38bf6 0x14642898836969f 0x17ec65285d49973 0x23ae1df88ea994b)))))))))) (q (q (q (q (w 0x32d42c8878f0f9d 0x23ac41b8ca50ba6 0x17ec28c87eb11f2 0x86c1c8478f95c6) (w 0x24bc4ab86af0d0a 0xdd43bd82a3077a 0x40c475817f0362 0x12bc15681ef18b6)) (q (w 0x146441c87eb088e 0x1c571878f0682 0x15340f5850482ff 0x91c2f183bb125e) (w 0x19c443b889b12ae 0xdd425786a30d36 0x32bc0bf89a88437 0x1e3e552824882ff))) (q (q (w 0x20a24d4c5910b7a 0x5fe0bf8ae38a32 0x1394273879707a1 0x14dc2fd8a130b22) (w 0x1fdc6588764994b 0x30440c94cb58f0a 0x32f628987d69977 0xf9a0bfc9a302fd)) (q (w 0x1e6c20985d50b76 0x1f2462d821b020a 0x1f042fd88f91952 0x111c1d787b50efa) (w 0x24ba3cdccaf0f66 0x4140d88a7d0546 0x1f244dc837518b6 0x9bc17380e101a2)))) (q (q (w 0x1e6c1a08963121e 0x1df43e0845b09de 0x1d8415683af0f6a 0x32bc3d984470936) (w 0x1ec43dd850b0f7e 0xa8c4d187bc8547 0xef42aa417f82fe 0x139c13088d68547)) (w 0x14dc2698b950f37 0x26e62898846921f 0x1f1428c883d121e 0x90f82fe))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1491011),(4,120411020517526),(5,51509329287318229683920247373133037572),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(22,7674638256168252850309),(43,126457663250575),(49,10330320810210796642311),(50,136903694672025),(72,108313439240333),(82,1121527164602957921),(88,67405289149334536252956812),(94,999919528296767638),(97,9187325324955051303060),(99,63475284052849770200481939),(101,14942159953224739758086),(105,15436415097),(113,163423802254450953630540414980),(125,15089828501747556081668),(131,2619680866042317520900),(140,7010591510957722378375),(151,1062190941012775684812910567445),(157,138549740404837),(159,2287666510258040504352),(163,124258908332187),(164,548888),(170,5030572427419408971847593758752865),(176,1126021967331434643),(178,454911394811650073),(179,549711270910478341008260219022),(183,828755251175686193),(185,8523224525002509721750),(189,1004406081533935756),(191,1139547607003365463),(192,828759099802173573),(193,7674638251220450508936),(196,8523413693229625057431),(216,1842008535035191302),(217,262474119626695511910847709250),(218,218259904036963),(219,224307217989731),(220,216060880781411),(226,31149669887231648398653689182141701081080587763718),(227,26297162090371742964039687),(228,1720444882952626235),(231,10773348923201055662084),(238,828761848849604741),(242,810742502202318980),(243,117661570228358),(244,1026918033095172228),(247,28412966863738020437499911),(251,10847144907794660253702),(262,819750800968704134),(263,1035923583082487942),(264,1035927981531652230),(266,792375319181330021054232731685),(267,77380587539275689678356637),(269,103069449089919675785691191),(286,307041168527758110209454997532),(289,9445804942310728138925),(291,1720444882952634419),(292,102266259734690),(303,2810165),(306,8449626707038980866180),(307,8191075030989351846035),(309,1067448230181314708),(320,1130525566757953671),(323,140753327480999),(324,13691822217),(334,837766848812695697),(336,6789163013784072249489),(337,13503516617594961977390),(353,136903560462488),(360,13909417040410885677094),(361,1148557009912316094),(371,17114833071),(377,138553766936617),(381,4848067889464883355353859535077400),(382,4686022490505305563183),(404,140203236565190),(405,1396149423549374502),(407,126035017979635242799349786),(409,1135011022027194523),(411,76774980719648480066453646),(413,115457101791187840623108118),(414,14966907031),(431,348491185592898399765734984093123702333465),(432,8449437548707872874653),(436,140203706269883),(437,76170776073269245562290324),(447,1148522920622260386),(450,1135011021691650204),(460,17114833125),(461,3911115110478472429574),(462,6789163015433339699335),(463,65289927187904617560219783),(464,140204712976574),(465,887298196832829572),(466,896305396087570564),(467,950348591616016516),(468,124804368744580),(470,765085331584284414987420729362),(474,15302492357),(475,13691822212),(476,15302434948),(482,3800421137435417001991),(486,12950091770787864870978),(487,126457663250566),(488,13691822245),(491,844313493766493848453028978708),(494,98966516277300),(496,15385134050509878386741),(498,1576329145255452749),(499,981897982156013608),(500,1441185969645789209),(501,8449455562006065258644),(502,15053020595190753755202),(504,923326993851793540),(506,77075810226505036154028182),(507,932334193106534532),(509,17613609726801645310645872814238875652),(510,986377388634980484),(511,119860593524899),(523,1148557009912430780),(528,98967322140813),(540,1148554809681100897),(545,3210048751038095368212),(553,119861130453138),(555,1261030437799796756),(567,113260906021007),(570,972895731106242695),(571,69823657410009289765077124),(578,1837537925522219069),(592,1134992877668802576),(604,140754602934447),(616,824258248953725061),(618,1040457422433755271),(623,12544240888116188323860),(625,37781219506949421613187094),(633,8523224525001905701000),(636,140754468438189),(637,1134995627052073057),(643,345768094591959315479784868784134937042964),(655,1837528577726857282),(659,26296424243129542303285273),(660,1711437685778645052),(661,855785096552431769),(662,855784545857093785),(665,1711436586065633325),(666,1639370194458083372),(676,8523220015354763034774),(677,846811137941312940441556729943),(682,1648378493358686254),(683,1153061709118496990),(694,1144045712428351662),(704,572025880273731639),(711,1927607717301207090),(724,1153058408234418329),(729,1153061709319626942),(730,38387453497858540018556983),(731,810717210481557556),(735,9187550532427432124542),(738,1144052860663316666),(740,124826203052176779900239909),(754,9482775003198496850098),(755,77682892790150197620842646),(758,10330613552982870114321),(761,855785096552554662),(766,2302073),(767,1751936540138848260),(768,1148555359906676919),(769,1769950938648330244),(770,1148555905367113890),(771,129754184147025),(772,1751958533056086060),(773,1823994134176776196),(774,1842008532686258180),(775,7748447747163028619411),(776,3449113),(777,2629913),(778,1153061709319880894),(779,3547445),(780,833265998501306502),(781,74961296837815008343826582),(783,3252503),(784,7748456756011550802067),(785,10293760624173689438274),(788,1540300898059345990),(789,3514649),(790,3547417),(791,3219739),(793,3514653),(798,3252517),(800,3186983),(802,3252519),(806,1769972931565568044),(807,124826092160020613624643610),(808,1783483730447679532),(809,14352044320389790793794),(810,1819512527466643500),(811,1842030525603495980),(816,1878038431565905940),(817,3121461),(819,51177427936563469212387987540404125700),(820,1441184868859117585),(822,1396220891536605206),(824,3547447),(825,14499618272979467206722),(826,14942340130748496445506),(827,945824577910286286126261583916),(828,14094708658021262041135),(834,3547457),(835,139104060145787),(836,139104932782233),(838,1031436478075805861),(840,8120721461),(841,1040449722765156487),(842,1261025489527668741),(843,1031423831812808851),(844,1878068121400131634),(846,1153052360249286825),(847,3449173),(848,3514709),(850,1400667318371532822),(852,3449175),(853,66524480405536),(854,1396146124611698710),(856,311992929976338370547801489474),(857,3318111),(858,140204444541154),(862,3514721),(863,3187055),(865,1945622115810689074),(866,423386197420056601),(867,3252585),(868,127008962543780),(869,125909249400996),(870,1035946675980648595),(871,1441205211233746973),(873,80273342496875),(879,756685010740740136),(881,1783486482179801134),(882,1026900988382969956),(883,1134987379439861884),(886,7969822190145161576581),(887,227056332455986),(888,1144034165945630846),(889,963850593599782998),(890,819735405523927094),(891,1035908187637710950),(894,3449209),(895,1540278906014556182),(898,684627416702812184),(899,80273342496864),(900,981897982156111924),(901,8523251547150365327510),(903,4612235516959716245536),(904,1117012568181407864),(908,1261030437799796758),(909,126459139006505),(918,127008962355364),(921,227055460081734),(926,7564052382712339865754),(931,15053020599039849775170),(932,1040455772025577641),(938,981897982155882520),(942,544968543817842724),(943,391843407708004377),(947,828762947891413139),(948,4686035996358532849689),(957,1837526928593633346),(959,11363649242107861958661),(961,1535760461839237140),(963,1148518522240155798),(964,8449437547607555735699),(965,1031424932129874068),(966,77075810226508334890238102),(967,8523413677836462293154),(969,1153060607526084765),(971,1153060606586691772),(973,9445872506202757021869),(975,1116994424628510761),(977,1153061708178972848),(978,3468379716618840883220),(980,619027450555921858451016532125),(982,10330568524683177787400),(987,119998505593084561080893444),(993,1842030525804879918),(999,1026940575633997924),(1005,139104932503721),(1009,3911146640622727110681),(1010,139653278580857),(1016,169878707732528),(1020,1157556511243518116),(1021,125356540370998),(1023,125356406153268),(1025,138553766936697),(1026,9408654724793481052317),(1027,4685896380920115945494),(1028,126457663250599),(1029,6936791021115223023769),(1030,9335083926778918805657),(1032,1116972980930379896),(1034,38388006922689952879124528),(1036,1148544913740587177),(1047,828762947891437631),(1053,828762948696850585),(1058,136903694557337),(1063,2150175604651270223274771988291604),(1065,11363649245956354228265),(1067,824256599484260375),(1071,1540287703718486098),(1072,12618036870511105556559),(1073,77380587570814081209483421),(1074,2892057),(1075,855785096552554646),(1076,6936804533563372576901),(1077,1720444885033271358),(1078,188022797295638),(1079,1720444882952806462),(1080,28412966809682178847457288),(1081,1387141674136125465),(1082,1387141674270367769),(1083,3383639),(1084,3383607),(1085,2547993),(1086,18740379584583234373206036),(1087,2287643992258695602198),(1088,3416445),(1089,7564052382712138514580),(1090,208924121587765),(1091,130857387319462),(1092,828758550046343304),(1093,6789226070776663449735),(1094,1441205211233591313),(1095,186923755388948),(1096,2150098843603716468584700197396484),(1097,1396149973036736534),(1098,1040432680737775752),(1099,1144019320726470803),(1100,136903694655641),(1101,3383679),(1102,6936791021115222950025),(1103,140204713124076),(1104,9187541497183919374388),(1105,1067452076055625780),(1106,136903694655657),(1107,3137657),(1108,348491518001470315034803826863143481917460),(1109,1017933926403367090),(1110,9445877016945182621720),(1111,17114833084),(1112,1589827299619561554),(1113,38387453493361538668937248),(1114,833265447134494760),(1115,140754199961769),(1116,1148519072331612310),(1117,3416405),(1118,139103590695108),(1119,1441205211233648665),(1120,1391646373744869408),(1121,115465033918161135642271766),(1122,1153061709319864508),(1123,1720444884831944759),(1124,66526292525078),(1125,2213825479221123923976),(1126,125352446582880),(1127,2629943),(1128,7010469897823791005838),(1129,1387141674538803225),(1130,1387138925356941332),(1131,140754468774076),(1132,1441221703773904944),(1133,1855536379099480096),(1134,262470492037476332793191841836),(1135,7932928714643804070023),(1136,846777897163399315),(1137,1121513967241732248),(1138,1396163716931960851),(1139,2531449),(1140,544965795038658580),(1141,4685936918815998140457),(1142,707149264137011296),(1143,77380587633873822646468705),(1144,105015844151461),(1145,3416373),(1146,833250050884157480),(1147,833258850064728118),(1148,140754468577468),(1149,18135842874288826065534996),(1150,84122774044768),(1151,3025572302003441532948),(1152,2576116112871358947048229018337300),(1153,1400686560898859058),(1154,1071983718196240553),(1155,9334881264245931221140),(1156,7010591510958125162646),(1157,100066027905078),(1158,4685968442362444513312),(1159,9445872475412336934999),(1160,140204713124024),(1161,138548666441752),(1162,140754199945385),(1163,262470492037476332790977044486),(1164,1148544913941913769),(1165,1148557009912447198),(1166,66526292508692),(1167,4685743240939995267094),(1168,186921540542484),(1169,8523224521153614774407),(1170,115465033918152339079282710),(1171,1153061707238965410),(1172,10330424396850718212115),(1173,1860016886029533206),(1174,138548935098465),(1175,1396185707164614694),(1176,1121500773102272665),(1177,98966516727829),(1178,1720444885033271351),(1179,16980582616),(1180,122408425186410819356295234),(1181,274854729019115366590001463342),(1182,17114800344),(1183,572025877991907383),(1184,1724930340168548422),(1185,1153061709319880926),(1186,3137847),(1187,18740379517029239962648584),(1188,8449437547608159789189),(1189,1139514621721690274),(1190,846777897297813668),(1191,154486887186452),(1192,314470321470415540720478142508),(1193,1387141674270367780),(1194,828762948898160788),(1195,12618144956902162448454),(1196,6789194545579271790725),(1197,139102919516317),(1198,1441221703438303264),(1199,1139536614974398628),(1200,1396149973036736550),(1201,1139514621251829917),(1202,17614218290707897049534109230584750124),(1203,77682671420237203461447816),(1204,6789226077373598974100),(1205,1126024165750956215),(1206,1711436586065690677),(1207,3514711),(1208,2810167),(1209,10330415389651463372805),(1210,127008962560039),(1211,9334881264245931221125),(1212,1396185707164639270),(1213,1860056471401062438),(1214,1387177408398270489),(1215,140754200215704),(1216,1387177408264028180),(1217,188022797295686),(1218,887308094182588581),(1219,140754199961781),(1220,2287666510258040471572),(1221,1787965337157812228),(1222,14563868759),(1223,756695457309204614),(1224,1031448573240713380),(1225,1139547608681193629),(1226,125909249663140),(1227,62870636653085369849487502),(1228,140753461944496),(1229,7674624745369370738828),(1230,76473007717332334281031812),(1231,1040450824827363480),(1232,71335072983966311997833381),(1233,1139547610291798184),(1234,6936696433976766767237),(1235,25994340335139282386731012),(1236,9335183031809378451618),(1237,125356406538292),(1238,1819512527466668073),(1239,549700692219197857197966205078),(1240,1950091627557322772),(1241,828761849185280148),(1242,125358687567913),(1243,1017933926738911410),(1244,136354877866025),(1245,125356405727284),(1246,7748434238013413949587),(1247,1400652473018236948),(1248,2150158270771006118223683948429316),(1249,4361173682034490242070852326752391),(1250,1071983720276615343),(1251,139104932405401),(1252,1387176309222187028),(1253,1040433780048076967),(1254,1387138925356941337),(1255,819740904289386517),(1256,1121496924677243028),(1257,125909248548901),(1258,1261096408027660296),(1259,14610298737421724516418),(1260,851279847053607069),(1261,138553767297148),(1262,139653278924926),(1263,141303955308668),(1264,1387137825643986969),(1265,139103590695076),(1266,2531609),(1267,1040457421293019305),(1268,1121499673590669476),(1269,2287612455515962130440),(1270,9224227824150620029085),(1271,92368640614409),(1272,1121500773102297238),(1273,9297920205609078169724),(1274,186930197839892),(1275,16980582584),(1276,136903627563161),(1277,1139547610896007344),(1278,127008962560166),(1279,896317493198864519),(1280,6936754985170774499476),(1281,1720444882952609847),(1282,14647012062339038109700),(1283,9334881263145278742681),(1284,1040432681274720431),(1285,544987237797257241),(1286,846777897163235461),(1287,846779545021554836),(1288,5172633490890096238072543470485671),(1289,1153060609606852796),(1290,127008760733831),(1291,1153061708313157822),(1292,1022420481855627428),(1293,1022418282630906004),(1294,8523224525002509566087),(1295,8191210148874247389329),(1296,8449437547608159715461),(1297,828762948898250902),(1298,1017928977191755954),(1299,6494006103054195196039),(1300,85772108734599),(1301,130857387729094),(1302,1720444885033402430),(1303,66524614623264),(1304,9445881505702812680354),(1305,238048428556320),(1306,9335115446478148223133),(1307,1130533264211607716),(1308,9445881505701738938530),(1309,125355601207437),(1310,6789226074625289691271),(1311,1153061709319880919),(1312,6789217063577542893701),(1313,7563957791726800871560),(1314,1878038432035807252),(1315,1153061709319749822),(1316,34714098371530974360876913147404806476809793323014),(1317,139104060145843),(1318,6288240242294397210951375544066070),(1319,139104932520105),(1320,77380661434328480908329117),(1321,968371786755506323),(1322,118209647976595),(1323,1396163717401862163),(1324,1396149973036507155),(1325,13909236883231651323929),(1326,6383334645811997974663),(1327,3137817),(1328,208924121587772),(1329,11437553330685045284889),(1330,972895730905170070),(1331,1720444884831576111),(1332,74960337607122626161082516),(1333,9150292209824074612856),(1334,140204713033950),(1335,75264155630643656852258966),(1336,169328347856925),(1337,1396146124343336982),(1338,103366442524835),(1339,544953148775759880),(1340,1135029716073300092),(1341,119687567288490562035482690),(1342,252559716987521837668862312452),(1343,210015244607582),(1344,210015244501051),(1345,115465402853049207104331808),(1346,1441221708136013856),(1347,1004420926618452022),(1348,108312969494662),(1349,9297992271997732044824),(1350,1148555359436914878),(1351,140203236311206),(1352,945862056898437423727169757278),(1353,968378385771675814),(1354,14093884496543492988990),(1355,1720444884026376251),(1356,127008023109777),(1357,269902968788186869195566759980),(1358,1837529677708247086),(1359,1130504673687797908),(1360,262463237744553761983627837444),(1361,1441221702968533024),(1362,127008761110703),(1363,1116981228810993680),(1364,2287666510258040471577),(1365,1148548762098712766),(1366,136354743648297),(1367,29319919473846178935898120),(1368,210560637960224),(1369,119688342092277903713206338),(1370,2287666498711490576404),(1371,2287666498711490560008),(1372,1860056472475123774),(1373,139104060145851),(1374,9445872503451897266338),(1375,9445872513896787853474),(1376,127006881996969),(1377,77380587633839737786450082),(1378,999917328065020051),(1379,125356539822121),(1380,127008023109798),(1381,1400689310483333182),(1382,1071983720276615337),(1383,8523395679381877997718),(1384,138550679707702),(1385,1134986279256858705),(1386,1860056471401062422),(1387,8523413684433464918150),(1388,544953148775776276),(1389,6789217068525815013509),(1390,115465033918169381509677135),(1391,7564011834922329342097),(1392,936844940499099788),(1393,15301607465),(1394,8412530502476195242009),(1395,6493974569610130817159),(1396,1477290084553752584),(1397,1396172513025081391),(1398,125355600846888),(1399,1261045830962585620),(1400,125354795540508),(1401,855786745887121574),(1402,1585320401456857105),(1403,1585320401456799761),(1404,76775497444674020832575662),(1405,130881457555906122228359190),(1406,140754468946149),(1407,6198813159129051332648),(1408,125907840303268),(1409,51177306242105847302383458256748167174),(1410,972878684850626695),(1411,65288783422203759506407569),(1412,1139548160047677613),(1413,125909249466541),(1414,227055460081686),(1415,6198813158030546354216),(1416,77380587548277941130772637),(1417,129757876101284),(1418,17114800312),(1419,129757876101316),(1420,6457112614906776092808),(1421,1040457421293019271),(1422,1121527164602982497),(1423,572024231006421054),(1424,572025880273862718),(1425,14093884489946423287870),(1426,12617964804669589348377),(1427,74961296851320859155153044),(1428,3088695),(1429,544965794837348374),(1430,3468379729263694389268),(1431,779215655408902277),(1432,1126026915805282482),(1433,1387141674270367764),(1434,13909236889828251312135),(1435,119860593524832),(1436,1720444884832075831),(1437,10330361346455935025169),(1438,140204444541157),(1439,1261061223655587860),(1440,140203236540582),(1441,12655038445049581330454),(1442,139103724937380),(1443,8781690619463803961513),(1444,8707894651363075236021),(1445,824258249356419222),(1446,1319612968828518444),(1447,140200551743650),(1448,1031427681043259561),(1449,1139537714687156393),(1450,1400689311288770615),(1451,14093884498193632993367),(1452,125909249327253),(1453,1139536614974202029),(1454,77077802650529023699435670),(1455,3539065),(1456,1261025489527685137),(1457,140754602811582),(1458,140204444131497),(1459,1040455773166313607),(1460,999917328870719511),(1461,131406002446470),(1462,1040455773099180166),(1463,1396185707164614678),(1464,1396185707164639254),(1465,136903694672041),(1466,1148554809681158241),(1467,119687567288493311217205314),(1468,1153061709051388094),(1469,1153061709051387967),(1470,1648378493358686257),(1471,9187302802008508219542),(1472,8449433044008532385925),(1473,6752296555481828442265),(1474,11437373172956055117849),(1475,117661570228361),(1476,130857387704455),(1477,7932928714643804045465),(1478,11437445230550093045801),(1479,1261037034399776776),(1480,130857387212871),(1481,846844681832268992830538719254),(1482,8707894651362471149736),(1483,614082943806124069787006083192),(1484,12617996332616565317651),(1485,7896134314484615553175),(1486,67103426665348848495566983),(1487,243223518479818758),(1488,1878056573977665561),(1489,1338760365869130634451910846971913),(1490,262474118076930293647676858374),(1491,175934678728736),(1492,1819524075560099884),(1493,1396207697866973206),(1494,119989097627488584571437060),(1495,1396207697866973237),(1496,14647012061239258005510),(1497,140204712976567),(1498,229254953058324),(1499,115461750888651257893732446),(1500,208915598770235),(1501,846853755896435891037435772948),(1502,626467483793485793100478750742),(1503,93695846661227923003334678),(1504,1387164214124453908),(1505,1153061709319823535),(1506,1139511323186667673),(1507,89618654216292),(1508,32040113239455028809351172),(1509,1040455772025577607),(1510,9297992278594801811480),(1511,1387137825308483604),(1512,123315119627687931564097602),(1513,262473513614020486333089488900),(1514,1783494179029631042),(1515,140203236565158),(1516,76167972019532010070442038),(1517,138004548853956),(1518,1040455772025315463),(1519,1134991228871409788),(1520,1819512527802261548),(1521,981897982156128310),(1522,1135026966690889852),(1523,1035947774888738918),(1524,123626574292476865271996437),(1525,125909249401001),(1526,101167217795220),(1527,349852315060547480115186777164437202051097),(1528,1387176309222187044),(1529,32040297805993102333558828),(1530,435612606965043339685143058709363996901382),(1531,1819512527668027438),(1532,98966247833621),(1533,139103590449316),(1534,1540278906819895303),(1535,92369446510632),(1536,88520954478620),(1537,88520953921552),(1538,74961296851319209887711380),(1539,756693258352263196),(1540,1040457421158785193),(1541,102266461036706),(1542,76470978287234057325674641),(1543,123625209210898512878149638),(1544,105015642783906),(1545,9445872513896116764834),(1546,6678405983748827086872),(1547,140202699489376),(1548,1387164214124494893),(1549,8523224525001905586323),(1550,139648446742625),(1551,8523224525002711048342),(1552,10847144917140509089798),(1553,767611684168205080125381959686),(1554,480527553797316414512964441883781452070918),(1555,100615448461408),(1556,1842008533156143110),(1557,11363685274753373192237),(1558,14094753694022032130095),(1559,6789226070776596316262),(1560,140754468774084),(1561,154488162369556),(1562,76168119602493448403320956),(1563,140754468692156),(1564,762659319474222659128772468740),(1565,762659319474213650280250245124),(1566,1860056473280561207),(1567,1148518522240155671),(1568,1116978479696379925),(1569,1144000077460652053),(1570,85772108300309),(1571,9224173766658688598148),(1572,828758550046359685),(1573,571992982470421140441039913110),(1574,1139536614974136489),(1575,1116981228542558305),(1576,127008761045158),(1577,828758550046113927),(1578,136354877866085),(1579,74959636504734939191738488),(1580,1148554259388268664),(1581,572010484828921878),(1582,837764099563708551),(1583,8412404431376664789092),(1584,1031448572703572100),(1585,125909249327236),(1586,55617266207344130883035289),(1587,56826302738953897734586516),(1588,55617266207346879662104724),(1589,9297974251003831173244),(1590,572010484828921881),(1591,14093884496541143916583),(1592,1153061709118496863),(1593,8523413677835724071074),(1594,9335183031808640229538),(1595,125355600846944),(1596,127004733988935),(1597,71946493676245762537683182017566621702),(1598,89162190343223924555874370),(1599,101166882300067),(1600,15384854802590949605381),(1601,139105067114660),(1602,60150848751903525773131908),(1603,6789163013784072274053),(1604,1035927981732978822),(1605,69520023849408354581545094),(1606,2854839789218971244820897547071973237972942854),(1607,1135007721545826428),(1608,136349911810145),(1609,37782842924017846845816876),(1610,824256600089084054),(1611,139103590695075),(1612,139099496538233),(1613,77077544414110445611589794),(1614,1026904286044692504),(1615,1265544484197007380),(1616,1153060606788083888),(1617,933445176927096136223401648149),(1618,139104932896956),(1619,1139541010336301218),(1621,1153060608801218733),(1622,85768349687833),(1624,9445881522747860074653),(1625,8707894651362471190696),(1626,77380587539261942896443420),(1627,127001042673703),(1628,15436906537),(1629,67102135271651103980306574),(1630,126455917215785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730338,get4 s2730338 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730338 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3441e083bd1791 0x1aa422c895701c2 0x2edc38e871f1176 0xedc203857f0a9a) (w 0x32cc1b383ab007a 0x134c5ca84e509ce 0x26e42578537088e 0x17dc42d849b0eea)) (q (w 0x203c4268831121e 0x1f743e28519107a 0x3044385417f82fe 0x1c2e3058bf68d53) (w 0x175c2a28c110f51 0x243e2a185d08f53 0xc72596c1a31659 0x1cc5574bc9825a))) (q (q (w 0x25c442f4ca98346 0x32561038c9492e3 0x1e6a4cec3b71339 0xab4538479b8a8a) (w 0x92415e8930995f 0x3ac4d24cbf9822 0x3142448452934b 0xaf44b5833f018b)) (q (w 0x71e08281c6867f 0x1212244c2b71701 0xc3c08c44858b96 0x172e1848c1e8233) (w 0x28f2445c30f1115 0x70464b4a3d861e 0x38e0a480e29703 0x31a22f3c3110bcd)))) (q (q (q (w 0xc544064c1f97da 0x29d653a8c66901b 0x25a2528c5f714a1 0x17dc658496997da) (w 0x2a462ca8a9097db 0x16d2611c0051845 0x29fc33b45b586f2 0x319e1b288e08cef)) (q (w 0x99a52ec1ab14b9 0x258c3d4426781ca 0x1eb603987ac8f53 0x1d3a634c31913ed) (w 0x21e43364c978a32 0x2cfc2538625148e 0x2b0a336c101165a 0x77c6084ac38702))) (q (q (w 0x14dc5a48a12965b 0x31a422d897e9963 0x1f8a660c17f0bf6 0x20d2661c2ad0dde) (w 0x17d442a87e10fc6 0x330e2238cc2998b 0x1f843eb84f50cd9 0x2cfc22186251986)) (q (w 0x2afa221c1010346 0x129c1c4ca470712 0x20d43ca86c50b72 0x110e66284430fa6) (w 0x17542ec85bd194d 0x3134124466d92c6 0x1b163d485910b7a 0x1c10985fb1919))))) (q (q (q (q (w 0x25fa3d4c74f05c6 0x116c3fb8a478bea 0x4b422d88e3025a 0x330c2fa87e0957f) (w 0x2cfc23f86250b4a 0x3236080812d08b6 0x5963e981651051 0x4043e98bbd0885)) (q (w 0x2afc6468165191a 0xc6c188874482cb 0x116c523875a8887 0x24442fd88ac948f) (w 0x33040b28a470636 0x67c038813882cb 0x116c2fd897e915b 0x116255fc12d148f))) (q (q (w 0x110c4fb43df87be 0x24043a64443957e 0x110c4e381490e86 0x1ea25dec213157e) (w 0x12bc62d81050206 0x2afc18d87430e9a 0x33040b28bbd0886 0x59666087db13ee)) (q (w 0x20f2221c595060d 0x1ea6423850b0732 0xd7a3edc85b1766 0xf5c3ba888f17de) (w 0x68c3ed84af0936 0x5fc3ee84471062 0x20c21afc1650eae 0xf5e0b2884d0fc6)))) (q (q (q (w 0x1d5c1eb835f0fe5 0x32421afc1650fba 0x59422d8831172e 0xd7e1af817f061e) (w 0x16e42fb8c711151 0x84c407890110b6 0x1fcc41882ad02fe 0x31540b287dd06be)) (q (w 0x16442eb43d782ca 0x1f8e29b89e30fb7 0xb2c16683410386 0x203c62d8103075a) (w 0x59441e82ad109a 0xeb41cc885a875b 0x1f7441883d7107a 0xd7e0b2835f0fe6))) (q (q (w 0x141c34d80f71619 0x9221d6c447111e 0x252c4d48c11067e 0xadc2698c9516b6) (w 0xeac5ed85d687af 0xf5e1eb88468a0f 0x21dc447885f107a 0x4e431386251176)) (q (w 0x1e9c223845b00e6 0x68c25787f306be 0x68c3d280f702ca 0x216c41884af0eae) (w 0x2f1464847a582ca 0x24060b2835f1153 0x20f45a883651921 0x59442d84af075a)))))) (q (q (q (q (q (w 0x1e943e2835f0612 0x5943f988311202 0x1e9628c87c4875b 0x118442f80f707ad) (w 0xf5e3d3844708b6 0x24066088a1f135d 0x216c0808375100d 0x26be0b283ad0eae)) (q (w 0x126c07b861b0ee9 0x186e22d883118b6 0x238453a8c531021 0x139250fc36510d2) (w 0x111c269821b13ea 0x211c28c883d0a6e 0xd7c30d87c511d6 0x20c442d84af135e))) (q (q (w 0xe8210dc3ad02ca 0x17dc2dc8bc31586 0x86c3d387a9075b 0x18920b2c16506be) (w 0x57c0c7421b9256 0x186e1228a3486bf 0x1ea60ce81a30e75 0x1be037819f13d5)) (q (w 0x8f2495c50b1055 0xa4414a81c98392 0x26be0d188bf0726 0x182c0f589ad043d) (w 0x3dc09880ff060e 0x5f42f68aa68263 0x4c423086af0c5a 0x203c42680c91476)))) (q (q (q (w 0x1dea098c1c30f8a 0x4dc26680fb086a 0x1abc43b862d0d6e 0xadc098807307ae) (w 0xdb41ba83710fe6 0x1c841b28a69135e 0x4bc3ee86830c96 0x3740d180d7019e)) (q (w 0x171c3ab8c4101b6 0x21340b280c9088e 0x4c625787c5101e 0xf5e66087a51079) (w 0x13941db840d02f9 0x14dc475884709a6 0x1dd40d483650192 0x4b424d80e30042))) (q (q (w 0x201c0b28105058a 0x22a425787f306ea 0x216c098817f07ae 0x38e66087c51062) (w 0x5fc3d383ad1371 0x38e66087c501c6 0x2bf2098c94505e1 0x27dc16a84e70b22)) (q (w 0x2baa0bfc537194a 0xf5e1ba85511596 0x17b607189c7148d 0x69421e8c250999) (w 0x1c8628587d48c97 0x216a3d2c50b1051 0x1fcc6368365115e 0x22d418487571882))))) (q (q (q (q (w 0x20c4071821302ca 0x31b448387f2900f 0x59406487571882 0x192c39a48a98bda) (w 0x53430580810c8e 0x316c1ba80f7020a 0x5364078213095e 0x2f0c62c896311f1)) (q (w 0x20f428588470aae 0x216c2dc85f70732 0x32447b81a9029a 0x11f441880e30f4e) (w 0x1dd407080d108b6 0x59406e875701be 0x554593414d8bda 0x11f441880c9189e))) (q (q (w 0x53406e875708b6 0x5362f680e302ca 0x17b40a688070fb9 0x319c4348c5682ab) (w 0x22a46488365143e 0x20c407181650192 0x5542f6814d0fba 0x16e42fb88ee81c7)) (q (w 0x5343ee80e310b6 0x218a071c5ed1062 0x19f45fa414d8a7a 0x25e4335887911e6) (w 0xdd41568a7d17ee 0x14243df41558c16 0x24720b2c71b0f7a 0x20aa283c0e30a0e)))) (q (q (q (w 0x175a2f6c7bb0a22 0x2c4c5ad82d51352 0x1d02325c53709a6 0x192c3de471b993a) (w 0x145428d80d30efa 0x38c2cf8323064a 0x192e28d8aec8647 0x32ac2e9480781c6)) (q (w 0xe842ac837f0a7e 0x27222e9c5b90bee 0x32dc2f1438d871a 0x21dc257895705a2) (w 0x1f22454c6f91136 0x22d607188af8a36 0x255c5db841b0ced 0x175c2d68447095e))) (q (q (w 0x1db4600817c8cef 0x226c33b87d301be 0x247437c80c910ee 0x98413188b50b42) (w 0xc2c2e98b950496 0x2c4c27783231932 0x14dc26984e50756 0x175a131c0e3100e)) (q (w 0x101c1db43238a6e 0x82430c857f11d7 0x16f4124855d18a2 0xc7c5ad82d50646) (w 0x2c4c272803d04c6 0x38c64c859f09a6 0x38c06988070a6e 0x24744e982ce8413))))))) (q (q (q (q (q (q (w 0x1c0c30b80df069a 0xdd445442638b42 0x32cc3d188b4863f 0x186640384d30a6e) (w 0x2d6c4a589a90645 0x1862454c4d3154a 0x314230cc8b50bee 0x134c46b894b050e)) (q (w 0x146c3dd42878a6e 0xa1c2fb88ae916b 0x201c0718c990c32 0x22d2143c0e301a6) (w 0x21dc12582610cee 0x2c4c27786f91136 0xa1c2d088070a6e 0x146c3d9461981c6))) (q (q (w 0x201c45485a1063e 0x22d422380e31932 0x38c2698619172a 0xa1e14388070a6e) (w 0x34a30cc5990601 0x2c4a143c0e3050e 0x326a33bc4d31342 0x13fc25f8c0b0486)) (q (w 0xe842ac85570702 0x1402121c5b90bee 0x1f942ac8243037a 0x1e8a403c28701c6) (w 0xe0460582490a7e 0x1f942fb83a105ce 0x201c0e0828701c6 0x3dc1dd88c88703)))) (q (q (q (w 0xe8610085490e92 0x20da3d1c51501c5 0x1e8e3d188078a1e 0x20aa1c0c0e30702) (w 0xdb42f148a9919a 0x14142cc854d060e 0x11841dd80f70a06 0x12bc43b889b12ae)) (q (w 0x145437c8829115f 0x233622382010b42 0x23be3e5831f0fa5 0x1454414831f0fd5) (w 0xa1c46684470b42 0x38c3d180e30702 0x6dc24283e08703 0x185c1568be90592))) (q (q (w 0xe8438186fb0fee 0x111c40b85a1123a 0x41c23041b789de 0x21dc257831f12ae) (w 0x9bc0aa41078df2 0x1db43f48a35166a 0x38406e8107105a 0x168434883a101a2)) (q (w 0x111c0db891d04c6 0x313427784d70426 0x13941d58b130386 0x134c5c082430a6e) (w 0x1682083c0e3050e 0x41c3f083a111de 0x31345c084470486 0x38c1c0828709a6))))) (q (q (q (q (w 0x1d6c5c186c4820f 0x247406e83990ef2 0x14dc62684e50756 0x38c24d82871702) (w 0x6de577891c82ab 0x1c0c31680dd0346 0x1862121c0e30b42 0x1cea131c115061e)) (q (w 0xc8a1d0c75b17da 0x22e41c1877912c6 0xe8408a830f04c6 0x5542c885990486) (w 0x5561438b810936 0x554121c50f1055 0x55607181070702 0x1fdc4308be90ef5))) (q (q (w 0x24741cc88551096 0x1c0838381088e 0x38c2d086f910ee 0x344070870a84c7) (w 0x23a459a8aeb0592 0x215442587f7055a 0x185c3388007088e 0x254c65a43a18e06)) (q (w 0xe842fb88c50682 0x98c1d58bfb0386 0x126c2d087030c2e 0x38c08383810a6e) (w 0x98c1cc883484c7 0x171c2db838102aa 0x11620aac38109ae 0x11840248b9f07a6)))) (q (q (q (w 0x22ec22384af12ae 0x168437c88770df6 0x70c5fd426381c6 0xd041d582cf0743) (w 0x14dc223850708b2 0x1bec45d87030c2e 0x90a283c0e30b42 0x16de07182e304c6)) (q (w 0x178c27a827914f9 0x2b54024837512f2 0x111c257895704c6 0x19c434882870426) (w 0x1be444d88770e06 0x31ea131c0e30b42 0xab459a81f30e16 0x20b43f4837512f2))) (q (q (w 0x3842db82631056 0x1c0c338850701a2 0x84c22385a10d22 0x41c1c084d7050e) (w 0x1f5a0aac0e302aa 0x38c08382638a1e 0x143c3f6410782aa 0x141e0768c1e82ab)) (q (w 0x255a2dbc5151051 0x18b443b813907aa 0x168448e87030df2 0x288a1eac4470346) (w 0x252c01d80f30176 0xc245a8878b06ca 0x24741738c428d8b 0x2034191894b06ca)))))) (q (q (q (q (q (w 0x278c2c88bfb0756 0x2e0408380e303b2 0x1cea173c2870702 0x3114636870b8936) (w 0xd94173891d139e 0x16441d586c50646 0x7645c089e317f6 0xa1c0718381101a)) (q (w 0x145440340e3820e 0x7045a087ae820f 0x14543a74287837a 0x22545c38b4685cf) (w 0x1e62191c2450aba 0x16442ea43818a2a 0x1e2e57187ba8d8b 0xc0a3d1cc970e81))) (q (q (w 0x1ec2403c1bf037a 0x30bc625480d8a36 0x205e10084ef0622 0x152a430c27f0491) (w 0xdb42a68505110e 0x22bc2c2886f0bba 0x152e44d8877095e 0x22be1d483a50e91)) (q (w 0xbdc60881d309e5 0xbde092811f115e 0xd161a283510ca9 0xb2a1a8c2010a95) (w 0xd4437c44f3855e 0x2e4452d48c58b42 0x226c19d85a10a9a 0x40443c8bab0202)))) (q (q (q (w 0xb3c1268396919b 0x21bc18f48ef8696 0xc7e25786f91136 0x1b8a47bc66d0ec9) (w 0x119446187b70836 0x1b8e02d83048837 0x20c23dbc2c70721 0x9ec43749078a36)) (q (w 0x106e20d88c308c2 0x2dc45a189451249 0x106a461c4af06ea 0x23e220dc8771136) (w 0x112c5cc492594a2 0x26860d58c0c92af 0x125c266849114f5 0xdec0f68960935f))) (q (q (w 0xc3c0878c1a9393 0x2b604980ac939f 0x14b24e9c6571539 0x1fc4429452d8402) (w 0x214e64f81388fe3 0x27ae0e086b50f39 0x2d224dfc9bf1709 0x27dc46b89a30b22)) (q (w 0xe9a46bc53715fa 0xaa411949f587fe 0x28ee27780d2943f 0x291e1bb82910729) (w 0x2152534c0750295 0x10d42664a7594fe 0x177413d855494f7 0x29fe185896884f7))))) (q (q (q (q (w 0x210a54ec1031759 0xe1c2964aa78a16 0x2afe27781068a5b 0x1026204840709c9) (w 0x2b0e1ba831f0b41 0x212a565c56d0af9 0x143c3a84ad58a1e 0x180c065869495db)) (q (w 0x2332065c6430c8e 0xc242f9464786ea 0x182432c45f38402 0x69439346098536) (w 0x14643dd4659833a 0x1f241ba87b28d2b 0x24c41b682468e4f 0xd0c16448cd9136))) (q (q (w 0x29f432181cd0c9a 0xbb40828c1903ee 0x19c430b896114ae 0x146c3e041cd855a) (w 0x169a48cc9190c87 0x20e22f3c3110bce 0x179c3e08519167a 0x21422f3c8550fde)) (q (w 0x2bbe48889318932 0x20843f781290bcd 0x213448c88388bcf 0x1fbc42a88430bce) (w 0x179c28a884c9233 0x143c2f3c9191086 0x20b457788549233 0x105a48cc919109a)))) (q (q (q (w 0x1b4a20bc54506ce 0x12ec00c8013003a 0x105c1bf82d30b66 0x20e424d8773121e) (w 0x16e42fc87a10a32 0xc443e0849910a2 0x105c287884c882f 0x1fbc41088551232)) (q (w 0x190a20bc82d0bce 0x16ce08e83050402 0x20241fc842902cd 0xc1425384790b66) (w 0xc0415e82bf0b36 0x229c53a4167823a 0x2c7a0b3c5db02ce 0x1484292816706da))) (q (q (w 0x59c28d88f482cf 0x1fbc4fc884d0fde 0x16ce2ad8a2a82cf 0x210a2f3c3cf08f1) (w 0x1b4a47ac2010a1e 0xc02369c1230256 0x2d4c421490f8252 0x213428d850f0f82)) (q (w 0x252c59689e89233 0x246418689f11446 0x1dca3d0c1290f42 0xc2436989770936) (w 0x1b4c0b98aa68da7 0x20e457287c10612 0x208441682b70f42 0x1b4e41689310ea6)))))))) (q (q (q (q (q (q (q (w 0xc1c2cd848108e5 0x177c1b6859f11ea 0x4a425385210a4a 0x168437c889b14ea) (w 0x20840b386430bb6 0x20e22cdc7ef082e 0x293c3e085191346 0x166c426849910a2)) (q (w 0x105c0b3882d0da6 0xfea0b3c7ef1042 0x262c5ea43fb83da 0x47418344178292) (w 0x100e20185348b37 0x156c23589ff03cd 0x190e28085030606 0x2344216804d013d))) (q (q (w 0x832026c13d031e 0x83628084ff00ba 0x4e2369c5151039 0xa2c1c547738086) (w 0x1e8607187d08717 0x23d62b283c709fd 0x8e09b80230265 0x76c2748033045d)) (q (w 0xca402e8bd69233 0x16845948a7280bb 0x1145504931945e 0xbc401181370566) (w 0x2964316893105da 0x8e2d087030ce2 0x19e2498c1a3145d 0xe9c23848a7914e)))) (q (q (q (w 0x38c3f34977874a 0x19a60cf866894e7 0x29d60c082a51821 0x2a861f7840715f1) (w 0x22ba4dfc2ad137d 0x804118888b00fe 0x1d724e7c9cf061e 0x2b943dc475d869e)) (q (w 0x2bbe21c885c954f 0x2be60de81c10a05 0x2c3626084bb0e11 0x1e5258fc47b1279) (w 0x24dc3d54b298932 0x1e72594c47b1652 0x7040de850b16da 0x2ca600b87a71652))) (q (q (w 0x139c2058011076d 0x704596c1bb09d2 0x2ca639f8b290f32 0x1eac0dd8b450701) (w 0x1bd41ba82869683 0x6fc00d836d0b36 0x6fe0de80170022 0x14042a68b21050d)) (q (w 0x2d040df81bd0382 0x5c5b641bf8f3a 0x6fc143c1c1037a 0xf3425b41bf8f3a) (w 0xcee1ba833a879b 0x2ca439f850f037d 0x16e42fb8a12837f 0x6ec29b84ea896f))))) (q (q (q (q (w 0x384005459b8382 0x2d72005c2ad01a2 0x1bd60c98429085e 0x179a3cec0d11761) (w 0x17bc2f885930abe 0xf3e20f83ce8be3 0x7060e081bb1329 0x2c924cac379152d)) (q (w 0x101c05a425f84be 0x1e1a509c3b7081a 0x67c59d47878252 0x2ca60948900952f) (w 0x182a271c2ad09c5 0x1eb259dc0cf01b6 0x28023d6c4471866 0x9ae13584eb04c2))) (q (q (w 0x118a275c50b0ded 0x1fc37946f78b0a 0x37c4904a0180f2 0x248645d88f314e2) (w 0x97e223825f10e9 0x2d066118c7d12ad 0x38c5a1c49910b9 0x16542e782da968f)) (q (w 0x2d2623d88988b9f 0x248a5a9c50b1081 0xf1c2d9492380ee 0x254c4f2813696bb) (w 0x14e42724b6d8202 0x4fe1a7813e9703 0x19c0fa821b026d 0x86e29b8a3483eb)))) (q (q (q (w 0x10ae27f842b08e1 0x2d2238cbdd15ad 0x1aaa057c0af030a 0x1d720c2c25904a6) (w 0x18c14d4259855a 0x1934305865b01fe 0xe5c1c982730caa 0x3fe0d4826680c7)) (q (w 0x5d60ba833302f9 0x99e1aa819b072d 0xcce26985bf1455 0xab40cc80d51311) (w 0x20fc28588488b7f 0x291c49c86549707 0x2e1e0f38ad68cab 0xc725c8c50b0fad))) (q (q (w 0x2e5e2d285a708f6 0xb4c48d828b1471 0x1e042a18545161a 0xb4e3ef87a10bea) (w 0xb4e16985db1141 0x1f5426284391721 0x1f4c3ef87a105a6 0x1e8607187de85a7)) (q (w 0x11ec18d8117160d 0x6943b187430e56 0x2b82450c19d0346 0x28e6044891b8882) (w 0x1e044b18ca50e41 0x30c44dd47218fbe 0x101c38449bb8756 0x228c10b8c310b06)))))) (q (q (q (q (q (w 0x1c8414f850b0faa 0x1f7c2fd878112b6 0x328210bc7a10fa2 0x85c1ee47218882) (w 0x1f5623d8844842f 0x25da0b9c12902e5 0x211623b81270242 0x1c2654c87210e11)) (q (w 0x10f44dd8ae91621 0x1a3e347878100e2 0xcaa384c2a90e11 0x8f406d80fd14fa) (w 0x22b409b82970526 0x18b445f839314b2 0x1c434786850ce2 0x5a44ad87090e56))) (q (q (w 0x84c3ef87d90f9a 0x1f2c1ba83dd0fae 0x1f543a185fb149e 0x1f843ef82171142) (w 0x85e3d087d105a6 0xb4e3c0855d0cd9 0xb4c58e82171355 0x32f43ef83dd0bf6)) (q (w 0xc7210bc2170f62 0x93c1c942d385c6 0x85e10b87d287bb 0x51a347ca170149) (w 0xcc05a4709818a 0xed61da83b9081a 0x4da395c539162d 0x4a423c45fd8bfa)))) (q (q (q (w 0x1b4033898a8e87 0x1ec62ac86008f43 0x1f2e194805d03cd 0x1f362eb856f0ba9) (w 0x29b23e8c1a5145d 0x17822afc55f0982 0x1d4056427b84f6 0x2b60d58b2880eb)) (q (w 0x1f5e15f81230605 0x15220b1c16314a5 0x2d823ecc201165e 0x2acc4d747e18342) (w 0x8e12780229143 0x22321c4c5b90711 0x134c626488d86ea 0xdc20683b692ef))) (q (q (w 0x1f1c18d8758806f 0xcc412e88609357 0xc2452089d090c3 0x23a24d7c1d70402) (w 0x26ee4b980d9004a 0x221c282833d060d 0xc6c50f433d8402 0x11444554a178102)) (q (w 0xb6c17c860e9157 0x77c63142f9856e 0xa2c183460f89a6 0x140a145c207138a) (w 0x113c00a84d316d6 0xcc417a82da9483 0xb5463142f5856e 0x3c269833f10ce))))) (q (q (q (q (w 0x3e060844f0b26 0x3c17a8a410a01 0x79a007c4d3017e 0x140418384270246) (w 0x167419c80150a06 0x2fe26982b7001e 0x219c060c2d716b1 0xce405f82f90176)) (q (w 0x3c2ce8147066a 0xb7a007c2b709a6 0x77c273826916b2 0x134c1038249017f) (w 0xbd6007801b056e 0xc0c12482d70d95 0x6c15b80bb0516 0x2ee26982f5001e))) (q (q (w 0x77c273826905bd 0x92408f828a84d3 0x6c00780bb04d2 0x2882007c2b709a6) (w 0x1c1a05dc1e316b2 0x289217ac6e70932 0xfe416f824908a6 0x139c0f38b590a76)) (q (w 0xbd217cc00d03c6 0x287219ac011002e 0x321417a850300b2 0xcd415b84d30176) (w 0x26a43e642f5801e 0x140402d828b1296 0x2d6c15b820b0a06 0x824379428b89a6)))) (q (q (q (w 0x826184800f0516 0x22d2145c1bb1689 0x168437c889b16ae 0x126441843358612) (w 0x206a19ac33507f3 0xcd619a84538932 0xcd43e4851b10b5 0xbd62e382f50612)) (q (w 0xcfa19ac28b0f55 0x28244a582491352 0x134c5ad8c11056e 0x15a40f38502867f) (w 0xb7c4a58207138a 0x82400681e316b2 0x82615b84d3067e 0x2f342d08ca307a9))) (q (q (w 0x1aa219fc4af10a2 0x2ec30786e7024a 0x21744128833067e 0xbd419a820910b2) (w 0x3c15b84d305c6 0x82c17c83a48413 0x140427f89c5037a 0xbd600782b709a6)) (q (w 0x134c05f42f98ab2 0xc3410440bf856e 0x82c28189ff0413 0xbd42a682b709a6) (w 0x15a628d8810867f 0xe8c272856f130e 0x134c19f88af0dbe 0xcfe17c82f5001e))))))) (q (q (q (q (q (q (w 0xbe419f82090175 0xbd42a682b709a6 0x2c8442b88c88177 0x15bc1dd89870f4e) (w 0x1e4457c833509ce 0x2ec0dd81bd178e 0x13bc26b82f50a9a 0x1b7a05dc2b709a6)) (q (w 0xf2c5e541bd8ad2 0xecc2ad80128413 0x261c0de42f58746 0x13a427281e30ade) (w 0x2fc12489b705ea 0x279c27f8af9040e 0x82400782b70a06 0x1e3a0dec4d30176))) (q (q (w 0x13a41d98013136e 0xadc05f83a503c6 0xf1c2698209001e 0x134c59680bb037a) (w 0x2ee0958a1c801f 0x1ee205fc0e30e95 0x38c41141bd81c6 0x103c2068b1685eb)) (q (w 0xc1415b832485f3 0x120c49d4307860e 0x17842ef8275083a 0x226c38186850722) (w 0x10142e38a610df2 0x22041a785af12da 0xaf447843258df6 0x14040fe89d8867f)))) (q (q (q (w 0x7645ac83eb06d6 0x326a1b5c31509a6 0x29a2206c5910b82 0x143c5e3440f8226) (w 0xbba281c5db0a2a 0x17322b4c2ed1842 0x94e1a9839104a6 0xbc2307c78308b1)) (q (w 0x1a9622381010d4a 0x58a354c15d0321 0x6bc4d241638582 0x1bce26386f48d97) (w 0x274a215c3c70855 0x6ac48046f58a42 0x102e2058aa08f07 0x1ba3c7c0110fb1))) (q (q (w 0x8fc191406f8532 0x1f3657c8abc8647 0x2a0fac0fd03e9 0x143c424400b8292) (w 0x2124284883e8fb3 0x1d6406e87de8a13 0x5d4130817c90af 0x2440ba44218842)) (q (w 0x140413e820c8123 0x144442448b58afe 0x26961bf8a309203 0x23224e2c37f15e5) (w 0x140c1bf49d38202 0x2b041848c1e8a07 0x27fe287877093cf 0x6ce37781b30d31))))) (q (q (q (q (w 0x134c60481d918c1 0x289628d87c69413 0x1bac1f684b304f5 0xcc2b882349463) (w 0x764504836b09ce 0xdae18a84d31812 0x254a518cbd11461 0x185c1ab852904ae)) (q (w 0x290637d88810e06 0x20721c2c23f0709 0x3f46144a5381c6 0x1e84534c139026e) (w 0x2a862588ab307da 0x19c3068c291251 0x1042494ca6900da 0xfa2a0c08f0a82))) (q (q (w 0x101c0ba817d04c2 0x5409185e6880f 0x641e485b28bcf 0x2ce21e4c4d31702) (w 0x16ce0cc83751562 0x78c0ec88eb1169 0x22d658b8b1309a6 0x1ae03580db0269)) (q (w 0x161c172825307f5 0x207a15ac2b50566 0xad417842e581c6 0xb8c003837505da) (w 0x23ae52085a0856b 0x2424520cbeb0491 0xaf452046198c32 0xaf430c49098b32)))) (q (q (q (w 0x6a41af46198602 0xed255ec4bf1563 0x101c1d9809f053a 0x74c01f800d07de) (w 0x15fa01fc2490116 0x108c4018c0b0a76 0x64c01f8be5085e 0xc6c42c83151562)) (q (w 0x9240ad89f30296 0xfe0c7815d0f56 0x2745f2808d02e9 0x2ac40c9803f047e) (w 0x56c4f9814b062a 0x27f4401403f831e 0x15442c808d8fb2 0xc6c01f86e7173a))) (q (q (w 0x57455881930296 0xfe0c7815b13e6 0x8bc04ec1c311d1 0x3244f987ab1816) (w 0x1fd40ae819300aa 0x56c07586e70232 0xfc07687df031e 0x8c412d8232813f)) (q (w 0x4b404f88591356 0x92402a89f30426 0xfc07586e70132 0x5743d5819302b6) (w 0x142c41f403f831e 0x26608b815280ab 0x323a04fc5131091 0x1a1410a43b580fa)))))) (q (q (q (q (q (w 0x80432142158ce2 0x1c0c31681b687df 0x27020dbc8590b42 0x21b40248415091a) (w 0x214422f8497099a 0x36c41984471026 0x17f41ec88c88093 0x124256877b01f6)) (q (w 0x21dc35e81b701b6 0x21442d086f90e02 0x68c42c88331026 0x231442c40499066) (w 0x216442e8a251066 0x46461a8b2681f7 0x2c8c1b681a9190e 0x126c27880f70eee))) (q (q (w 0x21dc44d862910da 0x20cc257845b0df2 0x216428887c7061e 0x21242d080490eb2) (w 0x3ee42c885d01f6 0x1be442484f50e65 0xdd42d08ac305a2 0x217425780fb0fea)) (q (w 0x8d207dc83310b2 0x3b44f987df013a 0x20cc49680c901ca 0x1fd4024875910b2) (w 0x30ec1a58b4c813b 0xac35583730c2e 0x6943e8870309c2 0xc9c2d088e9123a)))) (q (q (q (w 0xab41548c0b0e6e 0x216441987ab10a2 0x24b208cc28f0426 0x4643ef81b781da) (w 0x1d6441987f5013a 0xfd204ec0c90092 0x2f644458a3d04b6 0x46617187ab0dce)) (q (w 0x46401c89cf0fb1 0xafc45c41198f56 0x216404e8119021e 0x27607d80490eb2) (w 0x125c2ff8b7712ad 0x21dc61d863b0c7a 0x2cd4270802b0c2e 0x247415687030df2))) (q (q (w 0xc543ef85a111d2 0x2144064809d1516 0x216441984471026 0x27610980490eb2) (w 0x5d208cc3d31239 0x6945f287370112 0x2af401f8397098e 0x73c1b6824b049a)) (q (w 0x1f7c156821317ea 0x204c2ff863b0352 0x2f845d78a8e807f 0x214426b8c190a12) (w 0xb1c01f42d1855a 0x25d4424403f8fbe 0x2fdc5f08aeb12c2 0x20fc01f89530696))))) (q (q (q (q (w 0x464070860b05a2 0x21b44ab83bb01ee 0x3ec409885108be 0x1a142238b35013a) (w 0x1ddc37c88770ce2 0x1684381861714e2 0x1f7c156883310b2 0x1245458759062a)) (q (w 0x23540d8877a807f 0x1d1a08cc81310a2 0x12a440988510c1a 0x168459a803f095a) (w 0x2a2c3ac83150fbe 0x111c41988590092 0x384015891c85a3 0x13d424b8b408057))) (q (q (w 0xb4408188e51192 0xfc25681190056 0x2cd4338861710ee 0x1f7c2d087030df2) (w 0x204c4288a8b062a 0x1d6442c8833088e 0x2162015c2130092 0x30143bb403f9006)) (q (w 0x2c9a08cc49b01ee 0x116c08c42d189f6 0xac04e80490eb2 0x116c16841199066) (w 0xac04e80490eb2 0xca4645409d9066 0x2f7c089807f03b6 0x46446483bb013a)))) (q (q (q (w 0x1243ac82e3007e 0xfe42c802b01f6 0x14b41c386190a11 0xfc3fa87ab022a) (w 0x3ec024875910b2 0xae42c8a250056 0xbcc0158b751065 0xfe3e3809f0f8e)) (q (w 0x2332024c5130f8d 0x116447f869b0556 0x1ddc0d48420813b 0x11fc04e80c901be) (w 0x2c5c58983ab0386 0x116c2d585a70ade 0xfc42e84af088e 0x1f7c419802b163a))) (q (q (w 0x124424883f001e 0xf6c4a7409d8fea 0x68c0398ca90272 0x274189875910ae) (w 0xac223883f001e 0x12442484af0f8e 0x20cc01f885d0fea 0x2c8a024c7c70a32)) (q (w 0x2e344e486290546 0x1bac43c88771136 0x25bc314409d86ea 0x272410f866f07b2) (w 0xd2c5fb89ad07f6 0x38430582c90686 0x27432f864901a2 0x111c15681ef0362))))))))) (q (q (q (q (q (q (q (q (w 0x8743db40fb895e 0xdd404e867d01f6 0x111c15681ef0362 0x20cc4098851095e) (w 0x3ac210409d8fbe 0x11641d582650d92 0x144c42481c509a6 0x1d6408187770352)) (q (w 0x27463688c30936 0x21443ef82ad03de 0x12bc3e384471026 0x124419803f10ba) (w 0x1cf204ec13b107e 0x300c3bb89d902ba 0x1a141db888d0936 0x2c5c5898723007a))) (q (q (w 0x2c2c2b785e30492 0x134c2d3854d0aba 0xdd425787ab163a 0x20cc63687590632) (w 0x20fc04e809f0056 0xfc42e87c70276 0x12bc577403f8092 0x1260158833094e)) (q (w 0x141442e854d1645 0x226c4c183bb151e 0x126024883310ee 0x1a3a04ec1b71065) (w 0x24b207dc5f90ab2 0x52a081c83301ca 0x26ac3ac8103021a 0x40e015803f0426)))) (q (q (q (w 0x3dc219841b11b5 0x20fc0a580b50a16 0x840ed8039006a 0x20cc4ef84af1026) (w 0x84c4d582a9046a 0xac01f87590102 0x21244b889788073 0x1b9c0ff82030fea)) (q (w 0x285c0f581030072 0x1d6401f84470102 0x20cc01589df095e 0xf4c6078a308073) (w 0x125c314885f077a 0x1adc45d88771136 0x111c21e84cd0d72 0x21444618105095e))) (q (q (w 0x133205ac8331026 0x29bc56988491162 0x20cc223845b0f56 0x1fd408a803f0056) (w 0x12bc01c8737016a 0xac3ac883313be 0xfc10989ab0b4e 0x2c5442e40398056)) (q (w 0xe427d8832816b 0x20cc0ce80398eb2 0x321c07b88c28207 0x80c10086e70fea) (w 0xac10989ab0542 0x69439b8759007e 0x40c3bb80391066 0x2dfc4bc87f48207))))) (q (q (q (q (w 0x76c0ea867117be 0x142c42f883f0d5e 0x1eac25781031092 0xfc0158759088e) (w 0x8d405a81eb1066 0x1cdc0408a170552 0x1d6410989ab034a 0xe4419802b007e)) (q (w 0x68c06e884e8073 0x2d447187f4816b 0x20cc22d881310a2 0xe4096803f0056) (w 0x1adc02488488073 0x69426682250a16 0x1cdc56982dd107e 0x20407382bb0d2e))) (q (q (w 0x31b41ba875913e6 0xc5c58a885d095e 0xac01c803f042e 0x5044b440499066) (w 0x1fd45b9847f027a 0x85c18b845b0092 0x1260158039007e 0x7fc24d8c6b0eed)) (q (w 0xfc18b88330606 0xac01c8217056e 0x1ddc0788c8e816b 0x20cc10b80b50936) (w 0x323a05ac02b0072 0xc5c05a896909a2 0xfc0158039042e 0x31b404e8758816b)))) (q (q (q (w 0x2c5442e80b50fea 0xe401f8217062e 0x2e0a04ec8330056 0xc5c444889503b2) (w 0x2d460f892c816b 0x85c18b8049013a 0x20cc015803f0072 0x46c08886e68057)) (q (w 0x200c1b587d88073 0x2d2442c403f8f56 0xac412803f0093 0x27615b8302807f) (w 0x2094024803f1449 0x12bc3b4403f8056 0x21dc37f82ec8093 0x126410b40b590f2))) (q (q (w 0xdd436741038fa6 0x46649483ec821b 0x14a208dc49307d9 0x20343ee41b1830a) (w 0x21c4cd41b78206 0x7be01b826c838b 0x160210bc1a515e9 0x186c639421d895e)) (q (w 0x98c45184d312ee 0x1f743c085150ffe 0x126c3b187df0206 0x40e3e981b70932) (w 0x6de37a826f0419 0xb2a02bc42900ad 0x87e156834d1182 0x134c58540df81be)))))) (q (q (q (q (q (w 0x98e4738874844b 0x1f3a132c11318bd 0x10c2150c4c3097a 0x2a421840a7814e) (w 0x2a6420856b051a 0x20fa053c053014d 0x20a4071828d8932 0xa8604482a1103a)) (q (w 0x92437285c302c1 0x25c04a80930f9e 0x21404480870f32 0x316c05441618542) (w 0x1643f5881d1052 0x1b94092812700b6 0x56c12480f70f9e 0x644354819302be))) (q (q (w 0x21c0d5879902c2 0x2a615080850112 0x49c3a78c6d1039 0x17c0b0c82904ca) (w 0x9fc05380b3083e 0x1fac124838b0506 0x1e645a788411822 0x29e636882880bf)) (q (w 0x17c1228161066d 0x2d3c4208c110fd6 0x29c3f5405f8f32 0x2a45a788411822) (w 0x1d3c40e8799010e 0x57c0c68265024e 0x2240d5805f0f9e 0x21c05482a1010a)))) (q (q (q (w 0x1fac053874e80bf 0x994090881d1082 0x17c372815b031a 0x304415080850356) (w 0x1e6404380a9169e 0x114419c848a80bf 0x61c3e782490dca 0x17c04b80950126)) (q (w 0x22404282a10152 0x9b202fc799010e 0x107454d40938386 0x1c5c43585df12da) (w 0x29e32f86171136 0x2a630b821512a5 0xcca090c02b1049 0x10b40c541278ab2))) (q (q (w 0x13c1824161831e 0x95c167418780a2 0x1d620c8c3570a52 0x38c40d4215807e) (w 0x99624c87e8848b 0x2bf2136cbc90b55 0x2e5c13fc97718ea 0xa862fd8a730f0a)) (q (w 0x2b4415085fb02fd 0x10d4654417f8fd2 0x68c523865511ba 0xa8e1a188d28543) (w 0x2f3c24b848d0542 0x189c31588f30d06 0x1cc0d180dd0272 0x217442888130543))))) (q (q (q (q (w 0x3c08184d30d6a 0x11ec09042d18f8e 0x24241f7406580ca 0xb441888b73064f) (w 0x2a9419a80650eb2 0x31fc19342d189a6 0x2a9418888b70aea 0x1b8c58d432789a6)) (q (w 0x4fc544836d0416 0x3c08182ab057e 0x22ac00e413f8386 0xb4624c82d0866b) (w 0x205a032c0650eb1 0x293c46b41898312 0x5fc16883bd8bf6 0xc9e1938b7285a3))) (q (q (w 0x4a1afc4bf06bd 0x161c4b643d38766 0x139c165852f07b3 0x1a840e186170e2a) (w 0x111c22c860f0d46 0x2fe21edc34f01ba 0x1c5c30b82cf197e 0x20d41a785af12da)) (q (w 0x198c4b643ef8206 0x6ec0e183ee87eb 0x2c5c364852f0a76 0x134c55286b5001e) (w 0x19da1f7c3bd1066 0x32465f817d0a76 0x1c4c34f84591802 0x12943b68795154a)))) (q (q (q (w 0xf6c01b874d088e 0x40c1de88330756 0xfee1f784d3001e 0x3140cb813f0b39) (w 0xfcc44184210b8a 0x90430783b70192 0x2e5433b81c3007a 0xfec4b6852f09ce)) (q (w 0x111c1ed874d0626 0x1db42d7834f1036 0x134c35a8835094a 0xef441983ef0756) (w 0x5d2062c00f0206 0x4fe2738b590a76 0xf412d898f1425 0x1cc40cb813f130a))) (q (q (w 0x19fc31386690272 0x2fe401b8a4500e6 0x3144fc82090e9a 0x1eec1a784a50eda) (w 0x3c08183ef0756 0x5fc1de883309a6 0xc9c56640c585a2 0x622062c17f018a)) (q (w 0xc142cc874908d6 0x2dcc100831105fe 0x974130822c827f 0x626162831c82ff) (w 0xb2a120c3530cad 0x26d40de425b87b2 0x986572810284bb 0x22ba168c0c515c5))))))) (q (q (q (q (q (q (w 0x1cc434981290f1e 0x2fe45d08627115a 0x1f5416287950e9a 0xc441a782010fae) (w 0x309a193ca4f1066 0xc9c537813f14ea 0x80406288290f2a 0x1fa416887bb0622)) (q (w 0x26bc61385ca827f 0x40c06288290d2a 0x97209fc7e9027e 0x126409f425d81c6) (w 0xb4407187f485a3 0x4fc4ad890a864f 0xb443fa83270fce 0x14141138998877b))) (q (q (w 0xa9463a85d087b3 0x1c455743db8f0a 0xfee24d88f687df 0x1ecc3c283c71582) (w 0xc9c3f380c5158e 0x4fc16887f50bf6 0x26642ae83fa864f 0xc9c5f1853d07b6)) (q (w 0x17ec56387b3077a 0x3143c282d10fea 0xef645b8327827e 0x1df424d866d0ec1) (w 0x11ac64a43db8a32 0x157410385990a0a 0x2772103c3db154a 0x1e643de85d30542)))) (q (q (q (w 0x116c0b382071002 0xef42d2813f0f46 0x261c08185a70626 0xef44ed80c5064e) (w 0x31412e4207818a 0x314179425d877a 0x9741de87c705e7 0x1d02103c2d1040e)) (q (w 0x6041d2425d8a32 0x2943a482090aea 0xc443eb8207027e 0x5ce0b98599064e) (w 0x60610385fb05e5 0x1f1c188820102e5 0xb443d588250302 0x5ce10385fb064e))) (q (q (w 0x2bdc39b83b5143d 0x8041a88a6f0d6e 0x19414384af0622 0x17ec193817308b6) (w 0x20fc09d813f040e 0xb4410385fb018a 0x31624c89de80cb 0x19609f820700ca)) (q (w 0x4fe07184990055 0x5ce41a8b47104d 0x139c38488830d19 0x15bc12489d909ca) (w 0x6062698b0b0aba 0x2602103c12d08fd 0x126441a42d1855a 0xc9e2fd88d685e7))))) (q (q (q (q (w 0x84c179885d13ba 0xd463ea875a85e7 0x1b141dac1fd18a1 0xd343bc866d077b) (w 0x1bc21edc7af0682 0xaa4390841312b6 0x126c39c877b0ef2 0x2e8431388ad1252)) (q (w 0x277c13f884107b6 0x37424c81a310ba 0x21543d782e3000e 0x19417987c902e6) (w 0xbcc3e4817306a2 0x2d240b942f3906a 0x2d0a1a8c2f30206 0x1ebc2ae89d9194a))) (q (q (w 0xd443ad8ae50666 0xbcc081817308b6 0x31448a4173906a 0x5cc3e482f30206) (w 0xcc4b340c5906a 0x134c48a8a091812 0x20d40628c1c82e7 0x9b6171826c818b)) (q (w 0x29841cb824d00c5 0x2204315867d0592 0x19ac337887911e6 0xd3c06c80cd0346) (w 0x195c28f896c80c7 0x220443b8a610dee 0x189c312824d095a 0x4dc5b688cb10e2)))) (q (q (q (w 0xbbc53e80450096 0x149c1b9836f00c6 0x4041718007069e 0x36406682ad0346) (w 0x13bc03282130056 0x38c015404b81c6 0x189c47982d100c7 0x194080804b167e)) (q (w 0x12c5b281028097 0x9c40e6404b818a 0xbce2628844826f 0x2f8408280290c15) (w 0x239416482cb1832 0x19c430b896105de 0xd4615682e3000e 0x19fc38e8c2d0399))) (q (q (w 0xb8c00383e10d86 0x16bc1a78447055a 0xfd44a941cd86ea 0x16bc0e684db09b2) (w 0x1c7449a41cd869e 0x6e45ea83e1096a 0x73428e86d10d8e 0xb8c00384ef0b3e)) (q (w 0x111c032882d0426 0xc6c58a80c50b5e 0x109407f83f6839b 0x7f41918ac11892) (w 0x30040768507073a 0x40c18d84a50eda 0x6fc3a6881b039a 0x7341228832839b)))))) (q (q (q (q (q (w 0x2a191c499039b 0x25e4166839d808e 0xdd4338861716e2 0x271c09042cd855a) (w 0x2fc48943238646 0x1d3205fc1cd0646 0xb3439141cd8932 0x2b244ad87548647)) (q (w 0x218c336853d03fa 0x1cec05f81bf0bf6 0x1d3424c849b0eb2 0xbb41ce82ea87b7) (w 0xe7633882eb855a 0x11dc25383230bc5 0x2fc3ea83da8647 0x24ec11b8a9a817f))) (q (q (w 0x2b7459c85cd0926 0x21dc44d88810946 0x1c277867d0cfe 0x111c03284d705c6) (w 0xdd406243db8b5e 0xfee5bd83f580ca 0x2b8a1fac3f50bf2 0x2fc2ed87bb024e)) (q (w 0x29c3ce82ca880f 0x69c25184930c72 0x1c15684a5038e 0x71e22385af05c6) (w 0x2e1c2da841316f9 0x103c0dc864d0d7e 0x69c07686370c6a 0x20b417184ef0eda)))) (q (q (q (w 0x1cc40cb882909a6 0x71c0818319094a 0xe4c14c82950522 0xfd441483db0722) (w 0x31405f87bb105a 0x206c2238065080e 0x1eec28c874d08f6 0x1fc429a41b9817e)) (q (w 0x24ec36e82370522 0x120c202841d0cea 0x1c8c2e689350bbe 0x40c15680a90e2e) (w 0x1c27781b91132 0x20b41fa874d05c6 0x16bc03280bf0f76 0x6da054c407018a))) (q (q (w 0x195a0dbc4ef0a9a 0x128c08d892f03da 0x6dc59c87230ce2 0x30c49f82ab0b32) (w 0x1db45a480ed1036 0xd541a983470206 0x16bc0548341069e 0x20b43a682e3000e)) (q (w 0x31403280bf0f76 0x11ec12240a9880e 0x1d340548833126e 0x24ec243864e8153) (w 0x2992061c41d0dea 0x4c4ce411b822e 0x6e621f89fa836f 0x1d20e3c4990151))))) (q (q (q (q (w 0xedc3644075835a 0x7b64c886c8835b 0x20fa11bc0fb0189 0x71c58f8b3d14a6) (w 0x159c609831c8523 0x2c742dc85f51222 0xb8c148874f0eb2 0x6fc05480bf00ca)) (q (w 0x32c43ac4291838e 0x169c18e84d3038e 0xd4e05f806505c6 0xd4c2dd85bd05f5) (w 0x2d6c0548b1d037e 0x19417185a7063a 0x134c0e38759017e 0x2c5c16a879685f7))) (q (q (w 0xc7417d854312be 0x2fc03282e30b4e 0x17ec26981c70eb2 0xbee0e3874f0eb2) (w 0x46a1a9c47b14a5 0xd4c071881d078e 0x71c2ad8b1d107e 0x24da08dc2fb0152)) (q (w 0x71c41f82fb06a6 0x48463489a286a7 0xd4c17d81c7017e 0xe40e1832287b7) (w 0x1cac2b783b309ce 0xdd40e381bf126e 0x134c14880c500ca 0x116c0548b1d0a9a)))) (q (q (q (w 0x2d24081847b0b4a 0x6dc5f2403985f6 0x134c1ed8b490072 0x71c05f811b06a6) (w 0xf4458b403985f6 0x16942b784e70237 0x134c58e83db08f6 0xbec01c83f306a6)) (q (w 0x2fc09d40398152 0xe22054c039038e 0x24dc054413b8bea 0x6f428c80388153) (w 0x71c054847b0242 0x13141c440a9817e 0x2fc054825c836f 0x1ac15a40398072))) (q (q (w 0x1c34312867100d7 0x2c9405a86af0cfa 0x2a622383750202 0x16ca05fcc3d0c49) (w 0x4c4fa41c786aa 0x16bc0e3876a84bb 0xa461e58504838f 0x1ef215acaa71035)) (q (w 0x1b2217dc82915ca 0x22ca191c1e307a6 0x24a455083ed086a 0xd4e24682e3000e) (w 0x178c45f82950ca9 0x18ac44d8683132a 0xdd417180070c4a 0x3e41a943898346)))))))) (q (q (q (q (q (q (w 0x68c1ba83890e32 0xf0425989168713 0x2a43b4893f0946 0x20a441687bb0f5a) (w 0x1c09082b50092 0xf321e0c2e30206 0x12643e343d1883a 0x1a541f9cae507b7)) (q (w 0x24dc1e0845b05f6 0x17e406288a50072 0xbee03281030b4a 0x2c4c0dd81e31089) (w 0x129c2d28b1d0ade 0x60c03787308783 0x15e401b803301ee 0x139c36480bd0aee))) (q (q (w 0x134c42281e30646 0x1eec3ca84a716ba 0x229401c83c106ea 0x16942fc80c500ca) (w 0x12940bd876c80df 0xbe458982d705aa 0xc8c59b88450a72 0x220403580f70012)) (q (w 0x1c7434286710c5a 0x20b43dd89350e46 0x16ac49b87951066 0x31403288a50072) (w 0x1bc5ae85a50bf2 0x128450a80ae80d7 0x2be0b1817b0746 0x2bc23b80f71499)))) (q (q (q (w 0x1c8c14c86710c5a 0xdd40d185e3121a 0xb5412483db006e 0x2c4c0dd81e305ae) (w 0x15742b9856f162e 0x1ac58e854d0aea 0xe42d5893700de 0x16942fc80c5114a)) (q (w 0x1ae11284d300ca 0x71c58982d70301 0x12458e854d0ade 0x31403280390b56) (w 0x48414385a50bf2 0x24dc08182fb00d6 0x28ac06081808093 0x2a425283bb0eda))) (q (q (w 0x12440d882d0f76 0x134c03582870242 0x17e42d580c505f6 0x19445289370b4a) (w 0xe2024c1030072 0x1be024806b840e 0x1db2054c4d303d9 0x1c3c59b835502be)) (q (w 0x65c45a852f0a72 0xa0c1428193032a 0x11ac23485af06ea 0xccc280820d133e) (w 0x4b403282e31456 0x124081817309a6 0x3244ea40af8072 0x27640ae888302f2))))) (q (q (q (q (w 0x1cac31684a50eda 0x2ce459b872305f2 0x9242d782b9136e 0x8945ae855d018a) (w 0x20cc057854d0d6a 0x1cc3ca84d300ca 0xe408181730f76 0x40c0378173064e)) (q (w 0x27dc18b8694815f 0x2f605788290206 0x7ac2cb8b69128d 0xf32060c50509fe) (w 0x24d459c841d0946 0x1c39181638926 0x22b20b9c5af05c6 0x1664398889d0192))) (q (q (w 0x80c5b389230466 0x1db447088690e0e 0xe4c147834106aa 0x5cc342862d072a) (w 0x5ce1ba882d08b6 0x248c38381d712b1 0x1db43988a550552 0x3140b98199033e)) (q (w 0x1943c58317162a 0x2f441981030072 0x2a3a057c06f015e 0x4b44c640bd83d6) (w 0x5e6024803902e7 0x27bc09c8a5f0bb9 0x129c0cb80c90356 0x11e42d6873d1106)))) (q (q (q (w 0x27642a6859d028e 0x26dc5ae80190792 0x40c11282490572 0xf2c2388b1d0aba) (w 0x12401c812d08fe 0x134c03282e3015e 0x5ec2c989ec82f7 0x89412482b913b2)) (q (w 0x2bc58e855d0206 0xe940a380c682f7 0x5ec56b846708d6 0x92415c89b70646) (w 0x894269806505c6 0x4b423f8b5d0206 0x2c742ae80490072 0x7040d640c7815e))) (q (q (w 0xfcc06380110376 0x5e401c80af0206 0xf9c4cf87cc818f 0xd944c9879315ca) (w 0x4b406383270bf6 0x5e405780490206 0x31e05782370072 0x14c23f8a550751)) (q (w 0x2b041da88951892 0xc5c024812d03fa 0x51e06380390206 0x2941d482030521) (w 0x18942538ab882f3 0x1840278139159e 0x13e10183cb0466 0x15d402784990dcd)))))) (q (q (q (q (w 0x3a423f81790a9a 0x51c60f80c901e2 0x27dc48a8049025a 0xe40d18103062e) (w 0x3ec062806506ea 0x11fa063c0af018e 0x4b407880e902f2 0x2bc02481030072)) (q (w 0x11fc52a817881f7 0x29407d8a1b03ae 0x2bc0248039025a 0x311a07dc103062e) (w 0x3c4074847f009e 0x31fc15c83390192 0x15742ba838b183e 0x17e406280fb0a9a))) (q (q (w 0xdb4024812d05c6 0x40c48a8317018e 0xe405781a300ca 0x5cc26282b4809f) (w 0xe402780490206 0x2bc21c85db024e 0xe40d180ae81f7 0x51e226847e824f)) (q (w 0x5ce19a801904b9 0x2cc20bcc499015d 0xce44db840102e6 0x15341c583890572) (w 0x2b945ae84d3163a 0x40c3e38851104a 0xb8c01c804f018e 0x2bc07d80c500ca)))) (q (q (q (w 0x27bc06040fb82f2 0x267c2ad8a990986 0x1e4c23f8ae507ce 0x3ec2fd899311ae) (w 0x2bc0248103025a 0x49c032803906da 0x4b44c680c7009e 0x24b2024c0490072)) (q (w 0x2bc024804f8932 0x1bc22d8ae5064e 0x1be05781030072 0x1bc057804917fd) (w 0x1244fb804e80df 0x1bc0818317015e 0x1be34288be8093 0x2e92057c0f9167d))) (q (q (w 0x4e41a586790432 0x24bc1c9834312ba 0x30615681a306ea 0x7da063c34d0b7d) (w 0x248413886270196 0xb8c0038199043e 0xef418e40cb81ba 0xb8c4fb85fb0cda)) (w 0xb1401c812d00ca 0x9fc46b40fb8092 0x2c42093c28b0bf6 0x5ce3ca812d133e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1491011),(4,120411020517526),(5,767548818549701477222871900166),(7,127008962437301),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,20106723535091665441359745146522116118),(21,16912449623),(22,7674638256168252850309),(27,1613965),(28,16711999512),(31,138550613057660),(36,16711999540),(37,75264155427950332706742297),(38,4401753353801517744990785513848969),(39,16912711777),(42,138553766936679),(43,15436669071),(46,140203236565127),(47,1026907036435193956),(49,1015895),(50,16711999542),(53,136904701583574),(55,1950111969126514713),(58,936832844864520327),(70,1135015968889602169),(72,623981326038050252678826721424),(73,8707709976289488240677),(76,7969961814928219381896),(78,828762948898177174),(79,138553901154345),(82,1121527164602957921),(83,3445638017387039262691178680085681207889010732),(84,127008962617508),(86,67103315912816914985099409),(87,10330613560679451492371),(88,67405289149334536252956812),(90,15237402456538739040278),(93,8523364137141049639047),(94,140203236311079),(95,1265581322467655735),(96,34896920132503732609760281629438988004670117675014),(97,37726371510164027197026087488318415784874470653996),(98,139654688727166),(99,279253417023741977),(101,138846505399352649728444505383205689507846),(105,15436415097),(111,2287643992259769401373),(113,2072663),(125,9335174024610459173021),(127,122056328028307),(129,1474612),(131,15436906617),(134,11806488217657130016797),(140,5679337159514505195038023350485017),(141,1062976521022046373),(144,16913186940),(147,139104932913381),(151,1062190941012775684812910567445),(152,1724912745834659862),(155,4828255632155160073100154074422081500387541031),(157,1148557009912316066),(159,794711),(163,120411087593624),(164,548888),(166,77380587548281789421469853),(170,126456051998774),(176,932349587209011350),(177,7748194943148349934483164040282167),(178,126459139391609),(179,7181353014),(183,828755251175686193),(185,5192923326018178932960462205878297),(186,76168968238295280820322444),(191,851281496253997222),(194,66527768715296),(195,855785096552194183),(196,833265997897203765),(200,114859316629765052390809620),(216,114852638899400971724890144),(217,567659611894114294978831787170373013356594),(218,218259904036963),(219,1153061709319692450),(220,9335174028460025053329),(222,139102583586856),(223,1335320),(224,15369609379),(226,7674624745370176069774),(228,63473212971790566438557358302467293212),(230,10201571352),(231,10773348923201055662084),(238,828761848849604741),(242,810742502202318980),(243,117661570228358),(244,1026918033095172228),(247,8707750515283405938852),(250,3800277004653611393031),(260,1040455773166428295),(263,1035923583082487942),(264,1035927981531652230),(266,138550612819992),(267,193520556818449),(269,9335083921280756629661),(270,4686036011202611175479),(274,127008962420909),(286,307041168527758110209454997532),(288,15089999660526044921902),(289,15436030048),(290,16980295776),(291,1720444882952634419),(292,102266259734690),(297,14020966716627682312237),(300,563016477566214180),(301,114859316620748507757060116),(303,3210048753788418170905),(304,8412152194057900466201),(305,544968543952085017),(306,12214837302),(307,1441220603456757777),(308,8449626698792509481108),(309,69219341984059482428383380),(310,9187451425194189971481),(317,115465919361883271307444302),(320,1130525566757953671),(324,13691822217),(326,138553766740065),(334,837766848812695697),(336,38387305919393554017624089),(337,169328750534681),(353,136903560462488),(358,130870905833618138468745240),(360,1387177408398270484),(361,833264898385575991),(370,139103657705574),(371,125354527105048),(373,93694924139367856106307605),(377,9408879927867479441540),(378,139104865665144),(379,69822513563232643302219912),(382,4686022490505305563183),(387,74960411403106120388247702),(399,113949781466451338357882935),(402,113945944534679554886189109),(403,139104932896936),(404,140203236565190),(405,1396149423549374502),(407,126035017979635242799349786),(410,8338856175002692501651),(411,76774980719648480066453646),(413,14093884495994609393686),(414,8781690633207967834281),(415,860288146155643045),(418,1819512527667970077),(424,1072088114281993254781722206246),(425,381137354677211693627729465520515555991570),(431,9408825870374608806038),(432,8449437548707872874653),(436,140203706269883),(437,76170850062907523632218265),(447,1148522920622260386),(448,15302156409),(450,138551150108828),(454,11363748326797423681556),(460,17114833125),(461,3911115110478472429574),(462,130869393092517703228522517),(463,65289927187904617560219783),(464,139103590449189),(465,887298196832829572),(466,896305396087570564),(467,950348591616016516),(468,124804368744580),(470,1148557008704020642),(474,127008761045161),(475,13691822212),(476,15302434948),(482,3800421137435417001991),(487,126457864577158),(488,274854728797776962301364633666),(489,1031444175261311109),(490,4686017983609290563604),(491,4685936917164583174191),(492,77380034145959580081266857),(493,138549740183592),(494,1441185968907722784),(495,186922479812617),(496,15385134050509878386741),(498,1576329145255452749),(499,981897982156013608),(500,1441185969645789209),(501,8449455562006065258644),(502,15053020595190753755202),(503,29319919473846178935898129),(504,923326993851793540),(507,932334193106534532),(508,16644022392),(509,140754200354879),(510,986377388634980484),(511,119860593524899),(513,1639370194458026028),(516,125909249695949),(517,9371981930071911170222),(518,9408970008103478436002),(523,37782842923994754416951300),(533,8523413694331284504783),(545,1130507972356915350),(553,14362320982),(555,1261030437799796756),(567,113260906021007),(570,972895731106242695),(578,224308828790845),(580,1031424932129742981),(603,140204712960188),(604,140754602934447),(618,1040457422433755271),(623,12544240888116188323860),(625,4611965271844411670550),(629,1035908187637710949),(633,1387141674538803220),(636,140754468438189),(641,1148522920622260345),(643,6789217066326523355289),(661,855785096552431769),(665,1711436586065633325),(666,1639370194458083372),(672,936861435589664925),(676,8523220015354763034774),(677,124830114095222515898785879),(682,1648378493358686254),(683,1153061709118496990),(687,140204712845519),(692,767611684168060962188527058950),(694,1144045712428351662),(711,1927607717301207090),(717,139103590449315),(724,1153058408234418329),(731,15301812320),(740,124826203052176779900239909),(741,1040432131384615062),(743,9482766002593493065876),(754,9482775003198496850098),(755,69521425950599287018021011),(758,126455112474720),(760,633902377621617324592161013894),(761,1040435979809628329),(767,1751936540138848260),(768,1148555359906676919),(769,1769950938648330244),(770,1148555905367113890),(771,129754184147025),(772,32038674262801896899411984),(773,1823994134176776196),(774,1842008532686258180),(776,3449113),(777,2629913),(778,1153061709319880894),(779,3547445),(783,3252503),(784,7748456756011550802067),(785,10293760624173689438274),(789,3514649),(790,3547417),(791,3219739),(793,3514653),(798,3252517),(800,3186983),(802,3252519),(803,124830113842996195069714457),(805,15302197369),(806,1769972931565568044),(808,1783483730447679532),(809,14352044320389790793794),(811,1842030525603495980),(812,85771571437601),(816,1878038431565905940),(819,51177427936563469212387987540404125700),(820,1441184868859060241),(822,1153060604506030237),(824,3547447),(825,14499618272979467206722),(826,14942340130748496445506),(828,14094708658021262041135),(834,3547457),(835,139104060145787),(836,139104932782233),(840,8120721461),(843,1031423831812808851),(844,1878068121400131634),(846,1153052360249286825),(848,3514709),(850,3210048754887929675801),(853,66524480405536),(854,1396146124611698710),(856,311992929976338370547801489474),(857,3318111),(858,140204444541154),(862,3514721),(865,1945622115810689074),(868,127008962543780),(869,846763051877277829),(870,1035946675980648595),(871,1441205211233746973),(873,125358687854678),(879,756685010740740136),(882,1026900988382969956),(883,1134987379439861884),(886,7969822190145161576581),(887,227056332455986),(889,9408807865323961450646),(890,4095636594410358423596),(894,3449209),(898,684627416702812184),(899,80273342496864),(901,85772108308504),(904,1117012568181407864),(909,1026913084218744856),(912,1153060606586519697),(915,1144014372185038888),(918,127008962355364),(929,999917328870719671),(942,563016477431971876),(943,391843407708004377),(947,828762947891413139),(948,4686035996358532849689),(953,10330320810210863775751),(957,1837526928593633346),(959,11363649242107861958661),(961,67102135271651103778979985),(963,1148536114761842854),(964,8449437547607555735699),(966,77075810226508334890238102),(973,1153060608197542061),(975,1116994424628510761),(976,1787965337627672585),(978,15301664864),(980,85772108308513),(984,1148555359436914871),(993,1842030525804879918),(997,1148544913942167758),(998,1153060608331530428),(1003,968375087236694163),(1004,138553901154425),(1005,139104060465340),(1008,1261061223655587857),(1009,139103590383780),(1010,139653278580857),(1020,1157556511243518116),(1021,125356540370998),(1025,138553766936697),(1026,9408654724793481052317),(1027,101167352012950),(1028,126457663250599),(1029,6936791021115223023769),(1032,1116972980930379896),(1034,38388006922689952879124528),(1036,1148544913740587177),(1047,828762947891437631),(1053,828762948696850585),(1058,8523395679932774629508),(1065,18135842811238431282331656),(1072,105016045478050),(1074,2892057),(1075,855785096552554646),(1077,1720444885033271358),(1078,188022797295638),(1079,1720444882952806462),(1081,1387141674136125465),(1082,1387141674270367769),(1083,3383639),(1084,3383607),(1085,2547993),(1086,18740379584583234373206036),(1087,2287643992258695602198),(1088,3416445),(1090,208924121587765),(1091,130857387319462),(1095,186923755388948),(1096,2150098843603716468584700197396484),(1097,1396149973036736534),(1099,1144019320726470803),(1101,3383679),(1103,140204713124076),(1104,8032705751221024314995692940820509),(1107,11437553349376742924335),(1108,126459139006560),(1110,153933305774097),(1111,69822218352273219801628804),(1113,38387453493361538668937248),(1114,8781713155606768435381),(1117,3416405),(1118,139103590695108),(1119,1441205211233648665),(1121,4685909891718528278550),(1123,1720444884831944759),(1124,66526292525078),(1127,2629943),(1128,7010469897823791005838),(1132,1441221703773904944),(1134,262470492037476332793191841836),(1135,7932928714643804070023),(1136,846777897163399315),(1138,1396163716931960851),(1140,544965795038658580),(1141,4686036011199792324653),(1142,707149264137011296),(1143,11807303344999421444116),(1144,105015844151461),(1145,3416373),(1146,1148544913740849359),(1148,140754468577468),(1149,18135842874288826065534996),(1150,84122774044768),(1152,1135033558257049641),(1153,1400686560898859058),(1154,1071983718196240553),(1155,16643784745),(1157,100066027905078),(1158,4685968442362444513312),(1159,968378385838825650),(1161,138548666441752),(1164,8449626696043126374533),(1165,923334141616988300),(1167,4685743240939995267094),(1168,229252738228253),(1170,77380661434337277001351325),(1171,1153061707238965410),(1172,15090697696477651927065),(1173,15435866208),(1174,138548935098465),(1175,1396185707164614694),(1176,544988885386919961),(1177,98966516727829),(1178,1720444885033271351),(1179,16980582616),(1180,122408425186410819356295234),(1181,274854729019115366590001463342),(1182,17114800344),(1183,572025877991907383),(1184,1724930340168548422),(1185,1153061709319880926),(1186,3137847),(1188,8449437547608159789189),(1189,1139514621721690274),(1190,846777897297813668),(1192,314470321470415540720478142508),(1193,1387141674270367780),(1194,828762948898160788),(1195,1540282755446136851),(1197,139102919516317),(1198,1441221703438303264),(1199,1139536614974398628),(1200,1396149973036736550),(1201,1139514621251829917),(1202,17614218290707897049534109230584750124),(1204,828762948898046100),(1205,1126024165750956215),(1206,1711436586065690677),(1207,3514711),(1209,10330415389651463372805),(1212,1396185707164639270),(1213,1860056471401062438),(1214,1387177408398270489),(1215,140754200215704),(1217,188022797295686),(1219,140754199961781),(1220,2287666510258040471572),(1221,1787965337157812228),(1226,1720444884026351671),(1227,62870636653085369849487502),(1231,1040450824827363480),(1232,9334836216703174738065),(1234,9445881505702342918306),(1235,25994340335139282386731012),(1236,9335183031809378451618),(1237,9298280511169976664088),(1240,1950091627557322772),(1241,828761849185280148),(1243,1017933926738911410),(1244,136354877866025),(1245,84629271732816998652125189),(1246,7748434238013413949587),(1247,26296424243129542303227924),(1249,4361173682034490242070852326752391),(1250,77075920911479125554020514),(1251,139104932405401),(1253,1040433780048076967),(1254,1387138925356941337),(1256,1121496924677243028),(1257,544983388365709337),(1259,14610298737421724516418),(1260,851279847053607069),(1263,141303955308668),(1264,1387137825643986969),(1265,139103590695076),(1266,2531609),(1267,69822771817656272775520404),(1268,1121499673590669476),(1269,140204443983974),(1272,1121500773102297238),(1275,16980582584),(1276,136903627563161),(1278,127008962560166),(1279,126454307168284),(1280,7895967656007152246870),(1281,1720444882952609847),(1282,14647012062339038109700),(1283,9334881263145278742681),(1285,544987237797257241),(1286,846777897163235461),(1287,846779545021554836),(1288,5172633490890096238072543470485671),(1292,1022420481855627428),(1293,1022418282630906004),(1294,8523224525002509566087),(1296,8449437547608159715461),(1297,828762948898250902),(1299,6494006103054195196039),(1300,85772108734599),(1302,1720444885033402430),(1303,66524614623264),(1305,238048428556320),(1306,9335115446478148223133),(1307,1130533264211607716),(1308,923334141617086609),(1309,11275280487),(1311,1153061709319880919),(1312,8449626701541020082338),(1313,7563957791726800871560),(1314,1878038432035807252),(1315,1441221702901375008),(1316,34714098371530974360876913147404806476809793323014),(1317,139104060145843),(1320,9408978992213727133853),(1322,118209647976595),(1323,1396163717401862163),(1324,1396149973036507155),(1325,13909236883231651323929),(1326,779215654804922503),(1329,11437553330685045284889),(1331,1720444884831576111),(1332,123622995529544924586516488),(1333,9150292209824074612856),(1334,140204713033950),(1337,139102583701558),(1339,544953148775759880),(1340,1135029716073300092),(1341,1585320401457242144),(1342,252559716987521837668862312452),(1343,824258247879999636),(1344,210015244501051),(1345,115465402853049207104331808),(1346,1441221708136013856),(1347,1004420926618452022),(1348,108312969494662),(1350,1148555359436914878),(1351,140203236311206),(1352,115461676867485035196833886),(1353,968378385771675814),(1354,14093884496543492988990),(1355,1261030437329993745),(1358,14647106643980540108804),(1359,1130504673687797908),(1361,1441221702968533024),(1362,127008761110703),(1364,2287666510258040471577),(1365,1148548762098712766),(1366,136354743648297),(1367,29319919473846178935898120),(1369,119688342092277903713206338),(1370,2287666498711490576404),(1371,2287666498711490560008),(1373,139104060145851),(1374,9408825870374407446678),(1375,15301812327),(1378,999917328065020051),(1380,127008023109798),(1381,77380624464301681355915438),(1384,138550679707702),(1386,139653412798585),(1388,544953148775776276),(1389,6789217068525815013509),(1390,115465033918169381509677135),(1391,7564011834922329342097),(1392,936844940499099788),(1393,15301607465),(1395,6493974569610130817159),(1397,1396172513025081391),(1398,126454038732824),(1400,125354795540508),(1403,1585320401456799761),(1405,130881457555906122228359190),(1406,140754468946149),(1407,6198813159129051332648),(1408,125907840303268),(1409,51177306242105847302383458256748167174),(1410,972878684850626695),(1412,1139548160047677613),(1415,6198813158030546354216),(1418,17114800312),(1419,129757876101316),(1420,6457112614906776092808),(1422,1121527164602982497),(1424,572025880273862718),(1429,544965794837348374),(1432,1126026915805282482),(1433,1387141674270367764),(1434,13909236889828251312135),(1435,119860593524832),(1436,1720444884832075831),(1437,1823994134646661126),(1438,140204444541157),(1439,1261061223655587860),(1441,139654889193569),(1442,139103724937380),(1444,136903627546777),(1445,824258249356419222),(1447,140200551743650),(1448,1031427681043259561),(1449,139653278580839),(1450,1400689311288770615),(1452,125909249327253),(1454,127008962699471),(1455,3539065),(1457,140754602811582),(1459,1040455773166313607),(1463,1396185707164614678),(1464,1396185707164639254),(1468,1153061709051388094),(1470,1648378493358686257),(1474,11437373172956055117849),(1476,130857387704455),(1477,7932928714643804045465),(1479,1261037034399776776),(1481,846844681832268992830538719254),(1485,7896134314484615553175),(1488,1878056573977665561),(1489,1338760365869130634451910846971913),(1490,262474118076930293647676858374),(1491,175934678728736),(1492,1819524075560099884),(1498,229254953058324),(1499,115461750888651257893732446),(1500,208915598770235),(1501,846853755896435891037435772948),(1503,93695846661227923003334678),(1504,1387164214124453908),(1506,1139511323186667673),(1511,1387137825308483604),(1513,262473513614020486333089488900),(1514,1783494179029631042),(1515,140203236565158),(1520,1819512527802261548),(1522,1135026966690889852),(1523,1035947774888738918),(1525,125909249401001),(1528,1387176309222187044),(1529,32040297805993102333558828),(1531,1819512527668027438),(1532,98966247833621),(1534,1540278906819895303),(1535,92369446510632),(1536,88520954478620),(1537,88520953921552),(1539,756693258352263196),(1541,102266461036706),(1544,105015642783906),(1546,6678405983748827086872),(1547,140202699489376),(1550,139648446742625),(1555,100615448461408),(1557,11363685274753373192237),(1558,14094753694022032130095),(1563,140754468692156),(1564,762659319474222659128772468740),(1567,1148518522240155671),(1576,127008761045158),(1578,136354877866085),(1582,837764099563708551),(1586,55617266207344130883035289),(1587,1139511872942481555),(1590,572010484828921881),(1591,14093884496541143916583),(1594,9335183031808640229538),(1595,125355600846944),(1596,127004733988935),(1600,15384854802590949605381),(1601,139105067114660),(1604,1035927981732978822),(1608,136349911810145),(1609,37782842924017846845816876),(1618,139104932896956),(1622,85768349687833),(1623,169328482099229),(1628,15436906537),(1629,67102135271651103980306574),(1631,9187302803108221173913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730338 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x256c0b9814d166d 0x32c497414d8f2a 0x21fc33580f901fa 0x5343b681991242) (w 0x84c15684ef06ea 0x267c1ff8c748197 0x1f342dd853f0a7a 0x26241a085d50bb2)) (q (w 0xab409681a306ea 0x1ac1d780cb01ba 0x194171831d0bf6 0x4b44fb8049058a) (w 0x3ec3b740cb8072 0xdd44c480c70682 0x32c3cc88290346 0x3740938065055a))) (q (q (w 0x1dfa063c0490072 0x32e036897313ca 0x15a42248bb50cd5 0x1c3228a051316) (w 0x154c45940fb85c6 0x2acc4eb8651086a 0x19bc3158134824f 0x281407d8b7100ce)) (q (w 0x37415682e3000e 0x27ac0db40678a32 0x31c06285f509de 0x364065406b80d6) (w 0x32e1a18988818f 0x302035c06b126d 0x30644d862b0cfe 0x19402482c504d9)))) (q (q (q (w 0xb0419a40d98072 0x53625e8b3681f7 0x5ce2d78b5516e1 0xe409682d300c9) (w 0xd4a0bcc049058a 0x16b406280bf06ea 0xb042008b310bca 0x1534269806501f6)) (q (w 0x2dc01c81a3163a 0x2d9c37383b51482 0x21443d5842b02f2 0x16ac2d284d300d6) (w 0xe9c26a8178816f 0x1ac3d580b7089e 0x76c3fc40b78b56 0x2c742d280b701b2))) (q (q (w 0xd2c09340b789a6 0x2aa424684970686 0x2fe1ba806780ce 0x1c27781a313be) (w 0x12442882ad05c6 0x84035803900ca 0xfec03380c481b3 0x8406c81a3127a)) (q (w 0xab4171800709de 0xe4032804910a2 0x1c05f406780d6 0xab40d180c705c6) (w 0x2fc17980c4817f 0x21443d5806509de 0x19c024803900d6 0x19e05b806b107e))))) (q (q (q (q (w 0x164453c89df0bd5 0x20fc05f80c5014a 0xe4024806b10a2 0x3142ac84ef00ca) (w 0x214403284ef017e 0x1ac41f80490072 0x23cc43c80c0814b 0x11e205bc65f0cca)) (q (w 0x51c25e891909fa 0x139c1db8be50ae2 0x27340e186c90152 0x3dc07e87c7016e) (w 0x3141ba887f0542 0x1c27786b50ab6 0x2144032812d05c6 0x19c024806b01ba))) (q (q (w 0xe40d18b1d09a6 0x2ce2033c499014a 0x128c61685330186 0x19fc38e8717126a) (w 0x21d45d0865f0c2e 0x13bc06285af06ea 0x19415682e3000e 0xd3c414882d0072)) (q (w 0x29603588330092 0x155c4b084690179 0x1ad42fc859107f6 0x1945d0866b127a) (w 0x1241a788290072 0x296052806b1066 0x1c5c12940a9967a 0x23cc30b80a70cfe)))) (q (q (q (w 0x1c43a84a30926 0xdd42d7834f05c6 0x20b405480c5014f 0x1ac419803900ca) (w 0x19c05284d70092 0x1ac24c882480cf 0x2e92033c0671036 0x189443c82ef04ee)) (q (w 0x14066887d0266 0x12c18e4005855a 0x4b417185db162a 0x12e0328049058a) (w 0x1ac01c883300ce 0x29446180c4814b 0x40403580491066 0x1ae032803900ce))) (q (q (w 0x2961ab8c2b0b99 0x18b435386a11775 0x111c36186990b1e 0x404156852301ba) (w 0xe4033804900ca 0x24ec202896c8153 0x12cc25a82751102 0x298c3b481730cd6)) (q (w 0xb8c003834f123e 0x12427785af0202 0x16bc054803900ca 0x1ae033806b018a) (w 0x12e01c80670096 0x2c5402583d9182d 0x25bc23283bb0ab2 0x2de41b68b850cde)))))) (q (q (q (q (q (w 0x16442ab84a70092 0x19408085f90d6a 0xc74035803900ce 0xb1409682e3162a) (w 0xe403580650092 0x12618b81028073 0x2622025c37509c5 0xaa032c2ad06ea)) (q (w 0x2542015c0e3094a 0x19c44b04067892e 0x162426f89e080d7 0x22ec38186170b16) (w 0x20a054c0dd0df6 0xf3a016c0b3005a 0x21c4cb80ab00a6 0x1b8413d408380ae))) (q (q (w 0x2ae21a84c90ce6 0x1f1205bc1b11751 0x1be205ec7bf0072 0x2fe1ba870315f6) (w 0x40a060c4c5124d 0x27c408140c381da 0x36626183e6818b 0x2d8a076c2bb0205)) (q (w 0x35447740fb8bf2 0x9345f841278332 0xd2c0c2839712da 0x5e60e88102828f) (w 0x40a0bdc3190205 0xb74081418185b2 0x6160ee81028307 0x40a0cac8670205)))) (q (q (q (w 0xc3408141ad85b6 0x6de16f81028363 0x3d20ddc2e10205 0x3c408140f5858a) (w 0x3a6074810281e3 0x40a073c0e70205 0xc5408140ef81de 0x7460eb8102838f)) (q (w 0x40a0ebc3090205 0xadc08141dd8616 0x7b615c810283c7 0x40a0fbc35b0205) (w 0x764081420386ba 0x77e0ef810283b3 0x792103c2c50641 0xb5408141e5858a))) (q (q (w 0x8661b28102841b 0x40a10fc3630205 0x27a40814237929a 0x9b64b4810284bb) (w 0x40a13bc9d90205 0x261c081427b93a2 0xa1e506810284ff 0x40a145c9b30205)) (q (w 0x288c08142919296 0xa8651081028533 0x40a15aca190205 0x295408142b79436) (w 0xaee3c481028573 0x40a160c3610205 0x252408142d387d6 0xb5e56d810285ab))))) (q (q (q (q (w 0x40a16cc9550205 0x202c08142db8d2e 0xb7e5a5810285bb 0x40a170c4890205) (w 0xb145fc42f9978a 0xc26162893285f7 0x40a185cc150205 0x2014081430d8b96)) (q (w 0xc5e4708102862b 0x40a18ccb510205 0x281c081431d98ca 0xc8e63381028643) (w 0x40a199c3ad0205 0x2d2408143358be6 0x5d616281748673 0x40a1a9c5cf0205))) (q (q (w 0xb14048435b93ce 0x9a613481028123 0x40a162c36b0205 0x22d4081400f801e) (w 0x27604e810286bb 0x40a01fc03f0205 0x8540814361953e 0xd8e2838102842b)) (q (w 0x40a1b2ca7f0205 0x16344f04103844a 0x9c012822588b2 0x177c1e8886a804f) (w 0x3204167436b8b5e 0x1c0c30b86fb01c2 0x165c50885048713 0x23d42b289050b22)))) (q (q (q (w 0x16721c5c3c70982 0xfc21d3c5c103da 0x7dc0db43ad82b6 0xadc27441b783da) (w 0x9061a38240877b 0x96e479888104b5 0xbdc457817f050d 0xcd408f81251822)) (q (w 0x5fe10081d7061a 0xfc2143c3250b41 0x14d217bc0eb01ca 0x208a186c96d080a) (w 0xcd62298825138e 0x208c01c8513103d 0x15f219ac3350f72 0xcd21a3c61510c2))) (q (q (w 0xad45ac43c18a36 0x1ee40ec82d3078f 0x206a169c3410782 0x1a140b78397033a) (w 0x30c3b585a10e06 0x28040ec82d3066a 0x28040b743c985b6 0x2caa0b7c1d905b6)) (q (w 0x8ae14e822b03d6 0x1a141cb81a51035 0x3dc115872f16be 0x280416983350f22) (w 0xaac16c87e705b6 0x7641e4818303da 0x65c355422b82de 0xf240b7822b0296))))))) (q (q (q (q (q (q (w 0xb6c50082d3066a 0x5bc1e087b882df 0x8ae608830482df 0x2da14ec8e90fe9) (w 0x1a141c986fb1102 0x36205bc5a10e06 0xd0c27940d9897a 0xb6e1ed87ba85a7)) (q (w 0x12643dd43c1864e 0x2edc24680668793 0x181a033c3410696 0x9345e943cd851e) (w 0xf342ee85870592 0x2a043e084cd0d56 0x1e0c51c80d8879b 0x1f1c3be836712c6))) (q (q (w 0x11d206cc0630f72 0x50e4d0820f0286 0x2541028aff11a1 0x164c54884430286) (w 0x1ca406c85d70d96 0x19c1c483cd034a 0xdb41bb872705f2 0x45c3e385db0efa)) (q (w 0x226c54087030c2e 0x126c60387610df2 0x1ee42d087010d7a 0x19e3da84ef00c6) (w 0xe7439480d90f65 0x8641c982cb034a 0x91c2d685d70682 0x1d8460380670bc2)))) (q (q (q (w 0x1a1430b889b0936 0x168438186f9022e 0x18c3dc87c70e82 0xf243e385370f76) (w 0x19e26b83c10f8a 0x1bf42d083c10f89 0x50e0de82da81b3 0x2bdc39481ab0059)) (q (w 0x28d413e8285040a 0x14dc3be89510496 0x1d8424b848d1502 0x68c26684330936) (w 0x1ed409483070d76 0x50c2ed872706da 0x19c09680d90e3e 0x862016c2db064e))) (q (q (w 0x2edc2c3834110e6 0xf7449842058bba 0x1d841028951005a 0x68c24d848d092e) (w 0x2a0429b86810f6a 0x1c0c30b80d90e3e 0xb6c19387c50b42 0xf9a016c7bb00ce)) (q (w 0x227c26084bb0a86 0x1f141ed813b037a 0xb43e4877d1476 0x19e51d87c4805b) (w 0x1eea06cc0dd1159 0x258c343402d805a 0x13345ff8ae10156 0x2bdc0d1848d0e52))))) (q (q (q (q (w 0x1ed43be87c10f76 0x1c0435e86f91136 0xe43e287c90b42 0x1ca45ff81ab0f7e) (w 0x100420487bb15ee 0xf438083b70d7a 0x2d1458b85a1006e 0x1f1426983990a6e)) (q (w 0xb43df87410072 0x2c3c4d040ab85b6 0xedc204807515c2 0x300c3b08037007a) (w 0x85c24d8b170e52 0x12643e38537168a 0x168438086bd0f76 0xe43e284d30efa))) (q (q (w 0xb601687bf0156 0x2ffa055c24d12a5 0x10454481bd81fe 0x422020c02d094e) (w 0x111405f84590172 0xf2c10484790f66 0x116c02081bd0dbe 0x4b41d586fb1176)) (q (w 0xedc20086730c3a 0xf44228481022e 0x12ac29b84e5168a 0x1f142d087c10f6a) (w 0x12c41ed84d30072 0x15343be802d094e 0x1042ac87c88083 0x2e6007835c8083)))) (q (q (q (w 0x2a2442281bd0901 0x1df427284e7007a 0xb42698b89094e 0xf6c29b80390082) (w 0x70c112402d8f76 0x37427284e70756 0x2fe06e82ea8083 0xb43df83c100cd)) (q (w 0x11c449402d8286 0x19e41a2404792c2 0x192c28580bc80cf 0x2f9a016c02d0f7a) (w 0x2e9205ec7110072 0x2d9c0164143808e 0x31bc4b041bd8a32 0x8961bd88791136))) (q (q (w 0xb403e80771021 0x3c0bf871a849b 0x3a0bfcaed0e7e 0x2bb40a484ef050e) (w 0x9f61b685150e9e 0x1d6a142c3190059 0xc9213ec27d070e 0xb6e2d0828786ea)) (q (w 0x1de41d3846d06d1 0x17fa17cc1b70ed6 0x15a2183c0f901fa 0xc1c3568b8f008a) (w 0x11661c863b0c82 0xe4183c49910b1 0xc9e01c8c908633 0x1121a2c0e3104d)))))) (q (q (q (q (q (w 0x1c0c338862d0c2e 0xf4c58040458b42 0xab4022437b8026 0x105c1e281b4808b) (w 0x25b424989d709ba 0x220425183e112a6 0x111c1a785af11e6 0x6d606880e1055a)) (q (w 0x69c21d80a307c5 0x117431c89d70736 0x2ff44638a9d0966 0x1c741c9839116e2) (w 0x19fc335868b0d4e 0xd3c07080d1036a 0x12642d784a5088e 0x94c20140a3927e))) (q (q (w 0x1b64447845912da 0x194c350867f0e2e 0x128c33288f30c2e 0x24fc0518b330926) (w 0x28e223834f0b5e 0x6a40b0846f11a1 0x329410689f681a3 0x1b450288a081c3)) (q (w 0x1af409c8133093e 0xcd44bf41338c56 0xe3a0b0c5fb0b3e 0x299c55141b597c2) (w 0x19d41f680b70482 0x16bc0d2849d091e 0x1be444d87030d0a 0x8d401640b78b42)))) (q (q (q (w 0xb415d8828841b 0x6b211ac51b0a2a 0x76401642418b32 0x39c076818283b3) (w 0x20ac16288288577 0x1e603c802c858b 0x11ec01c81110d99 0x8c6118802c8223)) (q (w 0xe260f583bb151d 0x131426387cb0b6d 0xb121c7c0391062 0x20c427787950a2a) (w 0x11542e442c58072 0x10345f5896d1052 0xdb45468aab0b5a 0xd3c3ae8b3305d6))) (q (q (w 0x1e5409682c5055a 0x185c33886f908b6 0x168437d88810e06 0x29b441980391062) (w 0x2242175c38f0ab2 0xbbc125837306de 0xa40f589cb12c2 0x81c59981c3045a)) (q (w 0xe4156834f0eba 0x168438186170ce2 0xe42db8830840f 0x2f5c08189ca85df) (w 0x15641c7836905de 0x302c175874d040e 0x20b4536883306d2 0x20c42ac87fd0f2a))))) (q (q (q (q (w 0x81e3f4838f0072 0x14041dd81eb1725 0xbc2175c10109fe 0x2aac1b68a5b0712) (w 0x19c42ac810105d6 0xbbe37c88770e06 0xd3c1aa82dd0ed9 0x8b216ec5990682)) (q (w 0x25821b7c1c702f2 0x2d3a09bc671026e 0x1db21b7c79506de 0x7f41b18373894a) (w 0x4dc14781c706de 0xdb441482dd0722 0x1ff44168aab09a6 0x1a14109855909de))) (q (q (w 0x1684177874d0e06 0xe4418838f1066 0x19c44b082c4826f 0xe441885a10e06) (w 0xb5c07383a4858b 0x16540e3817906c2 0xb5c1a7835085af 0xdb45468beb1052)) (q (w 0x7ac1b48249058a 0x13fc1da85011712 0x1c0c177874d026e 0x206c12288330b42) (w 0x1e54416838f040e 0xe441887e90ab2 0x17a434e8502826f 0x20c425d833d166e)))) (q (q (q (w 0x4dc1c585590072 0x20642c885590c02 0x16443d84207826e 0x1192162c1371032) (w 0x168437c8877187e 0x81c40d82c5094e 0x80448288870776 0xe44188559026e)) (q (w 0xe441884d318ee 0x536261814c826f 0xe5c1b882950cad 0x81e52387c30726) (w 0x91c59c841d0de9 0x9cc33342478b0e 0x1a1430b8393024e 0x2b6435587030086))) (q (q (w 0x3541a685a114ee 0x9ce44d836a824f 0x7e383819d003d 0xb163d48cad0e99) (w 0x65216bc0c306c9 0x66c3b642dd9822 0xb7c18e86590e62 0x3bc0a5807b0062)) (q (w 0x4b40df81dd032e 0x8d4383407b822a 0x8d608a83648337 0xfe12284a5007d) (w 0xfc46f85130059 0x39c00f8a1d1056 0x78c16b876d046a 0x8d603d811503ba)))))))) (q (q (q (q (q (q (q (w 0x78c50e88df01a5 0x4fc3b540d383ba 0x34e06180d305af 0x34c3ba847b05ad) (w 0x39c32c801f160a 0x1ec08a81dd0186 0x45411a826d033a 0x68c398401f83ba)) (q (w 0x6943a6407b8e4a 0xa9c4e140d3833e 0x5920eec1e30e0a 0x68c38380bb11be) (w 0x614160808703ba 0xae440381951822 0x1ec0cb81e30252 0x17b205dc01f01a6))) (q (q (w 0xc5c3838a5d143a 0xa646088277030a 0x5963ca81e3032a 0x22a463b83bb06b5) (w 0x309c07882a11192 0x206c0f1816501ee 0x1ec05d817f0346 0x289a05dc01f01a6)) (q (w 0x21c383825d11e2 0xdf407880e904ee 0x9b418182991822 0x78c3ca8831018a) (w 0x289c0f4825c82cb 0x9dc160808714ba 0xa6460880f10616 0x1d5c062826d0606)))) (q (q (q (w 0x78c0b281a3037e 0x1ec05d8169032e 0xbfa05dc01f01a6 0x304413b80311632) (w 0xa2c0d68183010a 0x6fc1858705010b 0x2120b2c16903c6 0x68c3ca8c2701e2)) (q (w 0x2ec092811f02ca 0x65c0f180d300f6 0x21600f82c5003e 0x2140d8817f0ead) (w 0x3a40bb401f803e 0x3c2f640bb82b6 0x7c0d1883118ee 0x7e04281b103ae))) (q (q (w 0x15ea042ca370bad 0xe427541258ada 0x7041db41658f4e 0xe020bfc3b90746) (w 0x594373817f0b36 0x1b9c0bf859b0dca 0x65628a86e482cb 0x6540bf83a91179)) (q (w 0x142c05e41958dce 0xfdc1f883fd032a 0xea445e86e502ca 0x1ea05ec6e702fe) (w 0xe4366407b81a6 0x47e08f862081a7 0x179a0b2c4a300c5 0x148449d417f889e))))) (q (q (q (q (w 0x6b61a7825a832b 0x132097c4af025d 0x16bc616404d828a 0x6fe44b89bc828b) (w 0x9a0e0c5f7068d 0x374005402781b6 0x77618d802c8017 0xb20f4c2a50059)) (q (w 0x5e401641d383a6 0x8d6188802c82f3 0xb212dc2a90059 0xa7c01642218442) (w 0x89e113802c8517 0xb2040c0810059 0x1f4016407f80fe 0x1de03b802c80fb))) (q (q (w 0xb20e8c1d10059 0x75c016429f861e 0x7e60fc802c83af 0xb20fdc1fb0059) (w 0x80401641fd83fa 0x7560ea802c8403 0xb20edc1db0059 0x8a401642238446)) (q (w 0x7fe0ff802c8453 0xb20e3c1c70059 0x8b401640498092 0x8ce119802c845b) (w 0x83a016c22f0059 0x84c0f2420f8426 0x626109818883cb 0xe4a002c0f90009)))) (q (q (q (w 0x2f2011ca2f0046 0x84e38380bd8932 0xfdc1fe80bd166d 0x7742d540bd87e2) (w 0xa865338608845f 0xbc41598279048d 0xdd459c853305da 0x82c48042478b5e)) (q (w 0x754016420b83fe 0x14c152c54903d2 0x1f64046851b00b6 0x14e3d5820b1006) (w 0x82e09487ab0549 0x8a4152c7d70425 0x1fc15240318062 0x1cb42a44229853e))) (q (q (w 0x79c10581290062 0x146c2698501084e 0x1eac40187d9011a 0x23614f8b8a8063) (w 0x29dc38180251361 0x3541a685a1024e 0xc6029803081ab 0x204c428819901a9)) (q (w 0x213401c884280a7 0x1334258877a824f 0x7a414582488333 0xa962fb89248417) (w 0x84a01ac03503c9 0x39410942a980f2 0x7fc095830485af 0x53c1cf82d685bf)))))) (q (q (q (q (q (w 0xb5e376811d02a6 0x150c4af81d51469 0xc3e01c892a85db 0x23411982bd0415) (w 0xb340ec4311853e 0x226c12343178386 0x1bec37c86711102 0x7440dd42478e06)) (q (w 0x80411440ef81de 0xc04141820e8453 0xa0e15f81230fae 0x1db218dc30f1051) (w 0x23b201fc0c3007e 0x54e0a7815300f2 0xcf61068c890461 0x45408988fd03b6))) (q (q (w 0x20ac09e850b1052 0x44e11781dd0072 0xc14181833f0465 0xcfe0fc8248827b) (w 0x1e341bf82bd060a 0xd6e0f4820c868f 0xe410881dd00f2 0x7a41164361847e)) (q (w 0xd860ee836106c7 0x1db42738597023d 0xc3c414802b0a76 0x7fc383835b0282) (w 0x8bc0ee836106c6 0x9240fd8212823f 0xfc0c181ed01da 0x18a076c1dd0f2a)))) (q (q (q (w 0x7e465f40a38146 0x3b41ba80a28283 0x4b422d882d0ffa 0x1e5408f81410fd2) (w 0x3b458a883481db 0x1e411840ed83ba 0x3b40ee82bb0426 0xc3e0ee82308307)) (q (w 0x20540268b4f1069 0x56c116828f0516 0xc3c03c80810e0e 0x1e543fe84a50eda) (w 0x18c0ee80391056 0x60c076811f045e 0x60c11587e88307 0x7743ca811f01da))) (q (q (w 0x7543d240ed8226 0x1fa41828c11023f 0x60e01c882b0f2a 0x56c0ae8c5d0425) (w 0x20d20c9c18f0326 0x64c1b68b4f0146 0x197c43b8983094e 0x1294164876d1802)) (q (w 0x1e543fe834f055a 0x20ac1df812d105a 0x1e92051c0630072 0x20ac08f80a303b2) (w 0x3b40e181130072 0x60c08f81408147 0x1e5407680a30fd2 0x44c0ee80391056))))) (q (q (q (q (w 0x20ac0ed87a48147 0x8c2076c0a30072 0x7743ca835b0282 0xcf407680a300fe) (w 0x28c006807f01da 0x20ac28981dd0072 0x143c418400d8072 0x76416c40a3801a)) (q (w 0x1684417832481db 0x20ac100829f0ffa 0xa7c0f1883a8227 0x44c051882b0402) (w 0x116c12288330146 0x1d9a089c00d1062 0x1e403f8213021e 0x20c428d8112821f))) (q (q (w 0x295c5244113801a 0x16bc50183790692 0x1ff41434141855a 0x20cc08987e90b42) (w 0x34418845b048a 0x300450741838146 0x9241a083550eda 0x195c134826f028a)) (q (w 0x6cc1f682ab0566 0x231c129803f0966 0x20b43ca87fd06ea 0x135c44087030d0a) (w 0x594051882b09a6 0x111c56e85af0df6 0x168437c88771136 0x91441981130fd2)))) (q (q (q (w 0xfe22d800d1062 0x2cd41f0814117e5 0x2b7401f88eb044a 0x20b43fe84d7088e) (w 0x185c33880a30b5e 0x21dc37d88810e06 0x1fa42d086f91136 0x116c12288330226)) (q (w 0x65201fc00d1062 0x2ce411d8bb90a62 0x51437a41418b5e 0xdd42d782531672) (w 0x16bc12986f4828b 0x26c59b4165896a 0x924045808f0426 0x5f40bb815f02ba))) (q (q (w 0x3dc19b87950176 0x30c0b2826f048e 0xd041aa876d1802 0x12cc25a8141028a) (w 0xdd44638b39094e 0x226c01f88290306 0x1bec37c86851102 0x44c3f485a10e06)) (q (w 0x1ff42ed85af0146 0x20c422d82451066 0xac3b6403f801a 0x1064230408b8186) (w 0x804280409b88c6 0x2ee10082428147 0xa7c05d810f0465 0x20a205dc00d1062))))))) (q (q (q (q (q (q (w 0x143c28a882b17ae 0xfc41a800d1062 0x1e403f819a821f 0x44e045800d1062) (w 0x544006845b08f9 0x96404581d111fa 0x914419820d0386 0x22e006883108b6)) (q (w 0x99c3b6815b01a1 0xdb40828b03052e 0xab44b086ad06a2 0x84c47e8731069e) (w 0x1e403f80810226 0x1a1441687fd0116 0x19c40f588e50c2e 0x91441985a10e06))) (q (q (w 0x22e006883108b6 0x13b42098539166d 0x284048835f17aa 0x65c0b581a70eda) (w 0x2a7412581470c6e 0x4144148b030c06 0x324014836d01ee 0xb444b086ad06a2)) (q (w 0x88c1a782ad04b2 0x7ac472808b038e 0x19c430b8881021e 0x168438186fb0d0a) (w 0x20b43fe80bb0fd2 0x20cc01f8835025a 0x116c0068831048a 0x1ab407b80d08117)))) (q (q (q (w 0x1db418e815d169e 0x1c0c342867104ce 0xfc41a87950b42 0x3441882451066) (w 0x2460f5873108b6 0x2443f48115068d 0x20d43ca82270442 0x53a048c28f007e)) (q (w 0x6a403f804d11fa 0x70c0648b4f0462 0xc540ae825905a2 0x1a1430b82670eda) (w 0x27143f485a10e06 0x914419803f106a 0xa3c22d800d1062 0x96c14580910e62))) (q (q (w 0x22c0f487950416 0xf9404d8964809b 0x1ff44ab844b0906 0x20b45f086b3007e) (w 0x182c2238b348137 0xd445f082e90136 0xd3c41687fd0396 0xa437c88770e06)) (q (w 0x116c122883304b2 0x90a014c00d1062 0xe44014882917ae 0xd3c15682cb0d0a) (w 0x1fa414787030c2e 0x91441985a1053e 0x71c006883108b6 0x96c1458091009a))))) (q (q (q (q (w 0x22c0f487950416 0x20c428d803f106a 0x8044fe400d801a 0x5e461382dc8053) (w 0x2b9a01fc79503a2 0x4f4118404d80ee 0xbfc430822c80ef 0xddc2a88a2c8117)) (q (w 0x9240bc820c8123 0x3142028c1fb00a2 0x74109409b83fa 0x2692009c0130032) (w 0xf40f2401989f2 0x28629b80b8803b 0x28da05cc1d909d9 0x2ee2a381e10766))) (q (q (w 0x632028c0510459 0x754396405780ae 0x15140ea84e681a3 0x43e03f8212820b) (w 0x4f615f811380f2 0x2720a0c179046d 0x4ae0eb81ff0256 0x5060eb821f0281)) (q (w 0x1b6a0a2c00d1035 0x41a0a3c1cf0c7a 0x12643ec414f8732 0xd7c009414f829e) (w 0x43c10641518de6 0xc740db828b00a2 0x7640e382bb0186 0x53e0a78242821f)))) (q (q (q (w 0x14e3ac80530eed 0x4a0aec1c702dd 0xc320b2c95b0a7a 0x25c0094147828e) (w 0x16c4159832e82d7 0x196c317864d02ae 0x5c10941578536 0x62008c01b0022)) (q (w 0xa9452880130976 0x20ca00bc5f70abe 0xa2c1064019925a 0x11cc22283e08037) (w 0x3dc07e860d090a 0xa8c0d18b3f000a 0xbca002c0dd0bb6 0x5143a640218042))) (q (q (w 0xa7c114807682f3 0x134c1048201023a 0x68c0128a768307 0x1fd4419829d008a) (w 0xeb2012c0dd000e 0x1814009818f0176 0x1ddc5468abd0352 0x32bc07b836d14f2)) (q (w 0x19c430b86ad12c2 0x176c3fa85a10e06 0x3fc1bd83f08177 0x300455e8151098a) (w 0x1ab44b080f706da 0x1c0c0e1876d0ce2 0x9942d082590932 0x17400880bb094a)))))) (q (q (q (q (q (w 0x7ac269809b16ba 0x53c1cc8bd70402 0x1740e6875880bb 0x17dc51f405d8732) (w 0x53c2ac88030177 0x54424c85b682a3 0x98c3f4405d80ba 0x804012834f0932)) (q (w 0x13bc26b8bd70732 0x2a1c4a14025829e 0x5462ed87f50bee 0x54410088870f0d) (w 0x29e400241518ab2 0x2a405d88851066 0x11431686171102 0x1c12a87030df6))) (q (q (w 0x98c01085a111d2 0x13bc2ed815105c6 0x28a002c0dd0ab2 0x126413187fb026e) (w 0x12040128005069e 0x442cf805d025a 0x1b4a002c14f0ab2 0x8603181210732)) (q (w 0x12640bc80250b6d 0x602002c0050042 0x26c18a402183da 0x6440184d30206) (w 0x4424c85590176 0xbe200cc14f000a 0x2d6404d8249094a 0x134c194810303b2)))) (q (q (q (w 0x2ec419845b0bb6 0x440a780050ab2 0xbfa00cc0190b6e 0x78c0eb8201070e) (w 0x441998120804b 0x12640a78019000a 0x282c25382ee808b 0x5e42d080250fd2)) (q (w 0x53c00c80451036 0x2b7a002c51b000a 0x26da00cc2f7035e 0x3c414402583da) (w 0x11628885171056 0x12dc05d85610521 0x182c59d80ae80bb 0x2e8a054c2e3000e))) (q (q (w 0x16423c40af80e2 0x76401640599012 0x53e2098012826f 0x2bb20a8c0830e85) (w 0x1f5c089418d8412 0x2f20c7c2010622 0x4740a540bd81d6 0x2dc1504193853e)) (q (w 0x5ac05940b7950a 0x96c059c1ab1486 0x2ce40b3416b8102 0x4a0cac5250a42) (w 0x96c52180b3087e 0x84c07581928167 0xb7c18082bf0226 0x39405e40eb853e))))) (q (q (q (q (w 0x56c08940bd8022 0xe342f140e582ee 0xbb4009415b8bba 0x134c4ad809b02ef) (w 0x1fec0aa8ad116ba 0x7fc05e41558022 0x66e14f80770326 0x44c05e844f037d)) (q (w 0x3ac0cd838300f2 0x140d4811702aa 0x240bb8030817b 0x2d742698aa50932) (w 0x2bb417381290402 0x167c05e84810e8a 0x4143ac40318022 0x80409484990a92))) (q (q (w 0x2bb4173801109a6 0x41404d8a34817b 0x11241ef41558a6e 0x185c45d8027134e) (w 0x29dc38186fb0086 0x68c2d0869115b2 0x9e01880dd08b6 0x27fc3b281830e75)) (q (w 0x102018c49b15e2 0x22ec020c53709a6 0x2bc44ff86170087 0x1a4406a87030df6) (w 0x68c24c80530b42 0x116c0b38031025a 0x55442e4027804e 0x2b543f2849909a6)))) (q (q (q (w 0x1f62018c011000a 0x56a029c1070fc6 0x19e413c83950996 0xd0c02984ef174a) (w 0x2ccc0e182550682 0x25e402380bf059a 0xc40ca83750932 0x185c338868508b6)) (q (w 0x168437c889b0e06 0x145461c4031804e 0x26ec07e80a90c7e 0xc406e81a3167e) (w 0x168438186170c5a 0x1460e4031804e 0xc5c5a240538062 0x126457889ff0eee))) (q (q (w 0x16843818617195e 0x35624d89fe8153 0xc422d80a900a5 0x126c5784053804e) (w 0x2a45a2804e8153 0x35402989e10386 0x168438186170062 0x4a013c027055a)) (q (w 0x62c26181711236 0xd9c1c18095015a 0x256c0d5812912c6 0x130c65d40318022) (w 0x4a421f8097038a 0x1dea029c0110356 0x25625884cb040e 0xdc13580350109))))))))) (q (q (q (q (q (q (q (q (w 0xd62eb817d0b22 0xdc4b182f702f9 0x134c58b8aa50412 0x14dc08d80110a7a) (w 0x1d400c4037968a 0xc44ad805f0026 0x66008803700a6 0xcfa018c2af0195)) (q (w 0xc04182824b057a 0x44262813a806f 0x44c0d4809880bf 0x21ec57540758222) (w 0x10dc30440859252 0x12c445983d7121a 0x59444f409786ea 0x53c46e40998abe))) (q (q (w 0x2a61a0834b11f2 0x184065c1ab0165 0x2a661b80a881ab 0x9bc01880650682) (w 0x44600883750cda 0xdd41c988cf017d 0xd041a180a88237 0x2a6008866d04de)) (q (w 0x446054811b0221 0x1c8400985630371 0x4e406a87388277 0x19944ad862b115a) (w 0x9c4035414f8596 0x154c2f1890d0e46 0x662035c3750962 0x237416684350d82)))) (q (q (q (w 0x5561a1834b0f86 0x1cd4040895b0165 0x25a040c197034a 0x35439a409792a2) (w 0xe8206ac8ad0272 0x2914167883d0756 0x56e47980dd1742 0x237432b84350331)) (q (w 0x23cc34186c111de 0x354313862b0c5a 0x203c426837112b6 0x56c33f416581ba) (w 0xa6c037415b8726 0x2abc26680710d82 0x193449c84350cb6 0x56c1a58bf711ba))) (q (q (w 0x203c42681650062 0x440c7406f81ba 0x10d42a788b282b7 0x3940c941658962) (w 0x292c04681ff14d6 0xe0c60889630a7e 0x4408e81a901d6 0x68c0408756811b)) (q (w 0x42c30887728103 0xe4c55a82b10d02 0x3740a740e59312 0x21543ad82ad0152) (w 0x8d400380990fee 0x26649b89f708f6 0x258c0e0855d108d 0x1c4429e88f90a16))))) (q (q (q (q (w 0x17dc2af895b107a 0x223a054c0110732 0x1adc45d889b10de 0x25c266851d0d72) (w 0x237436b8939086a 0xc41a587c317ee 0xab4407884d00ca 0xb1c0aa409786ea)) (q (w 0x203c42680970236 0x20f4584821a812f 0x258c17e850b0b5a 0x28ca075c01104de) (w 0x133445986c116fa 0x10f40b587348217 0x2fc447414f8866 0x21e411288bb0b0a))) (q (q (w 0xa4c1ca867d0cfe 0x3fc08980b30e6a 0x14740a7810b094e 0x1ba44ad81a901d6) (w 0x25c03586750daa 0x125c246845b0eae 0xdd4040880f109a 0x25e3f980a910b6)) (q (w 0x183436a80c70a39 0x1ac075877b0cea 0x21fc03780f901fa 0x2a442d8375012e) (w 0x125c24687f3055a 0x1ae040880f109a 0x1bc046c08d0ead 0x216c0408497091a)))) (q (q (q (w 0x5e008806b002e 0x412037c08d00d5 0x14dc2eb8a350b22 0x2360088963107a) (w 0x189c04780930cc1 0x35438881e90a7e 0x2b24094895b0a92 0x1bc00880dd0402)) (q (w 0xebc4b1806b0102 0x9bc046850b108e 0x19200bc011002e 0x329441c406b8236) (w 0x1ac09383410a16 0x392037c5fb0222 0x2060b381650c46 0x16442b184090025))) (q (q (w 0x2bf44ad85830afa 0x1fb428587eb0a6e 0xe422d809900de 0x1c2fd866d0516) (w 0x1be00889f7046a 0x1bc03d895b0275 0x17ec336847b0516 0x125c00b8011126e)) (q (w 0x4cc3414017891a 0x3242037c19d021a 0x32943b7408d802e 0x307403283410a16) (w 0x126c184877100be 0x77448582c50072 0x23400b89f7046a 0x1d2032c307002f)))))) (q (q (q (q (q (w 0x1d64d5875908f6 0x2ea2046c2351629 0xde008836d006e 0x13b2047c08d10b9) (w 0x7a429d81d503de 0x21241a0805580aa 0x182c0da40938072 0x2bac09c806d015e)) (q (w 0x3e443c862b0cfe 0x23ec32f866511e6 0x304125809310ea 0x23c56882ad03ea) (w 0x214440980dd0346 0x277c42e80391092 0x16a43ac406d8022 0x1b64ef806d1356))) (q (q (w 0x2abc0e9806106b5 0x7e421a82130492 0x24e433a82bf057a 0xdc16f8301060a) (w 0x4411a81a306da 0x92415e8300806f 0x154047c0111822 0xd041a588dd04de)) (q (w 0xdc04081650062 0x116c3fa82350252 0xe442488511026 0x237201bc0dd0346) (w 0xc41a5877b010a 0xab41ba806b02ca 0x123424b80dd006e 0x2144409845b0346)))) (q (q (q (w 0xc603680391092 0x12640188075009d 0x110a00bc01700ca 0x17bc2f8859300b2) (w 0xe41c3812901f6 0x144c00b40318bf2 0x20f44798042806f 0x68c22b85190c4e)) (q (w 0x126442c884701ba 0x2541024043802e 0xa8c5e7885b12a2 0x226c34183990a6e) (w 0x1894315883d11e6 0x213422b85190c4e 0x125c24681a3101e 0x5c24d877501ba))) (q (q (w 0x10e021849910b2 0xd401e836703c9 0x20f45a28537162e 0x32442c81a90a32) (w 0x10c3ab8499002e 0x1fca01ac49b0eea 0x1cd446381af0032 0x2c2404a82170b5a)) (q (w 0x1ae438e840906ce 0x19841db81e50cfe 0x70c42d83ab007a 0x2d141cc8537162e) (w 0x5c28c883d09a6 0x126442c880f109a 0x126c3ba80430eae 0x6601b8847006a))))) (q (q (q (q (w 0xd623d831305ad 0x16444f1801d09c9 0x20dc00ec53715fa 0x1dc4336823f0a32) (w 0x5c42485fb0936 0x4400c80390932 0x47401a4017806e 0x762fd801c8033)) (q (w 0xc60c484c50061 0x2b8a01ac93d1069 0x279406c401d803a 0x1c841a0873110ea) (w 0x14dc3d2403791f2 0xdc00985630afa 0xa2c11a87e912b6 0x19b411f801d13ee))) (q (q (w 0x4401c882b0bf6 0xdc344874c806f 0x3d40ba4037802e 0x104420583b3054e) (w 0x14e4220808915c2 0xf602981ab0026 0x364021c6130cd1 0x34c004803c80ab)) (q (w 0x15439880390252 0x146441480a70fd2 0x176c3a6882d069e 0x10c54b40099066) (w 0x15628680a68087 0x492004c0090069 0x1104044853915c2 0x14ec56540598356)))) (q (q (q (w 0x534056823f054e 0x166008805300b2 0x5601c80150505 0x12f40af80570e85) (w 0x168c00a803d089a 0xe40d5812900b2 0x15402187e90e62 0x20b4419834f0bb6)) (q (w 0x20a417d80391056 0x263a680090a32 0x2441a80311629 0x22405883008013) (w 0x4c0bf82bf0882 0x6ac0948039007a 0x544056401580a6 0x440d5844d097a))) (q (q (w 0xee42a0808e8063 0x1104044807d15c2 0xc400980b3002a 0xe412d81ab00a6) (w 0x51a00ac129046a 0x1a0c47780318762 0x23cc440850b148a 0x36442986270c56)) (q (w 0x54398807b00e2 0xbec01c882b069e 0x20cc2d785db0e9a 0xdd4139865e802b) (w 0x116c00a87e905a2 0x20cc17d87fd105a 0x2441984a30926 0x84c07b8ac4802b))))))) (q (q (q (q (q (q (w 0xb4030807d026a 0xe44158083023e 0xb44332862b0e9a 0x21c026821105f6) (w 0x1fa40f480390356 0xb406c8730805b 0x1fa416886650c56 0x131406084b9011a)) (q (w 0x442fc874d05f6 0x20cc0048015106a 0xdaa004c017006e 0x20b41ba8979128a) (w 0x1fa40f880350ffa 0x20ac22d81a90032 0x54a00ac47b0072 0x540ee81a9022e))) (q (q (w 0x128c249800908f6 0x2600b80371066 0x20a42e885910f35 0x17ec00e85190a7e) (w 0x18c40ac816c802b 0x2bc3d0823904a2 0x18ac3198aeb0272 0x199406f80f910f2)) (q (w 0x21d41ba88fb0cbe 0x27dc11a87e9055a 0xd3401c882b0ffa 0x20cc02f8835002a) (w 0xb143a68495094a 0x2400b83090eda 0x12943448832802b 0x5c00480150eda)))) (q (q (q (w 0xe5430984568013 0x5c0048830802b 0x10f40d083ee8013 0x6624c8848802f) (w 0x761a483570ca1 0x9da016c0110491 0x4414840358022 0xf60088a34806f)) (q (w 0x1522021c0111821 0x444d4404d8022 0x156008886080a7 0x82a02bc011021d) (w 0x4402840598022 0x17e008808a80a3 0x56a008c01100b9 0x102c144405d853e))) (q (q (w 0x14ec0ea820d09da 0x28a032c23f03d2 0x1ac4436406b89a6 0x97c32f83c310ee) (w 0x1b6031834f12fa 0x1c63f0886515ed 0x32a03ac2f510b1 0x126403a407b849a)) (q (w 0x334052815680eb 0x26fc13a88f31102 0xdd448f81730cd6 0xd3c156810114c6) (w 0x95c018407d8b5e 0x6b45228ba1059e 0xc61a788f31102 0x1772026c2010099))))) (q (q (q (q (w 0x2403a40819282 0xc0c09e807680eb 0x20c203bc29f0402 0xcd43a5407580ea) (w 0x2160b088248107 0x12c259819f00f9 0x20aa025c1010ed2 0x1bbc036407d8032)) (q (w 0x25f408080070cbe 0x128c22382e3055a 0x114c042406d8926 0x22603a8009010f) (w 0x1b2045cc8315f9 0x1f4416875f0096 0x18c24c80e30fd2 0x12e03a80390112))) (q (q (w 0x8d409680090585 0x1f2025c0750096 0x22407180750072 0x202025c04b0a26) (w 0x1b625a854f0786 0x24025813f0105 0x26004804b02f2 0xb94424404b8a36)) (q (w 0x1f62c2888e80eb 0x29f2018c0dd0061 0x9c40f40818cf2 0x20a2044c0091056) (w 0x2072046c8330082 0x23401388250082 0x22ec38186170a2a 0x22400485a10df6)))) (q (q (q (w 0x79c02d804c8083 0x1fd403580290ab6 0x1c0c33880d114c6 0x2422d80750b42) (w 0x2402080e31006 0x1ac17587f4809b 0x21742ac880309a6 0x1c0c33886f910ee)) (q (w 0x2422d80750b42 0x146c02080e3009a 0x16bc01840418012 0x242d086fb0082) (w 0x20d2018c0090a36 0x2424c804d800a 0x1fd2018c0310082 0x143c018404194e6))) (q (q (w 0x29ec33a40318012 0x16e24f84911272 0xc00081090ad1 0x187c31e8645039e) (w 0x1d642d78225003a 0x19c430b8b451666 0x23a438186f90386 0x1d6c3a887530b42)) (q (w 0x1d141568009000a 0x2d143ac40018062 0x67402d40038386 0xb2c1558a92803b) (w 0x185c004834f04fa 0x113c4b5405b8e06 0x76c029802d0426 0x16c3ac8b45020a)))))) (q (q (q (q (q (w 0x16840008201031a 0xb9c269809b0a2a 0xc43a8874b0012 0x644001874e8003) (w 0x185c4408bc1059e 0xd2c01887030df6 0x1d6c3a880010b42 0x60048031000a)) (q (w 0xe1a580ab11b1 0x43a5802705f5 0x1d32000c0090062 0xa1c3a282010a96) (w 0x38c3ac87510292 0x42d086f90062 0x143ad40018012 0x143c00480310002))) (q (q (w 0x6004851b0012 0xc61ba814312f1 0x2082029c0051081 0x141a2405b80c6) (w 0x23600287788113 0x4004805d0da5 0x1da047c009020e 0xa40c184271736)) (q (w 0x23c415800100d6 0x13416d87e88053 0x23e2db800880d7 0x4096814900d5) (w 0x175a035c0290012 0x16f44a980938682 0x1c0c01681c30c2e 0x26c29b8105168a)))) (q (q (q (w 0x1ac3f488330b42 0x23c014800909a6 0x45403b40299056 0xa7c100852a80d7) (w 0xa1c19287e706da 0x207c000812d0292 0xa4006800080ef 0x1410e8b42801b)) (q (w 0x209a047c5c70012 0x1684002808f00ee 0x1de00484ef001a 0x2d14112807d1039) (w 0xb3416981c30062 0xc18f80470016 0x48402d834506ea 0x14000812d00ee))) (q (q (w 0x185c33886850df2 0x168437d88bb0e06 0x9c00484ef001a 0xe00484ef001a) (w 0x2e27784990019 0x4005806b0081 0x13bc00680270006 0x12640a240038012)) (q (w 0x143c03a40018002 0x600180010012 0x2001c4f71671 0xa2005c009004e) (w 0x116c004800b0a1e 0x26e2000c04b0002 0x92004c001001e 0x1242d5400b8002))))) (q (q (q (q (w 0x1244fb400d8002 0x1242d340258002 0x5743a540278002 0x2dc45f40298002) (w 0xdd40d18253152a 0x1c0c34282e3000e 0x1be444d86fb1102 0x2ce2018c5af0b42)) (q (w 0x1540c3404189e2 0x7fc0eb822d0462 0x1ea41c940478002 0x16442eb83410432) (w 0x244c000853713c6 0x1d6c38183750d0a 0x1d5c3a280050b42 0x12e00081d9038e))) (q (q (w 0x84c073849b0615 0x80c01d828b00a2 0x2e415a82b7006e 0x40ec853713c6) (w 0x84c03f833c80ab 0x1ae24c821480b7 0x12e000804b00aa 0xb202ac00100d5)) (q (w 0x40c2ae80371576 0x14dc28988470142 0x4025851b00aa 0x1e400d80368097) (w 0x2d144f1805b056a 0x6e00081d90576 0x4dc0308a690ef5 0xcb41958a8303d6)))) (q (q (q (w 0x93c24d8031047a 0x6541c9828f114e 0x1a140d1837512ba 0x226c381862d0ce2) (w 0x168438086bd0df2 0x8643ed40318002 0x76402dc53713c6 0x2345a180618002)) (q (w 0xc600280310936 0xc4485806115a1 0x2d0a018c04b000e 0x1ae00280e318da) (w 0xf542d0812f0e01 0x1403587ef0fee 0x1ac28d803080d7 0x1a414d40318096))) (q (q (w 0x1dec4c5865d14d2 0x280c5418ab31272 0x126424b823d065a 0x229c07e8001049e) (w 0x8c1c98a590936 0x68c1ba819512ba 0x1c0c31686710d0a 0x1c0435e86f91136)) (q (w 0x123408c40238b42 0x126402d885880d3 0x72202dc00103b2 0xa5455b84a71136) (w 0x5403982810c4a 0xf4137848108ae 0xb5406481df0426 0x292c1ba83530302)))))))) (q (q (q (q (q (q (w 0xc8c42d85d90bae 0x208c00885370432 0x4b424c806310b2 0x40d18169109a) (w 0x4b43f9805b0f3e 0xc464880310096 0x1a2410c870a8023 0x20c10a8001194a)) (q (w 0x4008859f00c6 0xc62bc820c802b 0x5ec19c813f02dd 0x244a01ec0010022) (w 0x5600a803d0b8e 0x8600081f70041 0x84c07880330779 0x8402c8051041a))) (q (q (w 0xce00081d90572 0x1bc1a083c70375 0x2144019877701ae 0x12401389f713be) (w 0x4031808503b2 0x17ec070808a804f 0x401c809f007b 0xf43fa4027804e)) (q (w 0x4400a8007004e 0x1a2008c4990002 0x68c3408611092e 0x9e0318084802b) (w 0x1d3400081c70035 0x40c2401b8022 0x12e0008358807b 0x80a028c00103c5)))) (q (q (q (w 0x410c405b8002 0x1ae000825c80d3 0x9b2037c0010189 0x401a40738002) (w 0x1d6000827a806b 0xda03bc00104fd 0x414c40378002 0x1f600082b880f3)) (q (w 0xb0203fc00104c1 0x416a40838002 0x23600082e0810b 0xc82047c0010615) (w 0x419140958002 0x2660008338812f 0xd72007c001001d 0x404e409b8002))) (q (q (w 0x27e0008214813b 0x3a2051c0010205 0x40d840a58002 0x2a600080c2814f) (w 0x382055c00101e1 0x402440ad8002 0x2be00081d88093 0x902058c001038d)) (q (w 0x40e840b38002 0x7e000801e816f 0xaea05fc00103ad 0x402b40c18002) (w 0x28600080a080af 0x3b2061c0010509 0x407740c58002 0x32e0008140818f))))) (q (q (q (q (w 0x2e201fc001007d 0x409540b98002 0x60008044819b 0x241a00dc01b013d) (w 0x27c00881450d12 0x6e008874d0036 0x1d34008805706e5 0x6e289801b0022)) (q (w 0x15742ef80370d0d 0x11629b80a10a9a 0x2e005826f0059 0x14e45dc80130dea) (w 0x153420e809b0a5e 0x16bc590893504a6 0x220444d8045013e 0x1c0c37d86f90d0a))) (q (q (w 0x20c402685a106ea 0xe426980a316ba 0x6c008882b02f2 0x26c2ae802c8037) (w 0x2c46e40458146 0x124c5dc80130946 0x24d42978539083a 0x220444d809b04a6)) (q (w 0x1bec37c854d0d0a 0xdd42d08b210e06 0x16bc05184d3000e 0x24c1f4400b96ba) (w 0x1844f1876d0b22 0x16843818685015e 0x1441a83750a6e 0x58a009c0110a22)))) (q (q (q (w 0x1be444d882d000e 0x4c41985af0b42 0x1441a801b08b6 0x16bc02040138022) (w 0x91440d812113a6 0x168437c889b0026 0x4400288350036 0x11402d8aba8027)) (q (w 0x10600888330a6e 0x20ac020882d0015 0x4400288350026 0x2c323881a8017) (w 0x168437c80131056 0x4400d8005106a 0x17ec056808a800b 0x12401983728017))) (q (q (w 0x144c008800b1066 0x1441880391056 0xefc352400b8022 0x1641ba822d03d6) (w 0x12458a8021106a 0x144c01c882b015e 0xe4415802b0eda 0x20c4005881b0022)) (q (w 0x1600d8011000a 0x1fa2005c0ab0425 0x32002c011000a 0x9c17a400d88fe) (w 0x13441840118242 0xdc0fc805e8027 0x2bc028809f0037 0x8600280c3017e)))))) (q (q (q (q (w 0x2bc028801b10b1 0x6e00280c3017e 0x3dc3428ba70601 0x1442d08ad90e06) (w 0x31406480c30682 0x7e002801f017e 0xb4198812900dd 0x17e40fc802780ca)) (q (w 0x7c00d807700be 0x2fc057800f00a2 0x6e01080050186 0x8400d801f0021) (w 0x23406082128037 0x8600280bf015e 0x1443ab827d121d 0x140668021017e))) (q (q (w 0xcc58a80268067 0x840478169070a 0x314061800f019a 0x6c2e38005017e) (w 0xa409f81788043 0x7e00f80218042 0x9e00f83f90035 0xec01780310171)) (q (w 0xcc4037812301e6 0x1dc58a8065005a 0x17c0fc8035004e 0x30c057800f00a2) (w 0x8409680bf018a 0x4b40064027800a 0x8400f802707f2 0x6e28d800d8036)))) (q (q (q (w 0x6c00680090009 0x28a404180428013 0x1e410789f9000a 0x4a40378073013a) (w 0x24053800d001e 0x20c514401b800a 0x7e03c8043041e 0x4609080890021)) (q (w 0x3c40f85111045 0x8600680050036 0x1bc181801f00e5 0x29c006800f00a2) (w 0x21c010400d800a 0x2143b6400f8036 0x5140068c270056 0x29c00d8051027e))) (q (q (w 0x1600780050012 0x743678067145d 0x2dc154814a8013 0x25403e80a90352) (w 0x22006c0b1022e 0x1b4a004c375033a 0x142db400f800a 0x140068af08037)) (q (w 0x1af433880550012 0x1be444d81950e02 0x16843818685000e 0x1fec28d800505ce) (w 0x4c01b000a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,100613434900521),(1,115457101795687592563761191),(2,229),(3,1491011),(4,7932919676654397866008),(5,86321663197318),(7,14362288214),(8,14362329212),(9,16644030560),(10,97020208170709666933170201),(11,436900842579329041),(12,138553900974177),(13,991328),(17,314473343563585628512094322713),(18,16980582440),(28,2040039),(30,101166680875141),(31,828762947823861800),(33,12819292332),(35,851280945893924904),(36,16711622696),(37,11658900734477227884572),(39,16912711777),(40,1499315),(41,125352782274660),(46,1040449723704746024),(49,1015895),(52,16980091037),(53,136901815623844),(54,4686022490507453284431),(56,436900842579345425),(58,136901479923860),(61,74961444303668561774051368),(62,14429692051),(63,1026874047126118425),(64,4259864304157894386017838450971214229958344708),(72,1720444885033345071),(75,139100570230931),(76,16711868569),(82,10537312403),(83,16711622839),(84,10537345173),(88,12416393256),(89,124807187726484),(90,15237402456538739040278),(93,140204713033943),(94,64986514997230966160031768),(95,12416639016),(99,846777895284154408),(101,139100503253032),(102,118209782013992),(131,15436906617),(152,1724912745834659862),(159,794711),(188,14362083352),(222,1040455773166035045),(256,127005875298344),(265,9798992004),(291,113945944534679557234941974),(297,14020966716627682312237),(326,138553766740065),(396,138553968230497),(397,16711975008),(403,127004062974049),(410,117658012811350),(413,14093884495994609393686),(682,1648378493358686254),(731,15301812320),(824,3547447),(834,3547457),(957,1837526928593633346),(1021,125356540370998),(1084,3383607),(1101,3383679),(1108,126459139006560),(1124,66526292525078),(1153,1400686560898859058),(1172,15090697696477651927065),(1180,122408425186410819356295234),(1197,139102919516317),(1213,1860056471401062438),(1226,1720444884026351671),(1366,136354743648297),(1375,15301812327),(1403,1585320401456799761),(1418,17114800312),(1424,572025880273862718),(1449,139653278580839),(1463,1396185707164614678),(1503,93695846661227923003334678),(1578,136354877866085),(1596,127004733988935),(1608,136349911810145),(1609,37782842924017846845816876),(1628,15436906537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2730338 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x1c03f80230ff5 0x1400485b7000a 0x2cc0de82128013 0x2c40348097018e) (w 0x1d5c18c80a90a32 0x1441e850b108e 0x20f42858847064e 0x360048831000a)) (q (w 0x226c4bd80810729 0x3f428586850ce2 0x1b0435b80db019e 0xdd457b801700e2) (w 0x1ec39a40178346 0x20f403e895b002e 0x142c2aa4017800a 0x12c44d823b132a))) (q (q (w 0xe4c494824f0c4a 0x1dec33d86e9072a 0x5c2588939002a 0x213424c849710b2) (w 0x5a40d18375107a 0x20c43f98007000a 0x20c4006807f1922 0x41a003c0050012)) (q (w 0x146c00280bd00ba 0x84c01e80428013 0x144094807d0602 0x13a006c0cd017e) (w 0x3418080430196 0x2403f80bf0252 0x6c002800700a2 0x20f402e8c548013)))) (q (q (q (w 0x1455680050eae 0x1fc0068c90802b 0x1c0048831002a 0x3c4114007800a) (w 0x2940054007800e 0x2e002828c8013 0xe4005850b0031 0xc6c003400b800e)) (q (w 0x940058005001b 0x14343a8400b800e 0x264002807f0e9e 0x34003800b0072) (w 0x1fc3a5400d800a 0x2c00683351036 0x1e00280070b3e 0x2efc123400b827e))) (q (q (w 0x4041ba833b016a 0x19c422d81791052 0x168437c889b0e06 0x3600280070016) (w 0x226c05a800305e1 0x2c0bc810110f2 0xe1ba800708b6 0x36003800d00c5)) (q (w 0x18c41687fd1925 0x2dba007c00b000e 0x18c2d784471206 0x2c22d81790202) (w 0x7cc0984015800e 0x54159800f0122 0x1b433e870d04a6 0x20ac267800306ea))))) (q (q (q (w 0x40400688310072 0x20a4223845b02f2 0x1c00580630b5e 0x31e45904003800a) (w 0xc0c1b680f71192 0x22a405f820105fe 0x14400380630002 0x1400580030fd2)) (q (w 0x1294004876c8003 0xfc03a806b008e 0x1fa40008831014e 0x2c00380630006) (w 0x20c401c882b0a1a 0x1400588290002 0x1455f883c8003 0x145402940038a16))) (q (q (w 0xc62003c0050002 0x208c00985590176 0x4001884710b6 0x12640084003800e) (w 0x20c4000800308b6 0x2d4a004c0070007 0xe442580050002 0x2c52000c0010012)) (w 0x32e400480010092 0x1c0018039000a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  intro h28 h32 h36 h42 h44 h46 h52 h58 h59 h64 h79 h100 h106 h112 h120 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2730338 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4087,(R u1 Z3 1),(R u1 Z3 1)⟩,Z971,Z1905,Z3318⟩,⟨Z184,(R u85 Z1159 85),(R (R (R Z2275 u100 100) u106 106) u112 112),Z3616⟩,⟨Z522,(R Z1390 u123 123),(R (R Z2642 u116 116) u123 123),Z3863⟩,⟨(R u79 Z754 79),(R u79 Z1595 79),(R u120 (R Z2910 u116 116) 120),Z3984⟩⟩,⟨⟨⟨Z35,Z4127,Z35,Z35⟩,Z1016,(R u101 Z1987 101),Z3427⟩,⟨Z353,(R u120 Z1218 120),(R u46 Z2345 46),Z3713⟩,⟨(R u79 Z551 79),(R Z1443 u96 96),(R u37 (R u21 Z2716 21) 37),Z3885⟩,⟨Z795,(R u37 (R u1 Z1678 1) 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4007⟩⟩,⟨⟨⟨Z88,Z4147,Z88,Z88⟩,(R u85 Z1062 85),(R u120 Z2053 120),Z3498⟩,⟨(R u65 Z447 65),(R u121 Z1280 121),Z2425,Z3764⟩,⟨Z606,Z1500,(R u120 Z2795 120),Z3922⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1774 36),(R u121 Z3144 121),Z4028⟩⟩,⟨⟨Z141,(R u85 Z1107 85),(R (R Z2193 u44 44) u59 59),Z3564⟩,⟨(R u42 Z479 42),(R Z1340 u122 122),(R u52 Z2557 52),Z3820⟩,⟨Z651,Z1543,(R u120 Z2841 120),Z3943⟩,⟨Z928,(R u52 (R u36 Z1837 36) 52),(R (R Z3234 u59 59) u64 64),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4091,(R u1 Z16 1),(R u1 Z16 1)⟩,Z981,(R u101 Z1934 101),Z3323⟩,⟨Z288,(R u85 Z1169 85),(R u101 Z2320 101),Z3652⟩,⟨(R Z534 u15 15),Z1422,(R u52 Z2649 52),Z3870⟩,⟨(R u79 Z770 79),(R u79 Z1599 79),(R u57 Z2926 57),Z3990⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4133 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1029,(R u101 Z1997 101),Z3434⟩,⟨Z395,(R u120 Z1227 120),Z2383,Z3719⟩,⟨(R u79 Z557 79),(R u21 Z1449 21),(R u101 (R u85 Z2742 85) 101),Z3900⟩,⟨(R u79 Z804 79),(R u101 (R u65 Z1704 65) 101),(R (R Z3101 u122 122) u123 123),Z4013⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4152,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u57 (R u42 Z2074 42) 57),Z3508⟩,⟨Z459,(R (R Z1310 u28 28) u58 58),(R u46 Z2437 46),Z3774⟩,⟨Z611,Z1507,Z2799,Z3927⟩,⟨Z898,Z1810,(R u46 Z3166 46),Z4033⟩⟩,⟨⟨Z152,(R u85 Z1111 85),Z2201,Z3572⟩,⟨Z491,Z1358,(R (R Z2591 u116 116) u122 122),Z3824⟩,⟨Z671,(R Z1548 u96 96),Z2851,Z3948⟩,⟨Z932,(R u37 Z1878 37),Z3247,(R Z4056 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4098,(R u65 Z22 65),(R u65 Z22 65)⟩,Z988,(R Z1957 u110 110),Z3331⟩,⟨(R Z296 u69 69),(R u32 Z1187 32),(R u46 Z2333 46),Z3661⟩,⟨Z542,Z1429,(R u52 Z2656 52),Z3875⟩,⟨(R u79 Z774 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u121 Z2939 121),Z3998⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4138 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1039 u116 116),Z2009,Z3445⟩,⟨Z403,(R u57 Z1245 57),Z2390,Z3752⟩,⟨Z567,(R u85 Z1475 85),Z2770,(R Z3909 u112 112)⟩,⟨Z830,(R u42 (R u36 Z1727 36) 42),(R u57 Z3112 57),Z4017⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4158,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1079 21),(R u121 Z2109 121),Z3521⟩,⟨(R u42 Z469 42),Z1315,Z2511,Z3794⟩,⟨Z615,(R u32 Z1514 32),Z2824,Z3933⟩,⟨Z920,(R Z1815 u100 100),(R (R Z3205 u110 110) u122 122),Z4040⟩⟩,⟨⟨(R u36 Z159 36),(R u21 Z1130 21),(R Z2217 u123 123),Z3579⟩,⟨Z502,(R (R Z1366 u28 28) u59 59),(R u52 Z2600 52),Z3835⟩,⟨Z705,(R u32 Z1557 32),(R u120 Z2889 120),Z3954⟩,⟨Z945,(R u101 Z1890 101),(R Z3262 u123 123),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4102,(R u65 Z27 65),(R u65 Z27 65)⟩,Z995,(R u37 Z1969 37),Z3341⟩,⟨(R u79 Z343 79),(R u32 Z1199 32),(R u46 (R u42 Z2341 42) 46),Z3670⟩,⟨Z546,Z1436,(R u52 (R u36 Z2663 36) 52),Z3880⟩,⟨(R u32 Z789 32),Z1659,(R u121 Z2943 121),Z4002⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4142,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1046 21),(R u36 Z2022 36),Z3471⟩,⟨(R u1 Z408 1),(R u121 Z1268 121),(R Z2406 u15 15),Z3759⟩,⟨(R (R Z591 u28 28) u44 44),(R u85 Z1488 85),(R u120 Z2791 120),Z3917⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1762 u100 100) u106 106),(R u121 Z3132 121),Z4024⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4165,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1085 21),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3545⟩,⟨Z473,(R Z1336 u122 122),(R u52 Z2542 52),Z3810⟩,⟨(R (R Z644 u5 5) u15 15),Z1525,(R u120 Z2837 120),Z3938⟩,⟨Z924,(R u52 (R u36 Z1828 36) 52),(R (R Z3210 u110 110) u122 122),Z4044⟩⟩,⟨⟨Z175,(R u21 Z1142 21),(R Z2222 u123 123),Z3602⟩,⟨Z515,Z1375,(R Z2620 u59 59),Z3858⟩,⟨(R Z721 u110 110),Z1566,(R u120 Z2900 120),Z3960⟩,⟨Z967,(R u101 Z1895 101),(R u120 Z3295 120),Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4088,(R u1 Z5 1),(R u1 Z5 1)⟩,Z972,(R u37 Z1911 37),Z3319⟩,⟨(R Z191 u100 100),(R u85 Z1166 85),(R u46 (R u37 Z2278 37) 46),Z3618⟩,⟨Z528,(R Z1391 u123 123),(R (R Z2644 u116 116) u123 123),Z3864⟩,⟨(R u79 Z755 79),(R u79 Z1596 79),(R u120 (R Z2911 u116 116) 120),Z3985⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4130,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1017,(R u101 Z1988 101),Z3430⟩,⟨Z370,Z1220,(R u46 (R u42 Z2346 42) 46),Z3715⟩,⟨Z554,(R Z1445 u96 96),(R u37 (R u21 Z2719 21) 37),Z3886⟩,⟨(R u32 Z796 32),(R u101 (R u65 Z1692 65) 101),Z3097,Z4008⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4148,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1064 85),(R (R Z2059 u100 100) u112 112),Z3500⟩,⟨(R u65 Z449 65),Z1282,(R u79 Z2426 79),Z3767⟩,⟨Z607,(R u32 Z1501 32),Z2796,Z3923⟩,⟨Z883,Z1782,(R u121 Z3150 121),Z4029⟩⟩,⟨⟨Z146,(R u85 Z1108 85),(R (R Z2194 u44 44) u59 59),Z3566⟩,⟨Z480,Z1341,(R Z2566 u58 58),Z3821⟩,⟨(R u79 Z656 79),Z1544,(R u120 Z2842 120),Z3944⟩,⟨Z929,(R (R u36 Z1840 36) u44 44),(R (R Z3236 u59 59) u64 64),Z4051⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4092,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z982,(R u101 Z1937 101),Z3325⟩,⟨Z290,(R u85 Z1170 85),(R Z2325 u110 110),Z3653⟩,⟨(R Z538 u15 15),Z1423,(R u52 (R u36 Z2650 36) 52),Z3872⟩,⟨(R u79 Z771 79),(R Z1601 u96 96),(R u57 Z2927 57),Z3991⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4134 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1036,(R u101 Z1998 101),Z3437⟩,⟨Z400,Z1235,Z2385,Z3721⟩,⟨Z558,(R u21 Z1452 21),(R u101 (R u85 Z2745 85) 101),Z3901⟩,⟨(R u79 Z805 79),Z1712,(R (R (R Z3102 u116 116) u122 122) u123 123),Z4014⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4153,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,(R u57 Z2080 57),Z3514⟩,⟨Z460,(R (R Z1311 u28 28) u58 58),(R u46 Z2439 46),Z3776⟩,⟨Z612,(R u32 Z1511 32),Z2804,Z3930⟩,⟨Z901,Z1811,(R u46 Z3168 46),Z4034⟩⟩,⟨⟨Z155,(R u85 Z1112 85),Z2205,Z3574⟩,⟨Z496,(R (R Z1363 u28 28) u59 59),(R Z2592 u122 122),Z3825⟩,⟨(R u46 Z684 46),(R Z1550 u96 96),Z2852,Z3951⟩,⟨Z936,(R u37 Z1882 37),(R Z3258 u123 123),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4099,(R u65 Z23 65),(R u65 Z23 65)⟩,Z989,Z1958,Z3333⟩,⟨(R u79 Z331 79),(R u32 Z1190 32),(R u46 (R u42 Z2335 42) 46),Z3663⟩,⟨(R u79 Z543 79),Z1430,(R u52 (R u36 Z2657 36) 52),Z3876⟩,⟨(R u79 Z775 79),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u121 Z2940 121),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4139 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1040 u116 116),Z2011,Z3456⟩,⟨Z404,(R u57 Z1248 57),Z2394,Z3755⟩,⟨(R (R Z588 u28 28) u44 44),(R u85 Z1481 85),Z2771,Z3913⟩,⟨(R u21 (R u1 Z836 1) 21),Z1757,(R u57 Z3117 57),Z4018⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4159,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1080 21),(R Z2112 u106 106),Z3522⟩,⟨Z470,Z1316,(R u121 Z2516 121),Z3795⟩,⟨Z616,(R u32 Z1515 32),Z2826,Z3934⟩,⟨Z921,(R u52 (R u36 Z1821 36) 52),(R Z3206 u122 122),(R Z4041 u112 112)⟩⟩,⟨⟨(R u36 Z161 36),(R u21 Z1131 21),(R Z2219 u123 123),Z3589⟩,⟨(R Z507 u106 106),Z1369,(R u52 Z2601 52),Z3840⟩,⟨Z718,(R u32 Z1558 32),(R u120 Z2893 120),Z3955⟩,⟨Z954,(R u101 Z1891 101),(R Z3263 u123 123),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4124 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u52 Z996 52),(R u37 Z1970 37),Z3412⟩,⟨(R u79 Z344 79),(R Z1205 u56 56),(R u46 (R u42 Z2342 42) 46),Z3707⟩,⟨Z547,Z1440,(R u52 (R u36 Z2667 36) 52),Z3881⟩,⟨(R u32 Z791 32),(R u37 (R u1 Z1666 1) 37),(R u121 Z2944 121),Z4003⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4143,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1050 21),(R u36 Z2024 36),Z3488⟩,⟨(R u65 Z434 65),(R u121 Z1271 121),Z2420,Z3760⟩,⟨Z598,(R u85 Z1490 85),(R u120 Z2792 120),Z3918⟩,⟨(R u85 (R u65 Z862 65) 85),Z1765,(R u121 Z3137 121),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4166,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1103 85),Z2170,Z3546⟩,⟨(R u42 Z474 42),(R Z1337 u122 122),(R u52 Z2545 52),Z3813⟩,⟨(R u79 Z645 79),Z1532,(R u120 Z2838 120),Z3939⟩,⟨Z925,(R u52 (R u36 Z1830 36) 52),Z3211,Z4045⟩⟩,⟨⟨Z178,(R u21 Z1144 21),Z2259,Z3603⟩,⟨Z516,Z1378,Z2636,Z3859⟩,⟨(R Z722 u110 110),Z1571,(R u120 (R Z2906 u116 116) 120),Z3981⟩,⟨Z968,(R u101 Z1896 101),(R u120 Z3301 120),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4089,(R u1 Z9 1),(R u1 Z9 1)⟩,Z979,(R u46 (R u37 Z1913 37) 46),Z3321⟩,⟨Z284,(R u85 Z1167 85),(R u46 (R u37 Z2284 37) 46),Z3619⟩,⟨Z532,(R Z1392 u123 123),(R (R Z2645 u116 116) u123 123),Z3866⟩,⟨(R u79 Z759 79),Z1597,(R u57 Z2924 57),Z3986⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4131,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1018,(R u101 Z1995 101),Z3432⟩,⟨Z383,(R u120 Z1221 120),(R u46 (R u42 Z2348 42) 46),Z3716⟩,⟨(R u79 Z555 79),(R Z1446 u96 96),(R u37 (R u21 Z2720 21) 37),Z3895⟩,⟨(R u32 Z797 32),(R u101 (R u65 Z1698 65) 101),(R (R (R Z3099 u116 116) u122 122) u123 123),Z4011⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4149,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1066 85),Z2064,Z3501⟩,⟨(R u65 Z450 65),Z1288,(R u79 Z2427 79),Z3769⟩,⟨Z609,(R u32 Z1503 32),Z2797,Z3924⟩,⟨Z894,Z1785,Z3155,Z4031⟩⟩,⟨⟨Z149,(R u85 Z1109 85),(R (R Z2195 u44 44) u59 59),Z3569⟩,⟨Z486,Z1352,(R (R Z2588 u116 116) u122 122),Z3822⟩,⟨(R u79 Z657 79),Z1545,Z2849,Z3945⟩,⟨Z930,(R u37 Z1873 37),Z3239,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4093,(R u65 Z19 65),(R u65 Z19 65)⟩,Z983,(R u101 Z1938 101),Z3327⟩,⟨Z291,Z1180,(R u46 (R u42 Z2330 42) 46),Z3656⟩,⟨(R u79 Z539 79),Z1424,(R u52 Z2651 52),Z3873⟩,⟨(R u79 Z772 79),(R u32 Z1609 32),(R u57 Z2928 57),Z3992⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4135 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1037 u116 116),(R u101 Z1999 101),Z3439⟩,⟨Z401,(R u57 Z1239 57),Z2387,Z3722⟩,⟨Z565,(R u21 Z1456 21),(R u101 (R u85 Z2746 85) 101),Z3904⟩,⟨(R u79 Z808 79),(R u42 (R u36 Z1723 36) 42),Z3105,Z4015⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4156,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1077 21),(R u121 Z2102 121),Z3517⟩,⟨Z462,(R (R Z1312 u28 28) u58 58),(R (R Z2460 u44 44) u64 64),Z3784⟩,⟨Z613,(R u32 Z1512 32),Z2806,(R Z3931 u112 112)⟩,⟨Z903,(R Z1813 u100 100),(R (R Z3180 u58 58) u64 64),Z4036⟩⟩,⟨⟨(R u36 Z156 36),Z1128,Z2207,Z3575⟩,⟨Z497,(R (R Z1364 u28 28) u59 59),(R (R Z2593 u116 116) u122 122),Z3830⟩,⟨Z692,Z1553,Z2858,(R Z3952 u112 112)⟩,⟨Z941,(R u37 (R Z1888 u5 5) 37),(R Z3259 u123 123),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4100,(R u65 Z25 65),(R u65 Z25 65)⟩,Z990,(R u37 Z1959 37),Z3337⟩,⟨(R u79 Z334 79),(R u32 Z1193 32),(R u46 (R u42 Z2336 42) 46),Z3665⟩,⟨(R u79 Z544 79),Z1434,(R u52 (R u36 Z2661 36) 52),Z3878⟩,⟨(R u79 Z776 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u121 Z2941 121),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4140 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1041 u116 116),(R u36 Z2016 36),Z3469⟩,⟨Z405,(R u57 Z1251 57),Z2399,Z3756⟩,⟨(R (R Z589 u28 28) u44 44),(R u85 Z1482 85),(R Z2776 u56 56),Z3915⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1759 u100 100) u106 106),(R u57 Z3118 57),Z4020⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4160,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1081 21),(R u46 (R u42 Z2124 42) 46),Z3524⟩,⟨Z471,Z1325,Z2537,Z3799⟩,⟨Z617,(R u32 Z1516 32),(R Z2829 u56 56),Z3935⟩,⟨Z922,(R u36 Z1822 36),(R (R Z3207 u110 110) u122 122),Z4042⟩⟩,⟨⟨Z172,(R u21 Z1133 21),(R Z2220 u123 123),Z3591⟩,⟨(R Z509 u106 106),Z1372,(R u52 Z2604 52),Z3841⟩,⟨(R Z719 u110 110),(R u32 Z1560 32),(R u120 Z2894 120),Z3958⟩,⟨Z956,(R u101 Z1892 101),Z3291,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4125,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u52 Z1002 52),(R u37 Z1972 37),Z3424⟩,⟨(R u79 Z346 79),Z1214,(R u46 Z2343 46),Z3708⟩,⟨Z548,(R Z1441 u96 96),(R (R u52 Z2669 52) u56 56),Z3882⟩,⟨(R u32 Z793 32),(R u37 (R u1 Z1672 1) 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4004⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4145,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u36 Z2029 36),Z3491⟩,⟨(R u65 Z437 65),(R u121 Z1274 121),(R u79 Z2421 79),Z3762⟩,⟨Z600,(R u85 Z1493 85),(R u120 Z2793 120),Z3920⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1770 36),(R u121 Z3138 121),Z4026⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4167,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1104 85),Z2188,Z3550⟩,⟨(R u42 Z475 42),(R Z1338 u122 122),Z2548,Z3816⟩,⟨(R u79 Z647 79),Z1533,(R u120 Z2839 120),Z3941⟩,⟨Z926,(R u36 Z1831 36),(R (R Z3232 u59 59) u64 64),Z4047⟩⟩,⟨⟨Z179,(R u85 Z1156 85),(R (R (R Z2270 u100 100) u106 106) u112 112),Z3614⟩,⟨Z520,Z1384,Z2639,Z3860⟩,⟨(R Z723 u110 110),(R u79 Z1591 79),(R u120 (R Z2907 u116 116) 120),Z3982⟩,⟨Z969,(R u101 Z1898 101),(R (R Z3313 u96 96) u112 112),(R Z4085 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4090,(R u1 Z11 1),(R u1 Z11 1)⟩,Z980,(R u101 Z1932 101),Z3322⟩,⟨Z287,(R u85 Z1168 85),(R u37 Z2291 37),Z3620⟩,⟨(R Z533 u15 15),(R Z1393 u123 123),(R Z2646 u123 123),Z3868⟩,⟨(R u79 Z764 79),(R u79 Z1598 79),(R u57 Z2925 57),Z3989⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4132,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1020,(R u101 Z1996 101),Z3433⟩,⟨Z392,(R u120 Z1224 120),Z2382,Z3718⟩,⟨(R u79 Z556 79),Z1447,(R u101 (R u85 Z2736 85) 101),Z3896⟩,⟨(R Z799 u15 15),(R u101 (R u65 Z1703 65) 101),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4012⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4151,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1068 85),(R u57 (R u42 Z2067 42) 57),Z3505⟩,⟨Z455,Z1305,(R u79 Z2428 79),Z3773⟩,⟨Z610,(R u32 Z1504 32),Z2798,Z3926⟩,⟨Z897,Z1808,Z3158,Z4032⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1110 85),Z2198,Z3570⟩,⟨Z488,Z1353,(R (R Z2589 u116 116) u122 122),Z3823⟩,⟨(R Z669 u69 69),Z1546,Z2850,Z3947⟩,⟨Z931,(R u37 Z1875 37),Z3246,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4097,(R u65 Z21 65),(R u65 Z21 65)⟩,Z985,(R u101 Z1941 101),Z3328⟩,⟨Z293,Z1182,(R u46 Z2332 46),Z3660⟩,⟨Z541,Z1428,(R u52 (R u36 Z2655 36) 52),Z3874⟩,⟨(R u79 Z773 79),(R u32 (R Z1627 u28 28) 32),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3997⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4136 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1038 u116 116),(R u101 Z2000 101),Z3443⟩,⟨Z402,(R u57 Z1242 57),Z2388,Z3724⟩,⟨Z566,Z1470,Z2753,Z3908⟩,⟨Z814,(R u42 (R u36 Z1726 36) 42),(R u57 Z3106 57),Z4016⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4157,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1078 21),(R u121 Z2106 121),Z3519⟩,⟨(R u42 Z463 42),(R (R Z1314 u28 28) u58 58),(R u57 Z2490 57),Z3789⟩,⟨Z614,(R u32 Z1513 32),Z2823,Z3932⟩,⟨Z906,(R Z1814 u100 100),Z3188,Z4037⟩⟩,⟨⟨Z158,Z1129,Z2214,Z3578⟩,⟨Z499,(R (R Z1365 u28 28) u59 59),Z2594,Z3833⟩,⟨Z700,(R u32 Z1554 32),(R u120 Z2887 120),Z3953⟩,⟨Z944,(R u101 Z1889 101),(R Z3260 u123 123),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4101,(R u65 Z26 65),(R u65 Z26 65)⟩,Z992,(R u37 Z1961 37),Z3339⟩,⟨(R u79 Z335 79),(R u32 Z1196 32),(R u46 (R u42 Z2340 42) 46),Z3668⟩,⟨(R u79 Z545 79),Z1435,(R u52 Z2662 52),Z3879⟩,⟨Z777,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u121 Z2942 121),Z4001⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4141,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1044 21),Z2020,Z3470⟩,⟨Z406,(R u121 Z1265 121),(R Z2404 u15 15),Z3758⟩,⟨(R (R Z590 u28 28) u44 44),(R u85 Z1487 85),(R u120 Z2790 120),Z3916⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1760 u100 100) u106 106),Z3129,Z4021⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4161,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1083 21),(R u46 (R u42 Z2135 42) 46),Z3525⟩,⟨(R u42 Z472 42),Z1328,Z2541,Z3800⟩,⟨(R (R Z640 u5 5) u15 15),Z1518,(R Z2830 u56 56),Z3937⟩,⟨Z923,(R u36 Z1825 36),(R (R Z3209 u110 110) u122 122),Z4043⟩⟩,⟨⟨Z173,(R u21 Z1140 21),(R Z2221 u123 123),Z3598⟩,⟨Z512,Z1373,Z2613,Z3854⟩,⟨(R Z720 u110 110),(R u32 Z1562 32),(R u120 Z2899 120),Z3959⟩,⟨Z959,(R u101 Z1894 101),(R u120 Z3292 120),Z4064⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4126,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1010 u28 28),(R u101 Z1985 101),Z3425⟩,⟨(R Z349 u69 69),(R u120 Z1215 120),(R u46 Z2344 46),Z3710⟩,⟨(R u79 Z550 79),(R Z1442 u96 96),(R u37 (R u21 Z2710 21) 37),Z3883⟩,⟨(R u32 Z794 32),(R u37 (R u1 Z1677 1) 37),Z3052,Z4006⟩⟩,⟨⟨⟨Z87,Z4146,Z87,Z87⟩,(R u85 Z1060 85),(R u120 Z2047 120),Z3495⟩,⟨(R u65 Z441 65),(R u121 Z1277 121),(R u79 Z2424 79),Z3763⟩,⟨Z601,Z1496,(R u120 Z2794 120),Z3921⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1773 36),(R u121 Z3143 121),Z4027⟩⟩,⟨⟨Z139,(R u85 Z1106 85),(R (R Z2191 u44 44) u59 59),Z3563⟩,⟨(R u42 Z478 42),(R Z1339 u122 122),Z2551,Z3818⟩,⟨(R u79 Z648 79),Z1536,(R u120 Z2840 120),Z3942⟩,⟨Z927,(R u52 (R u36 Z1834 36) 52),(R (R Z3233 u59 59) u64 64),Z4048⟩⟩,⟨⟨Z181,(R u85 Z1157 85),(R (R (R Z2271 u100 100) u106 106) u112 112),Z3615⟩,⟨Z521,(R Z1389 u123 123),(R (R Z2641 u116 116) u123 123),Z3861⟩,⟨(R u79 Z751 79),Z1592,(R u120 (R Z2908 u116 116) 120),Z3983⟩,⟨Z970,(R u101 (R Z1904 u69 69) 101),Z3317,(R Z4086 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
