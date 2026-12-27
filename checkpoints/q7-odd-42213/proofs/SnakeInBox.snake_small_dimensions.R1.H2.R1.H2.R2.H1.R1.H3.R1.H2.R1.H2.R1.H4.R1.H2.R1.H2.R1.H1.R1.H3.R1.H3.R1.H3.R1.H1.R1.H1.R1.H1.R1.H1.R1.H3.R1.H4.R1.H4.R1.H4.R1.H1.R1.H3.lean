import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1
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
private def s2715732 : Store4 := (node (node (node (node (node (lf 57349) (lf 1466419) (lf 141302345490649) (lf 3195179)) (node (lf 113811198713999) (lf 103916399665309) (lf 132506789388457) (lf 1335452)) (node (lf 846763051944411276) (lf 57179973926980) (lf 132507192107217) (lf 12080472116)) (node (lf 15637815465) (lf 1080978823360118928) (lf 16980599003) (lf 136354877866086))) (node (node (lf 2483101701) (lf 32988906012692) (lf 486445941139456036) (lf 3293515)) (node (lf 14161207443) (lf 69823216705591) (lf 62129722662989) (lf 1376291)) (node (lf 303139) (lf 1794255) (lf 67076786634802) (lf 138550679928886)) (node (lf 3288703013) (lf 134154513055892) (lf 1153060609606910140) (lf 16912466044))) (node (node (lf 4764803079) (lf 12282388631) (lf 495453140528414790) (lf 3318163)) (node (lf 5838659603) (lf 1728707) (lf 130307497500845) (lf 1925155)) (node (lf 95119098552453) (lf 1062963875027648652) (lf 9224480056518695862450) (lf 16644595832)) (node (lf 8707709976289488437388) (lf 9076798002144061472918) (lf 141304157569248) (lf 8707709976289488437388))) (node (node (lf 92918464454791) (lf 12685107379) (lf 66527500755045) (lf 1376400)) (node (lf 188425) (lf 5839052807) (lf 132507192058031) (lf 1835176)) (node (lf 10847144912192639614982) (lf 16040714439) (lf 16577650871) (lf 1835115)) (node (lf 11745419407) (lf 1126021967331868826) (lf 3293463) (lf 11745419407)))) (node (node (node (lf 9518817198302440767492) (lf 3959873587) (lf 123709958062288) (lf 3326251)) (node (lf 97316510998665) (lf 139100905971885) (lf 1117024664621449384) (lf 1278019)) (node (lf 103364630315148) (lf 630851) (lf 9445818464107210014928) (lf 138550545711156)) (node (lf 10994736881380318609442) (lf 12470404365078690807826) (lf 2072701) (lf 16108052592))) (node (node (lf 4630814725) (lf 12685058197) (lf 125909316706469) (lf 3293521)) (node (lf 3556941829) (lf 105015844192430) (lf 62129722466349) (lf 12214255651)) (node (lf 1351843) (lf 1679437) (lf 2007251) (lf 1835075)) (node (lf 7315234853) (lf 52232641470487) (lf 69827243532351) (lf 7315234853))) (node (node (lf 2582715319200744800263) (lf 12282405033) (lf 128108608643271) (lf 3178861)) (node (lf 47832446984211) (lf 5167947781) (lf 9298226494919463764140) (lf 16107462768)) (node (lf 125905424130181) (lf 7449747535) (lf 16712114357) (lf 1597566)) (node (lf 7449485359) (lf 136904298930391) (lf 3195139) (lf 7449485359))) (node (node (lf 95118293082253) (lf 16845889723) (lf 8121032807) (lf 1597584)) (node (lf 155037179535378) (lf 98531217821735768159698950) (lf 1080995317913600174) (lf 1925288)) (node (lf 100616656707719) (lf 1712209) (lf 16712130777) (lf 16913268860)) (node (lf 8781505959783715618958) (lf 69825364451415) (lf 3293467) (lf 8781505959783715618958)))) (node (node (node (lf 1597573) (lf 12148170899) (lf 140752589619408) (lf 3227973)) (node (lf 936845489248256140) (lf 1135011022429913260) (lf 876643) (lf 15302099044)) (node (lf 14966841499) (lf 745551) (lf 9445818464106941382832) (lf 117659958689846)) (node (lf 1925293) (lf 14698602707) (lf 68727664902204) (lf 16913358972))) (node (node (lf 13221601413) (lf 30239992635415) (lf 9003074085041039229092) (lf 3244381)) (node (lf 12147925139) (lf 4161241136) (lf 110016824881924623630434348) (lf 1597603)) (node (lf 1351717) (lf 6241755205) (lf 2023635) (lf 15435874371)) (node (lf 11879686285) (lf 47834259308566) (lf 69827176415294) (lf 11879686285))) (node (node (lf 13355835527) (lf 12215287976) (lf 9076870068535266394310) (lf 3285391)) (node (lf 14429642899) (lf 13758931077) (lf 62129856897071) (lf 16912769148)) (node (lf 8412490009117514285188) (lf 7449862223) (lf 2007269) (lf 14362173526)) (node (lf 4228243471) (lf 6376104027) (lf 3293443) (lf 4228243471))) (node (node (lf 918828891648401540) (lf 1548349) (lf 8121098345) (lf 15436218470)) (node (lf 14698127515) (lf 127008023044231) (lf 62129856946225) (lf 1376382)) (node (lf 127005338427527) (lf 132506252353743) (lf 17249018073) (lf 15772450916)) (node (lf 1369155862660497452) (lf 123710025195735) (lf 3309861) (lf 1369155862660497452)))) (node (node (node (lf 1335443) (lf 33538661834789) (lf 15504023779) (lf 3162443)) (node (lf 3025491222364862709779) (lf 8523341883) (lf 1925347) (lf 16107405424)) (node (lf 122058542629014) (lf 1695949) (lf 1007667) (lf 12214689846)) (node (lf 1532067) (lf 134154915823812) (lf 139105067180221) (lf 138554572243056))) (node (node (lf 7231862348606289805445) (lf 30239925518358) (lf 9003074085041038983332) (lf 3211615)) (node (lf 12147925125) (lf 680003) (lf 139104396091597) (lf 1835171)) (node (lf 55528894275589) (lf 15906513101) (lf 2056371) (lf 1925315)) (node (lf 15906218149) (lf 9076798002144061571270) (lf 141304224686305) (lf 15906218149))) (node (node (lf 7305658333200028598407) (lf 4228358203) (lf 9076870068535266164902) (lf 3219847)) (node (lf 14429905047) (lf 1630279) (lf 69826438291503) (lf 12215189558)) (node (lf 56628540137479) (lf 14966989007) (lf 16712130775) (lf 138552827412566)) (node (lf 12819243183) (lf 6376087579) (lf 3244303) (lf 12819243183))) (node (node (lf 96216999387271) (lf 4094074925) (lf 136905372803303) (lf 16644178040)) (node (lf 86322065875085) (lf 5436399685) (lf 508967238281003056) (lf 117659824472116)) (node (lf 11342766217) (lf 123709085556881) (lf 8389615707) (lf 15301853284)) (node (lf 97318390276241) (lf 15101321423) (lf 3260711) (lf 97318390276241))))) (node (node (node (node (lf 155653) (lf 3691421747) (lf 141302345490641) (lf 3244331)) (node (lf 11745222791) (lf 139100906021045) (lf 136904835899561) (lf 1376412)) (node (lf 86321998758028) (lf 57179302821896) (lf 132507191877809) (lf 15772057652)) (node (lf 15637749897) (lf 1728595) (lf 16980598971) (lf 138553901154406))) (node (node (lf 4630585349) (lf 29140413874196) (lf 468429893160960036) (lf 3342667)) (node (lf 7748434236364146507923) (lf 69823216672815) (lf 62129722662957) (lf 1376419)) (node (lf 319523) (lf 1925327) (lf 2023669) (lf 12214845494)) (node (lf 4094042157) (lf 134154915709076) (lf 1139548161054703804) (lf 4094042157))) (node (node (lf 2617434119) (lf 12819292311) (lf 495453140528414758) (lf 3342687)) (node (lf 3691175943) (lf 1859779) (lf 139104127393965) (lf 1335403)) (node (lf 125905692598437) (lf 1695823) (lf 16980582645) (lf 16912449603)) (node (lf 1433647) (lf 9076798001593970114710) (lf 141303889133792) (lf 1433647))) (node (node (lf 92918464454789) (lf 12685107355) (lf 7047274597) (lf 12080775220)) (node (lf 172041) (lf 6912794631) (lf 132507191861423) (lf 15302197348)) (node (lf 100617059377319) (lf 13893165199) (lf 1117028512710705334) (lf 1925344)) (node (lf 16040452263) (lf 1567320846287716428) (lf 3195163) (lf 16040452263)))) (node (node (node (lf 1106053) (lf 3691405331) (lf 140752589668568) (lf 3211569)) (node (lf 114908697043081) (lf 139100905971869) (lf 1925227) (lf 1597596)) (node (lf 10403111055) (lf 745549) (lf 9445818464107210014896) (lf 12080627764)) (node (lf 1433773) (lf 1761491) (lf 68727732019293) (lf 16643981419))) (node (node (lf 9463472261) (lf 12148056213) (lf 130307766132933) (lf 3227987)) (node (lf 1243022085866012676) (lf 516157) (lf 68726792429645) (lf 12215148598)) (node (lf 1368227) (lf 5436448837) (lf 2007219) (lf 1835203)) (node (lf 7315365933) (lf 52232641372183) (lf 69826438225983) (lf 7315365933))) (node (node (lf 10134560903) (lf 16711606453) (lf 131407277777063) (lf 3342701)) (node (lf 47832446984199) (lf 6778560517) (lf 1957999) (lf 16643981347)) (node (lf 125906229502117) (lf 6375989319) (lf 16980549861) (lf 15034138710)) (node (lf 4228243495) (lf 16711950553) (lf 3227907) (lf 4228243495))) (node (node (lf 112710479126669) (lf 12550824091) (lf 66528037642341) (lf 14362476630)) (node (lf 155037179789339) (lf 127008023109831) (lf 1076488969238724782) (lf 16107503728)) (node (lf 127005875314855) (lf 7583965263) (lf 17249018101) (lf 1835134)) (node (lf 1450033) (lf 69825364418639) (lf 3326235) (lf 1450033)))) (node (node (node (lf 1204359) (lf 12550856883) (lf 1859683) (lf 3293509)) (node (lf 936845489248256136) (lf 1135011022429847708) (lf 1007723) (lf 15436316774)) (node (lf 14966513807) (lf 745539) (lf 9445818463007429755056) (lf 15033876534)) (node (lf 1433763) (lf 14430134419) (lf 68727664771132) (lf 1032299))) (node (node (lf 11074183301) (lf 34638307581975) (lf 8707908163813707907236) (lf 3277149)) (node (lf 99516339626117) (lf 1597507) (lf 139104396091621) (lf 14362001443)) (node (lf 29140078338053) (lf 7315497029) (lf 2023603) (lf 15436636262)) (node (lf 15906250925) (lf 51682885550102) (lf 69826371108926) (lf 15906250925))) (node (node (lf 11208417415) (lf 16644489396) (lf 9076870068535266394278) (lf 3342703)) (node (lf 118209782145171) (lf 125907840311429) (lf 69826572574799) (lf 1032227)) (node (lf 8412526040113556504708) (lf 7449731087) (lf 16443547829) (lf 15772336214)) (node (lf 7449600047) (lf 6241869907) (lf 3318163) (lf 7449600047))) (node (node (lf 148439304364038) (lf 4094124085) (lf 132506789404901) (lf 1179755)) (node (lf 120409073885339) (lf 1035945575865442498) (lf 62129856913457) (lf 100067638165556)) (node (lf 127005875298439) (lf 123709085573265) (lf 9445854497302812360920) (lf 131956697071716)) (node (lf 97318524493969) (lf 15101321435) (lf 3326245) (lf 97318524493969)))) (node (node (node (lf 1597587) (lf 29140480991253) (lf 1876069) (lf 3195211)) (node (lf 10134659219) (lf 4228309039) (lf 2056427) (lf 16644276344)) (node (lf 122058542629006) (lf 1679555) (lf 811091) (lf 15772074038)) (node (lf 1925307) (lf 118761350267028) (lf 141304224653501) (lf 16107159664))) (node (node (lf 1105927) (lf 34088551759894) (lf 1892455) (lf 3244383)) (node (lf 810733704834072708) (lf 811075) (lf 139104396091565) (lf 15302156388)) (node (lf 10773132750418740527108) (lf 15906480325) (lf 1859795) (lf 16107044931)) (node (lf 12684992653) (lf 8191327264458147414166) (lf 141303956250849) (lf 12684992653))) (node (node (lf 1122313) (lf 4094124083) (lf 9076870067985174806694) (lf 1278096)) (node (lf 118209782145159) (lf 5839118407) (lf 110620845065368920025317422) (lf 1376323)) (node (lf 10846928735012479320070) (lf 16040730831) (lf 16712130743) (lf 14362329174)) (node (lf 11879702671) (lf 16846151899) (lf 3326223) (lf 11879702671))) (node (node (lf 113809185431687) (lf 8389107765) (lf 132506789404841) (lf 16912613500)) (node (lf 103914386186389) (lf 4765294601) (lf 508967238012370992) (lf 15033860148)) (node (lf 11879653541) (lf 132505178579089) (lf 8389615675) (lf 15435915366)) (node (lf 132503030833321) (lf 14967070935) (lf 3309863) (lf 132503030833321))))) (node (node (node (node (lf 155655) (lf 3959857203) (lf 141302345441489) (lf 3260715)) (node (lf 13892706439) (lf 139100906021021) (lf 136905372803241) (lf 12080873524)) (node (lf 103364630364308) (lf 57179973926920) (lf 132507057660081) (lf 131953475846196)) (node (lf 8560081976655523119240) (lf 6107619411) (lf 16846119099) (lf 15436071014))) (node (node (lf 2483200005) (lf 32988905898004) (lf 486444291670442020) (lf 3178833)) (node (lf 1220629) (lf 12819325111) (lf 68727060930637) (lf 12080021539)) (node (lf 417827) (lf 1794243) (lf 2056437) (lf 14362001475)) (node (lf 7315267629) (lf 1761367) (lf 1153060609204256956) (lf 7315267629))) (node (node (lf 4764917767) (lf 12282290327) (lf 468430992672604198) (lf 3309923)) (node (lf 5838659591) (lf 1613893) (lf 8855504637150434525356) (lf 1925283)) (node (lf 99517145063557) (lf 5436465223) (lf 16712114405) (lf 16913031292)) (node (lf 3288719399) (lf 15101272279) (lf 3162371) (lf 3288719399))) (node (node (lf 86321394720901) (lf 16845873339) (lf 66528037642343) (lf 12214992950)) (node (lf 1476558856) (lf 56630687948871) (lf 131407143362735) (lf 15436415078)) (node (lf 96218610196615) (lf 16040845519) (lf 2039929) (lf 16107962480)) (node (lf 16040583343) (lf 191321265094732) (lf 3244315) (lf 16040583343)))) (node (node (node (lf 1204357) (lf 12282405043) (lf 140752589668560) (lf 3350935)) (node (lf 792713258540826760) (lf 139100905906333) (lf 893035) (lf 14362574934)) (node (lf 14966546583) (lf 876621) (lf 8892402629997261095088) (lf 12214362166)) (node (lf 1417379) (lf 1794259) (lf 68726792364093) (lf 16644923512))) (node (node (lf 13221568645) (lf 9002857884217955877012) (lf 130307497435301) (lf 3277139)) (node (lf 99516339626131) (lf 516145) (lf 68726792429613) (lf 1597475)) (node (lf 1466531) (lf 6241787981) (lf 2056439) (lf 15301640259)) (node (lf 11879686309) (lf 51682885648454) (lf 69827176546398) (lf 11879686309))) (node (node (lf 11208302727) (lf 16711606441) (lf 128108608413863) (lf 3211631)) (node (lf 10256777044238822162438) (lf 11953940561512599404548) (lf 69826572574823) (lf 16644333688)) (node (lf 125906229436549) (lf 7449731143) (lf 2072821) (lf 125358687682646)) (node (lf 3154436111) (lf 136354476007638) (lf 3252619) (lf 3154436111))) (node (node (lf 95118293049477) (lf 16845856923) (lf 7584161893) (lf 1835152)) (node (lf 10537361555) (lf 118211393151111) (lf 1974385) (lf 16644374648)) (node (lf 127004935774343) (lf 7583965261) (lf 16712114409) (lf 126459138850916)) (node (lf 7583703087) (lf 1576312102422495310) (lf 3178789) (lf 7583703087)))) (node (node (node (lf 1335431) (lf 12282388627) (lf 6913040483) (lf 3342661)) (node (lf 936845489248239752) (lf 1564735) (lf 1941739) (lf 1278059)) (node (lf 104463940632718) (lf 876635) (lf 1007715) (lf 125356540198966)) (node (lf 1532079) (lf 14564352149) (lf 68726725247036) (lf 1925246))) (node (node (lf 13221666949) (lf 34088551858214) (lf 9003056068993060733092) (lf 3293533)) (node (lf 10537312389) (lf 565315) (lf 132507057823949) (lf 14362632278)) (node (lf 55528894341157) (lf 7315628109) (lf 2056419) (lf 1925187)) (node (lf 12684992677) (lf 423386199232135190) (lf 141304224751857) (lf 12684992677))) (node (node (lf 13355901063) (lf 16644489384) (lf 8781695141208057757862) (lf 3252619)) (node (lf 12282159239) (lf 15369543813) (lf 69826572574767) (lf 1335422)) (node (lf 1368103) (lf 4058707078566841466894) (lf 2007221) (lf 131955757547606)) (node (lf 4058562945784431820814) (lf 6376087635) (lf 3326211) (lf 4058562945784431820814))) (node (node (lf 148439304617999) (lf 8389107771) (lf 136904835916005) (lf 1925264)) (node (lf 14698373275) (lf 963883583311200390) (lf 62129856716849) (lf 12080144436)) (node (lf 11342766245) (lf 132505178595473) (lf 2056315) (lf 136354743648356)) (node (lf 132503030849705) (lf 123710025162959) (lf 3211559) (lf 132503030849705)))) (node (node (node (lf 873787397950718084) (lf 33538661720085) (lf 59930162274341) (lf 3244363)) (node (lf 10403094675) (lf 8523341879) (lf 1941613) (lf 16912711804)) (node (lf 122058542596238) (lf 1794253) (lf 811059) (lf 131953610063926)) (node (lf 1053944579064430754) (lf 134154915823764) (lf 1153060609606975724) (lf 138555109113976))) (node (node (lf 1543577607) (lf 12819292339) (lf 56631493189671) (lf 3277151)) (node (lf 1237015) (lf 1614019) (lf 139104127590605) (lf 15435874339)) (node (lf 10773348923200854310916) (lf 13758931085) (lf 1859763) (lf 16107724912)) (node (lf 15906349229) (lf 9076798002144061571222) (lf 141304157634800) (lf 15906349229))) (node (node (lf 73735) (lf 4501284810151336230938) (lf 1908841) (lf 1179683)) (node (lf 188437) (lf 6912860231) (lf 110621361578709332567638062) (lf 1597608)) (node (lf 10847144912193109418018) (lf 14027448463) (lf 16577781975) (lf 15302656100)) (node (lf 16040468655) (lf 14967070875) (lf 3277077) (lf 16040468655))) (node (node (lf 11745239183) (lf 8389107757) (lf 136904835915945) (lf 1179774)) (node (lf 103914386186381) (lf 5436399625) (lf 508966138500743216) (lf 125356405981236)) (node (lf 11342749833) (lf 132506252353681) (lf 8523833435) (lf 15772467302)) (node (lf 132503030833297) (lf 14967038159) (lf 3326247) (lf 132503030833297))))) (node (node (node (node (lf 548871) (lf 3557187603) (lf 1153045214564909264) (lf 3309867)) (node (lf 13892968591) (lf 103915996946589) (lf 1080992019110461608) (lf 12215091254)) (node (lf 103364630364300) (lf 57179973910536) (lf 141303419314385) (lf 136351522422836)) (node (lf 483373) (lf 5839151123) (lf 1135045110511911098) (lf 16107044971))) (node (node (lf 4630683653) (lf 12685058213) (lf 486445941139210276) (lf 3211601)) (node (lf 3556941843) (lf 12819292335) (lf 68727060930605) (lf 12080930868)) (node (lf 811043) (lf 1053962173398220994) (lf 2007267) (lf 14362894422)) (node (lf 4094009381) (lf 52232641470535) (lf 69827243663455) (lf 4094009381))) (node (node (lf 4765048839) (lf 9076653868811560468630) (lf 495453140528185382) (lf 3342691)) (node (lf 5838921751) (lf 6778626117) (lf 9298240007368015970476) (lf 16107044899)) (node (lf 125906229469349) (lf 6376005711) (lf 2040053) (lf 1032259)) (node (lf 4228259887) (lf 16711885015) (lf 3187075) (lf 4228259887))) (node (node (lf 95117487743109) (lf 12819325083) (lf 7584161895) (lf 1179715)) (node (lf 1269787) (lf 56630687883271) (lf 1080995317913796814) (lf 1376363)) (node (lf 127005338443943) (lf 8781650092566125265038) (lf 17249018103) (lf 16644833400)) (node (lf 16040452239) (lf 1826911) (lf 3277083) (lf 16040452239)))) (node (node (node (lf 1335429) (lf 12550840499) (lf 1153045214564909264) (lf 3178821)) (node (lf 936828446616682632) (lf 851282596235411612) (lf 909419) (lf 1835164)) (node (lf 12819062927) (lf 647235) (lf 9445818464107209818288) (lf 13087719478)) (node (lf 1532077) (lf 1728659) (lf 68727664902236) (lf 16912449643))) (node (node (lf 11074117765) (lf 1499191) (lf 9003074085041039229124) (lf 3178845)) (node (lf 10537312403) (lf 499761) (lf 110016382146554406048989228) (lf 1335363)) (node (lf 1859747) (lf 7315529805) (lf 2023651) (lf 15302418532)) (node (lf 12685025453) (lf 51682885648406) (lf 69827176546366) (lf 12685025453))) (node (node (lf 13355786375) (lf 16711590057) (lf 131407143297191) (lf 3244399)) (node (lf 12282159251) (lf 15369609413) (lf 62129856897103) (lf 16912449571)) (node (lf 6641602578041397330052) (lf 5302181903) (lf 16980549813) (lf 126458199326806)) (node (lf 7449468967) (lf 1794139) (lf 3260675) (lf 7449468967))) (node (node (lf 112711552966797) (lf 9224227824150620029082) (lf 8121032805) (lf 15302000740)) (node (lf 12550643867) (lf 127007486173319) (lf 62129856946257) (lf 16912810108)) (node (lf 127005875364007) (lf 1513271052884099148) (lf 17249018089) (lf 15301697636)) (node (lf 7583703085) (lf 1576329145188302926) (lf 3227941) (lf 7583703085)))) (node (node (node (lf 1597575) (lf 1482805) (lf 106993846205060452603936802) (lf 3342663)) (node (lf 1812127763) (lf 4228341815) (lf 1958123) (lf 1925276)) (node (lf 122056126677134) (lf 12175328519692063703106) (lf 1007699) (lf 126456051843126)) (node (lf 1925295) (lf 14564237461) (lf 141304224768237) (lf 136355548954736))) (node (node (lf 13221798021) (lf 34088551858198) (lf 9003074083391570215076) (lf 3342685)) (node (lf 12147990677) (lf 581699) (lf 132507057823917) (lf 1835043)) (node (lf 55528357404677) (lf 14027432133) (lf 2056403) (lf 1597547)) (node (lf 11611185293) (lf 122609976533143) (lf 141304224751841) (lf 11611185293))) (node (node (lf 13356032135) (lf 16644473000) (lf 9076843046387410583718) (lf 3187075)) (node (lf 14429642887) (lf 1026932878448541828) (lf 69826438291535) (lf 12080971828)) (node (lf 56628540203047) (lf 14027448519) (lf 16712130791) (lf 136353804124246)) (node (lf 11879702695) (lf 8255168603) (lf 3350935) (lf 11879702695))) (node (node (lf 9731956871) (lf 68723570860085) (lf 128108608659625) (lf 16107307120)) (node (lf 981886983818403986) (lf 1035941177349128326) (lf 508967238281003088) (lf 13087703092)) (node (lf 11879653543) (lf 132506252353741) (lf 8523849851) (lf 138553766936676)) (node (lf 132503030849681) (lf 15101321431) (lf 3227943) (lf 132503030849681)))) (node (node (node (lf 1089541) (lf 32988906012708) (lf 486445941139456068) (lf 3260747)) (node (lf 12013707411) (lf 8523341871) (lf 68727060930661) (lf 1278078)) (node (lf 1335331) (lf 1695939) (lf 679987) (lf 136351656640566)) (node (lf 1417261) (lf 1098997070428668052) (lf 1153060609606975676) (lf 16644030584))) (node (node (lf 2617319431) (lf 12282388647) (lf 61029808136231) (lf 3293535)) (node (lf 3691175955) (lf 1630403) (lf 139104127590573) (lf 15436374118)) (node (lf 99517413531813) (lf 15906480269) (lf 1728691) (lf 16643981379)) (node (lf 15906218125) (lf 9076770979996205891734) (lf 141304157634784) (lf 15906218125))) (node (node (lf 73733) (lf 12819341499) (lf 62129454243941) (lf 1335440)) (node (lf 1543675913) (lf 6912925767) (lf 132507192058063) (lf 14362673238)) (node (lf 10847144907794593103878) (lf 14966972615) (lf 16577781943) (lf 15436873830)) (node (lf 12819226791) (lf 16846119067) (lf 3326229) (lf 12819226791))) (node (node (lf 13892722831) (lf 68723570810925) (lf 136905372803301) (lf 1277987)) (node (lf 103914386137229) (lf 7047012361) (lf 141303419363565) (lf 126455917625396)) (node (lf 15637749925) (lf 1080987069898670284) (lf 8523833403) (lf 131956831289446)) (node (lf 132503030800529) (lf 1008928926708973774) (lf 3162411) (lf 132503030800529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x168a3d1c2df0759 0x15dc2d847a584e2 0x1ea628b85b08f4f 0xfe408e805506cd) (w 0x1c23d5c1d903ba 0x14942d04071867a 0x149c21c45a18b4a 0x17b409e44338866)) (q (w 0x10e600485c50b8e 0x1696299853d08a5 0xb5a3d6c4cd0b5d 0xe641ce84b3006a) (w 0xe342a685810b3a 0x1ec628c82368f5f 0x1ece1fc83f3064d 0xe6a3dac51f075d))) (q (q (w 0xe721cdc3a30a52 0xe8e2a6859d0a6e 0xf023dbc203046d 0x3da1ddc3bb0a62) (w 0x17e21e0c2150426 0x14b42ce45f98ca2 0x1eee20a84408f73 0x15ca3dec6590c35)) (q (w 0x119427d47bf8a8e 0x1f0e28d83ac8f83 0xef23e2c5770b59 0x145c2d647c787ee) (w 0x16ba3e5c3ad0f93 0x1dc40ce47cd8aee 0x1f3e094813f028e 0x15dc3e8c29d0b61)))) (q (q (q (w 0x178e32c85e28fa7 0x8d23eac2030445 0x168a0e6c1d1039a 0x150c38441d1893a) (w 0x12cc2d047d78a92 0x174e2e985e08fb3 0xc5c30386410c41 0xd4c3e545e18312)) (q (w 0x9c42cf434f869e 0x6242eb860886a7 0x1f6e1c5839c8c13 0x1623eec7a90759) (w 0x147421147df82d2 0xa2c2a7859e8fc3 0x1f962c1819c8fc7 0xe723f3c4cd0b65))) (q (q (w 0x1d0400e47e98a9a 0x3b400e47418d9a 0x1fb607680a28fd7 0x11623f7c0af042a) (w 0xf823f8c16b0abe 0x181c0c447f38b02 0x1fd61b084ea8c0f 0xeba3fbc52b0b39)) (q (w 0x15dc2c947f98f52 0x1ff614e82348ff7 0xd7c1eec3dd07fd 0x15021ffc11d022a) (w 0x1ef432647ff8b0a 0x200e26d8801862e 0x1f42402c2c50601 0x20263fe88078a32))))) (q (q (q (q (w 0x172a405c2030469 0x203600486030caa 0x203e14182890339 0x1082408c203043d) (w 0x3c41f048138a2a 0x205e14e880a902b 0x67240cc51d0469 0xaa240dc285051a)) (q (w 0x99e08e811704ce 0x28a2eac5d70ba9 0x84c2a045d78422 0x207e2bb858e903b) (w 0xbd2410c5810a81 0x15142b94823857e 0x1c5424f871c904b 0x20a613d8220904f))) (q (q (w 0x31c11d482b8406 0x151c1e38572905b 0xbd61af82f4905f 0x1642418c4a70b21) (w 0x80c11c483389e2 0x17342e58008906b 0x17362a2842e8b97 0x46241bc49f0b1d)) (q (w 0xe443ff483981de 0x20ee30486528fff 0x67241ec3330b1d 0xa542d7483f82ce) (w 0x203640681889083 0x622421c5190441 0x145420f46038c06 0x187630e8316908b)))) (q (q (q (w 0x211e14382810339 0x1bc2424c5170b25 0x93c385484b849e 0x213e077826e909b) (w 0x16c2428c4bf0861 0x171400448538a32 0x31c1d845c58b8e 0x215605e83b28b8f)) (q (w 0x1d6a41bc577106d 0x3c419348578ffa 0x136c14c883a90b3 0x20ee2d685b103a6) (w 0xe7242bc20310ad 0x31c11c485b814a 0x217e1e387da90bb 0x8e2430c24b0db1))) (q (q (w 0x31c431c3b10a3e 0x219e16a843490cb 0x21a60de82650525 0x208a435c5450861) (w 0x3b4082486d80ae 0x21c6034809090df 0x21ce11085190b25 0x42408280650fd5)) (q (w 0x7f404847eb872e 0x21de16a839a90eb 0x150243cc0a50741 0x1fb243dc38f042a) (w 0xe3c3f747ed815e 0x21f612686d68fdf 0xef243fc0f10209 0x9ac2a048818716)))))) (q (q (q (q (q (w 0xedc17a426b84da 0x9fc2c8426d857e 0x1ef431c42f5894e 0x98c14843b7862e) (w 0x220e05e83b08f7b 0x127c442c27b0b21 0x4641b18858910f 0x216615f87b3023a)) (q (w 0x222621a833b0861 0x1b82445c2c50735 0x146c220488d849e 0x1f4049488f8762) (w 0x224e26685ac9123 0x155c23a841908ad 0x225e1fa83b8912b 0x22661c883f10771))) (q (q (w 0x178244dc36109d1 0x111244ec4d709b2 0x1064229489f8a36 0x228e28a84409143) (w 0x1ece37b87030f65 0x1642452c3f10815 0xb6422d48a7893e 0x22ae03e81e89153)) (q (w 0xeca44fc89f0761 0xb6422248ad85be 0x22061e28880915f 0x412458c2c50845) (w 0xb7c1d848b381de 0x22de0278456916b 0x111a2eac5d50011 0x1f408e48b985be)))) (q (q (q (w 0x22f620a84429177 0x25245fc4cd09f1 0x105422248c186fa 0x1142462c2df1187) (w 0x10ac2ce48c78832 0xbc0db81509193 0x1c6018807082a3 0x161a0a8c12902a1)) (q (w 0x125c27545878936 0x139e24b84e689d7 0xbda179c2bf05e5 0xaf416b42f7857e) (w 0x13a624b84e885af 0x131a262c4950989 0x125426444c7892a 0x53e094814e8993))) (q (q (w 0x1fd20a9c12902a5 0x156441747f5892e 0x21a62cc8868905f 0x12c244dc4971135) (w 0x123425744b1891a 0x5860918160895f 0x5720adc12302b5 0x48c0af415d8246)) (q (w 0xe2615c838882bf 0xba2166c2b50599 0x48409d42e9856e 0x137624784dc8277) (w 0x105a26dc48f09b5 0x48409e44178922 0x21462a58850827b 0x2312433c55110cd))))) (q (q (q (q (w 0xc943d748c588c6 0x232e2a687a48f5f 0x22721a7c3eb069d 0x76c3d5489d891e) (w 0x1eae15e87ea83b7 0x2221cc1210871 0x172400445d18ba2 0x262e780088b93)) (q (w 0x6222e7c5ff0311 0x18140c445ff8c02 0x180630c83168313 0xc5a302c61b062d) (w 0x188418b46198c3e 0xc5e31183168c37 0xe2230fc62b0711 0x191c20b43898c5a))) (q (q (w 0x105e32284168c43 0x18022e7c6570b9d 0x19642e446018cae 0x17fe32c85fe8b93) (w 0x17ba302c6590c09 0x19542fb45ef8caa 0x184632a86108bef 0x2230fc6550c3d)) (q (w 0x19440c440098ca2 0x186632886188313 0x184a2f4c6410bd1 0x190431446138c82) (w 0x18a632086348c47 0x1742315c6410c7d 0x190430d45d18c82 0x176e30685da8c37)))) (q (q (q (w 0x17aa2f9c60d0be5 0x18342fe45eb8c1a 0x177e30685de8bfb 0x72306c7390039) (w 0xb0400e431f863e 0xaf615e801c8583 0x72316c6ad0039 0xacc00e46358e6e)) (q (w 0xafe15f801c8567 0x72161c2c30039 0xc9400e431b8636 0x18fe36e801c864b) (w 0x72320c72f0039 0x1d2400e46458e8a 0x194639e801c8c8f 0x7232ac7270039))) (q (q (w 0x1ccc00e46578e1e 0x1ab6395801c8cb3 0x7236ec6f70039 0x1a2c00e46698cd2) (w 0x6e00d8326803b 0xc9a345c6b1064d 0x5c19340118022 0xc9e362868a802f)) (q (w 0x18b2306c6c50c19 0x1b0c31a462d823e 0xace35782b28c6b 0x1882161c12f0585) (w 0x49c20b4621824e 0x18fe351863e882f 0x1912320c6bb0c81 0x1b5432346458da2))))))) (q (q (q (q (q (q (w 0x194636486508c8f 0x195a32ac6b50ca9 0x1afc32c46578d56 0x1a2e35c86ac8cb3) (w 0x19a2356c6a70db9 0x1a0400e46698cbe 0x1ac618e87ae803b 0x2032362c49d086d)) (q (w 0x1d0236ec207040a 0x1e3400880170036 0x1c3e2af84568def 0x7ec147472782d6) (w 0x16842ce85130b06 0x1cae240854b0966 0x1cbe26281bd0b3d 0xe741cd833b0a6e))) (q (q (w 0x882399c3a30a9a 0xb7c37f47378406 0xe1c17085ca8e73 0x1bfa39ec3af0766) (w 0x1de23a2c705099a 0x11bc38a474988de 0x1184235877e8f5f 0x203613d86848fd7)) (q (w 0x101a397c72f0b39 0xcec39748cd86e2 0x11bc37e48cf8732 0x234e237877691a3) (w 0xe8246ac16b08a5 0x132c2d748d7858a 0x236629a857508b6 0x8da46dc1bf0129)))) (q (q (q (w 0x54408448dd8402 0x108428a858e91bf 0x167c0d987e491c3 0x2fc2e547e58b42) (w 0x2396274845a91c7 0x3a2473c4a1062d 0x14dc1df4097812e 0x7460e884fc91d3)) (q (w 0x23ae246848f09f1 0x16041fd83911029 0xe4c06880a291db 0x2b605680ed0422) (w 0x8da46ec8dd0459 0x23c605f88ef8416 0x13ea479c51f046d 0x160c2cf48f58996))) (q (q (w 0x2600485dc91ef 0x177605880b90565 0x153c47cc0b70739 0x23f605c839c91f7) (w 0x105447fc4cd0881 0x240e28c82349203 0x1e5400880170c8d 0x241e24e84f6920b)) (q (w 0x242603b80690119 0x238a485c4210ef1 0x133427b48e38186 0x243e24f841e921b) (w 0xad415d872d0e86 0x124c2c8878e9223 0x15dc4534913891a 0xcf401882d6922b))))) (q (q (q (q (w 0x2dc08483a1122f 0x124c2c749198aaa 0x24762bd85929237 0x247e0e381c90b5d) (w 0x2486116820d04a9 0x123430086490961 0x248e16c83048963 0x71c0e28903123d)) (q (w 0x189630086249207 0x1082455c2a71155 0x123448d49258922 0x249e13a891c9237) (w 0x12ac19588450b1d 0x2600480aa9253 0x1102495c0450889 0x24aa496c34b06a2))) (q (q (w 0x105420f492b8086 0xcc419a8426925f 0x8b429c859e9263 0x124c24785ac9267) (w 0xa642bf85b0926b 0x24ce2a78932926f 0xe8249cc4151255 0x1234492493b8716)) (q (w 0x21164228590924b 0x91a49ec0370579 0x5c320493f82de 0x91a4a0c0110036) (w 0x237c490494382e6 0x251614a85b091bf 0x91a49ec1291279 0xf9c1dd494781b2)))) (q (q (q (w 0x193c26d494985b2 0x1234248841e9297 0x253e2bf85ae929b 0x254603f83750121) (w 0x136a420c4cb1081 0x5bc22949538ca6 0x5c32a495589c2 0x255e3a9801b0022)) (q (w 0x8da4acc5830b45 0xb2c1814807900e 0x257626585ac92b7 0x115c22881e30339) (w 0x167c25d85350b06 0x2c41ce495f8b42 0x258e270845892c3 0x24f24b2c2c50605))) (q (q (w 0x4416b4967802e 0x1e5400d890492d3 0x2dc05c801c920b 0x25b605882be92d7) (w 0x201a4b5c0b112d5 0x15dc3d64807853a 0x25c61c982c092df 0x2424b9c06b0211)) (q (w 0x1dc046497580fa 0x54429f822c92ef 0x25e61ad84e882a3 0x25ee37182490e29) (w 0x8b22f9c5f30275 0x12ac20f497d816e 0xcec16b497f858e 0xadc15a83009303)))))) (q (q (q (q (q (w 0xc0402e82e89307 0x261616e830085d3 0x8d2174c2e9060d 0x8e24c3c29b02ae) (w 0x1744471898982b2 0x1102471c6070c06 0x13724c5c349068a 0xac048498d8c9a)) (q (w 0x344320402b8126 0x9b602a826c931f 0x16721cfc547073d 0x12cc2ce49918b72) (w 0x2656215872e9327 0x208a4cbc49f1089 0x13445b499986ae 0x265e13d8996916f))) (q (q (w 0xbda4cdc49d083d 0xd7e1df83bd06be 0x267626782dd0881 0xe824cfc4690dc9) (w 0x52c21849a1871a 0x11c437549a3896e 0x269e20c8430934b 0x26a623a84190b99)) (q (w 0x26ae06780d50c7d 0x22524d6c38b077d 0x134c2d649af82e6 0x30406285d49363) (w 0x26ce30e83170e7a 0xb6c1a7c34f06a9 0xb141cc435589a6 0x26de017808c936b)))) (q (q (q (w 0x26b24dcc3c50fb5 0x117c21049bb81b6 0x43408149bd882a 0x27061be8666937f) (w 0x270e15c82b70b8d 0x15144e2c4190a81 0xe6401a839c938f 0x1b6a4e4c547006b)) (q (w 0x1bd24e5c6f5049e 0x270c39249cd849e 0x2746078828e939f 0x1482419c8330b5d) (w 0x15dc15d82b90406 0x27560f3811c93a7 0x260a4ebc3c5139d 0x2766204836908e2))) (q (q (w 0x16e44edc37d0819 0xae415b83b093bb 0x6c00882b293bf 0xefa4f1c37113c3) (w 0xddc4f143bf8aba 0x279621683a093c7 0x1c924f3c54d0b45 0x2d415949e98b8e)) (q (w 0xb5449d49eb813a 0x27be2b2825293db 0x270c39285550fb5 0x1ca24f8c70d13de) (w 0x177438689f113ae 0x119447f45dd93de 0x273a4ebc55d0e62 0xe2c01a49f18716))))) (q (q (q (q (w 0x273e1e489ce93e7 0xef2207c373081d 0xed24fac559078e 0x155c2b943b5818e) (w 0x150c1e5839c93ef 0x27ee13d821e93f3 0x151c34489eb0739 0x1c344f885dd0e7e)) (q (w 0x27ac1e389e893d7 0x177439f82b9056e 0x1cd44f145dd8e1a 0x27a63e9874693c7) (w 0x11f436d49eb87ce 0x27f62bb889293e3 0x27fe2ab84790ae5 0x1d0a500c47513ed))) (q (q (w 0xadc1da4a0393d6 0xfdc39243b58572 0x1541de43b5876a 0x24043a34a058772) (w 0x120c242872d0e76 0x11744f887310db6 0x119c22049f1856e 0x2826233873a940f)) (q (w 0x15641c583c71409 0x1d1a506c9eb1417 0x15cc2da873b11fe 0x156415d82b7078e) (w 0x16d45044a0f8a86 0xf1c2a185590ae6 0xa743d64a09941e 0x28345048742941f)))) (q (q (q (w 0x28264f885dd0e1a 0x11440b8836509d1 0x5b436d417188ae 0x35c1e14a0d88ae) (w 0xf242dd85729423 0x16dc5014a138ab2 0x1ca41e48573140a 0x280e2ac85270a76)) (q (w 0x283250ac4b30861 0x282439882f11406 0x15642ee870d13e2 0x280e4e1870c93e3) (w 0x1d0a4f8c9f10e4a 0x15dc5074a0993a6 0x283e1138430941b 0x101a50bc3e7080d))) (q (q (w 0x10ac2b94a1987f2 0x286e1d1839b0a62 0x287625984b905ad 0x1f4250fc17f0459) (w 0x152c4c94a2187ce 0x76e0ed80929327 0x1c92511c54d0b3d 0x2812501ca03078a)) (q (w 0x1d1c39d838b13ae 0x1ca415d82b70b72 0xda420449d78e4a 0x1cc42348983144b) (w 0xe2c1e28a050aba 0x11c439d4a2787ee 0x28a61b489c11306 0x1cfc4e18a270e49)))))))) (q (q (q (q (q (q (q (w 0x1ca438685dd13e2 0x16e44f487428bbb 0x27a6204841107ce 0x27a24f1c01713c5) (w 0x27a6501870d1452 0x27824f8c38f0739 0x1cd44f149e1802e 0x1cd44f049e386e2)) (q (w 0x289e0df84c693c3 0x1022515c4190869 0xfc43f94a2d87f2 0xad415b83028fe7) (w 0x28c614e82b0945f 0x102c4eb80af0565 0xe2c1fb839d006a 0xadc2a685c70e4a))) (q (q (w 0x275e3868a030572 0x275c3a189eb13b1 0x1cea4ebc70d1406 0x27824ebc9d713d2) (w 0x275c34449d987e6 0xe6429b859c93af 0x153419b833913d3 0x16dc504874693d7)) (q (w 0xf9c1da870c9407 0x275c39f8a03080e 0x1ac08343b58e1a 0x20c613e88309413) (w 0x275c39f83b51395 0x272e14e8236876b 0x28d60638a338406 0x1efa51bc1bd098d)))) (q (q (q (w 0x275c39f85bb090a 0x274c39787429473 0x160448849d38e8e 0x15cc22e848313a6) (w 0x1cec12786f50a8e 0x1c344eb873f1472 0x280c4e649118db6 0x275c39f870d1222)) (q (w 0xdcc33349118db6 0x24461da891113c2 0x133415d82b7140d 0x155c3988747139b) (w 0x274e4eb873f1222 0x274c39d83e113c5 0x14c429683b50bba 0xd644ec45dd9222))) (q (q (w 0x199a2eec3b50bba 0xed61da85dd06f2 0x1cfc1da89cf0e19 0xadc1d643b593ae) (w 0xed439445dd8572 0x1c361f385b2876b 0x24461bd806b0129 0xee24e7c4e30a15)) (q (w 0xe441de49d385ee 0x27662b0824693af 0xe624f0c1cf09b9 0xadc47f49e38a9a) (w 0x6dc0a748ff8576 0x1cc423484449407 0xaec15b815502d6 0x169c3a34a07876a))))) (q (q (q (q (w 0x28e623484408b4f 0x47251dc2bb056e 0x115c1b0882300a2 0x28ec398847708a6) (w 0x80429e85210b4e 0xed415d82b9048e 0xc0a2d3ca0707ce 0x1cc42348a3d81c2)) (q (w 0xed415a82b70abe 0xdbc31185fa947f 0x260c47f84d902b6 0xadc2348a3b088a) (w 0xc2415d8007061e 0x226a184c3b5045e 0x114c22b8431096e 0xc24398841908ee))) (q (q (w 0xa943a3819d0286 0x281c51f85a7054e 0x1cd435785510db6 0xec405e83ad076a) (w 0xc2639282b70572 0xad415b846f1479 0xad615b82b90762 0x1cb22d3c0dd0441)) (q (w 0xad63928309056a 0xad615a83c50e51 0x25c2184c7b50471 0x15741dd83bd05e2) (w 0x25c603581028e5b 0x142a4c1c1dd09d1 0x168440d84e103ea 0x11542ae8822940f)))) (q (q (q (w 0xf4418b4a3b88a6 0x157c40e4a3d866a 0xa8415185e0903b 0x1efe1e587be947f) (w 0x6d4520c037029d 0x167429a84310b9a 0x17362da84b30fb2 0x110422281cf02b5)) (q (w 0x291620c87269487 0xdb42c783310601 0x119c4ce4a47894a 0x67440d8958933b) (w 0xe3c05885d692b3 0x1fce1c887f29493 0x292e23484710efd 0x293606387b5046d))) (q (q (w 0x16740de825f0339 0x206c34c4a4f8b3e 0x882528c7890d92 0x7e40c246dd8dba) (w 0x10da529c0630282 0x11dc5224a558982 0x87c0d48594948b 0x11c1d84a5784fe)) (q (w 0x27ea52cc0cb0472 0x296e3528121024a 0x49c09182df0889 0x297e266844294bb) (w 0x11dc24086c70d7a 0x117409381230d42 0x22860b788a094c3 0xeba531c2490d41)))))) (q (q (q (q (q (w 0x52c42847c98f92 0x49409187fc94cb 0x1e9624e87a494cf 0x2172534c3330601) (w 0x297a42ec1250246 0x1b4a091c1270246 0x297e53186a914ce 0x208a4b1c16712c5)) (q (w 0x2972531c45306c2 0x297c52d4a5d88d2 0x299e531872694b7 0x9343504a6b916e) (w 0xcfc0df84c494db 0x484092822294df 0x1aa2538ca5f0d4a 0x2941124a6d94da))) (q (q (w 0x29b642e8a6c94e7 0xd4a53ac5370741 0x7cc4484a778a9a 0x29ee1ac841094f3) (w 0x1af442c855f118d 0x18b452e8a6101aa 0x132c018833d05ae 0x1ea42d683a1052a)) (q (w 0x153436085170706 0x296c3678a6d0d96 0x48a52ec85d0d52 0x1a8452286bd08ca) (w 0xcfc0df86c7098a 0xb6453b89e70b72 0x297429083ad0aea 0x42442e86a9024e)))) (q (q (q (w 0x296c367810501da 0x48410f8271014a 0x1a94538867f024a 0x48e53686cb14be) (w 0x35403c82a70239 0x194034862d033a 0x3bc09183e70cba 0x1adc084810501da)) (q (w 0x217410f86a904e2 0x49453880a50cfe 0x1a9409086c1023e 0x157c450407994be) (w 0x48e109884e823f 0x1b3a03cc0790da5 0xddc289412794b6 0xf141ce462d8972))) (q (q (w 0x245a32ec38b0a9a 0xf1435b467f8aa2 0xe72350c0790d66 0x153442d46a98aa2) (w 0x1a8409081250446 0x1acc1c58a5f0d4a 0x105a03cc12700f2 0xaec31041218576)) (q (w 0x49e19f8a26824b 0x27d220bc54710bd 0x118446146218716 0x1a9623089388d43) (w 0x26ea359c557138d 0x155447e46b78ac2 0x1b062468a3c8d7b 0x2402363c47b12c5))))) (q (q (q (q (w 0x15544b046cb88be 0x1b4e235890e8d9f 0x23622e6c5450b99 0xfac1aa484f8a5a) (w 0x217623d8a0686ab 0x115622a852f08b1 0x173222cc38f0d9d 0xcb449445cd88fe)) (q (w 0xd561b583548d9f 0x1684499853713c9 0x217e05b828b0b3e 0x2602450c01b12cd) (w 0x168429b83a1006e 0x2dc14587e31266 0xcfc26247e38a9a 0x236653781089187))) (q (q (w 0x4e411148fd8b42 0xe1c06083b09203 0x110a494c2df121f 0x71e0e481c71032) (w 0x105440cc2df0881 0x24e61c188d69267 0x3924b0c3ad0602 0x7744bc4963818e)) (q (w 0x25063b8894092cf 0x26ee25d82890b41 0xfba4e3c03f02b5 0x1e4c4f2c6050c72) (w 0x128420f49f58e8e 0x25b2503c51b058e 0x82c11c496d8172 0x11bc3b94a278192)))) (q (q (q (w 0xbcc02c4a3d88e2 0x229a271c1e709c6 0x6c33448139026 0x296e33a80170022) (w 0x103252eca7b0815 0x73c27d4a5f86ee 0x145c4d84a61838a 0x29b61e289e29363)) (q (w 0x164a1c4c3d50711 0x3443964a6f84fa 0x3600c800d07ee 0x108419984a30bc1) (w 0x16b2538c0790846 0x16ba53bc57d07d2 0xfac2f04a7b8f62 0xc0253ec07907d2))) (q (q (w 0xdcc0084a7f88de 0x14ec1d04a8186f2 0x1e441d4a838a4e 0x227603c889c9077) (w 0x17222e2c0790b89 0x1e42ea45c980f2 0x172e03c85ca8bab 0x181a2e8c0790ba1)) (q (w 0x1e4304460780f2 0x180e03c86028c13 0x17fa2e7c0790b9d 0x1e40c445ff80f2) (w 0x1cf603c873c8313 0x222f0c0790bc1 0x1e4471400980f2 0x26ce03c89b291c7))))))) (q (q (q (q (q (q (w 0x1b7251fc079147d 0x2bc31f407980f2 0x107e163841e8dbb 0x2a162e885fb02bd) (w 0x181a319c6190c65 0x17ec0ad4a878ba2 0x11dc2294a898ba2 0x56a545c41902d6)) (q (w 0x16ca546c6030bee 0x5c3454a8f87d6 0x2a463b1801b0022 0x1fda549c5d5062d) (w 0x6f408447f78a72 0x4ac41f4a95837e 0x180431783e4907f 0x8840128438952f))) (q (q (w 0xd1c27b4439843e 0xeb254cc4d30b5a 0xa3a54dc3eb05b6 0x87a54ec18b032a) (w 0xbc422b4a9f826a 0x2a8e2ae816d1543 0x8da552c1c909b5 0x116a553c203018e)) (q (w 0x157c5454aa982d6 0x2ab602788229557 0x114246ac55f11a9 0x2842557c45300ae) (w 0x208c22d4a1185e2 0x282c1c589d29563 0x129c2f049d38ab2 0x2ad616f83009567)))) (q (q (q (w 0x215255bc2d908a9 0x157c22d824705b2 0x2ae64f3879090ab 0x29062188a41085d) (w 0x64624c84950322 0x99a55dc1810dd1 0x235255ec05500a2 0x8d246ac499092e)) (q (w 0x5dc2294abf90a6 0x2b0e0bb86e89583 0x31c479c8f30b8d 0x115455e8a3a958b) (w 0xc8c0cb84971586 0x1e5251dc22f0932 0x60451d4abd853a 0xe2c5364a3b8dd2))) (q (q (w 0x2b0e18082c514db 0x23524f9c54d13e5 0x28ec563c71b0302 0xa743ee4a3b8dd2) (w 0x2aec46a871b0f2a 0xf9c37482f10ea6 0x17fa3eec2d91476 0x57c53885f5034e)) (q (w 0x134c26a85150afa 0x24dc2d987d10086 0xa7455f88071462 0x10ec0f587350916) (w 0x1dc422e8a3b07ce 0x1ba423d878908ee 0x125c56087d18f2a 0x2b1c2ae86e90932))))) (q (q (q (q (w 0x1ba419187dd1046 0x125c2af8aa88fbb 0x1f4422a4aa98932 0x1ba4554871b092e) (w 0x55440487948fa3 0x1ba4554871b0fa2 0x1f463ee8a3b07ce 0x9c43eec5a30f21)) (q (w 0x125424d82b10f4e 0x2a7a404c3e703d6 0x2a7e5468a3b84f2 0x24dc40487710396) (w 0x1c0c21884451256 0x147c28d824902f6 0x125424583ad0766 0x11a411783e70932))) (q (q (w 0x158c3e8877d05be 0x148c3e885650ea6 0x1c6c14e88088ac7 0x158e29185630ac2) (w 0x6ac4c589870bc1 0x146428a857d065e 0x1eb445f84fb129e 0x1cd42458465099a)) (q (w 0xa743e8877d03d6 0x1e240ff86749013 0x7ac51888099012 0x1eb428a88189583) (w 0x1194564c4cd158f 0x1df433a81ff0f12 0x15843a98acb8fa2 0x223a566cac10e36)))) (q (q (q (w 0x13342328acf85be 0x1e2568c7d10efa 0x1834112801f0352 0x92403b80ed0e06) (w 0x31406e811d0232 0x119445f8ad1017a 0x19d434b81ff0f12 0x1df40f587350916)) (q (w 0x2b4e14a829f0fa2 0x125424d827b0fb9 0x92438147dd84e2 0x2b3456987dd15ab) (w 0x2b0438d85610ea6 0xe822b1c5630a46 0x9ec55c47dd9162 0x22c624a849b04e2))) (q (q (w 0x10c22b1c5630f29 0x12540bd8ab98aa2 0xa6c2f0417b8932 0xf0c03b82f69583) (w 0x91c08e853f0cea 0x28c438d80d907ee 0xac414a87630f2a 0x158c0f583231162)) (q (w 0x128c54643238fa2 0x133445f80c5117a 0x19d40ff878915a2 0x122c14c829d053e) (w 0x1f443be846103d6 0x2b2c3ca45638f2a 0x1dc419187530ac6 0x92438d417b82f6)))))) (q (q (q (q (q (w 0x158e16f8ac48647 0x2af415888090f29 0x5ec381832303d6 0xc8e3d487a282f7) (w 0x7ac38188b10561 0x934127871b053a 0x5ee0bd878d0f2a 0x1f4617380cb113d)) (q (w 0x87a0bdc17b0dd1 0x2aec0bd48098402 0x17820bbc6e902ee 0x1254435417b89a2) (w 0x934374486b8932 0x2a9c4178752913f 0x93c381871b157a 0x164244fc6e9113e))) (q (q (w 0x16dc3b148b18aee 0x93c3744abb913e 0x2b362e885fa9597 0x28343be4ad19486) (w 0x2b2c443870295a7 0x2aec3c887950aee 0x227c3b185bb0f12 0x1c6c2298ad2910f)) (q (w 0x2b2c0c8824d02ea 0x1e24443877110d6 0x15ac3ca87630b76 0x227c55d87910ace) (w 0x1ba20c8c499092e 0x159e0c88789090a 0x15ae25184a10bc1 0x15b424d84950b39)))) (q (q (q (w 0x1c6a2b6c1910ade 0x11f4126877d141a 0x1e442b387950322 0x14417b41918ada) (w 0x6460c886e88acf 0x15b605480a711c5 0x19d2435c0a91201 0x125c286888786fa)) (q (w 0x102244fc177092a 0x1e255dc3f7078a 0x136402f805d01c6 0x1d4c16f8933060a) (w 0x12b439a848b1576 0x2b2e13d85770b22 0x1d4c1e883d30f45 0x2b2c4c58abb152e))) (q (q (w 0x1cd4245827b0ff6 0xf4e20a897f0ec6 0x17c02e83e91525 0x24cc182896109ae) (w 0x2aec3a982df1252 0x122c34b8555016e 0x1c0c20a897f0e6a 0xe141f483ac9597)) (q (w 0x2aec3a98ad385be 0x262c1b786270c0a 0x10544bf83d31596 0x11ec240877d0ee2) (w 0x122c44f845d0a0e 0x1e243b187950e6a 0x141e2e7864887a7 0x1ba2312c62506dd))))) (q (q (q (q (w 0x33c3f643d387a6 0x1d8a313c38f042a 0xf4c3f6c50f110e 0x1e240bb8495092e) (w 0x221e14589e687a7 0x1e443c485b90ec5 0x125c3c483d30fda 0x253a1e9c177092a)) (q (w 0x26c41d647898532 0x126c44347ed868a 0xf442c74887892a 0x3142ea489f8af2) (w 0x15542a049b18182 0x9dc2c84acb8e06 0x107410f4ad78af6 0xb643b882010602))) (q (q (w 0x5ac554847710aa 0x13ec266877d11aa 0xf4c24c849709fa 0xb645544ad98dd2) (w 0x224c56dc3ad0efa 0x1ba41e9857d070a 0x2a4099822495bb 0x1cd424585e11366)) (q (w 0x1c0c56c87ed06da 0xf4c1558697110e 0x2b7414c829f052a 0x1a5a3f6c29d0e36) (w 0x23543be4ad9910e 0x1fb446ac45d08ca 0x6443c6829d0e36 0x1fb63ca86e907a6)))) (q (q (q (w 0x1ea438d84cd15b5 0x1ba41e98a4d0b66 0x1fb63c887ed0f2a 0x1df455482d91585) (w 0x2541b484fb099a 0x1dc306806300ca 0x47434b867501da 0x1ba41e981770232)) (q (w 0x4663ca83f701b2 0x1e42561c52b0b45 0xa5455e871b0232 0x64446a878c8233) (w 0x46446ac6e907a6 0xac208ccabd0e36 0x46424a849b1196 0x1e443b187ed0ea6))) (q (q (w 0x31454684428233 0x133444987c90a2a 0xd5450385e08fdb 0x2a2c16c8771075a) (w 0x1fb43be855f1552 0x122c24b829915ba 0x8bc37483d30e6a 0xa7438d88cb91aa)) (q (w 0x1fb456d4add8f2a 0xf4c24589370f52 0x1ba4526871b11aa 0x7bc0f68add0f2a) (w 0xfdc44047ed87a6 0x2b762b080d915b7 0x1dc256fcabd0e36 0x1df42f08a8b083e))))))))) (q (q (q (q (q (q (q (q (w 0x15f426684d309e2 0x16c42d989370a2a 0x1ba439a848b092e 0x23541e981ed03de) (w 0x1ec4021815e883f 0x157420f871b157e 0x13342ff877d0bea 0x122c2d885b3126e)) (q (w 0x2b7c1e981ed03de 0x4643f687530f2a 0x20c446541198ec6 0x1f4c2bb829f0e36) (w 0x107e08c879507a6 0x107c3f6c7a70f29 0x9ec56a441f8232 0x1df45458771114e))) (q (q (w 0xf4c37484971126 0x1d4c2b087950aee 0x46220fc119083e 0x2af438d41198fda) (w 0x80c565441f883e 0x220405e82370402 0x126624c849b0716 0xac23f6c10f0119)) (q (w 0x107c08c48cb83de 0x13ec0d284f68233 0x235617085ca883f 0x81c06e80a90762) (w 0x6a410f82250a3e 0xcbc381861d0bc2 0x1a5c27d84f9110e 0xf4c39a848b055a)))) (q (q (q (w 0x12542a685a304e2 0x16ac14f82990936 0x4643ca83e907d6 0x814074825c957f) (w 0x17842f38acb8afe 0x179e39a848b0c32 0x18661b682e10609 0x172c2f28acb0c05)) (q (w 0x38c05385e70c32 0xf4c39a848b0152 0x9c408c83e907d6 0x126c24a854d0b46) (w 0x179634b88870e06 0xb643b882c70601 0x13d42af8aa91516 0x1eb42d785e70efa))) (q (q (w 0x17941108519040e 0x7b434b88870e06 0x9c455f82b103de 0xfac1f4854d0b46) (w 0x125424b849b0f2a 0x1e4408c86e907a6 0x2a9c56c8702892f 0x125c38d8795053a)) (q (w 0x1844bb44978f22 0x19d407f80af0c1a 0xe7437481770d2e 0xf141c585a313e6) (w 0x126c24b87530a9a 0x5de3b18791092a 0x218a24ac2490dd1 0x125e0638041007e))))) (q (q (q (q (w 0x6443c6847102ed 0x122c4f2417787a6 0x17fc2fa449b8e6a 0x11c0af82090bcb) (w 0x1f3411d823709aa 0xa744188ac512de 0xf4c0bb848b0aee 0x2b1415684fa8bcf)) (q (w 0x18361a3834b06a2 0x165430cc32d09f9 0x19d625282ab055a 0x9c415587cf11b9) (w 0xf4444f8593093e 0x1ba40cd81970af2 0x65e1e981770232 0x16442c782af0c31))) (q (q (w 0x126c25286750f62 0x183434b80b7032e 0x31c2aa81190bce 0xf4c0bb84950e36) (w 0x2a5a0cbc7530e06 0xfa43fd8591094a 0x122c3ca857707d6 0xf4c3a981190e6a)) (q (w 0x65e0cb817704f6 0x12942c7832d09ed 0xf9c2ae84988337 0x1e52245cabd0232) (w 0x2af4245877d12de 0xf4c0bb84950e36 0x2202245c1970ec6 0x17940af449581b2)))) (q (q (q (w 0x1dc405286a88933 0xf4c0bb88a70442 0x12562b084948937 0x4663b1811907ce) (w 0x1c6c101827b0935 0x15dc1e2838b0232 0x1c0c0cb876302ee 0x181a08cc7950916)) (q (w 0x4620bbc29f0532 0x6443c683d308e2 0x64645187ac8233 0x22020cbc0b510ed) (w 0x55411d43d38aba 0x126e28a84428917 0x110a2f3c1590fa1 0x13ea306c1cb03a6))) (q (q (w 0xec230cc351068e 0x19d64d885d505ce 0xeb434bc34d0f89 0xa2c46f46a987d6) (w 0x12b42c846e98a9e 0x15ee2bd85908e07 0x95238dc29d0b5d 0x10fc11d4255845e)) (q (w 0xc5c17085d48e6b 0x1d8e0a6863e8ea7 0x1dc613c81350449 0x15ea381c27d0e05) (w 0x5cc22b457b84ea 0x124c24885208efb 0x1e464a6876e8f1b 0xc5a3cac2790449)))))) (q (q (q (q (q (w 0x1dc02c47cf8afa 0x48630d81208fa3 0x280a01ec03d0609 0x32404c4863805e) (w 0x1bec2dc870490ef 0x228e29a842e910f 0x237638985b90e39 0x23ba46fc473085d)) (q (w 0x106446f40c98192 0x67608c819c91bf 0x211a40dc1191035 0x46442c48478232) (w 0x203e08c880e90b3 0x1f92008c1190021 0x46400b47e58232 0x6e08c801a802f))) (q (q (w 0x25a2477c11912bd 0x464527495f8232 0x217608c885c92d3 0x2a024acc11912b1) (w 0x4644504a038232 0x46608c883e9143 0xc1a41fc0110d59 0x28fc4f24a4f89ea)) (q (w 0x4400d8656947f 0x2aa627088aa9503 0x191255ec16f03ee 0x5c32c4abf8036) (w 0xec2565c0110036 0x8742ca4ad585b2 0x29661018a5895b3 0x220a56ccad911c1)))) (q (q (q (w 0x5c41f4adf85b2 0x12dc218483f8036 0x18fa570c4810286 0x290a571c0110036) (w 0x19401c4ae59256 0x2ba613d859495cf 0x28aa575c519043d 0x5c55f4a2b88ee)) (q (w 0x6841584abf8022 0x181a576c21f0872 0x164a577c27304f2 0xb841d84af195d6) (w 0x10542114af38196 0x1cbc19c840c95eb 0x1ac2624af78b3a 0x2be608485a300d2))) (q (q (w 0x28ae2a981471455 0x42c40d81f30119 0x2bee03281030212 0x1ce257ec07d0119) (w 0x67257fc2d9148a 0x672580c1f503f6 0x4140348b0381de 0x672582c81b0212)) (q (w 0x290a583c2a7054a 0x2c262fa8a43882a 0x1682585ca950b45 0xde455f4b0d836a) (w 0x5c5714abf86e6 0x2a0600b8a8095c7 0x206c459c8b30339 0x2c460e5815e961f))))) (q (q (q (q (w 0x1ab2513ca270192 0x3543454b138136 0xcb41804b15819e 0x2c6626a85ae962f) (w 0x157c522889b1515 0x2c6e28084549517 0xac258ec1a9043d 0xbd40bb85af09e2)) (q (w 0x2c7e2bb827b0b22 0x2a962d78aa50561 0x2c862dc83710819 0x20e658388390339) (w 0x13e2591c91f0561 0x206c5854b2589aa 0x14f412382a7160e 0x2752585c5350a4e))) (q (q (w 0x1c9c229889b054e 0x12cc2a588a293ab 0x4f2451c9930902 0x2c9e1118221034e) (w 0x2ca606a80cf0e81 0x114a531ca6308ad 0x50c4284b2b9136 0x2cbe2708452965b)) (q (w 0x2cc61b983790ded 0x16e4599c37d0821 0x2cde1fc86f6966b 0x242259cc3f91641) (w 0x16e44c9490980c2 0x12cc24084309677 0x2cfe25f819c967b 0x114a5a0c1d90239)))) (q (q (q (w 0x2c925a1c5af0996 0x13545424b45923e 0x17425a3c5af00be 0x24225a4c68b0076) (w 0x3f408d490983f2 0x2ace2528ab29697 0x24a0a9c00b02a5 0x2c8a5a6c1830302)) (q (w 0x210c4424b23853e 0x7b45924b4f84f6 0x2d4602e80e4964b 0x9ec48a4b53818a) (w 0x2d5e265845496ab 0x1c825acc2df0d95 0x172c31d4b5b946a 0x85c1294b5d87de))) (q (q (w 0x2b0614b8ac096bf 0x2d8606780d50c89 0x422567c4cd159d 0x141c2574b63824e) (w 0x2d9615382468a0f 0x10425b3c16b1516 0x3c40814b6986ee 0x2db60ac8a8696d7)) (q (w 0x2d5a5b7c89b0e4d 0x15f44494b5785b2 0x2f411b4b7187d2 0x6725bac20316e7) (w 0x5da5bbc1f903e6 0x157c5b34b798ba2 0x2cec29a8b3c96cf 0x2cbc0ce4b7b8a96))))))) (q (q (q (q (q (q (w 0x2c1c123853d0426 0xddc4504b7d8abe 0x1cac451858106e2 0xc02395cb3b16f6) (w 0x206c47748a185c2 0xabc27e46c78d8e 0x4a459e86c891df 0x2b5656a845096f7)) (q (w 0x2a025bfc0511045 0x79c1ff4b8187e6 0x28562a58a149707 0xf025c2cb2b08ad) (w 0xf0608e811507e6 0x16940ce8b8308ad 0x1afa5c1c213047e 0x11943b64b879516))) (q (q (w 0x12ec0ce4b898ee6 0x160c4aa85a11717 0x22425c6c59f0a6a 0x35441141f783ee) (w 0x5bc59c845516fa 0x48c0ce48919036 0x29040d684308247 0x2e3e0aa8b56835b)) (q (w 0x16c42d682991139 0x160c4aa819c9723 0x13844484b938a6a 0x472448c81b051a) (w 0x11cc4d34b95960e 0x2e5e583893e934f 0x2e0e583853d1705 0x2cfa5ccc5d115dd)))) (q (q (q (w 0x2c1c0914b3f8b06 0x1672091c5a3097e 0xce43974b9b897a 0x167c59f85a0973b) (w 0x2e742ce4b3f9036 0xd4e2ba8352973b 0x206c0ce84c30b41 0x2d960b78b64973f)) (q (w 0x114c22881731045 0x2c344284ba189d2 0x280c0154851897e 0x5ee267817a961b) (w 0x214459f8b83172d 0x2e0e2af84190a96 0x157c583893f12b1 0x2d962af8b64927f))) (q (q (w 0x21c04181e71561 0x27ce1e289f2810f 0x281a500c5451401 0x154c42f4a0788da) (w 0x18b62dc862c90bf 0x2dea59ec54b1679 0x157c4aa4b7b825e 0x2e5e2a58b9a92ab)) (q (w 0x274a45fc465117d 0x82c43b49d3878e 0x21de2a58b3e8417 0x15aa559c48d1565) (w 0x123c0bd456b891a 0x21e0f0808682f7 0x71a0f0c4e109c5 0x1451341c782ae))))) (q (q (q (q (w 0x289e150894e89c7 0x20ea091c54b0245 0x14bc585483b926a 0x2bee0078afa9617) (w 0x29c2363c47b0d8d 0x217c3f14a71924a 0x217e2a58b7a8fc7 0x82a231c4631265)) (q (w 0x78c0f0420b870e 0x48e40d812283c3 0x2e2a499c12f1615 0x206c2cf85a10b06) (w 0x160c596819c9617 0x275259fc1230a6a 0x91a4eac16b0abe 0x2cda5bdc52d0a72))) (q (q (w 0x6ac27c4b3787e6 0x2c1c45d88388357 0x2e2e1b68a7c9177 0x99a5cdc3730819) (w 0x2cdc20642679682 0x2e8e2da89fe9683 0x210a5d2c46f0dc5 0xfcc20548438556)) (q (w 0x2ea614e86d8974f 0x1e125d5c0f507c1 0x1db25d6c77908c2 0x12cc42e4baf88d2) (w 0x21762dc84ed10be 0x191a5d8c4690dfd 0x23dc0ce4bb381aa 0x2eba2a7c54f101e)))) (q (q (q (w 0x11bc35d480f88de 0x1fae3f58b8891ef 0x2e2629a85270b3d 0x2ebe364846b0d75) (w 0x1c725dac1e51515 0x9cc21c4bb788e2 0x2f45194187830e 0x2ee610089ca8873)) (q (w 0x2c2a5ddc8911719 0x2af6336868f157a 0x2af43df8bbb0d35 0x1e25dec55f0a9a) (w 0x2efe3b882250272 0x1efa5e0c0c5075d 0x1bb43708bc38b6e 0x2f1e02e8bbe978b))) (q (q (w 0x29744f58ba715c5 0x1b841e585b70822 0x33c3564bc98dda 0x2f361b984089797) (w 0x2f3e057838f0fd1 0xe6a5e8c4e10a21 0x2f4e16a88670066 0x2f245eac56504ad)) (q (w 0x2f5e0b7819c9793 0x2c625ecc5b90ed5 0x2d40844bdb853e 0x1fc08e4bdd80ca) (w 0xd640494bdf87f2 0x10da5f0c07f023a 0x2f8e2a684bd059e 0x2f960d481a109f9)))))) (q (q (q (q (q (w 0x6724c1c9830309 0x9343b34be783b2 0x7b45df4be99792 0x2fa65f4871297d7) (w 0x114c3938b651135 0x157c2cf8b890a72 0xde43974bed82d6 0x275420685350832)) (q (w 0x1ac0f9897497df 0x2cdc1bc869b1036 0x25d65f6867917de 0x10344bc835708b5) (w 0x2d9458384c30dee 0x168429c858116f6 0x1b342af859f1712 0x2cdc5b28b9e97df))) (q (q (w 0x167c5f785390b06 0xde459b4bef8d9a 0x1f45f8c8bb169a 0x2ef25f9c81b051a) (w 0x2ef612686cd074a 0x153412686cd12e9 0x5ac2af8a6692eb 0xe8405a869a94cf)) (q (w 0x14ec20c872f05a2 0x3545948a670a6a 0x9341d28bbd12ea 0x2d447e49758a9a) (w 0x1a6c5f78b29177b 0xdb427b4bef8a9a 0x1f43668bf097eb 0x194031808c97e3)))) (q (q (q (w 0x7cc03e8bf11652 0x19e434d881b051a 0x25d423d847717de 0x25d612686cd02d6) (w 0x2c05a893314cd 0x29e45d0493382d6 0x91c5ef84030a7a 0x24240308b071176)) (q (w 0x157c3f789330e82 0x1a6c2dc86cd02d6 0x24ce1268679074a 0x29e4274882308a9) (w 0xd426284050632 0x14d429d84190b46 0x2ca45338a5300c6 0xe9433c893301aa))) (q (q (w 0x153412685b902d6 0x25e64bc84529743 0x101453c881b0d35 0x299c031853b006a) (w 0x19e449980d51652 0x93436683a51742 0x100c5a649338a9a 0x19e448480771176)) (q (w 0x2c1c5bd4ba18e82 0x236408485a300da 0x1fbc5d0806d816a 0x16e4366816b0d36) (w 0x2e862a6824d08ee 0x4242d1803114e9 0x1a6c018c0b511b2 0x11dc2dc8ba11652))))) (q (q (q (q (w 0x2fca5d0c54d049a 0x2e8433c869b0d9a 0x2d457d4ba1849a 0x2ca4031869b17df) (w 0x93449986791742 0x11f45e1493392ea 0x24cc38f89758aae 0x299a499cbc917d2)) (q (w 0x2e865c68b89002a 0x1daa55ec6b91579 0x114c26582ab0b5e 0x157c2cf8b890aea) (w 0x2b7c5f64be982d6 0x88428f8b890e4e 0x18c58a4adf97d2 0x206c0f98b65030a))) (q (q (w 0x4c435c868f0cda 0x9c411082250402 0x2af437d816b15be 0x2dec4208452957b) (w 0x12ec2d185350aea 0x19b2420c55f16fa 0x39405a805b15f6 0x1a3c42080bd162a)) (q (w 0x2b7e5ec86b902d6 0x19b440d81ff1551 0x5ac56f86b90d1e 0x10640a488669553) (w 0x159455485c295bf 0x2aa65e48933157a 0x2aa255ec1f31155 0x157c5d04aa98a9a)))) (q (q (q (w 0x114c39381e51136 0x157c2cf8b8916f6 0x14d44ea4ba182d6 0x2fa608385a30222) (w 0x1c9c09883611305 0x80429e85a50446 0x154533498382d6 0xe945d08b890e4e)) (q (w 0x14d409789689743 0xac40f5818514d6 0x157c1238b65052a 0x140c4b34a6b82d6) (w 0xb640c2840d08aa 0x1ed41d8805b07ce 0x29aa281c51f01ca 0x8040988503017a))) (q (q (w 0x2e841388221044a 0x29f2281c16b074a 0x2c6421184210666 0x146428e821910a6) (w 0x2a3c53b88e68667 0x172c30184d5164a 0x9cc19989011362 0x239e06280c10ee2)) (q (w 0x3144738beb0561 0x1fbc484864691cf 0x1a7c33e806d160e 0x1084337406d8daa) (w 0x168c484849d147a 0xf9c4ea85350586 0x259e28e821910a6 0x199c535c46b11cd)))))))) (q (q (q (q (q (q (q (w 0x2e8633786770ce6 0x168c04a853512f1 0x157c0c281b9036e 0x1a424bcc1f902d6) (w 0x1a54344869911ce 0x28f453382c30fde 0xe94529897900c2 0x239c35d4beb82d6)) (q (w 0x1b0c5d78bf18d92 0x2e845f58b070d5e 0x2d9c036829516ca 0x2fae0b5855f048e) (w 0x6c60d981b117d1 0x4c411289670445 0x1fbc01881b1030a 0x1b414a89790cb6))) (q (q (w 0x2dbc22941b182d6 0x6c4583812f12cf 0x2d9c5f580e500b6 0x157c0b5824716ca) (w 0x260c45b8a668363 0x239a4bcc55f0a7a 0x1a6434885af09e6 0x13ce34a86890d3e)) (q (w 0x1b0c5d78bf10da9 0x394279881b0d5e 0x4c40f5818500b6 0x88411282b10a32) (w 0x2d9c0d8829504e2 0x157c0b5824716ca 0x191a0d8c3a512f2 0x13ce34f867d17de)))) (q (q (q (w 0x260e16182bf0e4d 0x1314501833f011d 0x9bc2d180f50216 0x26dc0c240f58b06) (w 0x3d40ce81f300fa 0x2b7c018865b14a6 0x33c06a816b1306 0x4bc0c9896681eb)) (q (w 0x3d2085c16b0abe 0x206c34c40f58486 0xbfc26581dd09f6 0xb6417e81eb08aa) (w 0x147c09883b1030a 0x3d41388221044a 0x6c405e80e500b6 0x42c1d2897902d6))) (q (q (w 0x42e5da8aaa81eb 0x3d628185b901e9 0x16e45c688910d09 0xe820d8c6a70abe) (w 0x216408a833b01f6 0x16943fb872703ce 0x2c1c5b2853d0a7e 0x7ae0b5828d1036)) (q (w 0x90e3538bed0d0a 0x16c3428bef0cc5 0x35406780e50d5a 0x2424331426f817a) (w 0x2d9c58380310d5a 0x1a9c0b5855f048e 0xcec4f142ff8fde 0x168c4ea84010f66))))) (q (q (q (q (w 0xbfc29c853d0a7e 0x45407d87e885ff 0x16944ea81e70802 0x2c1c49f853d0a7e) (w 0xbfc2cd828d1036 0x90c34286a702d6 0x3d41d281b104de 0x88c102833281eb)) (q (w 0x3d449941b1844a 0x3d62a68aa91792 0xd416b8b9f0d1d 0xa944b485370732) (w 0x79e2af824716ca 0x14e429f88cf0fed 0x90c35c81e68487 0x19b20f3c5650b86))) (q (q (w 0x16c347868b17de 0x2f406a80cf01ca 0xf342a6816b03ce 0x41a0f3c565074a) (w 0x60c40d80690fda 0x91c5b28b070302 0x19f2121c16b0abe 0xbbc00b426f9742)) (q (w 0x167c5cf8581109e 0x112402c42ff9036 0xe540838541021e 0x43e2d188d9037e) (w 0x704177806f002d 0xcce2c08597109e 0x8642e883830131 0x2efc57789e301ce)))) (q (q (q (w 0x6fc59282d7020e 0x168c087849d0986 0x39401082ff0666 0x199c137803b0362) (w 0x19bc334867d0ce6 0x206c12180310cee 0xa945b284770fde 0x67c0c1818102fe)) (q (w 0x5ac1238295160e 0x39e22e847b0abe 0x752087caef177d 0x1cc08781ed09aa) (w 0x172c2fd85d902c2 0x1e9427e40738ba2 0xb6417e82af109e 0xe1c10383b10442))) (q (q (w 0x8402e816180e6 0xd5453581b101ca 0x1a2434f86990d22 0x2c1c0cf80e70d2a) (w 0x11ec21d8247052a 0x157c0b5845d08ee 0x1dc2748ab081cf 0x8f45ef83c100fa)) (q (w 0x5ac2af83a50cb6 0x236c45d417f8a7a 0x2392137c401080a 0x19a40428051010e) (w 0x6040c1826f023a 0x5ac2af83a5047a 0x100410a853d08f6 0x14fc23b898113c6)))))) (q (q (q (q (q (w 0x168c2cf817f0062 0x80429c822104e2 0x14623b847b01ce 0xbf415788f508b5) (w 0x81c1d8822105b2 0x4e402e8073070e 0xa5453581b101ca 0x1aec12383550ee2)) (q (w 0x1abc36186d50d92 0x10ec028812d025e 0x11dc23d816b0abe 0x213c0e8405188ba) (w 0x88416c82fd055e 0x1cc1c382070762 0x2efa039c3550876 0x39e14f80858556))) (q (q (w 0xd5402f805d02c2 0x1a5434c869102c3 0x213a0bfc0e50876 0xafc2a0805d01ce) (w 0xb0c16086350c82 0x19cc0e18bc68363 0x2bec138881b0cde 0x157c0d880b50062)) (q (w 0x16c06780d502d6 0x1b240b086ba8363 0x586072843b0d86 0x18d4320805d00e5) (w 0xaac01080310ca2 0x804110822304e2 0x13cc0bf81610362 0x33c07289df00b6)))) (q (q (q (w 0x11ec02880bd01aa 0x2f240b5845d08ee 0x100445d40219266 0x1ab44c0890913c6) (w 0x1a9c01885a30b3e 0x3f404640518fde 0x7cc03e81150306 0x14fc028881b054e)) (q (w 0x11dc23d82430a72 0x16c5f740518d4e 0x35406780e50d5a 0x198c3428051017a) (w 0x79c2a68bc90042 0x3d45e4847708f6 0x12845fa40219266 0x1f82028ca77062e))) (q (q (w 0x1ce09c89010596 0x175403c84d500a1 0x8841128207026a 0xe14503861c81eb) (w 0xb5a0b0c3af0e7a 0x2174395417f866e 0x24cc01089ee8363 0xf642f180ea8043)) (q (w 0x79e03087d083a3 0xeb211ec2050441 0x2d1c4b142439152 0x2b14170823b0192) (w 0x31c3d8822f076a 0x132c55b8ac484df 0x31c24580c714f6 0x1c1417ec47b055f))))) (q (q (q (q (w 0x10ec51a829d04de 0x8dc155873685ff 0x1c2c199c0c70406 0xeba17fc02105fe) (w 0xe1c10585f503a2 0x17c12c8a8502be 0x258c39b81cb00ba 0xed41018aa70472)) (q (w 0x2a120e8c0c7045e 0x2bc356420b870e 0xbfc0e886d6872b 0x1312010c0210876) (w 0x6744ac80ef1412 0x21ba17fc1f903e6 0x155c5e143c1815e 0xebc151820a8893))) (q (q (w 0x8bc1da8a4d0612 0x2d5c3e4420b818e 0x12864ba879e8917 0x46a261c22f04a5) (w 0xd6c1ac81e91606 0x13ce02383b2898b 0x293a281cbbd0d35 0x109c10e82b101c6)) (q (w 0xb1423685a1093a 0x38c16c8302843b 0x109e343816b109e 0xd5c1c08a0305ad) (w 0x1034427859b866e 0x874213828d0232 0x16041d085af058a 0x29429b85750b06)))) (q (q (q (w 0x2bdc236841b0a9a 0x2e2a10ec41b0a9a 0x140c15a84f7129a 0x106c2d0849d1302) (w 0x142213c2c508da 0x1a5434485038c12 0x253428145d988da 0x1312281c46d056a)) (q (w 0x103453380110302 0x21c06a8b290652 0x1b345bd8a7d12b2 0x140c38f878b0e7e) (w 0x109c2cc828d0232 0x160c2c083a1058a 0xe9429685350a6e 0x106c39983e70a9a))) (q (q (w 0xa6457b83eb0bb2 0x87414a829f0b56 0x106c1f3854d014a 0x182c17085c8810f) (w 0xac407181f1060a 0x228210ec0a70152 0x5dc2f085d1058e 0xda40e1821d0532)) (q (w 0x23f4206827114a2 0x1cec3c3869908de 0x29451d80870f2e 0xfa41f380a70152) (w 0xe82043c41b07d6 0x14dc2c0884f0b36 0x2c2c343421d8a9a 0x109e095816b02ce))))))) (q (q (q (q (q (q (w 0x14b429a85751685 0x6145568454898b 0x103459085050a02 0x2c04316450188f6) (w 0x137c411895f002a 0x160422984570742 0x14b429a85370b06 0x1402281c47b0a9a)) (q (w 0x1674138821f0262 0x21c21385030b3e 0xf9c2a680a5074a 0x87420640878836) (w 0x108a10ec71d02d6 0xb1420d821d08da 0x153405285370742 0x1a242378a70843b))) (q (q (w 0x116a236c69b0d32 0x166c08c895f06b6 0x23f4206828d066e 0xf9c14f846d0a0b) (w 0x87420d83eb07d2 0x14dc2c185810742 0xf9c2a6852d0a6a 0xf9c2a68af7014a)) (q (w 0x54c411421d8836 0x103458d8b210a02 0x16740de815388f6 0x87421385030b3e) (w 0x21c28e82050436 0xf9c2a680a5074a 0x14141d040878836 0xa1429a85370b02)))) (q (q (q (w 0x10342a688fd173a 0x1c54348855f0437 0x11b600b8822843b 0x464167845706ae) (w 0x14dc2c185810742 0x11dc20c854d0a5a 0x1a1c54e8a8a8a03 0x153459481ea8a0b)) (q (w 0x1c7c366847715be 0x299c02a89d483d7 0x166e23b8419148a 0x1c722ecc47109ed) (w 0x2aac12945fb8b36 0x7ac2fd85d90996 0x167c2ce849d0a0a 0x153420683690a02))) (q (q (w 0x7ae23b841910a2 0x115c229836108d9 0x16041d08119059e 0x153429685370b06) (w 0x872236c4770832 0x157c5dd41eb83d6 0x6c438a86bb0d22 0x2941d281eb08f6)) (q (w 0x21c1f3854d0042 0xf3439940878042 0x3544cc41b1874a 0x7d42708b7d0a22) (w 0x2e343638b0b051a 0x5ac2af854d08f6 0x2b7c58a8b82843b 0x1a3c10e81b108ee))))) (q (q (q (q (w 0xe9404387130d72 0x2152043c021014a 0x14d429c857512ba 0x2a0c10988548a03) (w 0xc6419d828f09d2 0x167439781bd153a 0x14162a685010b3e 0xa9c2d8857512d1)) (q (w 0x1a040b58505052a 0x86a282c54d0d0e 0x17662a68af70a5a 0x14062ba89450a01) (w 0x26cc26583850485 0x2a041aa83290b5a 0xed438c871d07f2 0x14d42ba85810a02))) (q (q (w 0x3741d742438a5a 0x1cbc19d83a10706 0xa1408c82430b3a 0x2a42ec88fd051a) (w 0x1414121c0a50a9a 0x1a42282c0a50836 0x132c3e542438486 0x17665228aab05b2)) (q (w 0x2e5c2ec83f91701 0x106442881eb08da 0x294282824308ee 0xeca0f5c3a50042) (w 0x12ec5be80bd0916 0x1a1c34085010b3a 0xc9c10e8a808487 0xa3459c815307e6)))) (q (q (q (w 0x140c2ce84b90b3e 0x90c42e83a50a9a 0x2940f5847b084e 0x6c20a9c54d0042) (w 0x1ae4347821d0bb2 0x2941d281530e26 0xaf2043c0870042 0xb3c19380170036)) (q (w 0xb041d0415385aa 0x5c008895f0036 0x21c12b41b1864e 0x116c48b8a82810f) (w 0x1fc03b882309d2 0x5ac2af8b4d012a 0xc1a0f5c1810306 0x90e1b484051116))) (q (q (w 0xb1416c8a830e4d 0x2a0a213c307060a 0xb845338303058a 0xdb418b85d50076) (w 0x1a42245c3a5084e 0x1a2434a85d902c2 0xc1416387528a07 0x24e41814505860e)) (q (w 0x175417083b10bf7 0x1a44282836d062e 0x2941d280e30b36 0x1a6434a80a70152) (w 0x140c1f383e90d12 0x1a641aa847101ba 0x29d2281c54d0152 0x1bc2d1866785ae)))))) (q (q (q (q (q (w 0x2c3c01888d90212 0x122037c54d1036 0x175403a815d05c2 0xdb418b85db0bfa) (w 0x70c53c866f0a0a 0x7ac32f806e8093 0xe9424581830092 0xab42d740498876)) (q (w 0x1d6249848f11d6 0x1d4024c2430091 0xe942cd83eb07d2 0x33c4c1407587ce) (w 0x22ec0158b4d00c2 0x62c03e81f314f2 0x1d4364867700de 0x37407189df0486))) (q (q (w 0x28f405380a9014a 0x1d61d283e70b36 0x57651780df13bd 0x19da03ac0750a05) (w 0x4bc024806f1156 0x115422d8a3d0302 0xb641a684cb148a 0xecc3e482b9070a)) (q (w 0x2a406e80e3075e 0x2940b5855f014e 0xd344a54049926a 0x6061d987c90e7a) (w 0x94c28180750091 0x12601080870b86 0x46c59480f11619 0x1b3403e81f31176)))) (q (q (q (w 0xe6a03ac2a70316 0x100459b8091067a 0x1f40f980750806 0x1b34052806f0cf2) (w 0x54c1cd40758d36 0x299c177840107e6 0x106423b8a450b36 0x1c7c05283a500ea)) (q (w 0x21c2e180210092 0x354420404984ae 0x14ec5978a671036 0x15342af83cd0fd2) (w 0x1ae41d2816b08f6 0x16e446e868f0dc2 0x84052804909da 0x183c1664049810e))) (q (q (w 0x21e024868480eb 0x86a0f5c32b0605 0x2d9215cc55f0b36 0xcfc1d089bf0a7e) (w 0x1404037859d0676 0xae41f387b30bb2 0x153435383a502d6 0x1bcc01080a50dae)) (q (w 0x95a15cc0870092 0x21c15c821d843a 0x12437986a7074a 0x2f2a043c0490df6) (w 0x29e445d802b00c2 0x90c33181f300fa 0x62c35380a501c6 0x294353859b00de))))) (q (q (q (q (w 0x62c4df893e8573 0x1bc19e833b0a7e 0x1ecc2ec839b0fd2 0x11c415c83e70802) (w 0x153435380a5074a 0x170c12b86850e0a 0x12438386f30042 0x13b444342b9810e)) (q (w 0x12602480870572 0x1f241d781d30f51 0xe3440a40878302 0x12215cc5810303) (w 0x13cc10540498986 0x1c4a105c0c70612 0x11f42248309849a 0x2804399433d8092))) (q (q (w 0x1b841a6c5b70796 0xcf40248021014a 0x100423c8bc48803 0xcf402485570aca) (w 0x2f741e08b48867b 0x10063b0827115de 0xd3219eca350679 0xd362a183cb1746)) (q (w 0x8405280490df6 0xb144a64049867a 0x281c16d83a10c3a 0xecc39e8383070a) (w 0x86c51783e7075e 0x11dc3bc8733079a 0x86e2a683a508ba 0xbe42458a450f21)))) (q (q (q (w 0xebc1d9838505b2 0xda41b5840d07ce 0x12842388a2f084e 0x86e2af821b0ed6) (w 0x1bc03e82431699 0x11dc22e86d50cfa 0xf3c48242f98b86 0xdac272806b0916)) (q (w 0x109c12188ab0122 0x19f458281f300fa 0x11c451786d50f26 0xbe42e1816b0942) (w 0x38c34f82570436 0x29c0548049014a 0x1ac333421b8042 0x15340848bdd15f2))) (q (q (w 0x12410d872285f3 0x84024879b01ba 0x296417085fa8437 0x2a405280e3150a) (w 0x8e411783b5014e 0x2a9c14d8203018e 0x10ec2a6879f08e2 0x86c3cd80210092)) (q (w 0x874129421b8092 0x1a7c5ec86d5074a 0x1daa10dc0490436 0x84052821b069a) (w 0x12438540218092 0x15ac27c40498042 0xa7c14c82ad0b56 0xfa41c283ae8437)))))))))) (w 0x23e03b808e843b 0x2974358837715c5 0x33d8822 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,2435204416456364179460),(6,1040455223477985427),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,85771705958532),(16,1139537711398051893),(21,936845489248256133),(24,76473561182722533073592453),(26,134154915823749),(30,468418346409451527),(36,139103724535895),(40,67793203930858071529951519323565178946),(54,344406301646204028226518390610891856068734),(55,76473413554697059309953172),(56,108313439240333),(57,468429890140667909),(58,1747451636101980164),(60,2150098844208105591415719610859524),(66,262473816140699861311606128646),(67,314470623664994976676175855620),(71,936828446482432135),(75,155037179535383),(86,118209647976595),(100,47832917008403),(115,314468810239245952600416354310),(122,11601929382714764480611152654729576078416856268804),(133,8855477612801408032937),(135,1000287592003346619396503273478),(140,1040433780048076967),(143,8781695141208258961583),(144,262474119626695511910847709250),(145,76473782494087081736028317),(146,224307217989731),(147,138554573168781),(157,1315079681447600132),(158,1315106069726666756),(167,810742502202318980),(168,604183655728356383366185123981),(169,125908712800453),(173,1324087980348203014),(174,57180443664405),(175,1324114368627269638),(176,2292174759029812583535615030771716),(184,609139043437913678975786860679),(187,1819524075560099884),(189,279808000370424893023302664236),(191,125358352932996),(192,137453853434013),(195,30225580726324977457053702),(196,1806001728584532012),(200,38387564232378275183771710),(203,125908578181253),(205,4612235519711716900941),(206,102266259734690),(213,4169459613796068098093),(214,604186074354943536044875063464),(216,9003038048545895186580),(227,468430989786751023),(230,30239925592079),(232,459414994439020564),(237,557135889458781340596358414471),(240,72846599139315178533879943),(243,7305671852795540676743),(245,468418896635412488),(251,1085481871150817416),(261,4685932413567103328260),(269,2576145825548438619958123845664831),(270,69825095983126),(286,32989308690452),(289,9482639878711765958664),(298,16644374583),(307,999899184713875598),(309,9076897086833086128283),(310,14966907031),(311,38387564196340129564385300),(343,8560329651539981877303),(345,80273342496835),(346,14563614787),(348,139103120875677),(350,887298196832829572),(351,896305396087570564),(352,950348591616016516),(353,124804368744580),(358,1459221259950268420),(363,125358017388676),(372,98531291680774055686422596),(377,126458200178887),(378,563017031214342189),(379,126457663250566),(380,76473413554704755555729553),(382,72846303788721623441850423),(383,42041784868921390053639908993659019409),(388,136904231428150),(395,15053020595190753755202),(397,923326993851793540),(399,932334193106534532),(401,572013783833829438),(402,986377388634980484),(403,119860593524899),(409,47832447229972),(414,9445872508951267573928),(422,1139547610426384532),(423,38387453479846891496267846),(425,1153060609203331133),(426,69826572378191),(431,74357424381469331744276614),(452,1801492083522560018),(458,6641535013599545688116),(461,14497120404),(463,1121515068565520532),(465,1153060608667222164),(474,1491011),(475,12950091770787864870978),(477,999917878962077846),(479,8523368657784919343254),(480,12617752723),(489,1040455223880638614),(494,1008928926440472731),(511,8265105224756295286926),(512,4543648508216305990367257271877636),(519,9445746397715736682641),(523,16711868564),(527,508967238012370989),(537,1062977070777794724),(540,83021651173429),(554,1071984270166769830),(556,14496997523),(561,60480052568151),(566,626473528497010441107438641300),(586,123709958054071),(587,47832446869511),(588,32040297616812779986280454),(589,554003234286264358),(599,13429734148748914294828),(600,307042983687519092713074475052),(610,9261310487120478986302),(611,1135039063399170220),(612,1135037413527748780),(621,13503521126143398363182),(622,13503584177088541343790),(625,1324114371378864147),(627,131957436235982),(628,131957436039342),(629,131407076245678),(642,144297005587169337887797071298041693143044),(643,277331515939669825596911108140),(679,9445872475962495828130),(689,56630687809591),(691,126457663250575),(693,279807395833728110513388732462),(694,17614360195764928077464284904494039061),(701,8389492795),(707,138555311210682),(720,140754468831420),(722,1071984270166614182),(723,32988906012695),(738,1751936540138848260),(739,47834259308599),(740,1769950938648330244),(741,1787965337157812228),(742,9335174030110768922792),(743,1751958533056086060),(744,1823994134176776196),(745,3318039),(746,1842008532686258180),(747,7748447747163028619411),(750,6308945987),(751,3350805),(752,262470492037476332793191841836),(753,3219739),(754,1328620168083259436),(755,468430991934283783),(756,3318043),(757,3350811),(759,3252517),(761,1842000837849948164),(763,3252519),(764,3285287),(766,3350823),(767,1769972931565568044),(768,14352044320389790793794),(769,1783483730447679532),(770,14499618272979467206722),(771,1819512527466643500),(772,1842030525603495980),(774,468430992672546863),(776,3252549),(777,3318085),(780,508963938873499696),(781,14942340130748496445506),(782,14610298737421724516418),(783,1787978535861379090),(784,136904097587350),(785,3318097),(786,33853834064321745236099138),(787,12282208403),(788,3318109),(789,3318111),(790,9335137996365679403184),(793,12876304794493026664514),(794,80273342496875),(799,92368775725188),(800,1026900988382969956),(802,1134987379439861884),(803,80273342496894),(808,1080944183911415920),(810,963850593599782998),(811,819735405523927094),(812,1035908187637710950),(814,139103322169492),(820,80274013601924),(826,123616465476733269268643844),(831,16443285645),(837,123155101302916),(843,572025878461669447),(848,544992186539229222),(850,544992186538844167),(852,572025877991931983),(854,810728206269186100),(857,9224493560170953719986),(859,972895730301067399),(862,118761350144133),(864,15053034108739421585474),(866,9003042556542897651821),(869,572019281996062790),(871,563007134804615245),(873,4612231016111485501508),(878,756691059061342340),(884,76473708702606087356129428),(891,1117012568181407864),(897,68727664844845),(902,122604070223934),(903,8560329705973257527462),(909,69827176546359),(915,8560329705973257527465),(918,69823657410009289765077124),(921,9445872508401713086612),(922,4095641094161963606038),(923,32989040254996),(924,1035926876180766772),(928,1116972980930379896),(930,8855473082259450224692),(932,125352782274665),(945,8449424029661579591814),(952,55528894341140),(958,74357498236005667501957255),(964,8523726907),(966,7181320242),(970,29140078329876),(977,56631157776466),(979,69827377741886),(981,65591494578024475215929478),(982,572024230469492798),(983,1026920778719633462),(984,67624126308374),(986,51682885394454),(987,34088551882774),(988,1153060609405649132),(989,495453140528439366),(990,1135011022027194523),(991,1153058410315186401),(992,4464621033075656753200),(993,54432134520902),(994,69827377872990),(995,9076811512942943682710),(998,69827377872958),(999,123315119627687931564097602),(1000,7305658333200229924999),(1001,69827377741879),(1002,30240126828564),(1003,136905640345652),(1004,1153060609002873020),(1005,134154915864724),(1006,73752223295593263903031332),(1007,59848580340445931772117127),(1009,140754468380829),(1010,77380587606819239265419426),(1011,572019281996005438),(1012,139102718148756),(1013,1080990369707925609),(1015,100615851262099),(1016,8781695141206178586793),(1017,1139534415481462938),(1018,131407076188334),(1020,572008835561537558),(1021,69827377725500),(1022,69822679760934),(1023,74357940935341591244529842),(1024,13540387581146570522690),(1025,2271904730338006202848682145497134),(1026,108308875313222),(1027,69825297047574),(1028,98410317652004),(1029,34088551882790),(1030,98966516506685),(1031,126459139006569),(1032,32989040255012),(1033,37783101313563761207377956),(1034,1126021967331868829),(1035,69822679785510),(1036,495453140528414807),(1037,1139514621251829917),(1038,75566866777478066511241399),(1039,69827377856604),(1040,76473634987712128990462130),(1041,117661570228358),(1042,9445854497302007029976),(1043,8855464076159572877366),(1044,68723033915412),(1045,68723168157716),(1046,47832917008422),(1047,140754200363223),(1048,68727664943149),(1049,38388007008284184792236081),(1050,30240126844950),(1051,572025879736918108),(1052,67102135280663800927461526),(1053,38387896282777701094899756),(1054,563017029805252677),(1055,981897982156111924),(1057,67624193400852),(1058,4612172464368527114300),(1059,851279847053607069),(1060,68725651431484),(1061,16711590014),(1062,136900540088372),(1065,69825297104947),(1067,963817602948702246),(1068,8301953676907440742550),(1069,134154915823637),(1071,1139536611148849264),(1072,136901345738806),(1073,98967322140813),(1074,47833453879334),(1075,1044961022799282309),(1076,138004615635100),(1077,55528894382085),(1078,117661570228391),(1080,7674638263315883761806),(1081,563000534983155732),(1082,8892267487367984693388),(1083,9445872502350774812829),(1084,134154513055765),(1085,9224480056518695641235),(1086,136901480054836),(1087,120409140994196),(1088,1108009218291196054),(1089,83018967040070),(1090,68727664902197),(1092,9003056068993060806820),(1094,16711942325),(1095,4058752127208035762198),(1097,572024230469492830),(1098,1121523316177813670),(1099,74357239914028594649227462),(1100,9076811514592278274246),(1101,131957435981998),(1102,314470321470415540720478142508),(1103,68726725271643),(1105,9445872508951535845545),(1106,1153045214363582679),(1107,563017031214735420),(1109,8781474434586324025489),(1110,56631157776406),(1111,896273507364388902),(1112,69827377856572),(1113,6936759492618826784916),(1114,56630687973398),(1115,9076843046387410083975),(1116,495453140528324646),(1117,67102135271651103778979985),(1118,495453140528439334),(1119,4686017992406793510960),(1120,8892344050210917417096),(1121,1080994217999040653),(1122,56631627538470),(1123,9076870068535266418886),(1124,77380587633871627113767109),(1125,62126568210477),(1126,9445818456959444779215),(1128,1026919679208005684),(1129,1135032458745421929),(1130,14647106646730057334788),(1131,134154512662597),(1132,8855504633849214902420),(1135,9003096605238333579460),(1136,4612172464368527310884),(1137,17614360195764928077450771906454241284),(1139,172882219891470141419934466895528312627220),(1140,9261373529272213880982),(1142,139102919516317),(1143,508966138500743229),(1144,4161200147),(1145,391851654649405462),(1147,125355265302633),(1148,1098997070428545181),(1149,1139529467074879645),(1151,572019282063188035),(1153,69822679752751),(1154,119860593524862),(1155,1067415241476603984),(1156,779215654804922503),(1157,8412282810545212244004),(1158,4685981960860727042128),(1159,5839044627),(1160,8892253978219175354504),(1161,16912310332),(1162,572025879736918076),(1164,1026936176379338909),(1165,8389484636),(1166,68725651243067),(1167,69827176046639),(1168,74962403673991226116571284),(1169,109408386940936),(1170,58830852235300),(1171,8389361723),(1172,6912925715),(1173,468430992672219143),(1174,468430992672809039),(1175,486445941273698372),(1176,468429892825489444),(1178,8523702366),(1179,8523595835),(1181,134154848600212),(1182,108312969494662),(1184,1026940575633997924),(1185,74357461157846294518218887),(1187,9076766462650871070886),(1188,972895727079120967),(1191,69826370846779),(1192,1085481321462112396),(1193,15053047628335000698926),(1194,8892375605650314944687),(1195,981902380337037398),(1196,76473561164678446676459677),(1197,468429891281420293),(1200,73749935701164241816518726),(1201,47832446959624),(1202,108308875231240),(1205,12147925126),(1206,896315842521899142),(1207,572025879736934462),(1208,923324245609709713),(1209,923341288241266833),(1211,792713258406576263),(1213,125356473090102),(1214,9002857884217955877021),(1215,563007134804754509),(1216,130307430326404),(1218,468430991464718404),(1219,56628540227631),(1220,463901001544548359),(1221,468430992672694351),(1222,14462814868921438027822),(1223,8412683654553561759844),(1224,9335178535360469500129),(1225,1153060609606951141),(1226,5192923331761572848966107301249221),(1227,4612194982366663966773),(1229,1067410293070250052),(1230,62129319985231),(1231,126455112474729),(1232,134155117035668),(1233,73753367372096930460377261),(1234,131952670613609),(1235,9003096605238333579428),(1236,1121526065091354820),(1237,100616589467780),(1238,1108004270018969750),(1239,9187519006128649724039),(1240,1842020080779714564),(1241,262471701406067351385574752260),(1242,134154915823685),(1244,134155519844500),(1245,1153060609002479789),(1246,508966138433806372),(1247,1004389038701052044),(1248,132506252353603),(1249,5839020087),(1250,75566940623003906559590578),(1251,1324087980348203017),(1252,136903694893189),(1253,69822679760918),(1254,69826572509251),(1255,77380144848956864486310063),(1256,8080525186881019019419),(1257,1121522765952377038),(1259,9076798003793396162710),(1260,7932955736241568268438),(1261,1153054010859307153),(1262,1139543211977195665),(1263,5839020054),(1264,13503584177088541343783),(1265,139102718148804),(1266,38085074455495893286748226),(1267,139105000063164),(1268,9445872510601273213124),(1269,1153060607324987597),(1270,1099004217589399685),(1272,134154915315859),(1273,139103322169477),(1274,567505785891438668),(1275,9445854496202495418584),(1276,1139547610023608468),(1277,68723033915428),(1278,572025879736934494),(1279,9445854496203099398360),(1280,1153058409308528856),(1281,1013429776952729733),(1282,9076798002144061571207),(1283,62129185644621),(1285,136904097587335),(1286,572025879736934455),(1287,73753182904656193364926645),(1288,9076838537839242788999),(1289,9187577559523157352663),(1290,9335137996365948010660),(1291,1153045214162190431),(1292,1153045214162190543),(1293,633901773859782878968665497748),(1294,1139543212782297220),(1295,73753072026006976002859156),(1296,122604070322231),(1297,140754468946108),(1298,123709958062161),(1299,69826370822199),(1300,123709084868675),(1301,1040457421158785193),(1302,123709555343567),(1303,6979870728),(1304,69823015346224),(1305,69822679785494),(1306,69824827285557),(1307,1135039063399170237),(1308,544996034964373574),(1309,55528894382125),(1310,131956697145449),(1311,2150170653798250262905154383044652),(1312,604186074354943536044875022504),(1313,88859885128368867582066694),(1314,1040457421293019305),(1315,4612235519711314026566),(1316,99516138307731),(1317,131956831363177),(1322,73752924623204367514050724),(1323,563000534513369133),(1324,391858251249393671),(1325,119860593524880),(1326,140752589619407),(1327,1153054010859307213),(1328,508963937866604583),(1329,74357498236005668575559814),(1330,9335097462319832539309),(1331,70126220951341721758015622),(1332,490949539357368390),(1334,139103322169540),(1335,68727664771117),(1337,81917643235364),(1339,69826371084375),(1340,936844941103079560),(1341,572017629976780822),(1342,2576128491667288936085707345477676),(1343,544991085618315332),(1345,15235317908),(1346,30830043577577798159613956),(1347,262463237744553761983627837444),(1348,19949268479188366558019588),(1349,8855477612800871088297),(1350,32038674285319895036256262),(1351,572017631654699070),(1352,123159933731020),(1353,262470492037476332790507159556),(1354,130303739011220),(1355,3911128627875028762690),(1356,4686022496006420889679),(1357,69824827506767),(1359,2150185499406429583244293052882950),(1360,74357498236005668642668679),(1361,8560329705974398263431),(1362,906210496653181138926179958844),(1363,47832917008437),(1365,1071983720276615337),(1366,117661570228361),(1367,9076870068535266394247),(1369,309519165997544756919495245870),(1370,468430991934488644),(1372,1062977070778040484),(1373,15101255888),(1374,8781474434036165558417),(1375,9298172442926566744188),(1376,262470492037476332793527459884),(1377,1139548160517439667),(1378,47833453936695),(1379,38387564232378275183910974),(1380,4685981958661636546622),(1381,1035947774888738918),(1382,1328598175166021636),(1383,4685981958661636546582),(1384,2109625644049131934423140899274756),(1385,69825901322327),(1386,609138438975003871652071751702),(1387,68726724976693),(1388,37782916828106975730901013),(1389,135255031472278),(1390,15101255863),(1391,1044962122512277637),(1392,9003096601389706879145),(1393,119860593524904),(1394,88859885128367218314625047),(1395,59243416400319521383055493),(1396,68726725247029),(1397,67623992074276),(1398,247607957420766206619247853574),(1399,1819512527668027438),(1400,563000534983155748),(1401,47834259185671),(1402,468430992873914404),(1406,792729751416569992),(1407,69217755492009345446109236),(1408,1085469776657326242),(1410,9334836216703174738065),(1411,105015642783906),(1412,118478567708927282362368006),(1413,77380587606848376122130589),(1415,9334836222201068494996),(1416,1324114369768120326),(1417,6641507992001781465140),(1418,123157584470148),(1419,468425493705179204),(1420,572024230469156911),(1422,490925348289396781),(1423,14905541237437054664757),(1424,1139543211977195727),(1425,69827176136751),(1426,572019282331631663),(1427,10773348928149528936452),(1428,1116993323036344440),(1429,609139043437913678974176051366),(1430,9335097462319832473769),(1431,74357830281905344559308966),(1432,9150598490336890331256),(1433,1153054010859258001),(1434,1139543211977146513),(1435,1117016417612955768),(1436,139104395993295),(1437,1139548160853319905),(1438,9335137994716478775460),(1439,626467786025373107750727598237),(1440,9445849982155896750200),(1442,4686022496006420889647),(1445,8191210156570627391629),(1447,68726724927508),(1448,1476558855),(1449,5838635015),(1450,572025879736918069),(1452,572019281996062807),(1453,9297978738109106020405),(1454,311989605208896927041224491012),(1455,16644489269),(1456,1135007721545826428),(1457,9298240007364928577684),(1458,1040432131183337622),(1460,1153054010859258061),(1461,120407060545676),(1462,17614360195764928077432756408097587204),(1464,572019281995980887),(1465,83017289097266),(1466,83017289097269),(1467,837766848812695697),(1468,314468808947960346194156240900),(1469,1130507972356915350),(1470,596757225156310956348273868950),(1471,117661570228367),(1474,74357793388417197140197542),(1475,72543998609917910120161382),(1476,140754468757692),(1479,1044962114592628775),(1480,314473646016437503046470615084),(1481,5132071149981424160061995609325730),(1482,8191178622027722571918),(1483,1153060609606852813),(1484,262463237855265752722788368388),(1485,1153045214564835473),(1486,77380587633871627583520977),(1489,9335174031760842088664),(1490,125355600846953),(1491,140752589643992),(1492,100066833457215),(1493,1126021967331868859),(1494,1035953267077488745),(1495,1080989265834221673),(1496,1035926878462746676),(1497,824241754735673470),(1499,1080963974248079414),(1500,98414813962262),(1503,262473816140686350512724017158),(1504,51682885648391),(1505,1139547611433074913),(1506,1139545961225584760),(1510,1013431976446255249),(1511,139102717714579),(1512,77380144830941916288123055),(1513,1044961022799708293),(1514,12080971897),(1515,8523233532201361793186),(1517,69827176570927),(1518,103364630290565),(1519,1013423728363749521),(1520,7637807827212045525128),(1521,1139536614974398628),(1522,508963937866588197),(1523,860289795288826018)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715732,get4 s2715732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x254a201c0a511ad 0xb5c4f144278c12 0x122e2a589a68893 0xe62250c38d0739) (w 0x13ce2a684c3871a 0x14061c1851b0fb9 0x2f8408a83dd0239 0xe1418b43dd80fa)) (q (w 0xb0405d83a08a07 0xc9c00d8011002e 0x166e2a684bd02a6 0x16744e489810731) (w 0x14b429885690a9a 0x228c2c081528ad3 0x2d4c03c45d99326 0x2c044e7819c8bb7))) (q (q (w 0x12cc29a8583165a 0x1cc2ed45fb8902 0x27422edc225026a 0x12ec1f983e104c6) (w 0x16041c689910b3e 0x118c3c2465f8a9a 0x18b4287847b0996 0xddc4c885831602)) (q (w 0x1de432f89050972 0x1f8c34f465f8a9a 0x153401a84488ccf 0x98c25d828e8893) (w 0xe341f089910b3e 0x1762131c54d0b02 0x26c05d428f8bf6 0x173429a8a0e8d13)))) (q (q (q (w 0x11fc25989930fb2 0x112629b84488b9b 0x2604358c53713c5 0x8a405c85a10b3e) (w 0xcf61e5833c8d87 0x1b0a363c3711431 0x27ac22446c38a9a 0x2f0a224c54d173a)) (q (w 0x11fc4c9872b8a5a 0x153450d89f88e5f 0x2324279473d8796 0x1ac23a9c54d0b02) (w 0x15342d0859f0856 0x54c2cd89e88857 0xc9c16046b18a9a 0x14dc5cb80170f23))) (q (q (w 0x1ac44f18bcf032e 0x10ac39546b182a6 0x10ae1e5854d0b3e 0x1222a7c9bb0a9d) (w 0x147c54f472b842e 0x1c4c58a82468f4b 0x1e8a3d4c295053a 0x95a3d9c8930a2e)) (q (w 0x54408447c9842e 0x23644f341519232 0x133c17287ba8f97 0x16b40e984da8fb3) (w 0x183e2e2860e8fbb 0xb7c1c189b50605 0x2b941d947e18f46 0x1fb63d182df0a36))))) (q (q (q (q (w 0x1c123fbc0170581 0x1dea420c71d0492 0x2632427c48f08c6 0x118c4628605039e) (w 0x8c166484f909e 0x1752428c3050602 0x110242ac0a9014e 0x2eca42ec51b074e)) (q (w 0xcdc217486f819e 0x7d45e848878672 0x354160488b8a9e 0xb7c14e8ac49123) (w 0x16e43f186829143 0x1eca451c6e117aa 0x26c430a48a987ce 0x13ec19786049193))) (q (q (w 0x56c0f785f5117e 0xa6414f829d151a 0x29dc28a80430f5a 0x133440c888f088e) (w 0x1b9c37586f106aa 0x228c4d282df0db6 0x2b2c25e84329147 0x233e1fc83f302a6)) (q (w 0x91a451c8a30dc9 0x16ac45648d781aa 0x81c2e448d988c6 0x16a40ad85210bea) (w 0xcbc25845a98c1a 0x2792258c92f0602 0x22b445a8385140e 0x1e4c3ec88c50466)))) (q (q (q (w 0x199a46dc29d0f36 0x2b9446c46678b72 0x98a46ec41505be 0x22fa131c5b90572) (w 0x7bc45f48e58342 0x29dc1738a8d0ad6 0x133436587d9117a 0x1722475c29f0532)) (q (w 0x1a942fa87e100be 0x118c46c88dd0b56 0x15941d283cd1252 0x146454f47e18e52) (w 0x22f43dd85ad05ce 0x1e9247ac29f0532 0x10fc1d983ad0d4a 0x2a3405487708f4b))) (q (q (w 0x1eec42e82e70b52 0xa6420a85ab117a 0x22843f0485d853e 0x2b3457247e18a9a) (w 0xd41c188b50d4a 0x23f616f8415003e 0x91c258819f160d 0xe6c298853f058a)) (q (w 0x100434744b1873a 0x2942ed80730cda 0x55447e8b150962 0x231426c84d707d2) (w 0xb7c49484630646 0x1ca42b283a5079a 0x228438986b90ec2 0x1a940608a868803)))))) (q (q (q (q (q (w 0x214c3fc84d91476 0x214c43585b3126e 0x15342c484008963 0x92437d87e109da) (w 0x1d743b588a10e26 0x1b54333865e8803 0x228c20085b91672 0xe1c51d8b788bb7)) (q (w 0x43a32fc3af0f6a 0x3043f0c5d101ba 0x1e9422282e70cbe 0x1054450893511ea) (w 0x118a32fc29f0532 0x2a407347a58b56 0x24d4073c65f0002 0x285c2ee465f8f4a))) (q (q (w 0x197c3d2c9c1056a 0x12c649a84b08cbf 0x10341bb826314b5 0x12c41f389dd1642) (w 0x1e9432f82170b72 0x1a94566465f8b72 0x1fe649488d911ba 0x1fe4435c05f12b5)) (q (w 0x1fe62dc87a505be 0xc8c1f389dd0cc5 0x27741248664918b 0x1fe4462832307ce) (w 0x10042ed88a10cbe 0x2a4110465f9146 0x17d42ff85c904f2 0x1e8c3f680c50a3e)))) (q (q (q (w 0x19ba3f6c929115a 0x22843f683e713ba 0xa643b785b90f4a 0x2ce44a0476f853e) (w 0xc8c1f38a5f04c6 0x1c5412486fd0ede 0x16e42ed88a10cbe 0x100640788a30802)) (q (w 0x22f43dd82e71511 0x31417383b28bb7 0x21605480848cbf 0x1dbe16f892915a1) (w 0x10043f589c311b5 0x1fe620a876e8f4b 0xec41c28a0713e9 0x231606282e70cbe))) (q (q (w 0x1e4c46280850ff1 0x1e9420a860d0fb2 0x10043cd84010fd6 0x1fe6124870a810b) (w 0x1e9404288d98e46 0x176a042c8a30e8e 0x29c05488ab0996 0x206c5df816303e6)) (q (w 0x230c04647a584e2 0x191c03080771212 0xc41e089e705fe 0x1e9217fc6d50a9a) (w 0xbfc461c81b0386 0x1b543c98747118a 0x19f43ec8aa70e46 0x2dea17fc69f0f36))))) (q (q (q (q (w 0x21bc323816900da 0x1a7c2a680310782 0x19f417f88c51186 0x1b54391869f0fb2) (w 0x1d1c553879b0f26 0x21420087eb1146 0x1b42b188d880db 0x1b63bc88a3010a)) (q (w 0x22843c3885d01cd 0x4e41d385a8810b 0x22f4492893505ce 0x21426688eb0d96) (w 0x1cea042c4151142 0x1e9433b40e791fe 0x1a6438e86c90f0e 0xe1c060809885ff))) (q (q (w 0x4e410c80eb0ba2 0x2efc21085e904e6 0x279c052849d021e 0x1e1c20a82ff0f96) (w 0x2af440d40998d32 0x39405287cb0cee 0x1a842658155007e 0x406282e70bb6)) (q (w 0x1c743648099000a 0x136423140998d32 0x2c1c484867681d7 0x19440b480d516f6) (w 0x153417f80310782 0x1a6404c871d0d92 0x19dc55e806e821f 0x55401f80e5014a)))) (q (q (q (w 0x43c06282e70d42 0x2642ba85af0996 0x1b2438e869901d6 0x21425883e91142) (w 0x210201fcb5901ce 0xfe450803f16b2 0x139c04883651695 0x7cc455807d06d2)) (q (w 0x58c156866f09f6 0x228438a86bb1036 0xa543b984cd0fd6 0x127415688be810b) (w 0x5a406a8b7b13ce 0x21401883c10c82 0x228438a87730a9a 0x1fac036803f0d22))) (q (q (w 0x21614a88a30802 0x26606282e7111d 0x1dcc2668085158d 0x1fac03688a3007e) (w 0x25ec37e403f8802 0x217c1478b3a80db 0x8cc223408589da 0x16e404240eb911e)) (q (w 0x181425488be810b 0x56c54685f503de 0xd5444784470086 0xa642668a7705be) (w 0x133440c8491053e 0x56e420810f9592 0x2cf210cc8a10ed5 0x78440c817d0826))))))) (q (q (q (q (q (q (w 0xa9c04181e90996 0xe942408b3f03ea 0x43c3b2423382d2 0x65c3458b150466) (w 0x15941d283cd179e 0x1dac38986b90e52 0x866234868f0432 0x2b1445685ab111d)) (q (w 0xd445ae4233818e 0x22b444780a9070a 0xccc2f389c30b8e 0xa3e49482df018e) (w 0x146c45d83e70f45 0x223c40c867d017a 0x61a17fc6d505be 0xa340e04187840a))) (q (q (w 0x50c25f81f900d2 0x271a17fc2ff0cfa 0xdb431e83050bf2 0xe1422289e507de) (w 0xb7c45688b50a36 0x1b5445d867c8667 0x10dc02f8964874f 0x48c30185350b96)) (q (w 0x62c0cf8143097e 0x61c3f683e7074e 0x133c19980bd018a 0x1b5439182ff09a2) (w 0x1e6c34f87470f26 0x153416f8929051e 0x228c20d8219010a 0x22ec33b428f807e)))) (q (q (q (w 0x2f428a85ad07ce 0x1b2416f888f1032 0x2a3217fc18b0e3a 0xcce0c38aed04f2) (w 0x17407284030605 0x146c26c84450666 0x223c2d5851f0706 0xb7c51a88ad116a)) (q (w 0xa7c3f643339252 0x2dea191ca350646 0x55409185af052a 0x206422382ff0a2a) (w 0xbfe38e86c905be 0x2a3405481330f29 0x4ce16f84450ede 0xb26164805f0605))) (q (q (w 0x9e4577889d0ba2 0x16ac099851d15da 0xc8c1f482ff09b2 0xccc05e80c5030e) (w 0x24a408787870d32 0x28d420d854d05be 0x2c7445f413381ce 0xa3a17fc1ef04f2)) (q (w 0xfc10c80850266 0xb242e441339146 0xd441f789e50c72 0x223c1d98385091e) (w 0x31c2f385c7076a 0xa3e49482df045e 0x39c0ad42c991b2 0x21409982c91142))))) (q (q (q (q (w 0x292c451803f0432 0x228c01f8219010a 0x6c2099c785007f 0x21c1f3826314be) (w 0x85c2a680a50152 0x21e59c85b909da 0x19c402d837d14f1 0x2c2c398808701ca)) (q (w 0x21e2dc854d0d7e 0x12e456583f304c5 0x21c05e8b7b1322 0x2c2c59c8163054e) (w 0x85c35f854d0b72 0x7bc4a78a7c810f 0x141415884f506da 0x38c0e183e90436))) (q (q (w 0x29c054806f02c2 0x1dfc1aa86bf014a 0x1cc43bd8693010e 0x228c3af8a350e2e) (w 0x1be01f876d0266 0x1cc072805d01e9 0x21c3bf835500de 0x1c5c398877b0d26)) (q (w 0x4cc451875f146a 0x19c2037c03f0eda 0x1a4c04380a505f2 0x1d7c0998a350e2e) (w 0x22ea07ac03f1146 0x19c40b0890907ce 0x196406a80f500e6 0x1bc13880310782)))) (q (q (q (w 0x1dfc1aa86bf0a9a 0x1cc43bd8693010e 0x228c3af8a350e2e 0xc601f876d0266) (w 0x239c3b8807316f1 0xc406280c101ba 0x1dec34980870efe 0x4cc51a87170e62)) (q (w 0xfc451875f0eda 0x16e43f186928063 0x1f2c29b891880df 0x1a4c14580b700e7) (w 0x92438b406f80de 0x1bc37f4087818e 0xc601f875f0062 0x139c1ad83f90819))) (q (q (w 0xa9c03e81f303d2 0x1be042887702c6 0x139c32c80cf17bd 0x58c15381e900c2) (w 0x1f40f98a790056 0x19c40378243160a 0x21435f80a501c6 0x7a41b984e68057)) (q (w 0xa9c03e81f314f2 0x242432c406f82c6 0xf04060cbdd033a 0x1bc091881b0b06) (w 0xac072867100b6 0x233a015c0850d7e 0x1bc45d818302fa 0x1be04286bf0316)))))) (q (q (q (q (q (w 0x48c40d85830181 0x2f43f7867100de 0x1a4c38b86bf0056 0xc43af88a3146a) (w 0x8b2015c03f0266 0xa2c05b87171772 0x51c04386930492 0xc4099802b0dfe)) (q (w 0xae01f88a30a9a 0x2145254031901e 0xfc3af802b0062 0x21b4229402b9146) (w 0x124015403188a2 0xa7417e85c280df 0x9243f187130ed6 0xac2b2806f0d1e))) (q (q (w 0xa7415740878dc2 0x3d62b282548183 0x1a0a091c9ab16c9 0x1a0a099c5650dd2) (w 0x4cc037415b816e 0x235a099c06f02b6 0x6542a7416182e6 0x199c03741638332)) (q (w 0x138c2ea4183810e 0x82c2d580510bfa 0x9bc072849700be 0x612028c0c706aa) (w 0xdc422a8aad044e 0x153c4458b0109c2 0x26ec0b1811908f6 0x299c355420b8b72)))) (q (q (q (w 0x114a10cc015025e 0x13842cf8b890a5a 0x864105c54f0416 0x60c0b181190182) (w 0xe9423d85b91376 0x1bc043802b0a9a 0xa2c34f41838266 0x86c039869e8437)) (q (w 0x136a10dc18300de 0x28c42ff865303de 0x57c13885f50bfa 0x82424781cf143e) (w 0x29ec1f580470402 0x201c562823b046e 0x31c10d80c1053a 0x1bc015843b0a9a))) (q (q (w 0x924343421b8266 0x1a1a12ac28b0487 0x86c12a824900e6 0x1ce0c1813300de) (w 0x1a6434a80510d3d 0x10ec11783b50d22 0x1cc05280b70486 0x4cc037802b0306)) (q (w 0x46447b820a80a3 0x2e9402489bb02c6 0x15341d28a3d0b72 0x14422e80870056) (w 0x168c216822c80a3 0x21e16a843680e7 0x4ce037828b0d05 0x48a043c14d010d))))) (q (q (q (q (w 0xb020b1c6d9041a 0x20744d5887b1286 0x8340ce8583054a 0x153436c81630abe) (w 0x53401580510832 0x3d409989210296 0x14403785650a9a 0x3d6351806f02b6)) (q (w 0x22dc2d281dd0309 0x1a7a08cc119033a 0x11dc14581338182 0xaf20adc28b0d0e) (w 0x14cc108820f0232 0x11b40ad80728233 0x4642a683a50492 0x2cb403781471456))) (q (q (w 0x106407a847715be 0x4ca039c02b00a2 0x2dc124868708ee 0x14407a806f00e6) (w 0x30436a406f8056 0x11dc1d2806f0432 0xae015805101ea 0x1bac028c7b30de1)) (q (w 0x1ce2db86ec80df 0x1bb207ac5690ae5 0x1b842dc802b067a 0x1bb42b48bc48233) (w 0x46424380730056 0x1bc2039c6e10056 0x1b0c02441199752 0x1cc2db83cb069a)))) (q (q (q (w 0x1b0c39940738dc2 0xac03986ec8267 0x17fc139821e80e7 0x57c54285f50272) (w 0x32411b80cb1476 0x1b9a065c2031016 0x22120adc719049a 0xee20b1c48d0926)) (q (w 0x231a0c1c38b078a 0x14a41dc41dd89be 0x1c6424a87508417 0x28e210cc75107ee) (w 0x1d8210dc491091e 0x2acc2c842198432 0x95624e88848487 0x1f0a131c3f30811))) (q (q (w 0x114a137c98b068e 0xac34642a5848a 0x102c1e282b90593 0xbf602b824685f3) (w 0x1fa2191c02b0d69 0xe2c1e289f30176 0x116c0958bd68667 0xaf4536433d8832)) (q (w 0x5c00d8327069b 0x103a1d3c3791406 0x148c3dc440187ea 0x82e291820a8807) (w 0x2ad2207c52d11d1 0xb9c432446d88ce 0x4dc21042e782b2 0x9f413a8a7c826f)))))))) (q (q (q (q (q (q (q (w 0x106423a84508843 0x54c1cc44918aae 0x155405b89b8892f 0xafc16083b88953) (w 0x134614e86468963 0x10d217cc3f305f1 0x95421944db88ea 0x89411081310a32)) (q (w 0xac37c44e384f6 0x13d62dd89fe89cf 0x18fa294c47d0dad 0x12cc245453388fa) (w 0x3c00c863e8917 0x54531454f802a 0xeb22d4c12f0256 0x2c5a2edc38507a2))) (q (q (w 0xcd454b45e78662 0xede1db83ec8bd3 0x2ae22fcc29d14f5 0x261231ec12f0252) (w 0x12f421b46679316 0x152c25984368d57 0x1782374c12f0252 0xd5c17b47318696)) (q (w 0x4bc09488888ef7 0x195a3cac431098e 0x5400787a5849a 0x251c32b47b98032) (w 0x3c0968019053a 0x1f0e14a812b002a 0x4bc094818d0f29 0x1a9c4b5822c831b)))) (q (q (q (w 0x11d459588948f2b 0x13b45c247eb8aae 0x155c0c9812f0256 0x5400780190a66) (w 0x196450687a4825f 0x3c00c86a3025e 0x14ce36886d5002a 0x4b4138827b0f29)) (q (w 0x1ac23cac129002a 0x2f0c243875314ba 0xf2c2db855b0496 0x1cf4114842a890f) (w 0x4ce1e585b70266 0x1ad4114c8a90815 0x1964241882f0daa 0x540078019025e))) (q (q (w 0x1ae429983cb0b6e 0x1fb622484108f4b 0x1fb43d2848704a1 0x16dc09784ed0266) (w 0x4be35c83cb0a66 0x2eba099c4d10cad 0x720c6c45d031a 0x121e0078019002a)) (q (w 0x18fa268c64307d9 0x12a435c45338492 0x20cc51847a5890e 0x1b543f7c577053a) (w 0x9c42a782490cae 0x1b442aa80b7045a 0x121c3d286b50056 0x4bc3a08129025a))))) (q (q (q (q (w 0x4a600a8019001e 0x5432b8a350da9 0x2f02243c00f0032 0xf942e8838507d2) (w 0x153e31480a9014e 0x634351810f170d 0x121c11781930aa2 0x15dc45386bb09da)) (q (w 0x1b4413d86af0daa 0x1d0409486ad0056 0x5400c800f025e 0x6361e287ec821f) (w 0x1962243c0c30f6d 0x1f0c12b810b12de 0x195c06c8561048e 0x9ec45387ef0d76))) (q (q (w 0x1954095812d0aee 0x1ab427686d5021e 0x64007812f0252 0xde455d410b802a) (w 0x19a44768bdf064e 0xaa451980bd0d02 0x1ae40cc81930cae 0x1ab436a810f0caa)) (q (w 0x3c08586d10252 0xfdc24a80150032 0x3c08786550d72 0x22ea085c0150032) (w 0x42c1a6410f81b2 0x19644b786468253 0xafc1e283b90aba 0x4a4322810b0582)))) (q (q (q (w 0xc7c1928a9107ee 0x4ca094c10b0636 0xfdc548412b8ac2 0xa7432b80d90786) (w 0xc7c15f83250c8e 0x4ac08582c10636 0xdac1db41298252 0x78c274412b86da)) (q (w 0xe7a096c45708a2 0x1b144a0412f878e 0x6661e283988267 0x2baa0f1c5470731) (w 0x4d617a827f026a 0x2a4412bc3cb03c5 0xc6c18f82bd0582 0x2212193c10b064a))) (q (q (w 0x146409888a70266 0x4ce13d8221044a 0x4ca1a6c4cd1031 0xaf416183a1014a) (w 0x255c01586450582 0xc9418d831f0252 0x4ce19387410216 0xb0415e896b0741)) (q (w 0x4ce09986ad0216 0xdb41b5850314b1 0x116c26584f702be 0xacc31a82c30cb2) (w 0x15543568523057e 0x11c42a88641093e 0xc9c3a0802b0c8a 0xc6c18f812912ae)))))) (q (q (q (q (q (w 0x5560aa810b064a 0xb7c494886b11c5 0x180c30485f702aa 0x80c55382390396) (w 0x4d41598635018e 0x1544320849f15ae 0x11c409985550d5a 0x4a44ab802b0c8a)) (q (w 0x42c192831b063e 0x197a0aac3270e82 0xb1c3b7817b113e 0x24bc231841510d6) (w 0x57e24f8ad705be 0x116c228816b0911 0xe1444f83ac873f 0x17842bc88848913))) (q (q (w 0x13e41b6836b03da 0x19641cf84cb09ee 0x2b5c0aa865702be 0x1ab4320849f026a) (w 0x4cc29185550aa2 0xacc31a82c309da 0xac3228471057e 0xc6c18f812912ae)) (q (w 0xc9c3a0810b064a 0x4d61f88a048267 0x6a0aac5170761 0x1064175854107be) (w 0x10d42398a3682bf 0xb540a680871242 0x10da193c4190492 0x9aa1cfc22710d2)))) (q (q (q (w 0x268224aca49071e 0x134c3e245038aaa 0x29c2e446698c32 0xdcc1bc89048b93) (w 0xf2c39e87328d03 0xcec4ca85728d5f 0xe6c1d185310a6e 0x1dba1d1c54d073a)) (q (w 0x1e7a35ac05f00ba 0xbac0ee46c5909a 0x1b1636286f083bb 0xd7604a835d0119) (w 0x2042399c4b5085d 0x1a0433e473d84f6 0xf2c205841107e6 0x2044391476f8ed6))) (q (q (w 0x16dc3d0827b049a 0x191a3d2c1310ed6 0x4ba3e1c0d101ae 0x4be1c580370066) (w 0x1bc43cf87a50edd 0x51c37846c58d8a 0x15041ed89048edf 0x1adc21482cf05da)) (q (w 0x15441c58399140a 0xf143b544298ac2 0x1c8c32384290d6f 0x88c10080330faa) (w 0x10a609880a50e16 0x1dbc21480af0d3d 0xd841b283ba8853 0x10a42a887da8edf))))) (q (q (q (q (w 0xbac44b44298d6e 0x148c3e347a58aba 0x1dac1c5839d0716 0x1e145d68af48f8f) (w 0xdc3e187c68fb7 0x1f6c3bc47c78d6e 0x1cb41fb876a8fb7 0xb1409886d50fb6)) (q (w 0x10a43e38397006e 0xde01b87c30d8a 0x10a6052827b0449 0x4c4214822b0e15) (w 0x1e823e1c0370736 0xdc1c587c313c6 0x106438740378d6e 0xf4416d89f48d6f))) (q (q (w 0x14041d787c38762 0x14062aa869f016e 0x204438581470ef2 0x1e8409883350b1a) (w 0x163637880c70056 0x1c2c28a81471215 0x1f1e09888110b22 0x51c3bc89310a01)) (q (w 0x16343e3827b0e16 0x31c01587a10262 0x51c38545018de2 0x4c44708ae90ef2) (w 0xbec00489628b1b 0x2b14064823b008e 0x2616582ab018e 0x2bcc14d85e51621)))) (q (q (q (w 0x147428d82370472 0x1e4c3ed84230876 0xb6c56042fb8ef2 0x164c1d885790f62) (w 0x12ac17d80091092 0x85c0a38779095a 0x31c09887470f26 0x1bc4280858d124e)) (q (w 0xdc3ad802b0f42 0x1c2c0a387490d8a 0x1d6c01587a10e7a 0x1bc409886c5006e) (w 0x3743e187b48013 0x9ec1128af105f7 0x1e8409886f10ff2 0x12ac28f875b0056))) (q (q (w 0xdc3ad802b0f42 0x108e00487230d8a 0x2bc419a851f05f5 0x51c385827b044a) (w 0x4c421187790de2 0xdc3ad802b0f42 0x92437842fb8d8a 0xbec442870b0847)) (q (w 0x1d6c01587a10a32 0x2439186c5006e 0x24211872285f7 0x4c417d89fb0e16) (w 0xdc3ad802b0f42 0x1ef408440098d8a 0xcac16640378206 0x108e24287ec85f7))))))) (q (q (q (q (q (q (w 0x275a280c5b7105e 0x106426d458d87e2 0xfec0a944db8a8a 0x1b1616a8ae68bcb) (w 0xffc1ee81d70fa1 0x68411241d780ee 0xb3c1cd43dd8346 0x1ec624186d687ff)) (q (w 0x1ed61bc8373107d 0x130a3dec5290dfd 0x1b2c37f44c38a8e 0x1f1e4a884ea8f87) (w 0x1cb406b80d10961 0x2ee00580ba81a3 0x1cb61b88377107d 0x14020c6c5b70319))) (q (q (w 0x106c37d87090792 0x285c3d945018dae 0x2f0c24287050892 0x140437c83cb0ad2) (w 0x16dc385841b0dae 0x102a280c6fb0e12 0x8a4382456987ce 0x1c2c37c83cb0e5e)) (q (w 0x1bf437d87090b6e 0x1ec42b942298a02 0x8a42ac83c90fae 0x1bec2db85010dfa) (w 0xfdc20542298e12 0xf2429489f68a03 0x8a437f80490df2 0x1c243eb86fb0b6e)))) (q (q (q (w 0x10441f887b48453 0x121436b45298816 0x22fc0d089bc8ae7 0x117c49741a18946) (w 0x132c3e244a3893e 0x40607781008e5f 0xe7224bc551092d 0x1ab424b858d0136)) (q (w 0x154436b8aa315be 0x23442ae84190f4a 0x11741c583c51762 0xef41ed85408f63) (w 0xe2c1ce809b013e 0xef620c855d0aa2 0x237a0eec55d03b9 0x1bea1edc153096a))) (q (q (w 0xd458947b18f62 0x125c2c68135073a 0x15742a8838b0f4a 0x15841e147d7878a) (w 0x1742e547db81b2 0xe2c1dc47f980be 0x2142403c559078e 0x7b430186118c22)) (q (w 0x1bd4493817b0f82 0x129c1e783690e02 0x5ee24f8467094a 0x7b619083f113a5) (w 0x1c1c1e588050985 0x1bec233836902f6 0x13340bb87cc82f7 0x5ec16e861b0e16))))) (q (q (q (q (w 0x1c0437a84a7094a 0x2434385417b879e 0x5ee232817b06d2 0x7b437c87390601) (w 0x130c162843b06d2 0xdfc0f6c4670796 0xc74190817b0e0e 0xc841bf417b89da)) (q (w 0x7b427687c1863a 0xc5c0f785f283db 0x25fc4ce84fd0052 0x105424f89bd125e) (w 0xda438086f50dfa 0x14a227ec465079e 0x11b437c83c50b7a 0xe042c48369058a))) (q (q (w 0x7b418e84ed0642 0x8c02e860e8a53 0x11b42f3830510a2 0xf1437c87391252) (w 0x106c2a885290732 0xe341b486f509fa 0x7b438384650876 0xc74190837f02f6)) (q (w 0x13340c8402389da 0x1fcc04e833282f7 0x241c2d1419189ce 0x1fcc3f4819101f6) (w 0x1c2c26687c1078a 0x1604276838d06d2 0x153438384e708ca 0x8e01187090452)))) (q (q (q (w 0x2a3207dc92b1311 0x11cc0ee4191808e 0x7b63ee85b083bb 0x1bf2199c2f1077d) (w 0x1b5c241847d0f86 0x201c16c882f0e0a 0x20ba1dfc82f0ae6 0x27f411444658ae6)) (q (w 0xf9c23287050f7a 0x17021dfc82f077e 0x8a42c483bf07ee 0xb5c04d831a88cb) (w 0xe641c589c9082e 0x1f5c2328a0b0c42 0x17042a3838b0d4e 0x11961148589077e))) (q (q (w 0x1b5c126871b0de5 0x11943a282290aee 0x11942dd86fa88cb 0x2d41ca43bf877e) (w 0x188404d82be872b 0xcca232c8071416 0xfdc37d446d81ae 0xb64512830089fb)) (q (w 0xe741cd820b058a 0x1c1c3d8838b0df6 0x2aea105c4fd077e 0xc7437d86630f6a) (w 0x2ee00980ba89fb 0x14a61f883f5107d 0xc0416c80d70775 0xb1455d83690ae7)))))) (q (q (q (q (q (w 0xe5450285230732 0x13f437d85290d0a 0xefc38387b10416 0x5ac0c2420b8716) (w 0xbdc01783bf88f6 0x24c03b807f0d5a 0x24ea27ec1ff012a 0x1dc0484529859e)) (q (w 0x82c1e286fa8be7 0x183e2a889ec8417 0xf1c4e48465082d 0x79427446218716) (w 0x172605485c88e8b 0x2f9a137c34504dd 0x2a5a0d7c25f035e 0x122640f83458912))) (q (q (w 0x2b923d8c43b109d 0x1ef61d983ad0a36 0x175a3e0c02b0e85 0x79412345d7848a) (w 0x157c0b7811f0f87 0xd840698822823f 0x4c3878453048e 0x8341c7854104d2)) (q (w 0x4e2a9855f0832 0x9ac00980b10bad 0x154c20c855f071e 0x9ae058822c8027) (w 0x6740a58431037a 0x154c106841902de 0x1d122ebc0130032 0x6741158431096e)))) (q (q (q (w 0x83404d811f048e 0xd8400980190aa6 0x10642eb84530e1e 0x6f411645d78abe) (w 0x1f5e2a9814b0862 0x1f5c0ce80cf023d 0x106400c80130bae 0x154c4d14013841a)) (q (w 0x54c39980168baf 0x91c1348541071a 0x834227882300aa 0x25542eb819d0aa6) (w 0x137c2af85a90832 0x10d443382bc889f 0x534522863e8e67 0x113c22b81730e66))) (q (q (w 0x16a420c85530026 0x534399444f8abe 0x114c2288173057e 0x16a400985530832) (w 0x4cc32847d78abe 0x1ccc3f9c14d0fbb 0x47c44d48058aa6 0x20140b9870f00aa)) (q (w 0x16a4009820d0832 0x1f5c22787d70abe 0x1ccc0a38762889f 0x1c3e2a984190026) (w 0x4c387800f0a65 0x157c178877c8027 0x106422780130a67 0x113e08586c88027))))) (q (q (q (q (w 0xc7413484bd0b0d 0x11cc23b86ea8d93 0xe44410470f8026 0x4416986aa8e67) (w 0xe2355c553029a 0x28dc21b40398166 0x2ce2a982270516 0x1d8e07883f3022d)) (q (w 0x91c02a80cf057d 0x8340a6814b160e 0x2cc07b811a8efb 0xd8c06782bf05aa) (w 0x15441183190642 0x654153824704da 0x11342af820d0832 0x2ce0098473089e))) (q (q (w 0x11dc05988470d05 0x2ce0098473089e 0x834341877d12f9 0x113c22684770aa6) (w 0x2cc2af801308e6 0x1b243be84368167 0x29244ec815f059e 0x150430782bf01a6)) (q (w 0x2cc178838b12da 0x83420c855f089a 0x4c239844f0aa6 0x14a41fe801a8167) (w 0x34c52483c307be 0x8341c585410166 0x3de2a9855f0832 0x1d12094c1290ca1)))) (q (q (q (w 0xf0c22d89d906ca 0x57e2af80db02e6 0x3da136c0b90c1d 0x57c13681290162) (w 0x11cc10684190716 0x8b207bc0b30026 0x4a62a9814b0512 0x67419e816f0f85)) (q (w 0x11cc227820d0abe 0x161a0afc0b30026 0x12541ef815f0252 0x21ec058820d1492) (w 0x33c20c855f0aa6 0x161c19084e88163 0xaf40b9845b02df 0xa1c0de839f010e))) (q (q (w 0x62c0c7814b045a 0x154c10684190abe 0x2cc0098473089e 0xc9c09141bd8162) (w 0x11dc0ce8587063a 0x10641068541089e 0x11d423985530abe 0x35418f41238026)) (q (w 0x13a41168247029a 0x48c0ca826504d2 0x4c239844f08b6 0x8342a080b10166) (w 0x48e2a9855f0832 0xcf413287f30459 0x6f4091844b02e6 0x2c4059801308e6))))))))) (q (q (q (q (q (q (q (q (w 0x157c20c820d0a82 0x54c1d041238aa6 0x4a419e819d09ca 0x113c09185810b06) (w 0x1504059801308e6 0x154c2af8419041a 0xf344df840c8247 0x28dc09383390736)) (q (w 0x1fda094c2930b7a 0x10dc09486ab17c6 0x54c2278553044e 0x5344484129871a) (w 0x6742728129045a 0x10642af833d02be 0x113c23a8553041a 0x3dc059801308e6))) (q (q (w 0x1a0a094c1230162 0x6f62a9822d0502 0x6f20b0c55f02c1 0x5841608477029a) (w 0x113c09180b1041a 0x2952091c01308e6 0x48a0dec5530296 0x11cc2278129160e)) (q (w 0x106416781bd0026 0x6560ca84e88247 0x116c0ca80d502bd 0x48c05c831b02e6) (w 0x4c239844f0abe 0x6f418c80b10166 0x1bba091c419059e 0x1b7a0afc6f10f9a)))) (q (q (q (w 0xa54376815f0056 0x5cc22d84cb08ee 0x3dc05984190abe 0x8340b0801308ea) (w 0x12fc14181288167 0x5340438327045a 0x48c05987dd0172 0x11cc2a9820d0832)) (q (w 0x4e058801308ea 0x21e2a88153085d 0x13c41a883d11005 0xac42d885af0392) (w 0x221419a85891226 0x2c613d87fb0aee 0x164455283351001 0x164c1e885770ff6))) (q (q (w 0x1f343d383510aee 0x9ec2aa86a68167 0x27843dd40f78f2a 0x15444e241238d42) (w 0x18641b683b68253 0xac40d28590829b 0xb2c180415f84fa 0x186c1aa8349095e)) (q (w 0xcbc5344195891e 0x172a0d2c5e7103e 0x17840ca8349007a 0xecc1d68385070e) (w 0x180c53e864b0f8a 0x1f1201ec6070c12 0x217a0cac7a703a6 0x1ba4227410b8216))))) (q (q (q (q (w 0x8362a18ba2837b 0xfa113c47715bd 0x2dc1ca403f8876 0x9b62db842a84d3) (w 0x1aba09ac3910269 0x15844a342838b6e 0x42e08585fa850f 0xe9a144c5450b99)) (q (w 0x2d4362429386e6 0x3462ae80d0854f 0x109a193c4670699 0x14b45c9432f891e) (w 0xd3620c87ea867b 0x1c420a8c0b702a1 0x1e0a1c3c75b1462 0x6d4084439588d2))) (q (q (w 0xda0dac863006e 0xda1cfc127152a 0xfcc206407180e2 0xf7e24e88b0874f) (w 0x1e62213c4690d25 0x443ee442b88e2 0x112e07880ed086f 0x4863c681210a41)) (q (w 0x194c18b83e903d9 0xf9440f41ed8f9e 0x1136300862f1566 0x116e2bc83d10b25) (w 0x8da24ac5bb1665 0x168212dc25b04b2 0xdc42de44e58b72 0x27c2278ca5d0812)))) (q (q (q (w 0xde45654529815e 0x172e3a986b08b43 0x1efc2e58b350fd9 0xf2c52e82510ab6) (w 0x229414945cb8b6e 0xa4c55d45cd8822 0x1d3c476802b0e9e 0x158438b42938056)) (q (w 0x16861b985a08bf7 0x1e0230cc3f713b9 0xf142e685b70526 0x1840b281848527) (w 0xa142e5842d16ee 0x9b443b87530b3a 0x2d42c084f3064a 0x14a41d185a10892))) (q (q (w 0xf2c20887e3166a 0x1d3c01587810b6e 0x19c435f854d0526 0xa161a5869684db) (w 0xa4e1a483470f89 0x14f41098ae10339 0xfe01f869c868f 0x111a1a4c02b0ddd)) (q (w 0xc0a1d1c1cb03a6 0x1c8217dc30505f6 0xb640bd444795ba 0x119c51980bd0776) (w 0x1022279c709053a 0x1b44068858d1406 0x80c279878316e6 0x1c241fb83c90ab2)))))) (q (q (q (q (q (w 0x1c843d0829d049e 0x284a279c6ef049a 0x13cc33d4581890a 0x1bbc2a385810f32) (w 0x93c51a870889e7 0x93439084f30eb2 0x24ba279c7a10dde 0xcfc264459d88c2)) (q (w 0x17dc3de41bf837e 0x69411984d70c3a 0x139c38486f50e02 0xb7c2208385074a) (w 0xc1219fc4690a36 0x193c30287f903d6 0x1c2a0f5c4dd0c9a 0xbdc44c433f867e))) (q (q (w 0x26c405580e485ef 0x69448781ed0bbe 0xc1a055c6f50e02 0x1c6a0f6c2c70d9e) (w 0xb5a264c4cb0aee 0x15402986ff112a 0x1ed43b180230986 0x2c1e5840906f2)) (q (w 0x12843da402380ee 0x151c011840904d2 0xf9c3e940238796 0x198c342870b0046) (w 0x8e11486f30df6 0x8a029c2d10735 0x15a43e9402390fa 0xf2c12686f30e16)))) (q (q (q (w 0x8c38285bb0452 0x11941ce40238dae 0x8c37d42298716 0x11962fa87bc8047) (w 0x91a261c551134d 0x1b5c23d816b0b4a 0xa5426583b3017a 0x157c3d387c5050a)) (q (w 0x15a61f580490e12 0x20fc45881811019 0x5dc30d83290956 0x16bc0cf86fd07ce) (w 0x6741a387c514ee 0x169459784cb09be 0x14e4295853d0426 0x157c37a87010d4e))) (q (q (w 0x5ac23d85690aee 0x299a109c0490e12 0x132c2d7829502c2 0x11ec1d2855f08a6) (w 0xcc4212434782d6 0x12ac00f858f0276 0x29f406786ad0bde 0xa7c12381610c06)) (q (w 0x1bd438082950532 0x10962bb87030abe 0xefc02d88d10155 0x15a421d801f0282) (w 0x8c38380490e12 0x2a4a00fc70503f6 0xec46881a510d6 0x8c38386f50e02))))) (q (q (q (q (w 0xb6437e80490e12 0x1c401684fc8157 0x1cb435683a1003e 0x1a1440a862704d2) (w 0x1fc416c890f0156 0x104c21285af0996 0x11ec1a385350a76 0xfa41f3821302d6)) (q (w 0x15a437e87031076 0x1c242bb843b0e0a 0x146c441401f8092 0x16bc14a8425048e) (w 0x1c9c22982d90996 0x1c0c41d801f0a4e 0x15dc2af843b0dfa 0x1c240b5847b0ad2))) (q (q (w 0x7e38282130092 0x15dc00f8419068d 0x1c1410980490e12 0x1c60348874803f) (w 0x7e37d801f0dad 0x79c16c81a50911 0x189c5ee86ad01aa 0x127c138880d0cc6)) (q (w 0x11c437a8701114e 0x15dc011870706aa 0x29dc3c485e08157 0x2bfc26581c3034a) (w 0x2ac37e8aab1516 0x1bd4380816b1062 0xd5423884ed0aee 0x1c2c00f80490e12)))) (q (q (q (w 0x7e36b80230e0e 0x1c2c00f820b0df1 0x2ae1be8408803f 0x69453e8a9714dd) (w 0xfac14f8bb10e72 0x1e243e28a770b5e 0x15dc37c86f50e02 0x1c1c10584e70e12)) (q (w 0x1e8a0a0c01f0046 0x79e0118707067e 0x84e2108a970ff5 0x6940f3824787d2) (w 0x1bd43808bb10e72 0x8c38384e70e12 0x135c26c820b0df2 0x1c2c0a0801f0dfe))) (q (q (w 0x2d4200fc02304a6 0x23bc2c840238186 0x159a0a0c36d094a 0x11bc3a641e786c6) (w 0x94e198883c8417 0x9a620c84730bad 0x15fc10482a104b9 0xcfe2dc84068543)) (q (w 0x19041c682610145 0x1f403b8941033a 0x28e35d811500fe 0x25040c082650339) (w 0x1aec03f811300fa 0x1902089c06b00d2 0x2502130c62701aa 0x263a132c3f307f2))))))) (q (q (q (q (q (q (w 0x1d721a3c74d01ae 0x44c08d836384ca 0x19403580690146 0x2502051c0fd01fe) (w 0x1dd2089c3fd07f6 0x46e01589dd0506 0xdcc4a082d70a05 0x190405083a0877f)) (q (w 0xefc049804b05ae 0x1d7408d82910aaa 0x3fc032806b00d2 0x1f41b18117068e) (w 0x2c1c0d7825f0552 0x1a435d80fd0146 0xd9a050c06500d6 0x79402c808b8116))) (q (q (w 0x5c08e82ed03be 0x41432080f101ae 0x1f405080650782 0x76a051c06b0226) (w 0x12c3ae80fd86e6 0x1f41e08641002e 0x3c403580650142 0x22e027808a8097)) (q (w 0x22c02c83570125 0x4740ef81e503b2 0x190407880170096 0x19403583c1020a) (w 0x7a2025c07d0142 0x4340eb8089009a 0x28c082807d0222 0x21fc4a0836504ca)))) (q (q (q (w 0x12e025806b0142 0x19402583c10c81 0x1a435d88b30142 0x28cc38a404b8142) (w 0x45405e82610ef2 0x1dc05b801f01f2 0x19402580af0c82 0xd8c5ba8116809b)) (q (w 0x2dc00f80f900d6 0x12c057864100ee 0x2c1c38a829500ca 0x12e03486bb009a) (w 0x3b402580af0205 0xdec25c8340809b 0x22615a873e80b3 0x1f72045c3330fb9))) (q (q (w 0x2052050c0b5015e 0x71c0ea40a387e6 0xa8c0e684d902ae 0x3e648181d4815f) (w 0x2db207fc2771239 0x80c3db82390396 0x4460158798821b 0x36e06d80d30fb9)) (q (w 0x22c4089c1a90449 0xac3a7411584fe 0x476015874a8237 0x22120d7c02b0e99) (w 0x127439181c78aee 0x1c842a281430862 0x7c23a8419165a 0xb3c26341cb849e))))) (q (q (q (q (w 0x10642a284db0862 0x29cc1ce41d588ea 0x9ec0988545071a 0x75e390824f003e) (w 0x15dc0eb8255010d 0x1c8c127801f0e42 0x5d4229889506c2 0x75e20c855708ea)) (q (w 0xef45e7859b010d 0x1243888aa30266 0x2254229836103ae 0x11d420c855702ea) (w 0x5d6113871d049e 0x105c099809f0a81 0x1243888aa30716 0x5d421881d50b2e))) (q (q (w 0x10642a28557044e 0x72c1278a0108ea 0x16ec389409f8e3a 0x27e36c8a01013e) (w 0x27e04f83cb0e25 0x5d624e81c70011 0x71e23a841917a5 0x15142ab887b0fba)) (q (w 0x131c52041cb8832 0x8541c986b283af 0x11d420c8533127a 0x76e1e486e083b3) (w 0x26a40dc812f029d 0x75a097c4db0026 0x44399889b0316 0x904122889505d6)))) (q (q (q (w 0x11d420c85450aae 0xb4c15280db0026 0x11d420c855701b6 0x16342e041df825e) (w 0x280411f81530e66 0x114c0ef812f0a8a 0x11d42ab845105d6 0x103a0f2c1db0832)) (q (w 0x29040ec818b1136 0x11d420c85450862 0x62c44d41d98026 0x1b842db81d7025a) (w 0x28043b781d90676 0x4bc0ef81e503b6 0x11d420c85450aae 0x72a097c09f0026))) (q (q (w 0x63c44d816f135e 0x16dc0eb816f8316 0x4c23a84190a8a 0x1242e041d99402) (w 0xcec0ec41db8e96 0x7640b78a4083b3 0x10642a281db0b6e 0x5be00984751402)) (q (w 0x26a40dc81c7029d 0x1d2a0a7c4db0026 0x72a024c0490b6e 0xc840eb818f0b0e) (w 0x11440b988230632 0x1240a7816f08a6 0x10642a285571402 0x1b820a7c01308ea)))))) (q (q (q (q (q (w 0x53e0a7816f8796 0x53a0b9c4f30ed1 0x1b82097c09f025e 0x1514097816f09ea) (w 0x4ca04fc09f049a 0xc22097cbdd0782 0x2d4c5df414f8796 0x1c8c5aa872082df)) (q (w 0x7c2a389f70b6e 0x1c740a78309049e 0x27c23e824d0e2a 0x63e1bc8410829f) (w 0x18220dcc14f0db1 0x245437841c784fa 0x27c0a786e304f6 0x72c125801e8397))) (q (q (w 0x63436f41b98372 0x27c0dc84f300e6 0x27e0a786eb029e 0x204a045c0db0115) (w 0x27c37041b9893e 0x934370409f829e 0x16ec3df414f8e26 0x53c2ab809f08f2)) (q (w 0x72e4238108813f 0x75e41d82db0079 0x76626f82eb08a9 0x27da0edc8b70c8d) (w 0x7a0efc5430b6e 0x84413541e5849e 0xb601681da842b 0x11f45e188290f41)))) (q (q (q (w 0x1dac2ab80a50de2 0x27c425801f0406 0x29e41fc84e883b7 0x19f4113c6810812) (w 0x11f401680c715aa 0x105c3ad809f0aae 0xe341c7853b0706 0xf2c27a81db073a)) (q (w 0xb637885470ed6 0x151c1c583c70731 0x11f43df876a83b7 0x78a11cc5570de2) (w 0x89c22941e3805a 0x19f4030816d08fa 0xe6c05a82c10de2 0x14ec1c7838d0d3e))) (q (q (w 0x1b542ab84f503c6 0xb63b5802d0a8e 0xb601685710471 0x32a0f1c0530021) (w 0x2d409940cb838a 0x89e2368417179e 0x8e614e870d0771 0x94211fc4cb0e35)) (q (w 0x16dc1418a010d86 0xf2c27a809f045e 0x1343ee42418a8e 0x92e0088790848b) (w 0x9561cd822b09b5 0x62c1ce822b03a9 0x15c0a9834d071a 0x116420c880505de))))) (q (q (q (q (w 0x9542a484f5089e 0x10220eac47503be 0x4b4248817106b6 0x106423a880503aa) (w 0x13d422784590aae 0x114a0b8c549111a 0x15bc0968057047e 0x1044016809f0aae)) (q (w 0x14ec16b8319066e 0x13d405b839d0736 0xb42bb81710a92 0x2234127824102e6) (w 0x7c12786830016 0x11442b7840a80af 0x155c1ab835906b6 0xe34029824b145a))) (q (q (w 0x1f7435e80b90a76 0x152427a845900ae 0x10da029c01f111a 0x100402bc01b002e) (w 0xe0205cc18f114a 0x2c225810300ca 0x4b62be83b68017 0x14c00f83cb1119)) (q (w 0x5c600b824a80a7 0x85c01083cb0e95 0x942010c3c700a6 0x27c11789f708fa) (w 0x842a18053042e 0xe2c113868e831f 0x63c2db80490eca 0x841068053042e)))) (q (q (q (w 0x1261fd8a908043 0xd41f0809d0579 0x113c310409d8732 0x63e1fb854709ea) (w 0x7561c583c71391 0x8a20c7c3c9031d 0x151c1e381d51442 0x1ae40168577013e)) (q (w 0x63e0c7802102e6 0x14c13d89150059 0x151c1e584f50eaa 0x7560c780210eb2) (w 0x195401684c9155d 0x1d3420c8475032e 0x151c1e5852903aa 0x1d64346809f0aae))) (q (q (w 0x63c3a58021031e 0x1d630080748043 0x14e04f8a3500a5 0x27e13f8b1d0b21) (w 0x8601080530059 0xb61c883fb1755 0x392029c91f09f5 0x11320c7c05f0152)) (q (w 0x289c0cd83eb0546 0x15dc53b87c50f9a 0x267c0ee8ba4832f 0x234027877a83ab) (w 0x2360f3806910e2 0x183c1688b6b0361 0x1b720d8c0651276 0x12a400f41df816a)))))))) (q (q (q (q (q (q (w 0x89e05b801e841b 0xcfa114c68304f6 0x31c430422b86ee 0x90613d8872847f) (w 0x1fe2108c211003d 0x2dc0e5424b9252 0x72e2a883da816f 0x1e3a029c4d500a5)) (q (w 0x11a4119424f8056 0x6a445f423385be 0x94c1b6830684a3 0x4fe09f801e84ab) (w 0x7a116c22d003d 0x155400f425f8a92 0x9962a9801e84c3 0x7a0a2c145003d))) (q (q (w 0x83c00f42498492 0x9ae140801e841f 0x7a0a3c147003d 0x85c148414b8296) (w 0xa2e145801e8503 0x7a148c847003d 0x2b400f42a591f6 0xaa6490801e815b)) (q (w 0x7a15ac919003d 0x1af400f42d392d6 0xbb63f1801e85d7 0x7a0d6c2170359) (w 0x54400f430994ca 0xc8610b868882a3 0x7a01bc217006d 0x1c3c00f43338a06)))) (q (q (q (w 0x6d610b81b4867f 0x7a01cc039003d 0x85c05d4347900a 0x4e009801e8177) (w 0x7a10bc217073d 0x9a400f4215842a 0xd3647c801e84d3 0x7a11fc23f003d)) (q (w 0xd441db401f816e 0x2de2bb85af0f4e 0xd5e06a80cf0ca9 0x106404384770dbd) (w 0x27f424e874d0e9e 0x3d21acc8b1122a 0x1c3420340f58a86 0x106c3a583cb0892))) (q (q (w 0x1d6414e84cd09da 0xd4c576435b941a 0x17e40ac80bf0e36 0x133410187251016) (w 0x1d643a6854b053a 0x55c30340bf941a 0xbfc1eb83ed0c56 0x267438d8a270fce)) (q (w 0x80c3a887571016 0x2fa0abc29d099a 0x10f40bd40bf86b6 0xa7423381571016) (w 0x55c2db80be82af 0x2fe50687590e96 0x55e107826b0459 0x9ae1e2838b092d))))) (q (q (q (q (w 0x2d7a0e3c275038d 0x13342fc42ff845e 0x1db441b877e86a7 0x12ba1b1c7830f0a) (w 0x227c32485d110d6 0x69444e85cf0c0e 0x8dc21f81590412 0x23c43e684d90476)) (q (w 0x17a21b2c4690f4e 0xd9e3fd88b108b6 0xfb21bdc47b0181 0x16c41ea861f0c76) (w 0x2874536439f8a42 0x1d621dbc4e513e6 0xad21dcc769088e 0xa2c11387cb0a6e))) (q (q (w 0x2bb413c8498877b 0x74c4054187830e 0xe340b841d3839e 0x15417e4171871e) (w 0x1b6c3738a9685fb 0x15dc2c988b1066a 0x11921c6c7c509ae 0x6740e184210bfe)) (q (w 0x11a40d2810501de 0x1a8c373823305be 0x9f413a86830db6 0x159411482a90296) (w 0xd2413d826504e2 0x30436c414b8dc6 0x2b121dfc01308e6 0xa741e4c71b0e6a)))) (q (q (q (w 0x52c1b343db818e 0xfac36d86e708c6 0x11120a5c3490f8a 0xe3413e8a8d133e) (w 0x197c1d6851b070a 0xa640a585ab05be 0xf6c21d86e7053e 0x10820a5c3490aee)) (q (w 0x13644cf8367034a 0x1e9c3e682df07d6 0x1b6c373843b0296 0x9840a8414b8692) (w 0xd24138827b077e 0xd9c1c6c14b0dca 0xfac1a486db0dce 0x2da457143ad8d06))) (q (q (w 0x7540e58ae287b7 0x12c20eac99f174a 0xfc401a839d0136 0x15742a8858d026a) (w 0x267c4d28ba503aa 0x26e1e2838b0d46 0xfdc1e280ab0cc1 0x27416285728157)) (q (w 0xe2c291852d0732 0x28140ef8682813b 0xda41bc8057013a 0xe2c35186611576) (w 0x2ac04d83f7078a 0xb144cb86e2813b 0xe6c37782610aa2 0xe2c04e87e9073a)))))) (q (q (q (q (q (w 0x2ac375809b078a 0xf145e686608137 0x13c204dc09b07ea 0x1b7c015856507f2) (w 0x2e9c1ed409d8136 0x2e9438181d68157 0x22c437281cb0dc6 0x1b6c373838d0296)) (q (w 0x24dc0ca832909da 0x2b8c1bb840907ce 0x1b7c1a48577013a 0xdf433041958136) (w 0x1bc4341819504c6 0x15c2de8ba6832b 0xac2b2866106f2 0x26c36f8195013a))) (q (q (w 0x15942de8410813b 0x26c36f81950056 0x15dc0eb409d813a 0x10640d6850c832b) (w 0x1b8c2a88473067e 0x1f142658195095a 0xeb43728335093a 0x52c3fd88b10532)) (q (w 0x1bc408c85771646 0x1b6c373866106fa 0x13b404d86df0692 0x1bc41d687a6835b) (w 0x26c36f8349035a 0x237c1cb81b4835b 0x22c41df849d0986 0x26c36f83490056)))) (q (q (q (w 0x2e942a8899f0d06 0x276378809d035a 0x1a0c04e838d0de1 0x20b204ec09b0dbe) (w 0x1b6408c81c30932 0x18fc009819d0076 0x54401781b701de 0x4141e082610552)) (q (w 0x9d4114827b0212 0x1b9435186e704e2 0x1b643e48012805f 0xbc48a87ef0dc6) (w 0x15dc0a588310dca 0xd2434185650de2 0x274375809b0dbe 0x1a8c31040138dc2))) (q (q (w 0x1b841fb80130dda 0xfac14f8242805f 0x224c3c485af16e2 0x15dc01786df0db6) (w 0x1bb401086e5099a 0xf2c205409b8026 0x1bac00986ed0b76 0x8fc45a409b8136)) (q (w 0x1a0c13d834d0706 0x8437285470136 0x1bb41e5802f0dbe 0x102a04dc6f10026) (w 0xf2c04d84f30b6e 0xa2204dc0130dda 0x1b8204ec6eb0b6a 0x144372409b8136))))) (q (q (w 0xf9c00986ed0042 0x27401786df0136 0x1b7c03980130dda 0xfe40554051805e) (w 0x1b9437889fd0dd6 0x1bbc04d83e70042 0x1bb402886e10796 0x16ec03740518026)) (q (w 0x26c1f386e100a2 0x84372802f0dbe 0x13e2009c0130dda 0x9e40f7821f0352) (w 0x5f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,1351806),(5,72543260843754245036605573),(6,1040455223477985427),(8,119860593524869),(9,168),(11,119860593524871),(13,119860593524883),(14,85771705958532),(15,783715406141554740),(16,2040039),(17,3691151367),(21,16979533911),(22,137453652074683),(23,4169459613795531243565),(24,74357719601440902302318798),(26,134154915823749),(27,9297933718607117778997),(28,59243416400315122732539956),(30,1416267479403036674224540755152299273803382828),(31,702629719711735895),(36,1008928926507581644),(37,1026907036435193956),(38,1026907036569444452),(41,4686022496006152257583),(43,131956026753228),(44,9335137981520325779596),(54,125351036895284),(56,8892267487368790024334),(57,139103523110999),(58,262473514794756239832709087236),(60,2150098844208105591415719610859524),(66,1139543212245655721),(67,8707908163813708087502),(68,16644776003),(69,594281042293027106009832898692),(70,8486398587000874836113),(71,936828446482432135),(75,155037179535383),(76,495453140528324615),(79,563017027187785773),(80,131951932645510),(81,1126023616599310493),(86,118208037281844),(87,4685941425712012869679),(88,4686036000755170132021),(89,314474553042897657137050665020),(91,314474552821464661863076216894),(92,9445813953359414747281),(93,85771907293237),(95,64682217331340771586400309),(96,1044962115666501687),(100,47832917008403),(101,17614340000019892293831591029203410983),(104,8523395679932774629508),(109,1080982120351064196),(115,1080933736537448515),(117,33249297426088228964261943),(122,9445872513349783945432),(123,10939768893),(124,38387453335714109019439118),(125,3837386691972967055367),(126,68009715093579065745014919),(127,68725651234869),(128,846779544820154508),(133,77380587638373577205080233),(134,17614360195764928077464281604348329988),(135,67103315912816914985099409),(136,1080932088410931287),(137,490925348289355796),(138,572025875709927444),(141,1139537163924217958),(142,139103255052409),(143,70126220964835477874401430),(144,2474706541639984282934696663859250),(145,7423673912400549873440004898406470),(146,224307217989731),(147,138554573168781),(148,9224480049372071608498),(149,34156065541748349005865026),(150,314473948358577372546760015938),(151,846763051340316785),(153,80273342496881),(154,9076811514592278274183),(155,3984965149814423920645),(157,1315079681447600132),(158,1315106069726666756),(159,95119098552372),(160,563017031214760013),(162,92919806599220),(163,125905424130100),(166,2292174759936543855249932266520624),(167,16711942198),(169,125908712800453),(170,67625804152854),(171,9002853371271070253108),(173,16710983734),(174,57180443664405),(175,68727664525357),(176,1040435979809603719),(177,8389484597),(183,262473816915476627055050080276),(184,14161658060),(185,16913473660),(186,130303201878069),(187,1819524075560099884),(189,4685981958661636407358),(191,125358352932996),(192,137453853434013),(193,1108009218291196102),(195,144296673259828553376508853785938282823686),(196,1806001728584532012),(198,9335174029560946368727),(199,3556950021),(200,32039153918684608174850087),(202,95044101696336390876397861263465508382179527716356140),(203,2576175538829796654158256926113847),(204,1099002018566652100),(205,4612235519711716900941),(206,102266259734690),(208,4686017992406457950253),(210,572025879132741702),(213,4169459613796068098093),(215,1139536064412590180),(216,73752408024271919598674053),(220,4612194982366663901220),(222,139103590449315),(223,138554371768461),(227,1842040974185308206),(229,8892371100950639263949),(230,30239925592079),(232,459414994439020564),(233,61026586763311),(235,778601282009859692592784149917160923178586459736574902316),(236,8892375605649576943782),(237,16711868612),(238,1085494519158989007),(240,72846599139315178533879943),(241,981903479848206469),(242,16711491636),(243,15436669071),(245,171520924371703915136817448353763143565330),(246,563007134804582408),(251,1085481871150817416),(261,1026938370905677910),(262,123709487816756),(263,12550823988),(264,12013690932),(265,21104029996757999578673185531229650990),(266,1098981674178469940),(267,9298240007362848129077),(268,7181353014),(269,66527634972742),(270,69825095983126),(275,10537312308),(277,9335137992517187469517),(278,9002857882567748780084),(281,572023680042459191),(284,609131789255712101702833127479),(286,32989308690452),(288,68725651185684),(290,72543961599320227121758308),(291,2576175536713622981927757274431534),(292,12282306612),(293,1787985682753929225),(295,68177841971287),(296,38387859393793699971702821),(297,68727664648261),(298,4612235519711314026504),(299,136904298873028),(301,33539064520726),(303,16712114228),(304,2007092),(306,16443547700),(307,999899184713875598),(308,1085494519158644788),(309,1031448024357462222),(310,1139537164662710374),(311,468430991934496847),(320,1135011022429847605),(321,1139547611030364308),(322,69827377619015),(323,968378385771675814),(325,139100905775156),(327,567510734566252599),(328,851275997957562420),(329,69827377635407),(336,571990141984759834),(338,1139529467074682932),(339,8449347462419258081413),(343,8560329651539981877303),(345,80273342496835),(346,1026936176379142196),(348,139103120875677),(350,887298196832829572),(351,896305396087570564),(352,950348591616016516),(353,124804368744580),(356,139102583488633),(358,1459221259950268420),(361,10000318516),(363,125358017388676),(371,56630687752199),(372,98531291680774055686422596),(373,118761349750836),(374,140754468184116),(377,126458200178887),(378,563017031214342189),(379,609136020865056176677292982406),(380,1153060607929049209),(381,11953958589105315053572),(382,9076694405056833142919),(383,16643448885),(388,9335097462319832473652),(395,15053020595190753755202),(397,923326993851793540),(399,932334193106534532),(400,702644564997996597),(401,139102583545977),(402,986377388634980484),(403,572019281996038231),(407,33854018585804027250196524),(409,120409677791284),(414,626473528865958842727098843298),(418,2535568627544910151174221363462210),(419,594281345004146868788713799732),(423,38387453479846891496267846),(425,572019281995685910),(426,69826572378191),(427,963870935705747542),(428,4422095194197244041338364466217020),(429,5192913417356609079248168686370871),(430,932341889620869256),(431,74357424381469331744276614),(433,9298240003519321784412),(434,172884214037719771400895015378371196846102),(435,38388006936216696223449148),(445,8892371067959182549047),(451,963870381587267632),(452,1801492083522560018),(458,1135033558257049705),(461,14497120404),(463,314473645831934026914346713106),(465,468430990793498671),(467,140752589643984),(474,1491011),(475,1139543211977138364),(476,138546787303478),(477,999917878962077846),(478,1139542662422175796),(480,12617752723),(484,38387896242237055963684886),(489,1040455223880638614),(494,29140346839060),(495,130300651741244),(511,125908578574484),(513,140754468921580),(523,16711868564),(527,508967238012370989),(529,633901773859733338823612629161),(531,126454307168361),(532,81922005311524),(533,1135039055815188585),(537,1062977070777794724),(540,83021651173429),(550,21104030014092484674631916113218715694),(551,1966243),(554,1071984270166769830),(557,68725852823612),(561,60480052568151),(566,1040450275608510599),(579,34088551882759),(581,1139543212379906212),(586,1121528813467664529),(588,32040297616812779986280454),(589,554003234286264358),(592,134155117199508),(593,563012082741321796),(609,1085497268072390820),(610,9261310487120478986302),(611,1135039063399170220),(616,1837520880809984078),(622,13503584177088541343790),(625,8560320682276428357652),(629,131407076245678),(633,138555177050236),(640,140752589619415),(642,144297005587169337887797071298041693143044),(643,277331515939669825596911108140),(679,1002769818647417039808016850965),(689,56630687809591),(693,279807395833728110513388732462),(694,17614360195764928077464284904494039061),(701,8389492795),(704,9187577559522687508649),(718,544994935452770372),(722,1071984270166614182),(723,32988906012695),(724,1108013067185864867),(738,1751936540138848260),(739,47834259308599),(740,1769950940997263366),(743,1751958533056086060),(744,1823994134176776196),(745,3318039),(746,1842008532686258180),(748,9445872508951535927465),(749,51133398310982),(750,6308945987),(752,262470492037476332793191841836),(753,3219739),(754,1031446924644434117),(755,57180846399558),(756,4021867640762514653250),(757,3350811),(759,3252517),(761,936845489248239751),(763,3252519),(764,69826370789398),(765,1112515566226948150),(766,3350823),(767,1769972931565568044),(769,1783483730447679532),(771,1819512527466643500),(772,1842030525603495980),(774,468430992672546863),(776,14647183223867581235270),(777,3318085),(780,1139543211977138321),(782,14610298737421724516418),(784,136904097587362),(785,3318097),(786,33853834064321745236099138),(787,12282208403),(788,3318109),(789,3318111),(790,9335137996365679403184),(793,12876304794493026664514),(794,80273342496875),(798,129757943210147),(800,1026900988382969956),(802,1134987379439861884),(803,80273342496894),(810,963850593599782998),(811,819735405523927094),(812,1035908187637710950),(814,139103322169492),(815,56631157776391),(819,468430992672677956),(820,4686036006805034360880),(826,123616465476733269268643844),(831,16443285645),(832,1013429776952729726),(837,123155101302916),(850,544992186538844167),(852,572025877991931983),(858,31435871780660139377737737),(859,8560329707622524969126),(864,15053034108739421585474),(867,1153054010859258063),(869,572019281996062790),(871,563007134804615245),(873,4612231016111485501508),(891,1117012568181407864),(897,68727664844845),(909,69827176546359),(917,139103723774005),(919,131400163369054),(920,2150170653798176453410861072367660),(922,4095641094161963606038),(923,32989040254996),(926,68723168157732),(928,1116972980930379896),(930,131957436039359),(932,125352782274665),(945,1013430323218923662),(952,55528894341140),(964,8523726907),(977,56631157776466),(978,8523409190731657134287),(979,69827377741886),(980,74357202849376718120017983),(981,65591494578024475215929478),(982,572024230469492798),(983,1026920778719633462),(984,2555860939762476901350322098241602),(985,572019281996005463),(987,34088551882774),(988,136900540391478),(989,495453140528439366),(991,1153058410315186401),(992,68177841807427),(994,69827377872990),(995,72846599211373323938308236),(998,69827377872958),(1000,7305658333200229924999),(1001,69827377741879),(1002,30240126828564),(1004,4169432591651232735311),(1005,999917328870719671),(1006,131951194325124),(1007,59848580340445931772117127),(1008,2150185501824244297445361305305092),(1010,77380587606819239265419426),(1011,572019281996005438),(1014,9445872508401713160408),(1015,572025879736582199),(1018,131407076188334),(1020,218257487446025),(1021,69827377725500),(1022,69822679760934),(1023,74357940935341591244529842),(1028,98410317652004),(1029,34088551882790),(1032,32989040255012),(1035,69822679785510),(1036,495453140528414807),(1037,1139514621251829917),(1038,75566866777478066511241399),(1039,69827377856604),(1041,117661570228358),(1042,9445854497302007029976),(1043,8855464076159572877366),(1045,68723168157716),(1047,140754200363223),(1048,68727664943149),(1050,30240126844950),(1052,67102135280663800927461526),(1053,38387896282777701094899756),(1057,67624193400852),(1058,4612172464368527114300),(1064,11953958589105986699334),(1065,69825297104947),(1066,1842008535035191302),(1067,963817602948702246),(1068,8301953676907440742550),(1069,134154915823637),(1075,1044961022799282309),(1077,57181383213061),(1079,100615448461438),(1083,9445872502350774812829),(1084,134154513055765),(1087,120409140994196),(1088,1108009218291196054),(1090,68727664902197),(1091,9003056068993060839629),(1095,4058752127208035762198),(1097,572024230469492830),(1102,314470321470415540720478142508),(1103,68726725271643),(1104,69825901289527),(1106,1153045214363582679),(1107,563017031214735420),(1110,56631157776406),(1111,896273507364388902),(1112,69827377856572),(1114,56630687973398),(1116,495453140528324646),(1117,67102135271651103778979985),(1120,8892344050210917417096),(1124,1463717712080592900),(1125,62126568210477),(1126,9445818456959444779215),(1129,1135032458745421929),(1130,14647106646730057334788),(1135,9003096605238333579460),(1137,17614360195764928077450771906454241284),(1138,38387859393796452441759781),(1142,139102919516317),(1143,508966138500743229),(1144,4161200147),(1145,391851654649405462),(1153,69822679752751),(1160,8892253978219175354504),(1161,16912310332),(1162,572025879736918076),(1165,8389484636),(1167,69827176046639),(1169,109408386940936),(1171,8389361723),(1172,6912925715),(1173,468430992672219143),(1174,468430992672809039),(1179,8523595835),(1182,108312969494662),(1188,972895727079120967),(1191,69826370846779),(1194,8892375605650314944687),(1196,76473561164678446676459677),(1200,73749935701164241816518726),(1207,572025879736934462),(1208,923324245609709713),(1209,923341288241266833),(1211,792713258406576263),(1215,563007134804754509),(1216,130307430326404),(1219,56628540227631),(1224,9335178535360469500129),(1225,1153060609606951141),(1227,4612194982366663966773),(1229,1067410293070250052),(1230,62129319985231),(1238,1108004270018969750),(1241,262471701406067351385574752260),(1249,5839020087),(1252,136903694893189),(1253,69822679760918),(1254,69826572509251),(1261,1153054010859307153),(1263,5839020054),(1265,139102718148804),(1267,139105000063164),(1273,139103322169477),(1274,567505785891438668),(1277,68723033915428),(1278,572025879736934494),(1286,572025879736934455),(1288,9076838537839242788999),(1289,9187577559523157352663),(1290,9335137996365948010660),(1297,140754468946108),(1299,69826370822199),(1300,123709084868675),(1303,6979870728),(1305,69822679785494),(1306,69824827285557),(1307,1135039063399170237),(1309,55528894382125),(1310,131956697145449),(1311,2150170653798250262905154383044652),(1313,88859885128368867582066694),(1315,4612235519711314026566),(1317,131956831363177),(1323,563000534513369133),(1326,140752589619407),(1328,508963937866604583),(1334,139103322169540),(1339,69826371084375),(1341,572017629976780822),(1342,2576128491667288936085707345477676),(1343,544991085618315332),(1345,15235317908),(1346,30830043577577798159613956),(1350,32038674285319895036256262),(1351,572017631654699070),(1355,3911128627875028762690),(1356,4686022496006420889679),(1357,69824827506767),(1360,74357498236005668642668679),(1363,47832917008437),(1373,15101255888),(1375,9298172442926566744188),(1377,1139548160517439667),(1378,47833453936695),(1383,4685981958661636546582),(1385,69825901322327),(1388,37782916828106975730901013),(1389,135255031472278),(1390,15101255863),(1392,9003096601389706879145),(1394,88859885128367218314625047),(1395,59243416400319521383055493),(1396,68726725247029),(1398,247607957420766206619247853574),(1399,1819512527668027438),(1402,468430992873914404),(1406,792729751416569992),(1410,9334836216703174738065),(1411,105015642783906),(1412,118478567708927282362368006),(1413,77380587606848376122130589),(1415,9334836222201068494996),(1418,123157584470148),(1420,572024230469156911),(1423,14905541237437054664757),(1425,69827176136751),(1426,572019282331631663),(1427,10773348928149528936452),(1428,1116993323036344440),(1431,74357830281905344559308966),(1432,9150598490336890331256),(1434,1139543211977146513),(1435,1117016417612955768),(1436,139104395993295),(1440,9445849982155896750200),(1442,4686022496006420889647),(1447,68726724927508),(1452,572019281996062807),(1453,9297978738109106020405),(1455,16644489269),(1456,1135007721545826428),(1457,9298240007364928577684),(1460,1153054010859258061),(1461,120407060545676),(1470,596757225156310956348273868950),(1471,117661570228367),(1474,74357793388417197140197542),(1476,140754468757692),(1479,1044962114592628775),(1480,314473646016437503046470615084),(1482,8191178622027722571918),(1483,1153060609606852813),(1484,262463237855265752722788368388),(1485,1153045214564835473),(1491,140752589643992),(1499,1080963974248079414),(1503,262473816140686350512724017158),(1511,139102717714579),(1517,69827176570927),(1518,103364630290565),(1522,508963937866588197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13da028c2730479 0x298424d406f86d6 0x126a029c4cd00a6 0x1f3204dc91f038a) (w 0x34c1e1409d89b2 0x2bd2055c5610726 0xfe45cd40d38262 0x52e2c080128233)) (q (w 0x1a3401582ed0d35 0x1a320a8c1e505da 0xef434d41ad877a 0x16e42db81ad0056) (w 0xa743ad415182a2 0xf2c21180f4835b 0x28d43cf41b58b6e 0xd6c3ad41b5836a))) (q (q (w 0x1d3c07a84850eaa 0x1d5c01085b70796 0x3d60a881b50e9a 0x23c41cf857f11c5) (w 0x199c09c875b053a 0x28ec11783b515ea 0x80c4c384150ea2 0x23c43f0413988de)) (q (w 0x1d4411783b50f6e 0x4e416581ad036b 0x80c20a80fb130e 0x3d40d7815108de) (w 0x16e4592875481f7 0x15d42d1859f093a 0x121c24c81d30e36 0x15343ad829d102e)))) (q (q (q (w 0x80c51d827104e6 0x6d209cc75108de 0xe1c14e81c5090e 0x88405488570eb6) (w 0x80c11780fb0272 0xac0a880f5035e 0x3ee00980f581ea 0x1d0209cc0c7159d)) (q (w 0x546009806300c2 0x29f20d6c0b50361 0x27f40cd8789053e 0x15dc41884cd12de) (w 0x6c612480128337 0x6d630e86250c21 0xa4c26b83eb069d 0x50e0a18012836f))) (q (q (w 0x10642a88ae10025 0x7562408012838b 0x2c20b5c16b0025 0x21407a41df853a) (w 0x93400940f58026 0x3d4114c711043f 0x7960f28012847f 0x42e4c9810b0bb1)) (q (w 0x1c4211fc23f0e95 0x1d6c00980bf049a 0x843a7823f0eaa 0x3ec38840bf83ca) (w 0x8fc0858012847f 0x214009410b8b72 0x8fe23d8012810b 0x4a0a2c1450025))))) (q (q (q (q (w 0x120c009413f827e 0x5b60b680128487 0x4a0a3c1470025 0xa4c4b0416782ce) (w 0x216c39b424987d6 0x32e065880a84c7 0x12212cc259129d 0xd44197404987fa)) (q (w 0x1464429871b0513 0x1d54042874c8527 0x1e02154c47108de 0x4a19fc46708e2) (w 0x4a1a4c0770fbe 0x1ac047416982d2 0xc2e18583ec869b 0xd3e25582530b39))) (q (q (w 0x1e9c26c84d7048d 0x1e12123c5770b5e 0x1e843cd87790946 0xe0e015871086b7) (w 0xe3624e80f71161 0x191432382bd0c7a 0x24f416187dd142a 0x2aea1c9c7dd03aa)) (q (w 0x1b321c9c39302fe 0xac03980fb0f72 0x4c242850880e7 0x1f7401085bb09d6) (w 0x1afa0c9c2bd0326 0x195c3ee823306f6 0x64c3a080130caa 0xe4c19d83370632)))) (q (q (q (w 0xb7c0ca4193857a 0xd9a01ec937007a 0x2c8c01e819587d6 0x15dc07b87031162) (w 0x87c366403d88de 0x18d40998193007a 0x191432083290566 0xe4c32a82cf00e6)) (q (w 0xf615e86d5057a 0x1f72039c1850025 0xf416b418583aa 0x18f41c68644807b) (w 0xb0c3ee847f142a 0x64e01e82bd127a 0x3dc0c283df0c79 0x3de15e802b0c8a))) (q (q (w 0x195407b81930d99 0x1b5401e82bd0726 0x1214009403d857a 0xf601e868a81ef) (w 0x616322868b14da 0x93432b80fb0d15 0x4c0c283230d9a 0x616322803d037a)) (q (w 0x1bdc4f183cb0d15 0xc7c160803d0056 0x19140c2831b064a 0x16d407b882e830b) (w 0x6f62a688788327 0x61432a8a6d0d15 0x8520c2c03d0c8a 0x1614016421584c2)))))) (q (q (q (q (q (w 0x93606c8356805b 0x1f62024c3f70091 0x2d40f142bd88be 0x72e18c81ca83c7) (w 0xd1a160c48d0a0d 0x20407e431b889e 0x26e0e4809a8103 0x2c8a07ec4610245)) (q (w 0xb940db41238aee 0x72623781ec836f 0x4a0f6c1f90025 0x11dc00941f983f6) (w 0x7fe0ff801283f7 0x4a0fac1f50025 0x18c00941f383e6 0x186030801280c7))) (q (q (w 0x4a0b2c1650025 0x5e400941498292 0x4e0be801282f3 0x195a0bec48f03d5) (w 0x75421741eb8362 0x9940a3843485cb 0xc8e0b58456863f 0xc8a192c1d5063d)) (q (w 0x2b7432b43238abe 0xf41cd80a50e6e 0x61413d868b078a 0x2efc32f883a866f) (w 0x48c3548a7d0582 0xcd428f82050c8e 0x88411281a90b16 0xacc13d8241169e)))) (q (q (q (w 0x19540c281330c6a 0x91c0584347866e 0x1fec458833502ee 0x1544172424784f6) (w 0x153c12387030c82 0x1fec458849d066a 0xd1c13d86470aee 0xf43ee86350566)) (q (w 0xcdc32a81850586 0xb963a081e5048f 0x8ec10481cf0525 0x83400e4293846e) (w 0xb9200ec68b048e 0x16a415f433788de 0x74161855f0646 0x195a15fc7dd047e))) (q (q (w 0x8fc32382bf0182 0xafe00e86550fba 0x16ac1c2892d0f61 0x31c47985c70766) (w 0xd1e20a881905be 0x3f41c286750ca5 0x3f649482df0f62 0xacc4bf834703d5)) (q (w 0x196420a82470266 0x19540c28337057e 0x1c0c149401d803a 0x4ce2bb829d0e36) (w 0x91c192801d0c81 0x763ee803d0586 0xf6348804d0cdd 0x194026c1ff1181))))) (q (q (q (q (w 0xb7c0c78a84830b 0x8fc03941eb808e 0xe52149c1ff02d6 0x1ca159c8d30d6e) (w 0xafe5be81f90286 0xe541598055009e 0x1b44215816911a6 0x36436882be809f)) (q (w 0x2df425b84c282d3 0x208c0b480d90026 0x157c20c845306c2 0x10ac46983950566) (w 0x18c04a40138da2 0x1a72033c06703da 0x1dc03186450c4e 0x8b2048c0950122))) (q (q (w 0x13c009416984c2 0x13e0ea850c8027 0x672116c4d70f75 0xe82159c1f903ea) (w 0x2d61c582d1016a 0xafe25a82cf0865 0x138a0ccc38b0331 0xe540438a83014a)) (q (w 0x72c25a81470236 0x66418e8319057e 0x11a422e82cf0aa2 0x10d40ba831e8587) (w 0xac20c8799085e 0x11c416187550efe 0x1174167819908d2 0x1cf43ce41758aa2)))) (q (q (q (w 0x1d1440482fc8587 0x157c19180311046 0x1e7413d82c30e3e 0x10d425e8131028e) (w 0x72c20c842f0063 0x66422e831d0632 0xf2c0ba82cf0aa2 0x2644214879c8587)) (q (w 0x21c29a8a8305a3 0xafc25a8131028e 0x5d4161833f0f2e 0x154418e831908ba) (w 0xbea0bac3cb059e 0xb440a342bf8c2a 0x10cc29a8a830262 0xc6425a81d5010e))) (q (q (w 0xf2c1678551063a 0xb460d8871e8587 0x1a6a17ecb310cf1 0xbf41a0867900d6) (w 0xbf618e83cb059e 0x22ea037c4cf00dd 0xcde38f83e7017a 0x187430a836b10a1)) (q (w 0x17c02e87f90baa 0x9c411381088683 0x1bc54b859515d2 0x22d2037c73f0f16) (w 0x1b342e387a3066e 0x19e4037838505be 0x49c260879d0d36 0xca417e849d097a))))))) (q (q (q (q (q (q (w 0x1e5c3ab878102ea 0x15440cc83cb0586 0xc4043406f859e 0x1544167831903f6) (w 0x1bc20c831d0396 0xf2c16785510332 0x1d64458875a8063 0x171c21e883480df)) (q (w 0x10c2084c51b018e 0x5d62a8841903f6 0x3920ccc2791195 0x219a020c041008a) (w 0x1160fd84190292 0xb0e3f3894902f5 0x1b2a17ec1cf0931 0xc762ac89ad05b2))) (q (q (w 0x1c4a194c38b06bd 0x189202ac0550472 0x1fbc05942398656 0x32c576432b853a) (w 0x121c15880c9130e 0x1f52065c29b0406 0x8f2013c029004e 0xd2c1d7423d84ee)) (q (w 0x291c51f42778762 0x5ac0fd86b68537 0xd1e0308976866f 0x22ec17281ed00d2) (w 0xa7c04e42e58c4e 0x140538078813b 0x1f143068730800b 0x105444e85af0f76)))) (q (q (q (w 0x59c59740798aee 0xfd4466434b847e 0x104c4cd850a86af 0x8fc270834b03ea) (w 0xc1413780fc86bf 0xb7c35a897f10d6 0x7207ec41508d2 0x4600d80170022)) (q (w 0x4200bc13505ed 0xf14280401b96d2 0x1a40f681c0826b 0x50c218426f8286) (w 0x2c9a0a1c54b097e 0x9b434942f78a3a 0x1ac03d805686c3 0x2d3a02bc5f30126))) (q (q (w 0x1fc008407b8226 0xd9e0e78a8c8227 0xdfa137c4bf04dd 0x2541ae81c10672) (w 0x7b404a41c180d2 0x35c3e8409580d2 0xbc6178816d00c2 0x26ca19cc33b146d)) (q (w 0x83c3ff435d87ce 0xdee2b28b5e841f 0xdfe03080630fb9 0x18c08180ed048d) (w 0x7fc488806b00c2 0x7403583468207 0x1ca0d6c1ad0022 0x72123c14703aa))))) (q (q (q (q (w 0x3e00c800f002a 0x1eda00ac149054d 0x5b4550401981ba 0xa9e04687da82db) (w 0x44e48881130125 0x244408983750021 0x1c6c10c411383fe 0x16ca1c6c493091e)) (q (w 0x16ca1c9c2a303a6 0x25621ccc5ad1086 0xff45ca41438286 0x3641ba807f00e2) (w 0x10640a14071801e 0x1fe007823f0966 0x6b20a1c5391585 0x1c631381ff00e2))) (q (q (w 0xd221bac21f0e39 0x2ec194434980c2 0xf1c20b89c90642 0x2ee01085590716) (w 0x1d7a190c3fd0bc9 0x6343ae426d84da 0xc7406d80548653 0xca43b58765099a)) (q (w 0x27240508321031a 0x18840ed83c7082e 0x8413685590716 0x1c4a02ac193001e) (w 0x284c10f876b0fa6 0x3dc310854707ce 0x27f43b540db801e 0x5cc010875f0eca)))) (q (q (q (w 0x3c31083f707ce 0x15602a817301b6 0x36e14e84390585 0x7020b9c28d04dd) (w 0x3b41bf801d0066 0x62c5828107068e 0x3c03481ed051a 0xfec153810e8067)) (q (w 0x42083c00f0722 0x2ea0c6c37306f2 0x16e409a405580aa 0x2f3c236801c8177) (w 0x1d9c1e2838b13e6 0x36c38f419380aa 0x64c19f878115ba 0xf1405d879f0f2e))) (q (q (w 0x60206dc0550ece 0xdc437b80170a5a 0x10ec1fb8abb06ee 0x5e02a8767078a) (w 0xd40f185250301 0x1e043d283f701a2 0x1d9c1e2838b002e 0x19e200bc00f00aa)) (q (w 0xf1400b85bd0172 0x5e02a80db0ece 0x25404680ab06fd 0xd6007810f03da) (w 0x2da046c0610039 0xd5c00840ab853a 0x2e62dc822b114a 0x5e02a80170d35)))))) (q (q (q (q (q (w 0x2bf202ac11f1709 0xa416640db83e6 0x2844022801c823f 0x9aa0c9c38b0aba) (w 0xf0a0e0c3f107ea 0x3c4296811703ce 0xfb20edc3910146 0x298407c41e385ba)) (q (w 0x1f9207cc2a3039a 0xff40d681f31036 0x15344768033021e 0x23b40384033801e) (w 0x3c0ce40718a9a 0x6b6007881a833b 0x1eaa0e6c00f0521 0x3c58341e7801e))) (q (q (w 0x8ae007883883db 0xcf2135c00f16f9 0x3c43b426d801e 0xa460078b0a84df) (w 0x22ea151c00f161d 0x3c58242a7801e 0x43e007810e859b 0x7a068c00f01a1)) (q (w 0x3c172401f801e 0x3e00782b285cb 0x2e61e281c10171 0x36c0d681010339) (w 0x40610f871681b7 0x4020d6c2431049 0x221c59b41018042 0xf8a159c4110816)))) (q (q (q (w 0x179c1e883eb0c66 0x1e2c39f82df0f66 0x1cac3c0833f0eae 0x1e7c00b87570f3a) (w 0x179c1e88a96863b 0x1e0419f82df0f66 0x5c3ab878b0e7e 0xca619a88848643)) (q (w 0x1e2c39f83d1152e 0xca219ec79f0aee 0xc437b43298aee 0x1adc3a082b305de) (w 0x10642a8804503f6 0x24543ba403182d6 0x16242de87970062 0x1e7c3e9871f0c4e))) (q (q (w 0x2a5c1e787670d36 0x1e2c39f833d0652 0x1e7c18e832104f6 0xfac3e240318f2e) (w 0x1e5c18e803109a6 0xc600b87570f3e 0x28416a814915cd 0x189c1bf80d51652)) (q (w 0x5240b982a68293 0x4e438f83e70d36 0x1e0433c87b3067e 0x5c3ab87970e56) (w 0x118c3cf879d0eea 0x1e743958781099a 0x1e7c3cb80170eae 0x15dc01885928293))))) (q (q (q (q (w 0xc63cf814904f6 0xfbc31c85c91055 0x526173827b08b6 0x10640b581fb08a5) (w 0x584411833682e7 0xc641b88b4082c3 0xb9e0a881128567 0xbbe59b82b90ded)) (q (w 0x75426584630ee9 0x12e431683770a1e 0xa4415981f505de 0x1d9c2dc854d0d36) (w 0x1e7439587810062 0xa02159c0170eae 0x2dac43f85850376 0x2ca411541818302))) (q (q (w 0xb9a0ddc09503ee 0xc405286270302 0xa9c03382e48303 0x60407280bd00cf) (w 0x5c3ab8a350e3e 0x1a6c1f382b30b12 0xc433c876706fa 0x1c7c0c281ba8303)) (q (w 0x1e7c0c08a3500b6 0x5c3ab867906fa 0x1a6c1f387670062 0x1fec2f485908303) (w 0x5440c241bb8aee 0x542067c0cf1652 0x19c59b89110c4e 0x19e41be81ff019e)))) (q (q (q (w 0xacc01887d30e3e 0x1e7c3b3869b0302 0x19e0b5826a8063 0x33e38984670271) (w 0x1a3423381390d3d 0x87c34380210d26 0x54601880170d32 0x1d7a05fc0bf0eb1)) (q (w 0x87c06741818042 0x7cc03940cf8302 0x1daa039c24304de 0x5c01880bf019e) (w 0xdfc03940cf8eca 0x2e5c12b8381085a 0x14c42018a5d0822 0x9bc0d681650a5a))) (q (q (w 0xf2c5e785b70fda 0x13cc0a882830142 0x3aa039c0cf0062 0x28340a48aa7099e) (w 0x1d6a067c46705be 0x8400b874f141a 0x1e12075c0730062 0x33a0a4c021146a)) (q (w 0xecc0a4822f076a 0x3ac0a480c705be 0x8a2067c0730062 0x1eca075c031002e) (w 0x5264e6815b032a 0x524018821f0e45 0x33c13d80eb0202 0x1e6a039c0730062)))))))) (q (q (q (q (q (q (q (w 0x5c3aa8375146a 0x44a039c03100e6 0x33e031806516d6 0x14c42ad82630e21) (w 0x1d2c2dd83cb0f7e 0x9ec03980f70a8e 0x5e00b8031017e 0x72046c0630119)) (q (w 0x28d400b40bf819e 0x19f2067c7130ed6 0x1cc1e58a35092a 0x5e06780170062) (w 0x1a1c05186c70035 0x3dc3df852d0a62 0x5c03980310796 0x5e018821f019e))) (q (q (w 0xc400b85bb019d 0x5e018821f00e6 0x12dc03487c70a15 0x111200dc18b03fa) (w 0x74c07c4031839e 0xf5c0a640738406 0x2f6c481839314c2 0x6642d382730932)) (q (w 0x272c51a8817090e 0x1dac3b08471053a 0x8bc1da82030eca 0x6a447240a3802e) (w 0x88401280a711c6 0xed400b82031022 0x68c0d54025845e 0x1da42ba8a22819f)))) (q (q (q (w 0x9c4506871b0b86 0x13340578a27004a 0x15943b2876b0ec2 0x5c05184690406) (w 0x1740208304804b 0xb8c02e83048147 0x474313803281d7 0x3de00b868f0067)) (q (w 0x19a40b986c10e5d 0xa64156875d0c12 0x22c448a812305ea 0x9ec3fd85770162) (w 0x170c33680f70ed2 0x1c4c2b2875f0abe 0x11c43948761004a 0x3de00b87650ed6))) (q (q (w 0x1a3c00b80330ed1 0x18ac33483ec8067 0x27f458f845b055a 0xcc13d896f0336) (w 0x11c407b85c30cda 0x1c4c3b587610e52 0x9400b85650eca 0xce08d8782804b)) (q (w 0x26741c282f50535 0x4242e388ad02aa 0x5c23880c7154e 0xd2400e40f785be) (w 0x4062ae85fa81f3 0xc1c15580e10f6d 0x29b405282c50e6e 0x38600b84710cba))))) (q (q (q (q (w 0x2aec33d8ba7157d 0x5c2b280e10b7a 0x60a070c025078a 0xb1418082d907ee) (w 0x38408083b914da 0x386012801708e2 0x9407083691575 0x6341a6801081c3)) (q (w 0xe4c2be812a8237 0x23c40c38bdb00e6 0xa74519841b0086 0x11c410180fb0ffa) (w 0x1ce3ac8725002e 0x934050806501b5 0x63404a82a701aa 0x356313837f0572))) (q (q (w 0x25406d808f0141 0xfcc008818d00d6 0x189c1bf80d507f2 0x1a3433580730e22) (w 0x94070875b0eb2 0x86438d879280e7 0x1cc047c493091e 0x25656e868680e7)) (q (w 0x5c2b285bd0a01 0xd62050c3c50b12 0xf941e7845b0232 0x16f43fd866b0c52) (w 0x15dc13d8b1f0282 0x11c42b280a10eb6 0x940398589002e 0x1972039c07302c6)))) (q (q (q (w 0x4b43f340a1814a 0xa7c5ed836b06da 0x892029c47100a6 0x36e00b83dd04a2) (w 0x19743bb81c10811 0x33c1b480db014a 0x5c238841f0342 0x78a070c3c5099a)) (q (w 0xa7438d817b0afa 0x644221411d899a 0xaac3d6412b8882 0x4ac28e85150442) (w 0xe64303862b023a 0x133408ec4710f12 0xee2095c01700a6 0x29406e8a330cba))) (q (q (w 0x5a070c0e10256 0xbea08ec4cd023a 0x38c2e882e30d96 0x184c08e80a9014e) (w 0x5c3c484710c0e 0xf9c06a411d899a 0x7bc1c385191126 0x19ac08e80cf005e)) (q (w 0x14c07087590d1a 0x5c23880e7004a 0x36a017c073099a 0x1a0455d4053819e) (w 0x1e8433e869f11da 0xbe012802f0eb6 0x15dc17a809d0239 0x33e00b847101ce)))))) (q (q (q (q (q (w 0xe74162855106b5 0x2941e2838b0736 0xeec1b4892281ab 0x36e1fb83c51576) (w 0xd406c81db0319 0x20ac34f867d0e46 0x10ec2c480d507ee 0x9401780cf0eb6)) (q (w 0x1334029402f80e6 0xbe047802e806b 0x10640fd8b6100a9 0x2f6c0b78777008a) (w 0x93c11082010a32 0x1e840b5855f0f82 0x1d8c08d4053802e 0x2f740978b6100ee))) (q (q (w 0x4641bf805304e2 0x16f434e867b0c4e 0x942b281d10e42 0xbc01583a50066) (w 0x8cc3d04053802e 0xac3d040558056 0x2f6c12c8a8c80e7 0x26428e85150442)) (q (w 0x133419380351172 0x93c029805500e6 0xd600b802f08e2 0x29dc3fc84ef060d) (w 0x180c08f83e50626 0x2c7c09186130c52 0x5c0b1827b08e2 0x14e252849f094e)))) (q (q (q (w 0x1e1402ac1750ef1 0x127c103813100a6 0x9041108225093a 0x14e11e827b169e) (w 0xc3418a83e51235 0x31c4ef80f6819f 0x35600b82df0436 0x267419389f50f45)) (q (w 0x12942ed851d0a3e 0x9ec5a782410442 0xbc01a805305be 0x21c5bf8762806b) (w 0x10640fd833716c2 0xd742064053808a 0x21e282836906da 0x87404380530eed))) (q (q (w 0x19ec08c80e301ba 0x28d42de82170e42 0x159401580330d3a 0x2a40528471074a) (w 0x1f041278035014e 0xbc012807306aa 0x37c15f4053802e 0x2d6404c888f10aa)) (q (w 0x1cc02982df099a 0x5c238802f0f82 0xc0a029c0350152 0x1d603a861d11aa) (w 0x21e00b847104aa 0x2c7c0a0854f0ff5 0x5c238815d04f6 0xec2e240998aee))))) (q (q (q (q (w 0x9c43178673025e 0x26448980cf0d2a 0x5742c480a70152 0xc1201dc01708e2) (w 0x72454b82db06d6 0x1fe4318409988e2 0x2ba42bc83e50132 0x265c24f88a7058e)) (q (w 0x15413d801708e2 0x243c2869f042e 0x29c052803b0f26 0xd40ae80530b12) (w 0xee00b8471005e 0x2b4c0d28341010d 0x11c42bb835516b2 0x15600b82df0436))) (q (q (w 0x54179886f01f1 0x189c2de837f0232 0x10ec2c485650ef2 0x19f406a8723074a) (w 0x2b6200ac01700aa 0x127c15e897f068a 0xb7c10d8471082a 0x232417d4087802e)) (q (w 0x1a7c04380148133 0x14c0ae803b00aa 0x9401a80a9014e 0x5600b8471005e) (w 0xbe38b81750e29 0x2b6a01ac0df0131 0x15740128a33017a 0xee00a879b0efe)))) (q (q (q (w 0xe2c4f98bcf0115 0x1dfc01d871d078a 0x5401287990d32 0x77c56e871c8077) (w 0x1e6c39d80250076 0x48c3cd403b802a 0x4c40ba877302de 0x1dfc5a78225093a)) (q (w 0x1e6413d873b0f0e 0xc0a029c0170056 0x221451e8773083a 0x85c0aa805d02ea) (w 0x32c09881eb150a 0x1dfc063873d106a 0x1a64015879904f6 0x2a4052873b0f0e))) (q (q (w 0x1d5400b8053014e 0x58202ac0150076 0x19dc3b982010232 0x153c0bb84ad013e) (w 0x22c42de8295066a 0x15942bb80b10ff6 0xac3cc827b0efe 0x5c3aa873b0f0e)) (q (w 0x14c02a871d0f36 0x5401d8755004a 0x23b40c68aba8077 0x943aa86770d32) (w 0x16f409a4053802a 0x942b2875500a6 0x1f32012c017002a 0x45444e85e10746))))))) (q (q (q (q (q (q (w 0x11a40db8ad3034a 0x14e00b823d05be 0x147c07f8a5700f1 0x92c33a8a9700ea) (w 0x14c30e83170152 0x11a40db8ad3034a 0x1e6c00b892905be 0x1cec012802b0f32)) (q (w 0x5c01d80150f0e 0x961bd8016802b 0x1d6201dc3610f05 0x186433e405581ea) (w 0x2d43d484c480eb 0x12ec00881430b46 0x36403388ed051a 0x76411781010d1e))) (q (q (w 0x1d7c2a6823f02d6 0x1d2c01280150ed2 0x21e0128add00f3 0x9c40de80a3177d) (w 0x14ec5c482c506d2 0x13841a5835f0a22 0x153414881c303ea 0x2142dc874d0d1a)) (q (w 0x21c2af87250eb2 0x5403c803b047e 0x2b743ad403b804a 0x23c012803b0ed6) (w 0xe541b0875e804b 0x1fc3ae403b802e 0x23c40c3868f0386 0x80c14e88170046)))) (q (q (q (w 0xed4389854d002a 0x1e606e8a328047 0x1a1c20c834b00fd 0x153401180790f5e) (w 0xec2ae801708de 0x42011c015004a 0x67401680878396 0x77420c81c50696)) (q (w 0x157400b802311a6 0x8e00a80250076 0x1a3c20c895500fd 0x5ac009854d0eba) (w 0x5c237845d0046 0x4e00a80250076 0x2072011c0790fa9 0x9b426f819d02e2))) (q (q (w 0x1c442af817312aa 0x237c09882cf0046 0x1064259848b038a 0x4c3ac874d0a9a) (w 0xec00b846f08ba 0x3a009c015004a 0x5fc4c885130b06 0x29b44f980b91302)) (q (w 0x1174154854d0b72 0xfdc00681928047 0x8c3ac88d3078a 0x5401d8013002e) (w 0x24245400d804a 0x1e1400b87a10e92 0x4c1c6800c8027 0x19a006c015004a))))) (q (q (q (q (w 0x244032806916c2 0x19ec11f837d03fe 0xac3b48b5b0d3a 0x3400a83a50066) (w 0x3401587a1002e 0xe9c043400d802e 0x77a009c37d0232 0x8e389800d076a)) (q (w 0x107416c836914fd 0x27ec19182c10a26 0x80429e819f03f2 0xcd406c828700ce) (w 0x22143fd8295093a 0x9ec058829f0532 0x1d2c11f816b0b7e 0x159401187290ebe))) (q (q (w 0x15dc2c4801509da 0x32011c017001a 0xdf4332402583be 0x9438880151576) (w 0xc0a012c023076a 0x1fe42378bbf0082 0x180c1608207083a 0x48c08a8221044a)) (q (w 0x1fec2bb8885066a 0x19a016c01704f6 0x8fc0e28045049a 0xc4422d883a8077) (w 0x1c0c304863707ca 0x2c414c803b0e9a 0xcd456e87250e9e 0x9ec44287fb0246)))) (q (q (q (w 0x13b4012822f0432 0x8c0068577002a 0x8f4394802c8047 0x11458a402582c6) (w 0x67c381826b0eba 0x1d7c0bb823f02d6 0xcd40b180b10a9e 0x15dc442827b0ff6)) (q (w 0x943948a350e26 0x2a6c0dd402589da 0x27c06e851f043a 0xa64016854f02ee) (w 0x1fec19a81630162 0xee2bb888504f6 0x28a42ee83e70811 0x1594012803b0112))) (q (q (w 0x54011801709da 0x159417f400d801a 0x2341494023802e 0x8c39186270cfa) (w 0x343c280090d3e 0x80c2b64009802a 0xdbc1858398801b 0xc1c18182dd087e)) (q (w 0x188c31587f9004e 0x9cc577860311c6 0x205c1da88f1034e 0x2bc14e87d50e6e) (w 0xe34234822f0406 0xbdc4954023802e 0x39406680010d4a 0x17bc00b84690ff2)))))) (q (q (q (q (q (w 0x1c4c038868e804b 0xedc013c0150cda 0x1401dc2710772 0x180c2e980250006) (w 0xe00480150c0e 0x26c14f803b0561 0x54276802308d2 0xe3400180170012)) (q (w 0x14400a84ed0046 0xe5c02c40038012 0xe9c008810300d6 0x16e459a837d0232) (w 0x1d643a5868d0cd6 0x44a001c0150006 0x1a3c14388ed02f2 0x163b4866d0e26))) (q (q (w 0x5400280bb0771 0x6ba002c2210402 0x143ac874b010a 0x1dc41ee82b1052a) (w 0x8c00b800304f2 0xe00a84ed0012 0xed43948add0e49 0x2e642d340038006)) (q (w 0x2bc14e89cb090e 0x1605380a90406 0x15fc12e83d901d1 0x178c2ff8205126e) (w 0x8e15881f10c16 0xbec163822d06dd 0x174417180eb0606 0x9a012c6130c46)))) (q (q (q (w 0x9e1dc80150176 0xbe40818b390021 0x1d2c346866b0b72 0x11a400283b9004e) (w 0xc0528017071a 0x1d0a001c0150012 0xc39487250176 0x17dc5214003802a)) (q (w 0x180c16082b7000e 0x20ac11e8115005a 0x22c419a809d08d2 0x9e00b827b0ff6) (w 0x38c011802502ed 0x2a413d809d08d2 0x8e00b8027014e 0x1a3c08781030091))) (q (q (w 0x9600a866d0e26 0xf141cd867f0739 0x9404a80370716 0x7843fa4025814a) (w 0x13c12680610692 0x7fc1be8065003a 0x19ac3a68627006e 0x943a5868d0e22)) (q (w 0x14011819f0e06 0x15dc2c484690876 0x29413d88b1093a 0x5c1c68003004e) (w 0x1600a84ed0012 0x9c00280e3145d 0x54276838d0006 0xe00b800908d2))))) (q (q (q (q (w 0x1a7c0ff81070225 0x1d43ad40058cfa 0xc00a87a10ed6 0x1dac02d80da8047) (w 0x1c8c3ad800501b2 0x54011882b000b 0x2400184690876 0x2843ad4023802e)) (q (w 0xc1a012c7a10ed6 0x18dc1f2832d0662 0x295c0ac857910aa 0x38c0068835013e) (w 0x261c00c829701ba 0x1400b84690406 0x1e4c3a38023004a 0x11a421d80150006))) (q (q (w 0x1da2001c0170012 0xe0c39040058056 0x7442c8348801b 0x19403581ed16c2) (w 0x7fc1be809100d2 0x34015867b0c4e 0xe94029803f000a 0x5c16f821b0466)) (q (w 0xc141f582388033 0x37407188ad0606 0x11a42768ad30032 0x6600b82df0436) (w 0x1714309805d05f5 0xd9a011c5ed0be2 0x206422288b50086 0x4f4111851d0a3e)))) (q (q (q (w 0x5c16f821b08d2 0x63c0d3810c804b 0x24a406387d50e6e 0x5c11e82df0436) (w 0x20641b38444804f 0x894111827f0a3a 0x402f83030052 0x8f416f821b08d2)) (q (w 0x9fc03d4001802e 0x3f40008023004a 0x11a416f823d004e 0x13b403980171252) (w 0x5f2000c019002e 0x223c1d18385125a 0x2a9c08485c7115a 0x24a416f8469018e))) (q (q (w 0xc40be4023802e 0x223c28d838506a2 0xb7c23488ad116a 0x2c22012c0171252) (w 0x9406280350b92 0x6400080a90046 0x5c23482df09da 0x194c08a84dc8003)) (q (w 0x8f40e785fd151a 0x57440c844515ca 0xaec4e187c113be 0x86c000830f000e) (w 0x54276800305be 0x600b800908d2 0xb0453e846f03ad 0x48c14c83350aee))))))))) (q (q (q (q (q (q (q (w 0xe05988b10ff6 0x1e3f383ab02f5 0x2643f89730021 0x563bc84c30f09) (w 0x5e000828b13cd 0x54c0ce8001041d 0x9a40ee834b064a 0x4132855d0832)) (q (w 0x8e0d8800c8033 0x1da43ac820d0d39 0xabc01940258002 0xa741d281d50466) (w 0x7ec0604027804a 0x9c3cc83530066 0x1e8401280c7074a 0x401283a50046))) (q (q (w 0x17e405e82c2804b 0x4a2013c4cd053a 0xb610882150b32 0x14d400b80b90d1d) (w 0x51c25981d5142a 0xbb434740178002 0x1a4a018c0010b86 0xb4c34c846d004e)) (q (w 0xc432e820d078a 0x9e000838b0aca 0xc6a016c0010059 0x10640ba802d02da) (w 0x51c22e8a4b0aba 0x1a7a016c0010716 0xb4013876b041a 0x5e0008025002e)))) (q (q (q (w 0x91a016c0010361 0x40fa816500c2 0xde1068686806b 0x5c01680010e26) (w 0x5c085874a802f 0xee11780250056 0xa2c152853f02d1 0x24a01fc001044e)) (q (w 0xdfc20281f30106 0xb341e0812f007e 0x19ac113828b05da 0x401587550592) (w 0x401581470e96 0x8c00b80250076 0xc200bc001002e 0x792011c001041a))) (q (q (w 0xee3ce80258002 0x1d9c020c20d0d35 0x10e0008017004a 0x1e0419f813905a1) (w 0x14600080850f2e 0x24151837f0101 0xa2c01f83c103ce 0x19e434d82270002)) (q (w 0x10640fd831f0612 0x1d5c3b3808500a2 0x51c00b879d0086 0x9400b879f0002) (w 0xfe1428248802f 0x82411b83a90241 0x15dc11783b5089a 0xce421a404387d2))))) (q (q (q (q (w 0x162413281fb02ea 0x1460008147002e 0x7416a806315cd 0x55c00d819d006a) (w 0x51c1328227015a 0x1a3c336800103aa 0x10ec00b85890b7e 0x1d9200dc74b0eca)) (q (w 0x1d2c00d875f0032 0x85402481928037 0x5d4028831f0676 0x28343af841903f6) (w 0x42768017028e 0x6e3b5801b0e96 0x75411980c10ebd 0xd600d876b0eca))) (q (q (w 0x1f4c26a81410085 0x15dc1198197053a 0x1dac238822f076a 0x12841ff80110686) (w 0x1d84132841b044e 0xf343478001002e 0x6e01a801b074a 0x1bc44f81c709a1)) (q (w 0x19ac1be804f093a 0x8341138157001e 0xe340a3858904ca 0x135c265809d0fa6) (w 0x400b85770e36 0x127444f80b6806b 0x14bc16c8431034a 0x1a341e288810776)))) (q (q (q (w 0xf9c1b280bd006a 0xa741c687d302be 0x8bc1da82650aee 0x40ea8017028e) (w 0x1a7c106875a806b 0xbc432d40438002 0x89c169868d0d26 0x73c11a820102d2)) (q (w 0x2cc1388275065e 0xed41c68147006a 0xd4414e815f045e 0x10c3e985770e36) (w 0xcba01ac001002e 0x12740ce857b0386 0x55c3a78175038a 0x5c132820d044e))) (q (q (w 0x109a024c001028e 0x11a4024868d0032 0x1c6c0af8351006a 0x10c2bb829d0fa6) (w 0xd1c00e4019802e 0x1d541068698806b 0x6600d80010032 0x123c10482e105f9)) (q (w 0x272c479815f0476 0x15dc119829d0e36 0x11a41474049818e 0xb6414a8ac4809f) (w 0x59c03e845503d2 0x4c25b84ff033a 0x3c33e80150f0a 0x99420d822702ae)))))) (q (q (q (q (q (w 0x1a7c00081d5028e 0x3e00b8049009e 0x131c10a81b30069 0x14418f833b024e) (w 0x10640fd8175008a 0x12433b804f0efe 0x3c00b81470b12 0x3e00d80190002)) (q (w 0x5a40ba82270d25 0x148444f8201093a 0x190c092838907da 0x9d40e384d30312) (w 0x25bc4788b1904e2 0x1fbc3e9871b1062 0x106c2bb838d053a 0x10c0008017028e))) (q (q (w 0x5d40288b628027 0x51c00b85890832 0x1e1400ac001044e 0x13b4024804f0d3e) (w 0x6c0078013002e 0x104009c767001f 0x66000800f0eae 0xb9a00dc29d0f3d)) (q (w 0x4113821510fe 0x6c2b18018806b 0xb644794041801e 0x13fc0e6816708aa) (w 0x1a6c33c89db006a 0x5d43cf87a707ce 0x75400d80410f02 0x640638147002e)))) (q (q (q (w 0x4e0008013001e 0xcfc3c081390f3d 0x4c3cb869b002a 0x1c4c007c00f0032) (w 0x401b87108027 0x5a2009c00f0026 0x59c27082710b4a 0x71424e819d1162)) (q (w 0x5c20d8717005e 0x51c113826502ae 0x6d200cc00103aa 0x6456982df034a) (w 0x1c641da841b0e3a 0x5438b401b802e 0xfc00d84ed0336 0x5c38c83b504ca))) (q (q (w 0x1a1c3918001044e 0x1c8c00c8686802b 0x4c00a8469176e 0xb42009c02d001e) (w 0x940008013001e 0x4e0008226801f 0x97a00ac0010275 0x413040178002)) (q (w 0x6e000828a8033 0x2b2017c0010399 0x415a40358002 0x106000806c806f) (w 0x832022c00105d5 0x419940518002 0xe6000803880a7 0x51200fc001003d))))) (q (q (q (q (w 0x409f40598002 0x6000816880b7 0x1f3413a827d0511 0x16c202ec0b30f4e) (w 0x1e5a02fc57d07a2 0x18c0c24065804a 0x19e03b826680c7 0xa842f580971395)) (q (w 0x178418b820904ea 0x35c033805680d7 0x6c0c68bdd003a 0xfdc01a837f11da) (w 0x45c0788112803b 0x15e06b807700c2 0x6e007801b006d 0xd40098057017d))) (q (q (w 0x6c3b487d307ce 0x1d941c5868f0cda 0x6e01687130e96 0x15dc4538271006d) (w 0xe2c018868f0ed2 0x6c276875d0e96 0x16c0ce401b801e 0xd601687108063)) (q (w 0x3200dc0250035 0x4443cb4057805a 0x1dd40d7877680b7 0x22843af4061801e) (w 0x6c00287670042 0x6c0028767029e 0x23cc39a8132800b 0x19e063829d0bf2)))) (q (q (q (w 0x1b6007801b0eba 0x1b4037c02d0e25 0x31c1e4406d800a 0x272a038c29d0036) (w 0x113412986d30a3a 0x1ca4063821d04b6 0x2d1448a8a990ec2 0x1b4235801b093e)) (q (w 0x3c00285770eba 0x15dc038401b80de 0x6c3b380210ebe 0x6c3b3814f000a) (w 0x1dcc3a680bb000b 0x6e0078777001e 0x6c1d2802500c1 0x1d3402886908037))) (q (q (w 0x52a036c00f000a 0x8241974017802e 0x272c1f581cf087e 0x2b1438d815f0476) (w 0x15dc14e80c70fa6 0x3c020801b00da 0x16e409a810a8037 0x8bc00280510d3a)) (q (w 0xeec11888ae8083 0xd941ea80bd0a42 0x105404e834f00d6 0x123c3d3835107ce) (w 0x57c11783b50f9a 0xf1400d829d0aee 0x2f41e9406b800a 0x14403581330d26))))))) (q (q (q (q (q (q (w 0x6c00287a707ce 0x104237806b853a 0x14404a40418036 0x12020c041000a) (w 0x34a02ac04100aa 0x8042e880010596 0x249c13885210c0e 0x17c22d83d50186)) (q (w 0x2741a780ab06ca 0x1a3400987a7082a 0x57c47887510e4a 0x1b600d8577053a) (w 0x3bc33580690339 0x70c138801f020a 0x4c14e805d0166 0x1a3403687510e4a))) (q (q (w 0x3c02080550416 0x1c7200fc041006a 0x1e6451e8755004e 0xd6016800f003e) (w 0x1ac020c02d0e39 0x7c51e8755006a 0x114068401f801e 0xd61e2838b07ee)) (q (w 0x412022c0250ead 0xbc0ce801101e6 0x1a428684e109be 0x8fc0268911037e) (w 0x4600781ff06fa 0x13634d80510009 0x5e0028017003e 0x5e00b801f0089)))) (q (q (q (w 0x5e00b801f00c9 0x10fc019823f0181 0xa7453d823b158a 0x361d2800d018e) (w 0x7e00d8067002d 0x27456982131721 0x15dc3818017069e 0xd2c01840338036)) (q (w 0x14fc29d80ef0002 0x9c401b81050a62 0xfc01980030e2e 0x1c0c1da80170026) (w 0x6438c801b0aee 0x7c3434001801e 0x5c006801f0002 0x7c3d74001805a))) (q (q (w 0x40078017001a 0x3ec38f4001805a 0x36007802d0007 0x6e14e8563002d) (w 0x23cc11d8b8f0f99 0x31c00d8781047e 0xe94006879d053a 0xb438f8005002e)) (q (w 0x102000c0250002 0x400b805b003e 0x3c07d4001804a 0x1a4400e866e801b) (w 0x427680050eee 0x14434e4017801e 0x13b4013401b800a 0x5c235801b0002))))) (q (q (q (q (w 0x8c34340178002 0x5c390800109da 0x19e400e869a802f 0x4002803b09da) (w 0x16401c4017802e 0x12c1bf82c5048a 0x1a4401e82e905e2 0x127c27783630cde)) (q (w 0x190c1f6889f00be 0x134c19581c70c2e 0x1e9c3e6848f09aa 0x13b414e8a0d08e2) (w 0x5c2c483b50002 0x1443434017801e 0xb40268017000a 0x343ac4017804a))) (q (q (w 0x23ba006c017000a 0x9d413e85e10d9e 0x22c41e884d509a6 0x11ac3d387cd103e) (w 0xa743a887250eae 0x1d34000800d093e 0x1d3a00dc00f002e 0x3400d802112de)) (q (w 0x1c4414e80170002 0x52006c02d002e 0x1a00ac5cf0bda 0x11ac00685f9053a) (w 0xe940308001099a 0xe9402b8565001a 0x134c5474007801a 0x4da00bc00d0002)))) (q (q (q (w 0x82424c8a850ad6 0x8ec02384d50a3a 0x2b1410e85f91396 0x1c12787c1018e) (w 0x423580170192 0x159400683a500c2 0x341d28057053a 0x1c024800c800f)) (q (w 0x199408c8008802f 0x22c413886870026 0x16f40028017104e 0x1c2c4800109da) (w 0x1e016800f0aca 0x341d280250005 0xe0078005000e 0xde4029800b05ad))) (q (q (w 0xf9c08c840d031a 0x1400987d30cf2 0x3c000800709da 0x9438f85bd0d36) (w 0x1c001803b09da 0x1daa000c02d0002 0x2a5a001c0010086 0x2f942ca85790d9e)) (q (w 0x15ec00a827d1062 0x40274005893e 0x1e7c00180010e46 0x1daa001c02d0002) (w 0xc3c2875b006a 0x9dc00240078002 0x21140e185170052 0x9c401788a70372)))))) (q (q (w 0x16f424f81190012 0xac3d087930f36 0x1dac34f80130ef2 0xb5a002c00f0002) (w 0xe3c07683a112e2 0x4c0028011011a 0x6400187850d3e 0x3c3b587490056)) (q (w 0x1a7c00280630002 0x31c3a4867d0ed6 0x41da8723000e 0xb4000879f001e) (w 0x4a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  intro h12 h16 h20 h28 h32 h36 h44 h58 h59 h64 h79 h92 h100 h106 h110 h127 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u131 := (R Z3340 u205 205)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2715732 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1235,Z2467,Z3519⟩,⟨Z336,Z1532,Z2686,(R Z3942 u14 14)⟩,⟨(R Z718 u80 80),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2888,Z4044⟩,⟨(R u92 Z1033 92),(R Z2060 u100 100),(R u121 Z3137 121),Z4151⟩⟩,⟨⟨(R u1 Z38 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2563 u58 58) u178 178),Z3668⟩,⟨(R u65 Z447 65),Z1566,Z2765,(R Z3981 u20 20)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1895 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4063⟩,⟨(R u21 Z1077 21),(R (R u106 Z2168 106) u110 110),(R Z3208 u110 110),(R Z4167 u127 127)⟩⟩,⟨⟨(R u1 Z92 1),(R u92 Z1370 92),(R (R Z2615 u59 59) u179 179),Z3756⟩,⟨(R u12 Z516 12),(R u101 (R u65 Z1703 65) 101),Z2798,Z4006⟩,⟨Z921,(R Z1957 u110 110),(R u121 Z2945 121),Z4098⟩,⟨Z1128,Z2221,(R (R Z3314 u96 96) u127 127),Z1128⟩⟩,⟨⟨Z173,(R u85 Z1478 85),Z2649,(R (R Z3900 u8 8) u20 20)⟩,⟨(R u16 (R u12 Z570 12) 16),(R u36 Z1774 36),Z2839,(R (R Z4025 u20 20) u48 48)⟩,⟨(R Z960 u20 20),(R u101 Z1996 101),(R u121 Z3041 121),(R Z4135 u48 48)⟩,⟨(R u85 Z1167 85),(R Z2325 u110 110),Z3428,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1248 57),(R (R Z2483 u80 80) u110 110),Z3525⟩,⟨Z391,Z1544,(R Z2699 u100 100),(R Z3947 u14 14)⟩,⟨(R (R Z723 u80 80) u110 110),(R u37 Z1874 37),Z2906,Z4048⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2086 u42 42),Z3158,Z4155⟩⟩,⟨⟨(R u1 Z45 1),(R u92 Z1326 92),Z2577,Z3694⟩,⟨(R u12 Z473 12),(R (R Z1601 u96 96) u127 127),Z2769,Z3985⟩,⟨(R u85 (R u65 Z862 65) 85),Z1905,(R u121 Z2933 121),(R Z4085 u48 48)⟩,⟨(R u21 Z1083 21),Z2183,Z3227,(R u21 Z1083 21)⟩⟩,⟨⟨(R Z113 u131 131),(R u92 Z1422 92),Z2623,Z3810⟩,⟨Z528,(R u36 Z1725 36),Z2804,Z4010⟩,⟨Z925,(R u37 Z1961 37),(R u121 Z2976 121),(R Z4102 u127 127)⟩,⟨(R u21 Z1133 21),Z2255,Z3319,(R u21 Z1133 21)⟩⟩,⟨⟨Z287,(R u85 Z1488 85),(R u36 Z2655 36),(R Z3905 u8 8)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1791,(R Z2856 u127 127),(R Z4029 u20 20)⟩,⟨Z970,Z2011,(R u92 Z3088 92),(R Z4139 u48 48)⟩,⟨Z1180,Z2394,Z3447,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1271 121),(R (R Z2487 u80 80) u110 110),Z3635⟩,⟨(R Z403 u80 80),(R Z1548 u96 96),(R u37 (R u21 Z2719 21) 37),(R Z3953 u14 14)⟩,⟨(R u79 Z766 79),(R u37 Z1879 37),Z2910,Z4055⟩,⟨(R u85 Z1064 85),(R u121 Z2102 121),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4159⟩⟩,⟨⟨(R u65 Z68 65),Z1355,Z2589,Z3745⟩,⟨(R u106 Z495 106),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2777,Z3992⟩,⟨Z883,(R u37 Z1910 37),(R u121 Z2937 121),Z4089⟩,⟨(R u85 Z1105 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z127 65),(R (R u92 (R Z1441 u76 76) 92) u96 96),Z2641,Z3823⟩,⟨(R u79 Z551 79),(R u106 Z1756 106),Z2813,Z4014⟩,⟨Z932,(R u37 Z1972 37),(R u121 (R u106 Z2980 106) 121),Z4127⟩,⟨(R u21 Z1143 21),(R u37 Z2278 37),Z3325,(R u21 Z1143 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1500,(R u36 Z2664 36),(R Z3911 u8 8)⟩,⟨(R u79 Z648 79),Z1811,Z2863,(R (R Z4033 u20 20) u127 127)⟩,⟨Z981,Z2045,(R u92 Z3097 92),Z4143⟩,⟨(R (R Z1205 u8 8) u20 20),Z2409,Z3495,(R (R Z1205 u8 8) u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1293,(R u121 Z2516 121),Z3661⟩,⟨(R Z429 u137 137),(R u32 Z1557 32),(R u101 (R u85 Z2745 85) 101),(R Z3957 u14 14)⟩,⟨(R (R u79 Z773 79) u80 80),(R u101 Z1889 101),(R u57 Z2925 57),Z4059⟩,⟨(R u85 Z1069 85),(R (R u106 Z2164 106) u110 110),Z3193,Z4163⟩⟩,⟨⟨Z87,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2593,Z3752⟩,⟨(R u106 Z505 106),(R u37 (R u1 Z1677 1) 37),Z2793,(R Z4000 u48 48)⟩,⟨Z903,(R u101 Z1934 101),(R u121 Z2941 121),Z4094⟩,⟨(R u85 Z1109 85),Z2217,Z3304,(R u85 Z1109 85)⟩⟩,⟨⟨Z139,(R u21 Z1449 21),Z2645,Z3868⟩,⟨(R u79 Z557 79),Z1765,Z2824,(R Z4018 u20 20)⟩,⟨Z956,(R u101 Z1986 101),(R u121 Z3028 121),Z4131⟩,⟨(R u85 Z1157 85),(R u37 Z2291 37),Z3385,(R u85 Z1157 85)⟩⟩,⟨⟨Z332,(R u32 Z1511 32),Z2678,(R Z3915 u8 8)⟩,⟨Z702,(R u36 Z1819 36),(R (R Z2881 u64 64) u184 184),Z4040⟩,⟨(R u92 Z1023 92),Z2052,(R u57 Z3111 57),(R Z4147 u127 127)⟩,⟨Z1220,(R u79 Z2417 79),Z3503,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z1239 57),Z2469,Z3521⟩,⟨(R u79 Z343 79),Z1533,Z2688,(R (R Z3943 u14 14) u20 20)⟩,⟨(R (R Z719 u80 80) u110 110),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2895,Z4045⟩,⟨(R u92 Z1035 92),Z2064,(R u121 Z3138 121),Z4152⟩⟩,⟨⟨(R u1 Z39 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2565 u58 58) u178 178),Z3670⟩,⟨Z455,Z1571,Z2766,(R Z3982 u20 20)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1896 101),(R u121 Z2930 121),(R Z4064 u127 127)⟩,⟨(R u21 Z1078 21),(R (R u106 Z2169 106) u110 110),(R Z3209 u110 110),(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u92 Z1373 92),(R (R Z2616 u59 59) u179 179),Z3757⟩,⟨(R u12 Z520 12),(R u101 (R u65 Z1704 65) 101),Z2799,Z4007⟩,⟨Z922,Z1958,(R u121 Z2973 121),Z4099⟩,⟨Z1129,Z2222,(R (R Z3315 u96 96) u127 127),Z1129⟩⟩,⟨⟨Z179,(R u85 Z1481 85),(R u36 Z2650 36),(R Z3901 u8 8)⟩,⟨(R u16 (R u12 Z576 12) 16),(R u36 Z1775 36),Z2842,(R Z4026 u20 20)⟩,⟨Z967,(R u101 Z1997 101),(R Z3050 u127 127),(R Z4136 u48 48)⟩,⟨(R u85 Z1168 85),(R (R Z2350 u42 42) u48 48),Z3443,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u57 Z1251 57),(R (R Z2484 u80 80) u110 110),Z3546⟩,⟨Z392,Z1545,Z2700,(R Z3948 u14 14)⟩,⟨(R u79 Z761 79),(R u37 Z1875 37),Z2907,(R Z4049 u127 127)⟩,⟨(R u85 Z1060 85),(R u121 (R u106 Z2093 106) 121),Z3166,Z4156⟩⟩,⟨⟨(R u65 Z62 65),(R u92 Z1328 92),Z2579,Z3701⟩,⟨(R (R Z484 u14 14) u42 42),(R u32 (R u16 Z1609 16) 32),Z2770,Z3986⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1906 37),(R u121 Z2934 121),(R Z4086 u48 48)⟩,⟨(R u21 Z1085 21),Z2188,Z3231,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u92 Z1424 92),Z2627,Z3817⟩,⟨Z532,(R u36 Z1728 36),Z2806,Z4011⟩,⟨Z927,(R u37 Z1969 37),(R u121 Z2977 121),(R Z4124 u48 48)⟩,⟨(R u21 Z1140 21),(R u106 Z2261 106),Z3321,(R u21 Z1140 21)⟩⟩,⟨⟨Z288,(R u85 Z1490 85),Z2658,(R Z3908 u8 8)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1808,(R Z2858 u127 127),(R Z4030 u20 20)⟩,⟨Z971,(R u36 Z2017 36),(R u92 Z3091 92),(R (R Z4140 u48 48) u127 127)⟩,⟨Z1182,Z2399,Z3449,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1274 121),Z2488,Z3639⟩,⟨(R Z404 u80 80),(R Z1550 u96 96),(R u37 (R u21 Z2720 21) 37),(R Z3954 u14 14)⟩,⟨(R u79 Z768 79),(R u37 Z1882 37),Z2911,(R Z4056 u48 48)⟩,⟨(R u85 Z1065 85),(R u121 Z2106 121),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z4160 u127 127)⟩⟩,⟨⟨(R u65 Z69 65),Z1358,Z2590,Z3746⟩,⟨Z502,Z1659,Z2790,Z3997⟩,⟨Z900,(R u37 Z1911 37),(R u121 Z2938 121),Z4090⟩,⟨(R u85 Z1106 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z128 65),(R (R u92 (R Z1443 u76 76) 92) u96 96),Z2642,Z3825⟩,⟨Z554,Z1757,Z2814,(R Z4015 u127 127)⟩,⟨Z934,(R u37 Z1974 37),(R u121 Z2981 121),Z4128⟩,⟨(R u21 Z1144 21),(R u37 Z2281 37),Z3326,(R u21 Z1144 21)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u15 15),(R u32 Z1501 32),Z2674,(R Z3912 u8 8)⟩,⟨Z654,(R Z1812 u100 100),Z2866,Z4034⟩,⟨Z982,Z2046,Z3099,Z4144⟩,⟨Z1214,(R u79 Z2412 79),Z3496,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1296,Z2541,Z3663⟩,⟨(R u65 Z434 65),(R u32 Z1558 32),(R u101 (R u85 Z2746 85) 101),(R Z3958 u14 14)⟩,⟨(R (R u79 Z774 79) u80 80),(R u101 Z1890 101),(R u57 Z2926 57),Z4060⟩,⟨(R u85 Z1073 85),(R (R u106 Z2165 106) u110 110),Z3199,(R Z4164 u127 127)⟩⟩,⟨⟨Z88,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2594,Z3753⟩,⟨(R Z506 u76 76),(R u37 (R u1 Z1678 1) 37),Z2794,Z4002⟩,⟨(R Z904 u20 20),(R u101 Z1937 101),(R u121 Z2942 121),Z4095⟩,⟨(R u85 Z1110 85),Z2218,Z3307,(R u85 Z1110 85)⟩⟩,⟨⟨Z141,(R u21 Z1452 21),Z2646,(R (R Z3896 u8 8) u14 14)⟩,⟨Z558,(R u36 Z1770 36),Z2829,(R Z4020 u20 20)⟩,⟨(R Z957 u20 20),(R u101 Z1987 101),(R u121 Z3029 121),(R Z4132 u127 127)⟩,⟨(R u85 Z1158 85),(R u101 Z2316 101),Z3390,(R u85 Z1158 85)⟩⟩,⟨⟨Z333,(R u32 Z1513 32),Z2680,(R Z3916 u8 8)⟩,⟨Z703,(R u36 Z1822 36),(R (R Z2884 u64 64) u184 184),(R Z4041 u48 48)⟩,⟨(R u92 Z1026 92),Z2053,(R u57 Z3112 57),Z4148⟩,⟨Z1221,(R u79 Z2421 79),Z3505,Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z1242 57),Z2478,Z3522⟩,⟨(R u79 Z344 79),Z1536,Z2691,(R Z3944 u14 14)⟩,⟨(R (R Z720 u80 80) u110 110),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2901,Z4046⟩,⟨Z1038,(R u57 Z2076 57),(R u121 Z3150 121),(R Z4153 u127 127)⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2566 u58 58) u178 178),Z3689⟩,⟨Z459,(R u79 Z1591 79),Z2767,Z3983⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1898 101),(R u121 Z2931 121),Z4083⟩,⟨(R u21 Z1080 21),Z2170,(R Z3210 u110 110),(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u92 Z1375 92),(R (R Z2618 u59 59) u179 179),Z3773⟩,⟨(R u12 Z521 12),Z1712,Z2802,Z4008⟩,⟨Z923,(R u37 Z1959 37),(R u121 Z2974 121),Z4100⟩,⟨(R u21 Z1130 21),(R u106 Z2250 106),Z3317,(R u21 Z1130 21)⟩⟩,⟨⟨Z284,(R u85 Z1482 85),Z2652,(R Z3902 u8 8)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1782,Z2851,(R Z4027 u20 20)⟩,⟨Z968,(R u101 Z1998 101),Z3052,(R Z4137 u48 48)⟩,⟨(R u85 Z1170 85),(R (R (R Z2351 u14 14) u42 42) u48 48),Z3445,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u121 Z1265 121),(R (R Z2485 u80 80) u110 110),Z3613⟩,⟨(R Z400 u80 80),Z1546,(R u37 (R u21 Z2710 21) 37),(R Z3951 u14 14)⟩,⟨(R u79 Z763 79),(R u37 Z1876 37),Z2908,Z4051⟩,⟨(R u85 Z1061 85),(R u121 (R u106 Z2096 106) 121),Z3178,Z4157⟩⟩,⟨⟨(R u65 Z65 65),Z1339,Z2586,Z3703⟩,⟨Z491,(R u32 (R u16 Z1614 16) 32),Z2771,Z3990⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1907 37),(R u121 Z2935 121),Z4087⟩,⟨(R u85 Z1103 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u92 Z1429 92),Z2630,Z3820⟩,⟨(R Z538 u15 15),(R Z1737 u42 42),Z2811,Z4012⟩,⟨Z929,(R u37 Z1970 37),(R u121 (R u106 Z2978 106) 121),Z4125⟩,⟨(R u21 Z1141 21),(R (R Z2274 u76 76) u100 100),Z3322,(R u21 Z1141 21)⟩⟩,⟨⟨Z290,(R u85 Z1493 85),(R u36 Z2659 36),(R (R Z3909 u8 8) u48 48)⟩,⟨(R u79 Z645 79),Z1809,Z2859,(R Z4031 u20 20)⟩,⟨Z972,(R u36 Z2023 36),(R u92 Z3093 92),Z4141⟩,⟨(R u32 Z1191 32),(R (R Z2404 u15 15) u48 48),Z3488,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1277 121),(R u57 Z2490 57),Z3641⟩,⟨(R Z405 u80 80),Z1553,(R u101 (R u85 Z2736 85) 101),(R Z3955 u14 14)⟩,⟨(R (R u79 Z771 79) u80 80),(R u37 Z1885 37),(R u57 Z2923 57),Z4057⟩,⟨(R u85 Z1066 85),(R u106 Z2147 106),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4161 u127 127)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2591,Z3747⟩,⟨(R u106 Z503 106),(R u37 (R u1 Z1666 1) 37),Z2791,Z3998⟩,⟨Z901,(R u37 Z1913 37),(R u121 Z2939 121),Z4092⟩,⟨(R u85 Z1107 85),(R (R Z2196 u59 59) u171 171),Z3301,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z129 65),(R (R u92 (R Z1445 u76 76) 92) u96 96),Z2643,Z3854⟩,⟨(R u79 Z555 79),(R u106 Z1758 106),Z2815,(R Z4016 u127 127)⟩,⟨Z936,(R Z1983 u167 167),(R u121 (R u106 Z2982 106) 121),Z4129⟩,⟨(R Z1154 u151 151),(R u37 Z2287 37),Z3327,(R Z1154 u151 151)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u15 15),(R u32 Z1504 32),Z2675,(R Z3913 u8 8)⟩,⟨(R u79 Z660 79),(R Z1813 u100 100),Z2869,Z4036⟩,⟨(R u92 Z1017 92),Z2047,Z3105,Z4145⟩,⟨Z1215,Z2413,Z3500,Z1215⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1305,Z2560,Z3665⟩,⟨(R u65 Z437 65),(R u32 Z1560 32),Z2753,(R Z3959 u14 14)⟩,⟨(R (R u79 Z775 79) u80 80),(R u101 Z1891 101),(R u57 Z2927 57),Z4061⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R u106 Z2166 106) u110 110),(R Z3205 u110 110),Z4165⟩⟩,⟨⟨(R u1 Z90 1),(R u92 Z1368 92),Z2610,Z3754⟩,⟨Z512,(R u101 (R u65 Z1692 65) 101),Z2796,Z4003⟩,⟨(R Z906 u20 20),(R u101 Z1938 101),(R u121 Z2943 121),Z4096⟩,⟨(R u85 Z1111 85),Z2219,(R (R Z3312 u96 96) u127 127),(R u85 Z1111 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R Z1470 u157 157),Z2647,(R Z3898 u8 8)⟩,⟨(R u16 (R u12 Z566 12) 16),(R u36 Z1771 36),Z2830,(R Z4021 u20 20)⟩,⟨(R Z958 u20 20),(R u101 Z1988 101),(R u121 Z3039 121),(R Z4133 u48 48)⟩,⟨(R u85 Z1159 85),(R u101 Z2317 101),Z3417,(R u85 Z1159 85)⟩⟩,⟨⟨(R u79 Z334 79),(R u32 Z1515 32),Z2682,(R (R Z3917 u8 8) u127 127)⟩,⟨Z705,(R u36 Z1825 36),(R (R Z2885 u64 64) u184 184),Z4042⟩,⟨(R u92 Z1029 92),Z2057,(R u57 Z3117 57),Z4149⟩,⟨Z1224,(R u79 Z2426 79),Z3506,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z1245 57),(R Z2482 u110 110),Z3524⟩,⟨(R u79 Z346 79),Z1543,(R Z2696 u100 100),(R Z3945 u14 14)⟩,⟨(R (R Z721 u80 80) u110 110),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2902,Z4047⟩,⟨(R u21 Z1046 21),(R u57 Z2080 57),(R Z3155 u127 127),Z4154⟩⟩,⟨⟨(R u1 Z44 1),(R u92 Z1325 92),(R (R Z2567 u58 58) u178 178),Z3690⟩,⟨(R u12 Z462 12),(R u79 Z1596 79),Z2768,Z3984⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2932 121),Z4084⟩,⟨(R u21 Z1081 21),Z2181,Z3225,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1393,(R (R Z2619 u59 59) u179 179),Z3774⟩,⟨(R u12 Z522 12),(R u36 Z1724 36),Z2803,Z4009⟩,⟨Z924,(R u37 Z1960 37),(R u121 (R u106 Z2975 106) 121),(R Z4101 u127 127)⟩,⟨(R u21 Z1131 21),(R u106 Z2252 106),Z3318,(R u21 Z1131 21)⟩⟩,⟨⟨Z285,(R u85 Z1487 85),(R u36 Z2653 36),(R Z3904 u8 8)⟩,⟨Z618,Z1785,(R Z2853 u127 127),(R Z4028 u20 20)⟩,⟨Z969,Z2009,(R u92 Z3085 92),(R Z4138 u48 48)⟩,⟨(R u85 Z1171 85),Z2382,Z3446,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 Z1268 121),(R Z2486 u80 80),Z3632⟩,⟨(R Z401 u80 80),(R Z1547 u96 96),(R u37 (R u21 Z2716 21) 37),(R (R Z3952 u14 14) u48 48)⟩,⟨(R u79 Z764 79),(R u37 Z1878 37),Z2909,Z4052⟩,⟨(R u85 Z1062 85),(R u121 (R u106 Z2100 106) 121),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4158⟩⟩,⟨⟨(R u65 Z67 65),Z1341,Z2588,Z3742⟩,⟨(R u106 Z492 106),(R u32 (R u16 Z1620 16) 32),Z2776,Z3991⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1908 37),(R u121 Z2936 121),Z4088⟩,⟨(R u85 Z1104 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u92 Z1435 92),Z2639,Z3821⟩,⟨(R u79 Z550 79),(R u106 Z1755 106),Z2812,Z4013⟩,⟨Z930,(R u37 Z1971 37),(R u121 Z2979 121),Z4126⟩,⟨(R u21 Z1142 21),Z2276,Z3323,(R u21 Z1142 21)⟩⟩,⟨⟨Z293,Z1496,(R u36 Z2661 36),(R Z3910 u8 8)⟩,⟨(R u79 Z647 79),Z1810,Z2862,(R Z4032 u20 20)⟩,⟨Z980,(R (R Z2035 u8 8) u48 48),(R u92 Z3096 92),Z4142⟩,⟨(R u32 Z1197 32),(R (R Z2406 u15 15) u48 48),Z3491,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1288,Z2511,Z3651⟩,⟨(R u1 Z417 1),(R u32 Z1554 32),(R u101 (R u85 Z2742 85) 101),(R Z3956 u14 14)⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57),Z4058⟩,⟨(R u85 Z1068 85),(R u106 Z2158 106),Z3186,Z4162⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2592,Z3749⟩,⟨(R u106 Z504 106),(R u37 (R u1 Z1672 1) 37),Z2792,(R Z3999 u48 48)⟩,⟨Z902,(R u101 Z1932 101),(R u121 Z2940 121),Z4093⟩,⟨(R u85 Z1108 85),Z2214,Z3302,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R u92 (R Z1446 u76 76) 92) u96 96),Z2644,Z3866⟩,⟨(R u79 Z556 79),(R Z1761 u100 100),Z2823,(R Z4017 u20 20)⟩,⟨Z954,(R u101 Z1985 101),(R u121 Z3027 121),Z4130⟩,⟨(R u85 Z1156 85),(R u37 Z2290 37),Z3328,(R u85 Z1156 85)⟩⟩,⟨⟨(R u79 Z331 79),Z1507,Z2677,(R Z3914 u8 8)⟩,⟨(R Z669 u69 69),(R Z1814 u100 100),(R (R Z2880 u64 64) u184 184),Z4037⟩,⟨(R u92 Z1020 92),Z2051,(R u57 Z3106 57),Z4146⟩,⟨Z1218,(R u79 Z2415 79),Z3501,Z1218⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2562 u58 58) u178 178),Z3666⟩,⟨(R u65 Z440 65),(R u32 Z1562 32),Z2764,(R (R Z3960 u14 14) u127 127)⟩,⟨Z830,(R u101 Z1894 101),(R u57 Z2928 57),Z4062⟩,⟨Z1076,(R u106 Z2167 106),(R Z3207 u110 110),(R Z4166 u127 127)⟩⟩,⟨⟨(R u1 Z91 1),(R u92 Z1369 92),Z2613,Z3755⟩,⟨(R u12 Z515 12),(R u101 (R u65 Z1698 65) 101),Z2797,Z4004⟩,⟨Z920,(R u101 Z1941 101),(R u121 Z2944 121),Z4097⟩,⟨(R u85 Z1112 85),Z2220,(R (R Z3313 u96 96) u127 127),(R u85 Z1112 85)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u85 Z1475 85),Z2648,(R Z3899 u8 8)⟩,⟨(R u12 Z567 12),(R u36 Z1773 36),Z2838,(R Z4024 u20 20)⟩,⟨(R Z959 u20 20),(R u101 Z1995 101),(R u121 Z3040 121),(R Z4134 u48 48)⟩,⟨(R u85 Z1166 85),(R u101 Z2322 101),Z3420,(R u85 Z1166 85)⟩⟩,⟨⟨(R u79 Z335 79),Z1518,Z2684,(R Z3941 u14 14)⟩,⟨Z714,(R u36 Z1828 36),Z2887,Z4043⟩,⟨(R u92 Z1030 92),(R Z2058 u100 100),(R u57 Z3118 57),Z4150⟩,⟨Z1227,(R Z2429 u127 127),Z3517,Z1227⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
