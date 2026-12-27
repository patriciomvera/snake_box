import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s2596664 : Store4 := (node (node (node (node (node (lf 57349) (lf 7449468943) (lf 118761685926038) (lf 3408169)) (node (lf 11610988677) (lf 1474728) (lf 1153045214430625952) (lf 3178845)) (node (lf 153933775536136) (lf 6912860231) (lf 132507057627309) (lf 12080930868)) (node (lf 1368103) (lf 14027448463) (lf 68726792364093) (lf 126458065109076))) (node (node (lf 2483101701) (lf 3288703017) (lf 16846135515) (lf 3391797)) (node (lf 7674638256168252850316) (lf 8389107771) (lf 13208364209916567371846) (lf 3424615)) (node (lf 990895282853200020) (lf 5436399625) (lf 16040911023) (lf 16107044899)) (node (lf 57727112241161) (lf 62128917192721) (lf 17181819070) (lf 131956428636256))) (node (node (lf 2617434119) (lf 1080961229026328744) (lf 15101305051) (lf 3473729)) (node (lf 3556941843) (lf 516155) (lf 62129454243881) (lf 3359091)) (node (lf 1318945) (lf 1695939) (lf 9445818464106941382832) (lf 16644374568)) (node (lf 10994736881380318609442) (lf 6107619411) (lf 3227907) (lf 16913465468))) (node (node (lf 73735) (lf 1387141674136010772) (lf 53332690001999) (lf 3260747)) (node (lf 5838659603) (lf 811075) (lf 1007723) (lf 3383707)) (node (lf 1466531) (lf 14027432077) (lf 17249018089) (lf 14362894422)) (node (lf 7315365933) (lf 121510599237829) (lf 3522833) (lf 7315365933)))) (node (node (node (lf 1106053) (lf 16040468655) (lf 123709622509781) (lf 3522857)) (node (lf 9731956871) (lf 4228358203) (lf 1892579) (lf 3318163)) (node (lf 1532059) (lf 56630687948871) (lf 9298240007368015970476) (lf 1597603)) (node (lf 6912548903) (lf 1071971074416623758) (lf 14020088513050138345532) (lf 16644735060))) (node (node (lf 4630814725) (lf 3288670225) (lf 1810525) (lf 3522869)) (node (lf 1543675923) (lf 8389107757) (lf 13208364209366475784230) (lf 3178861)) (node (lf 10805797015) (lf 7047094281) (lf 1974385) (lf 16912449571)) (node (lf 10920940892388331929608) (lf 132506252353741) (lf 17249050849) (lf 15772467302))) (node (node (lf 10134560903) (lf 3557187603) (lf 123709890928845) (lf 3227973)) (node (lf 5704687637) (lf 4228358193) (lf 16712016103) (lf 3252619)) (node (lf 6509830161) (lf 1053962173398220994) (lf 1007667) (lf 116560312827956)) (node (lf 1925293) (lf 14295916691) (lf 3318163) (lf 1925293))) (node (node (lf 2751602697) (lf 12685058213) (lf 53332690051153) (lf 3375445)) (node (lf 5838659603) (lf 1859779) (lf 2056427) (lf 9664225296)) (node (lf 29139809902597) (lf 15906611405) (lf 2056315) (lf 15436636262)) (node (lf 12684992677) (lf 990909030104334484) (lf 3408153) (lf 12684992677)))) (node (node (node (lf 1204359) (lf 12819226767) (lf 123159866687700) (lf 3260715)) (node (lf 13892722831) (lf 12685107355) (lf 129757943185572) (lf 3473761)) (node (lf 10403094669) (lf 127007486173319) (lf 13503516619794991923246) (lf 14362632278)) (node (lf 88859811084653856798556166) (lf 62128917192783) (lf 1153060609606910140) (lf 14362173526))) (node (node (lf 11074183301) (lf 91882494582086001678942224) (lf 53332555767885) (lf 3473719)) (node (lf 12013707411) (lf 139100906021045) (lf 131407143297191) (lf 3342703)) (node (lf 10403111055) (lf 1477237857080344584) (lf 13577312605488510795824) (lf 13087604776)) (node (lf 11342766217) (lf 1080987069898670284) (lf 141304224751857) (lf 16107044971))) (node (node (lf 13355835527) (lf 12148170899) (lf 15101305037) (lf 3408201)) (node (lf 117110136283283) (lf 175926021685296) (lf 136904835915945) (lf 3309947)) (node (lf 15100813457) (lf 7315529805) (lf 1666398938913718322) (lf 12080472116)) (node (lf 1532067) (lf 8043744303020015894674) (lf 3449251) (lf 1532067))) (node (node (lf 92918464454791) (lf 4228276263) (lf 1585320401323032608) (lf 3490133)) (node (lf 117657878806662) (lf 11953868503918561476612) (lf 68726792233005) (lf 123154966773776)) (node (lf 95119098552453) (lf 6376005711) (lf 2072827) (lf 16107044931)) (node (lf 15906218125) (lf 52232641372183) (lf 3522841) (lf 15906218125)))) (node (node (node (lf 1597587) (lf 1450033) (lf 1794139) (lf 3211569)) (node (lf 82209907429036952849072136) (lf 16845856923) (lf 1892455) (lf 3228003)) (node (lf 14832377997) (lf 1035945575395639430) (lf 16175194319) (lf 15436374118)) (node (lf 783718705347707014) (lf 53331750395921) (lf 17249034479) (lf 138552827412566))) (node (node (lf 1105927) (lf 97318390276241) (lf 12839366271999406669900) (lf 3244349)) (node (lf 12013756563) (lf 16980091061) (lf 1071984270166769830) (lf 3457393)) (node (lf 104464343318678) (lf 1695949) (lf 141303419347153) (lf 126455112319016)) (node (lf 15637749897) (lf 1728595) (lf 1157563659344281824) (lf 16912449643))) (node (node (lf 7305658333200028598407) (lf 33538661720085) (lf 16980353237) (lf 3539273)) (node (lf 117110136283269) (lf 1597507) (lf 136905372803241) (lf 3441021)) (node (lf 417827) (lf 100344827939109294114897932) (lf 1859795) (lf 138550545711156)) (node (lf 4094042157) (lf 1531274456545771540) (lf 3383707) (lf 4094042157))) (node (node (lf 9731940485) (lf 170427658059798) (lf 123709622460577) (lf 3424599)) (node (lf 1261025489326342152) (lf 14295801989) (lf 16175177933) (lf 138548129792016)) (node (lf 12148121765) (lf 7449862223) (lf 2056379) (lf 16912449603)) (node (lf 4228259887) (lf 1540282755446259734) (lf 3211559) (lf 4228259887))))) (node (node (node (node (lf 155655) (lf 11879702695) (lf 972895731106496662) (lf 3424553)) (node (lf 13758734477) (lf 2031796) (lf 1153045214162190496) (lf 3277149)) (node (lf 1269787) (lf 6912925767) (lf 16980484301) (lf 548899)) (node (lf 3154452519) (lf 16040714439) (lf 1711436586065690716) (lf 14227955796))) (node (node (lf 4630585349) (lf 62125695672361) (lf 14832853147) (lf 3424565)) (node (lf 7674638256168252850312) (lf 68723570860085) (lf 13208364209916567371814) (lf 3457383)) (node (lf 990895282853200012) (lf 7047012361) (lf 131407143362735) (lf 16107462768)) (node (lf 10920688686960707141640) (lf 132506252353743) (lf 16779165886) (lf 16644833376))) (node (node (lf 4764917767) (lf 1466419) (lf 139103053766869) (lf 3506497)) (node (lf 5704425491) (lf 516143) (lf 7047274537) (lf 3391859)) (node (lf 270353) (lf 1794255) (lf 9445818463007429755056) (lf 138549740404776)) (node (lf 1433773) (lf 5839151123) (lf 3252619) (lf 1433773))) (node (node (lf 1140924421) (lf 12685058227) (lf 1576312652513886286) (lf 3293515)) (node (lf 188423) (lf 1614019) (lf 1941739) (lf 10939924496)) (node (lf 1859747) (lf 14832738501) (lf 17249018073) (lf 15033172035)) (node (lf 11879686309) (lf 990910679573217476) (lf 3522835) (lf 11879686309)))) (node (node (node (lf 1204357) (lf 12819226791) (lf 136903762043093) (lf 3162411)) (node (lf 96216999387271) (lf 4094124083) (lf 15906709701) (lf 3375457)) (node (lf 1794203) (lf 56630687883271) (lf 1957999) (lf 14227767331)) (node (lf 3154436103) (lf 1712209) (lf 1711436585126035516) (lf 138552693194836))) (node (node (lf 11074084997) (lf 7583703081) (lf 53332555817045) (lf 3359031)) (node (lf 82814444134824463330082835) (lf 68723570810925) (lf 131407277777095) (lf 3309933)) (node (lf 12819112091) (lf 1477237857751449668) (lf 62129722499121) (lf 16912769148)) (node (lf 10920940892388331913224) (lf 123709085556881) (lf 17249018097) (lf 131956831289446))) (node (node (lf 11208302727) (lf 483379) (lf 139103322218709) (lf 3293509)) (node (lf 10182981059645083369476) (lf 4228358177) (lf 15638257833) (lf 3449251)) (node (lf 1319057) (lf 1679437) (lf 811091) (lf 117659824472116)) (node (lf 1433763) (lf 14698602707) (lf 3326211) (lf 1433763))) (node (node (lf 139273) (lf 12685058197) (lf 53332690051105) (lf 3391829)) (node (lf 5838659591) (lf 1613893) (lf 1941613) (lf 13087408144)) (node (lf 10773096719422698307588) (lf 15906480269) (lf 8389615707) (lf 876611)) (node (lf 11611185293) (lf 990910679573102740) (lf 3424537) (lf 11611185293)))) (node (node (node (lf 1335431) (lf 16040583343) (lf 136354006221012) (lf 3309867)) (node (lf 11745222791) (lf 16845873339) (lf 127558517031076) (lf 3490145)) (node (lf 14832328845) (lf 127008023044231) (lf 16175194343) (lf 15033172003)) (node (lf 127005338443943) (lf 6510223437) (lf 1153060609606779068) (lf 15772336214))) (node (node (lf 13221666949) (lf 97318524493969) (lf 68725987057749) (lf 3506487)) (node (lf 14161191059) (lf 16980091067) (lf 1071984270166999238) (lf 3375473)) (node (lf 12819062935) (lf 1477237857751449608) (lf 13577312605488242360368) (lf 116559507521576)) (node (lf 11879653541) (lf 1008921229322190992) (lf 141304224751841) (lf 16108052592))) (node (node (lf 11208417415) (lf 12550824083) (lf 16980386013) (lf 3424585)) (node (lf 12147925125) (lf 175926021685280) (lf 16712081641) (lf 3375485)) (node (lf 1335331) (lf 6241755205) (lf 2056419) (lf 15772057652)) (node (lf 1053944579064430754) (lf 1744981) (lf 3514795) (lf 1053944579064430754))) (node (node (lf 92918464454789) (lf 4228177943) (lf 123709890961617) (lf 3539285)) (node (lf 2214780949) (lf 14295867589) (lf 13429734148749316948012) (lf 126453501706256)) (node (lf 11611218085) (lf 7449747535) (lf 16980599003) (lf 16107724912)) (node (lf 8707709976289488437388) (lf 1540282755446358086) (lf 3244315) (lf 8707709976289488437388)))) (node (node (node (lf 873787397950718084) (lf 3288719401) (lf 6376104027) (lf 3244337)) (node (lf 6493974569610265067656) (lf 9224227824150620029082) (lf 57731273482279) (lf 3342691)) (node (lf 14832607393) (lf 5436399685) (lf 16175194287) (lf 1925155)) (node (lf 1035920284480454790) (lf 7584096337) (lf 17181917422) (lf 126458870415456))) (node (node (lf 2617319431) (lf 132503030833321) (lf 12839492374438441861196) (lf 3375425)) (node (lf 14161240211) (lf 16980091053) (lf 1071983720075411622) (lf 3482023)) (node (lf 104464343318670) (lf 1679555) (lf 141303419117745) (lf 11275165736)) (node (lf 8560081976655523119240) (lf 5839167571) (lf 3162371) (lf 16913358972))) (node (node (lf 1122313) (lf 1387141674136125476) (lf 16980353229) (lf 3162443)) (node (lf 954862087049461892) (lf 565315) (lf 893035) (lf 3473789)) (node (lf 811043) (lf 14027432133) (lf 1859763) (lf 14227767363)) (node (lf 7315267629) (lf 1531270608053633044) (lf 3293453) (lf 7315267629))) (node (node (lf 95117487743109) (lf 170428463366166) (lf 1153045214430691536) (lf 3473751)) (node (lf 153933775552532) (lf 954875284410613892) (lf 16175177901) (lf 11274616867)) (node (lf 11611185285) (lf 6375989263) (lf 16846119099) (lf 16913031292)) (node (lf 7449485359) (lf 119311441748167) (lf 3227943) (lf 7449485359))))) (node (node (node (node (lf 548871) (lf 12819243183) (lf 118761685827734) (lf 3457321)) (node (lf 1171471) (lf 2031784) (lf 1859683) (lf 3342685)) (node (lf 155037179535378) (lf 5839052807) (lf 16980484269) (lf 1597475)) (node (lf 56628003282983) (lf 13893165199) (lf 1711436586065690684) (lf 15772319828))) (node (node (lf 2483200005) (lf 3288702993) (lf 14698569883) (lf 3473717)) (node (lf 7674638256168252833928) (lf 4094074925) (lf 13208337187768711561254) (lf 3506535)) (node (lf 990895282450497676) (lf 5436383241) (lf 16040714415) (lf 2031651)) (node (lf 10920940892388331929636) (lf 123709085573265) (lf 17249050873) (lf 138553498501216))) (node (node (lf 4765048839) (lf 434227) (lf 14832853205) (lf 3522881)) (node (lf 3556941829) (lf 1564859) (lf 7584161833) (lf 3506547)) (node (lf 6509830161) (lf 1925327) (lf 1007715) (lf 12080144436)) (node (lf 1417379) (lf 14430150867) (lf 3260675) (lf 1417379))) (node (node (lf 2751537157) (lf 12148170917) (lf 1576312102422495310) (lf 3342667)) (node (lf 5838659591) (lf 1630403) (lf 1958123) (lf 92368640737296)) (node (lf 1351717) (lf 15906480325) (lf 16712016089) (lf 15033983072)) (node (lf 12685025453) (lf 990910679573217428) (lf 3277077) (lf 12685025453)))) (node (node (node (lf 1335429) (lf 11745419407) (lf 136904298930391) (lf 3195179)) (node (lf 113809185431687) (lf 94905178124558541550665754) (lf 15906414757) (lf 3408225)) (node (lf 12550627475) (lf 127008023109831) (lf 62129856897103) (lf 14228414548)) (node (lf 6912598055) (lf 6510223439) (lf 139105067180253) (lf 123159664394326))) (node (node (lf 13221568645) (lf 62125695639569) (lf 68725987057755) (lf 3408183)) (node (lf 10134659219) (lf 11658900734477227950124) (lf 128108608413863) (lf 3342701)) (node (lf 10805764239) (lf 1477224662940811272) (lf 13577312605488510992464) (lf 98967321215016)) (node (lf 11342766245) (lf 132505178579089) (lf 17249018081) (lf 16644882534))) (node (node (lf 13355786375) (lf 417811) (lf 15101305045) (lf 3342661)) (node (lf 12147925139) (lf 4228259873) (lf 136905372803303) (lf 3187075)) (node (lf 1843361) (lf 5436448837) (lf 811059) (lf 123157382692916)) (node (lf 1532079) (lf 14430134419) (lf 3350935) (lf 1532079))) (node (node (lf 2751602697) (lf 12148056213) (lf 1585320401457348640) (lf 3424597)) (node (lf 14429642899) (lf 5704884293) (lf 68727060930637) (lf 116557896908816)) (node (lf 10773132750418740527108) (lf 8707854109071898083468) (lf 8389615675) (lf 1925187)) (node (lf 15906218149) (lf 1761367) (lf 3473689) (lf 15906218149)))) (node (node (node (lf 1597575) (lf 16040452239) (lf 136354476007638) (lf 3326251)) (node (lf 1187857) (lf 12819325107) (lf 129757540286628) (lf 3514795)) (node (lf 14832607387) (lf 963883583311200390) (lf 132507192058063) (lf 15033720928)) (node (lf 127004935774343) (lf 7583965261) (lf 1139548160517701820) (lf 131955757547606))) (node (node (lf 13221798021) (lf 132503030849705) (lf 68725987057741) (lf 3522871)) (node (lf 10403111059) (lf 12685058221) (lf 1071984270166999206) (lf 3408241)) (node (lf 12819030159) (lf 1477237857751433224) (lf 13577312604388730732592) (lf 117659019165736)) (node (lf 11342749833) (lf 1080987069898670224) (lf 141304224686305) (lf 2031723))) (node (node (lf 13355901063) (lf 837768498751226002) (lf 139103053717709) (lf 3457353)) (node (lf 14295408773) (lf 175926021586976) (lf 16175145129) (lf 3391869)) (node (lf 303139) (lf 7315497029) (lf 2056403) (lf 131953475846196)) (node (lf 1417261) (lf 51132995510293) (lf 3547567) (lf 1417261))) (node (node (lf 92368171745412) (lf 170428463464486) (lf 123709890961569) (lf 3359063)) (node (lf 1543675913) (lf 117111747289221) (lf 13429788191944845393964) (lf 131951059927056)) (node (lf 12148088997) (lf 6375989319) (lf 16980598971) (lf 2031683)) (node (lf 1433647) (lf 1540282755446358038) (lf 3178789) (lf 1433647)))) (node (node (node (lf 1089541) (lf 3288719377) (lf 6376087635) (lf 3309873)) (node (lf 7674566190327676371080) (lf 1548349) (lf 57731273252903) (lf 3359079)) (node (lf 846764701211852940) (lf 7047012421) (lf 132507191861423) (lf 1335403)) (node (lf 1035923583015338118) (lf 6510223377) (lf 140754267521214) (lf 15033262176))) (node (node (lf 4764803079) (lf 132503030833297) (lf 12839492372788973043788) (lf 3408193)) (node (lf 7748434236364146507923) (lf 1135011022429913260) (lf 1908841) (lf 3506545)) (node (lf 104464343285902) (lf 1794253) (lf 9445818464107210014896) (lf 15771959336)) (node (lf 876589) (lf 6107603027) (lf 3187075) (lf 16644964464))) (node (node (lf 1140924423) (lf 1387141674136125460) (lf 9298167940976811344076) (lf 3195211)) (node (lf 1237015) (lf 581699) (lf 909419) (lf 3506557)) (node (lf 1351843) (lf 14832771277) (lf 1728691) (lf 14228676692)) (node (lf 4094009381) (lf 1531274456545656852) (lf 3244303) (lf 4094009381))) (node (node (lf 11611021453) (lf 1396149972701069334) (lf 1013430876934635680) (lf 3490135)) (node (lf 153933104447496) (lf 1630279) (lf 139104396091597) (lf 11275624488)) (node (lf 12148056197) (lf 14027448519) (lf 2072701) (lf 117661971955796)) (node (lf 4228243495) (lf 118211661586583) (lf 3309863) (lf 4228243495))))) (node (node (node (node (lf 9518817198302440767492) (lf 11879702671) (lf 118211594469526) (lf 3506473)) (node (lf 1216014783430647814) (lf 1531963) (lf 13060772241828601151522) (lf 3211615)) (node (lf 1269907) (lf 6912794631) (lf 15906480301) (lf 1335363)) (node (lf 2751782919) (lf 16040714383) (lf 1711436586065559612) (lf 131955623329876))) (node (node (lf 4630683653) (lf 7583703085) (lf 1126020867820241050) (lf 3506485)) (node (lf 1204243) (lf 8389107765) (lf 13208364209916567142438) (lf 3539303)) (node (lf 990895282853150860) (lf 7046995977) (lf 8855513644349823500462) (lf 2031779)) (node (lf 10920940888539839889416) (lf 132505178595473) (lf 17249050865) (lf 15435915366))) (node (node (lf 79187223900077411688054791) (lf 3959857203) (lf 16980353243) (lf 3547567)) (node (lf 5704425477) (lf 1564847) (lf 16175145191) (lf 3539315)) (node (lf 794657) (lf 1794243) (lf 1007699) (lf 13087703092)) (node (lf 1532077) (lf 14698586323) (lf 3293443) (lf 1532077))) (node (node (lf 73733) (lf 12148170901) (lf 1843297) (lf 3457357)) (node (lf 712727) (lf 1728707) (lf 1925347) (lf 98965710602256)) (node (lf 29140078370853) (lf 13758931085) (lf 140754200363224) (lf 15435874371)) (node (lf 15906250925) (lf 972894631594852500) (lf 3375385) (lf 15906250925)))) (node (node (node (lf 1597573) (lf 16040452263) (lf 136904298930389) (lf 3244331)) (node (lf 11745239183) (lf 12819341499) (lf 129757943185604) (lf 3440993)) (node (lf 10805797013) (lf 118211393151111) (lf 62129856897071) (lf 14362001443)) (node (lf 6912532487) (lf 7583965263) (lf 1153060609606910172) (lf 126458199326806))) (node (node (lf 13221601413) (lf 7583703057) (lf 68725718605909) (lf 3424567)) (node (lf 10403094675) (lf 12685107381) (lf 127008828350631) (lf 3285391)) (node (lf 12819112087) (lf 12101532530699875680264) (lf 13577312605488510992432) (lf 11274838056)) (node (lf 11879653543) (lf 132506252353681) (lf 17248952545) (lf 138553901154406))) (node (node (lf 10134610055) (lf 12550840499) (lf 139103322218701) (lf 3375433)) (node (lf 14295408787) (lf 1441185969645944864) (lf 132506789404841) (lf 3219847)) (node (lf 15100813457) (lf 6241787981) (lf 679987) (lf 126455917625396)) (node (lf 1925295) (lf 14698569875) (lf 3416479) (lf 1925295))) (node (node (lf 335881) (lf 846776247694688404) (lf 1585320401457250336) (lf 3473749)) (node (lf 14429642887) (lf 5704818693) (lf 68727060930605) (lf 117657408552976)) (node (lf 99517413531813) (lf 1695823) (lf 13946297033705294348346) (lf 1597547)) (node (lf 15906349229) (lf 52232641470535) (lf 3490073) (lf 15906349229)))) (node (node (node (lf 1335443) (lf 8781505959783715618958) (lf 136354476007636) (lf 3178801)) (node (lf 44533509398537) (lf 12550824091) (lf 129757942939812) (lf 3539297)) (node (lf 12684894357) (lf 1035941177349128326) (lf 132507192058031) (lf 15435874339)) (node (lf 127005338427527) (lf 62128917192781) (lf 1153060608667254972) (lf 16644751446))) (node (node (lf 7231862348606289805445) (lf 132503030849681) (lf 68725718556749) (lf 3359035)) (node (lf 12013723795) (lf 139100905971885) (lf 1044962122311188646) (lf 3441009)) (node (lf 87971266216078) (lf 12175328519692063703106) (lf 141303419363565) (lf 123156577386536)) (node (lf 15637815465) (lf 1080987069898653840) (lf 141303956250849) (lf 2031851))) (node (node (lf 13356032135) (lf 1482805) (lf 14832804045) (lf 3490121)) (node (lf 14295670933) (lf 175925887369248) (lf 16712016041) (lf 3416479)) (node (lf 319523) (lf 7315628109) (lf 2056371) (lf 16644472884)) (node (lf 3288703013) (lf 1531274456545771588) (lf 3358983) (lf 3288703013))) (node (node (lf 1206988890464952324) (lf 170428463464470) (lf 141302345474257) (lf 3408215)) (node (lf 2214764553) (lf 13758931077) (lf 16980517101) (lf 16644177936)) (node (lf 11342749829) (lf 7449731143) (lf 2056411) (lf 2031811)) (node (lf 3288719399) (lf 1540278906820018198) (lf 3309861) (lf 3288719399)))) (node (node (node (lf 1409359877) (lf 7583703087) (lf 8255168603) (lf 3375413)) (node (lf 7674638247921714299016) (lf 4094124085) (lf 61029808136231) (lf 3408231)) (node (lf 990879889287708812) (lf 4765294601) (lf 16040911055) (lf 1925283)) (node (lf 1384489) (lf 7583965201) (lf 17181917374) (lf 15772418144))) (node (node (lf 2617368583) (lf 132503030800529) (lf 139103322218715) (lf 3440961)) (node (lf 1220629) (lf 1564735) (lf 7584161895) (lf 3539313)) (node (lf 104463940632718) (lf 1925325) (lf 8892402629997261095088) (lf 131952670539816)) (node (lf 876591) (lf 5704933395) (lf 3195139) (lf 138554572243056))) (node (node (lf 2751537159) (lf 1387137825643986964) (lf 53332690034775) (lf 3244363)) (node (lf 188435) (lf 680003) (lf 876643) (lf 3539325)) (node (lf 1368227) (lf 15906513101) (lf 137454121795762) (lf 14362001475)) (node (lf 7315234853) (lf 119311307530437) (lf 3457297) (lf 7315234853))) (node (node (lf 13758505101) (lf 16711590057) (lf 1153045214430691488) (lf 3539287)) (node (lf 153933775552520) (lf 5839118407) (lf 139104396091565) (lf 12080021539)) (node (lf 6641602578041397330052) (lf 16040730831) (lf 68727732019261) (lf 123159530176596)) (node (lf 7449468967) (lf 118761685926086) (lf 3375401) (lf 7449468967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfca2b7c4e10add 0x16523e1c30908c2 0x1b2c34747c588b2 0xfd23e4c5eb0f8f) (w 0x7ac08e47cb8776 0x151c1eb47cd83d2 0x1541c447cf8b06 0x8261028209027a)) (q (w 0x179c2ec867507f1 0x9723e9c0ff0fa3 0x19d23eac2450192 0x1f6632787d78dc2) (w 0x179c3edc6e10c55 0x91407d82770fbb 0x1b523f0c0c90fbf 0x1f9634687e38dae))) (q (q (w 0x1f9e02f8065000d 0x3ea3f4c55b0969 0x15542cd47eb81ce 0x1fbe27b858e8fdb) (w 0xfd43f8c7d70bcd 0xfd23f9c06b01fe 0x33c00d47f58a9e 0x1fde1f183e50066)) (q (w 0x1fe62c7855507c9 0xf623fdc5710b1d 0x1f8c35a47fd8776 0x200629685830fff) (w 0x1d64401c5a50ff5 0x1b8433448058eae 0x1b5c31e48078cea 0x202e367865c9013)))) (q (q (q (w 0x1a2a406c5710b25 0x201c1ed480f8dc2 0x176436085509023 0x204e16381d28d83) (w 0x188a40ac5a50acd 0x1aec33d48178d96 0x1f6c30f48198d46 0x207636b866a9037)) (q (w 0x203c33a481f8d1a 0x1a4a1f9c3f3101f 0x208632186938d2a 0x2024310482388de) (w 0x209e365866c904b 0x1642414c6d70d19 0x16a4406482b8ae2 0x20be3ed863a905b))) (q (q (w 0x165a418c24504bd 0x1a24331483389ee 0x20d60e083370c26 0x164a41bc0d10035) (w 0x185241cc429053a 0xf9230ac1c10b9a 0xae42c9483b878a 0x20fe15f82d4907b)) (q (w 0xd22420c45907c9 0x1882421c44508ae 0x1ddc00d48458dae 0x1a5431347778e4e) (w 0x11c2424c671108f 0x19c2425c3dd103e 0x1b8434e484d8d2a 0x21462b98426909f))))) (q (q (q (q (w 0x1724429c6130381 0x114c41e485583aa 0x216641782d290af 0x1fda40bc8170db1) (w 0x205c2c347f79086 0x20de06c88369087 0x1e5242dc82504b9 0x217616b822b0b56)) (q (w 0x59442fc4eb0921 0x218e17c83e690c3 0xb94076801b01b2 0xd7c2474865878a) (w 0x21a61d8886786b6 0xb4c404c8090da9 0x180c365863e90d7 0x15ee2bd855e90db))) (q (q (w 0x1fda437c54f04b9 0xb9418a87f7878a 0xa02438c05702be 0x1b2c33c4873833e) (w 0x21d636586528cf3 0x21e619988778d1e 0x18ba43dc5710b35 0x1b242e0462f8d96)) (q (w 0x21fe003860f10fb 0x13ac440c2eb091d 0x124c0f685089107 0x4340924885891e) (w 0xade15b81d2821b 0xada443c6cb0c05 0x21f432f42b78562 0x161a43ec337000e)))) (q (q (q (w 0x222e23888898fca 0x22362ec862b04f1 0x96a447c2f91109 0x13ac2474891848a) (w 0x19ac36b86509127 0x225e0f38490912b 0x109a44cc10b084d 0xf2c2b9810b088e)) (q (w 0x227628184909137 0x74a44fc24504e9 0x172a450c2b30576 0x15dc2af45cb8b9a) (w 0x2c28481c704aa 0xd2444283cb05f6 0x6b424945cd84fe 0x57c17285cd06ca))) (q (q (w 0x22960d684909147 0x217c2c148a39146 0x22a60af8198914f 0x22041eb48ab80ae) (w 0x161c2c5854709d6 0x1b4a440c66b0daa 0x1a5433e48ad8fae 0x157a458c633115f)) (q (w 0x224c2c148b38ae6 0x22de2088566916b 0xf5c45cc2eb0925 0x11c441486209177) (w 0x22f63f284709053 0x57c0cc820b0b41 0x208416948bf80ae 0xfce1f9846c9183)))))) (q (q (q (q (q (w 0x161a461c2e50629 0x1d540a382a710d6 0x2094169486b8866 0x11c2462c25d104b) (w 0x23260a388c78736 0x229c36a85cf0d1a 0x14041a448a78866 0xb942a0853d06fa)) (q (w 0x23361f684109197 0x6bc46588a710d5 0x6640e9827f035a 0x15dc2bc82bf0416) (w 0x166c2d084e90ad2 0x12c4256805702be 0x2224236486b895e 0x229e20585669113))) (q (q (w 0x1b54467c85f0b09 0x166c2e7856911a3 0xa9c0a382d30c7a 0x9fc0d688a70e92) (w 0x168415f820b0332 0x2342469c05702be 0xa9c169863d0b9e 0x6b40a3874b11a3)) (q (w 0xafc105819904fe 0x234c2cd85a10ad2 0x27a469c05702be 0x1ac37388d580fa) (w 0x18ac2ec85e701fe 0x234646880e704f6 0x6b40d781b1028e 0x82c0e9819904fe)))) (q (q (q (w 0x16842b48579057e 0xd141c2837d0b36 0x6040af82e5062a 0x234e46983ed00ae) (w 0x234a46bc14b0145 0x234e25684b1095e 0x6be10181af0331 0x74a435c86b11a5)) (q (w 0x20242c248d38af2 0x236e458827891b3 0x2376073824507f2 0x1ba246fc4ef0b09) (w 0x1a5432b48e18296 0xccc472c60711c7 0x8ac262839b0352 0x17c62ea85f091cf))) (q (q (w 0x209c36c48e98202 0x13ac175858307ba 0xf62413c4910926 0x1b6433885870a8e) (w 0x188c31385d10ba6 0xa9c338c7d50c47 0x23b606488eb8866 0x23be2e185c1000d)) (q (w 0x9842a48165104d 0x10cc153862304ba 0x174433683d891e3 0x161c12e86d90a9e) (w 0x220c1ee466d8c46 0x12b447848838b06 0xf62478c0c9095e 0x1884335825f0a9e))))) (q (q (q (q (w 0x19b6153866c91e7 0x4e247ac2eb0f9d 0xa742c348f78212 0x23ee2a4827891f3) (w 0x19b247ec3cb0af5 0x1aa4279466d8192 0x23fe19b865b0b7a 0x180a480c0bf07b9)) (q (w 0x1822301c4710f8e 0x175431a46098baa 0x11c443b832c8c6b 0x240e0c981d28f8f) (w 0x24161cd84c50665 0x324418490780de 0x153c07a82789063 0x17543144909865a))) (q (q (w 0x21fe43f81c08c53 0x68a485c4eb0b05 0x1bd4114839d0c06 0x180e0a3806f11ce) (w 0x1b941cd806b0f8d 0x27c0a386030e7e 0x16ac0e9820d0406 0xd6c1b3855f0af2)) (q (w 0x1d41e68251067e 0x5d40bc801b05f6 0x1244175803502ca 0x57c17e82e5091e) (w 0x1cfa19fc0570302 0x51c30184710736 0xd7c1068203013e 0x15e428481d306d6)))) (q (q (q (w 0x138c0c0815f0b56 0x160c36a85cf0d1a 0xf34128855f0ad2 0x5e40be801b00ea) (w 0x57c17e82e502ca 0x1f1e275857d00ae 0x6640e185ab0a11 0x9fc3e3849306ca)) (q (w 0x15c0af833f09c6 0x324479433f8afa 0x1bc47387548f8f 0xf740b288b891e7) (w 0x1f1e064866b0f8e 0x17a445cc1470201 0x23cc06487c70b9e 0x972486c43300de))) (q (q (w 0xa9c06485490c46 0x243e39686238cda 0x243621985ab121a 0xf342bc82530abd) (w 0x5dc0b9801b03a6 0xbac2a388b49223 0x1b54335884b07b2 0x10cc238868d0b9e)) (q (w 0x6c14e810c9227 0xda41b5858b03a6 0x221427581ed02ee 0x4362be848f0926) (w 0x434175890907ad 0x1b543298913017e 0x173c2e8862b0cd6 0x1a2c346868f0bb2))))))) (q (q (q (q (q (q (w 0x16ac3aa839b08e2 0xb944768753028e 0x2434219805702be 0x24340c982fd0302) (w 0x12b40c082fd067e 0x21ac21983d3095e 0xcfe1cd832a821b 0xcda484c60f0381)) (q (w 0xabc0e9465f8cbe 0x20242c5490d856a 0xf5c2a385869013 0x244e2e7866b0daa) (w 0x24561cd806f0e7d 0x1a4435cc6bb0d71 0x24662388535122f 0x246e2d285ab0f7d))) (q (q (w 0x247641e855704dd 0x40244cc5771131 0x1bc473491f80b6 0x248e28384909243) (w 0x15e40d6834903a6 0x82c2cd81990aee 0x15c0af82e50b42 0x124c1b285cc924b)) (q (w 0x57c0d685cd8922 0x246c2d589210e86 0xbf417287bb124a 0x12bc25884ad0302) (w 0xf4c2d28927861a 0x188436b85e89253 0x249c494887a9257 0x292493c3d30962)))) (q (q (q (w 0x43449349298296 0x14d42ea86be821b 0xac03a45d58c8a 0x97e064825e8057) (w 0x17b432ac6bb0ca9 0x2e605c8254924f 0xb52496c9270201 0x1ac372492f8c7e)) (q (w 0x24b4482493180de 0x1f24238492d80de 0x124249ac1011267 0x1b5c3e349378a0a) (w 0x9ec3ee80fe8f8f 0x24e640e85e88fbb 0x10c41eb493b87b6 0x24fe13f8198927b))) (q (q (w 0x16ee2de85bb000d 0x16f62e7866b07b1 0x250613f806f0e85 0x17642f3814701fd) (w 0x250407383f70cea 0x4343cc83bb05fa 0x250e3eb861e9283 0x17b4302c6bb0c09)) (q (w 0x1fac3f883f6928b 0x19da4a3c3bb01ce 0x251c1fb846b0f8e 0x60417e80e711ba) (w 0x1e641dd84af095a 0x25043ac80c9021a 0x1f1e46d83f688d7 0x234a46ec0e7048a))))) (q (q (q (q (w 0x15a42d148d389d2 0x173c36a85871283 0x3ea4a4c2d70c7a 0x22d24a5c3d91272) (w 0xf5c13c82eb0a92 0x174c33486d30c66 0xfdc33a867d0bb2 0x12b40c083bb01ce)) (q (w 0x174e17e8433095e 0x22d60aa815904bd 0x174c478827f0e95 0x1f9a4a6c10d08d6) (w 0x253e07d810101be 0x173c33586d51105 0x170c2e0894f0bd2 0xaa415081c10c1e))) (q (q (w 0x16ac3ca822b1292 0x1e44387875f0866 0x7d41058941028e 0x57c4a681990e6a) (w 0x12bc25884ad00ae 0x434235886b0ba6 0x24fe0af893e9107 0x224c1de82eb07ad)) (q (w 0x1e443af8351066e 0x224c47d85829127 0x11c236847106f6 0x17442eb862b0d1e) (w 0x3fc2f385eb0bb2 0x198c3f3800701c6 0x184c2e185c90b82 0xaa415081c10c1e)))) (q (q (q (w 0x10cc33586d51102 0x51c3c8870f0ebe 0xdee07180fe808f 0x170c2e087e7000e) (w 0xaa415081c10c1e 0x173c2f4863d10ba 0x64c39a8147008e 0x30c063893f03ea)) (q (w 0x1e44478874b1106 0xbf42e9875f0e1e 0x12bc25680570302 0x11e235886b021a) (w 0x18fc235c6cb0bd5 0x3ea2e1c0fb0b83 0x11a2e4c0dd017e 0x15c42ce40478b4a))) (q (q (w 0x6be0af81ae8ba3 0x22da2e9c2bf04f5 0x119c1e9810d008e 0x12c443d4047895a) (w 0x175e1228278821b 0xf92086c5a50219 0x3ec23880bf0852 0x1cd22f5c5e70d16)) (q (w 0x3fa307c7951242 0x52c09346138fe2 0x1e5242ec07d0fcf 0x102c43848818736) (w 0x1b92441c30d10e3 0x179c07f806b11ae 0x224e07386750bb2 0x22de1fb854f04f1)))))) (q (q (q (q (q (w 0xac2ec88930c56 0x155c1cd826f0bd6 0x16ac2d1873f0aaa 0x1cd418a80e706fa) (w 0x224e0a382fd05ca 0x57c172830d0fed 0x4ea3fbc73d00ae 0x4561f2811b022a)) (q (w 0x1fdc44985a30aaa 0x6640d7820d0416 0x6043a1886b0ac6 0x57c02b88370962) (w 0x46e086827f05ca 0x15542d085630229 0xbe424941158962 0xf24449c01b0fef))) (q (q (w 0x98c13481150abe 0x57c41b84af095a 0x15c172820b041a 0x224e1288892822b) (w 0x22da46bc54f07ed 0x100233ac62b0cea 0x15c20583c510ca 0x158c2d0486582be)) (q (w 0xd400d48f18962 0xfac2ae83c904de 0x15c478883707ca 0x45410582e502be) (w 0x224e132889291f7 0x180c0518119013d 0xf241f3848d0a7e 0x594015817d0036)))) (q (q (q (w 0x10a4478889304de 0x12b40c082fd11f6 0x57c41b84af0962 0x82c106811b04fe) (w 0xc541be81150406 0x45602b82e510ca 0xb5c08cc5c101fd 0x9fc08a81988237)) (q (w 0x19d208ac05702be 0xbf4490453f81ce 0x180c2d587868c07 0x11c3c5886b0302) (w 0x9fc3998603821a 0x233208ac115008e 0x218412d483788ce 0x218630f86d30b0a))) (q (q (w 0x151c33a85d9054e 0x219612288dd01ce 0x2192449c0c50201 0x12bc256818105fa) (w 0x11c3c581150e92 0x1e144514865821a 0x216444f48a38b56 0x180c4518732919b)) (q (w 0x21ac432877d061a 0x11c25784ad0f16 0x15c4614047821a 0x219608381208c07) (w 0x161a451c07d0141 0x188436a825d0a92 0x21c430146218b9e 0x138c45281988c07))))) (q (q (q (q (w 0x15c0af8603039e 0x23320e7c4af095a 0xc3444048a5854e 0x173c34684710a7e) (w 0x161c36986d50bb2 0x1764430453f85fa 0xa9c12280e70cea 0x198c42a88d28b9f)) (q (w 0x1e4430783370326 0x10b42e7875f0e1e 0x168c2b4853f086a 0x229415f82c30582) (w 0x6040af82fd0b56 0x51c25784b1095a 0x73c186836f054e 0x211c12e41cf808e))) (q (q (w 0x220c023453f8bde 0x17aa2e7c10d0f76 0x19d42ec839b0ac6 0x1e6446e80e70772) (w 0x51c0e7891b0b9e 0x11c086818105fa 0xfe4407846e839f 0x176649380fe8b9f)) (q (w 0x4f22f5c2f907d5 0x16ac479460f81ba 0xbf40c081cf0e5a 0xb142d146d5822a) (w 0x1f446981d3108f 0x1ac373814b013a 0x179c0a380ff00b6 0x1d2c07386750dc2)))) (q (q (q (w 0x60436a8193039e 0x45425882fd02be 0xc341c2837d068a 0x1ac46a86f88dab) (w 0x179c0d8814701fe 0x82c37081d30332 0x166c2d086750af2 0x57c0c081af01ce)) (q (w 0xc3436a886b0f32 0xbf41a2837d070a 0x43608684b100ae 0xd1617288a70629) (w 0x180a36ac8e90d2d 0xd1408a81cf0ea6 0x15c2568047021a 0x28c03f83b0808f))) (q (q (w 0x2084238410d8136 0x73e1cd85ce822b 0x17fa1a2c6e10c9d 0x18ae31586038dc2) (w 0x48242ac5a510f5 0x209412d48618216 0xa6414b855e904b 0xcdc40586868533)) (q (w 0xa4415e446588ca 0x202e2bc88468523 0xfda423c22905ad 0x9f613e886b9162) (w 0x19d437086d3119d 0x1e343a680e7054e 0x1bb433686e69103 0x50c24080a30852)))))))) (q (q (q (q (q (q (q (w 0x1202441c8d10282 0x19b445284290282 0xafc441877d0e96 0xc541be83850b42) (w 0xb9417e8881081e 0xeec3c543158ace 0x1d643cc840f11ba 0x234c2b383150f4a)) (q (w 0x57c0c085690ae2 0x97218ac05705fa 0x20bc13d466d9036 0xc542cd488385aa) (w 0x9fc0c981b1035a 0x12bc02381af117e 0xc5602b84b1095a 0xc342cd84e91249))) (q (q (w 0x12c425784ad062a 0x8ac26281a8862b 0x22fe12b82808963 0x124c466c3650921) (w 0x170e2e182d6919f 0x123c015836b013d 0xf9a015c8850926 0xac37848d1878a)) (q (w 0xccc175838b073e 0x181c34a86570662 0xbf403784c50352 0x8ac3cf84af095a) (w 0x16940cc820d0406 0x67c0c085ab0f42 0xc542d6805702be 0x594440402b808e)))) (q (q (q (w 0x91446e825b0a8e 0x1b8430f874d054e 0x9fc3c680e70cea 0x12bc25682fd0302) (w 0xac39b85a50f4a 0x66602383150b5a 0x1e7c2d589110b99 0x57c43885ad0b4a)) (q (w 0x16b43cf805705ca 0x1cdc0c984af095a 0x16b40cc830d0056 0x402015c047062a) (w 0x1bc26281a9128a 0x80e03781a88333 0x152c2504315898a 0xe7c19944ad87ee))) (q (q (w 0x173604780a2895f 0x195e2648489096d 0x74a33ac07d024d 0x225419a48718a42) (w 0x22561e583fe9103 0x23563e5880707b1 0xcc2478c6d70d3d 0x1b2c35b48f38fb2)) (q (w 0x1ff440383f691f7 0x1292403c3bb0606 0x19f42a686950d4a 0x1a8a33ec3f704fa) (w 0x23c433546a38d76 0x180e301869c8cd7 0x194a478c50b0b35 0xe7c19a853511f6))))) (q (q (q (q (w 0xbf425b465380da 0x114c2c948fb8302 0xa6e084829a9223 0x1252490c50b0965) (w 0x13dc2c8492589d6 0x1e041dd878e924f 0x25061818794927f 0x16724a4c04d096d)) (q (w 0xe7c19a494d8aa6 0x172e2e58006929f 0xe22322c6470c89 0xd1419849518122) (w 0x1b2c35043458d3a 0x1a8624484b28d3b 0x234a365c3bb11a9 0x23562d0859f0a36))) (q (q (w 0x15a413b82bf0b3d 0x204c46a49538a92 0x167a409c5131016 0x255646981d3058a) (w 0x9520cdc15f0335 0x1394293425582c2 0xc5e17283168a4f 0xbea1e8c2e707a1)) (q (w 0x57c0ce42fb85c6 0xc661728318833b 0x5fa284c4e30a11 0xa5c05c417f82ba) (w 0xa5e26d84f48173 0x642279c4db09e5 0xb6c178419182ae 0x13d626e851085e3)))) (q (q (q (w 0x5aa243c4df090d 0x5540b6416b82aa 0x7260e488ca82db 0x822288c22d0ca5) (w 0x171c0034207840e 0x16fe2df80068413 0x2aa003c5c5000d 0x182c0e040ab8bc6)) (q (w 0x171e30681c08b8b 0xa320e0c6110381 0x196c19b428d8c6e 0x182e32e83368bc7) (w 0xcda306c661066d 0x199419b46118cc6 0xd663338358866f 0x121a31bc699090d))) (q (q (w 0x1b0c2a844878d36 0x196e36385508ca7 0x15ba2a8c6c50aa1 0x1b84146456f8da2) (w 0x194e36b8652851b 0xd622efc6bb0bbd 0x1a542f743598d76 0x178632385e08bdf)) (q (w 0x1712055c6470155 0x1b342f145c58d9a 0x16fe36785be8bc7 0x182a2e3c6cf0b8d) (w 0x1b242fd460b8d9e 0x191e36486488bf7 0x1a31bc6c90c6d 0x1abc0e040078d5e)))))) (q (q (q (q (q (w 0x1836357860c8383 0x192a2edc6890bb5 0x1a2410446498d12 0x184634486108413) (w 0x6a1a0c3410035 0xb8c00d42e785ce 0x192e382801a85c7 0x6a32ec76f0035)) (q (w 0xb9400d42d985b2 0xba6174801a85cb 0x6a19dc33b0035 0x1cc400d4347868e) (w 0x198e3ae801a8cc3 0x6a332c77b0035 0x1d8400d46678ee6 0x1a563b4801a8d13))) (q (q (w 0x6a34cc7650035 0x1bac00d469b8e8e 0x6600c83488037 0xd22357c7090691) (w 0x541a4400f801e 0xd2638f86ae802b 0x192a05cc1610171 0x1c7432e464b82a6)) (q (w 0xb6638382d88cbb 0x121a174c16305d1 0x56c31b448782b6 0x198637e86608c6f) (w 0x1992331c70d0cc5 0x1c8c33346658e56 0x1a2638886888ccf 0x1a6234ac7190d29)))) (q (q (q (w 0x1c0434d46998e2a 0x6e371801a8d37 0x21fa288c4c50a21 0x9740b48249048e) (w 0x643bb424984c2 0x1abe3db800f002a 0x1d3a35dc63504ed 0xc1447746c38606)) (q (w 0x1b161fa83f90786 0x26a363c24304ed 0x21f2108c2050422 0xcd2364c3bf077a) (w 0x24e41ee46cd8736 0x167a368c1010d9f 0x37c47746d78ae2 0xe441cb83368dc3))) (q (q (w 0xa6e127829a8dc7 0x1bae07f82730351 0xb5a382c24b10fd 0x137429747098456) (w 0x5540d2471f89b6 0x3b405e473182ae 0x3340838251079a 0x18242f886ea817b)) (q (w 0x3cc363826e8dd7 0x1aac14b46c7817e 0x93413b47478c22 0x164a3b0c0df0ebb) (w 0x1c2f247658aea 0x1da60c484a4800f 0x11643b7c0d707c9 0x1dee1b485928ee7))))) (q (q (q (q (w 0x29243ec0d907c9 0x13ac296487f80f2 0x1f404d48cb9056 0x11c24acc08912af) (w 0x38c3704397872e 0x256e03780fe8dc3 0x1ee24aec43308e1 0x257e26d84e10b0a)) (q (w 0x161a4b0c4e10b05 0x3bc3bb49638ada 0xb6c1eb496581da 0x153c13a496785be) (w 0x25ae05f810092d3 0x21ea30bc5c50c2d 0x7dc13d496d8b4e 0x136c4b0496f83f2))) (q (q (w 0x55c0aa81a692c3 0x25ce0ec858a92e3 0x32a4bac2a112c5 0xde42504007800e) (w 0x186e477861a92ef 0x69a4bcc2bf04e9 0xf141f4497b80de 0x25fe14e82d292fb)) (q (w 0x1a4c0c06f0665 0xd417140a98152 0x261603781009307 0x69a02fc05f06f5) (w 0x76c4b9437b804a 0x4044a281aa92e7 0xf1406b83e8930f 0x260e0ae89829313)))) (q (q (q (w 0x262e06e82fd0809 0x2824c6c51910f5 0x541d381370226 0x2824c7c0ef0112) (w 0x20324c8c091074e 0xd443e749938b4e 0x1f2407f4351869a 0x86c1108852932b)) (q (w 0x3c00a86888443 0xcd23c9c7930032 0x6a243bc46f10ee 0x101a436c2d510da) (w 0x21e42384997878a 0x17c44b5897c90f3 0x11bc43b869705d6 0x25ae1de83d690ef))) (q (q (w 0x2666235863f05a5 0x1aba4cdc5c10201 0x16524cec45b088e 0x17c407f499f8aea) (w 0x180e30181a89343 0x268e2f686550669 0x4b6052812d013d 0x101a4d2c5750b21)) (q (w 0xbac19849a7879a 0x166c2a984b49353 0x26ae26685ab0a26 0x26b62cd85530965) (w 0x13344d58513008e 0x18d435349ab8b56 0x26c616388d4935f 0xb4a4d9c2b5121a))))))) (q (q (q (q (q (q (w 0x102c1f248d991b2 0x16ac45349b5878a 0x26e62d2882a936f 0x6a44a2c94501fd) (w 0x191437582d49377 0x8ac2378697137b 0x27061be83b0937f 0x11c24e1c43308d9)) (q (w 0x13a42cd43998732 0xbf420349c589ca 0x11ba4e4c0dd138f 0x199a4e5c1010f92) (w 0x27363d98019002a 0x273e31d87db04ed 0xaa4277880905ad 0x2746127826e9013))) (q (q (w 0x22a24e9c69708e1 0x83e25b84b3041e 0x21b2497c46b125d 0x207c1ec49d58312) (w 0x84c29349d788da 0x276e36b887b13b3 0x20f23bdc77b1371 0xf3417349dd8852)) (q (w 0x74c162859c93bf 0x278611e823711a6 0x2824f1c07f024d 0xb1c2ce49e5811e) (w 0x22404d49e78a36 0x27864f0854093d3 0x2724f5c5ab0acd 0xdd423749ed8226)))) (q (q (q (w 0x9ba4f7c38d0656 0xc8407f49f181ae 0x25de180897693e7 0xffa4fac9670eb5) (w 0x185c11849f785fa 0xb0c0c682748c2f 0x27ee0c7827893f3 0x214c48482090dc2)) (q (w 0xb7416d832a93fb 0x280611282d693ff 0xae259802b0969 0xc5a501c2a70b09) (w 0x11ba255c4ab0706 0x163a502c145073a 0x112c1f54a078b6a 0x19ec35c852c9413))) (q (q (w 0x16262a385889417 0x2522506c4ab0b35 0x203c1fa404b8096 0x1434308480f88da) (w 0x143418084a09293 0x14cc48b8470941f 0x22f645e858a922f 0x202a508c07d0149)) (q (w 0x5e42484a138a16 0x12341f44a1589f6 0x12cc02384b4891b 0x2866163859e942f) (w 0x123a50dc4890921 0x13ac50ec4c90912 0x3343304a1f85d6 0x13242448a169443))))) (q (q (q (q (w 0x289640c84a09447 0x20ea40cc8190949 0x213c256483b8812 0x112c2cb44ad8fae) (w 0x28a63eb83f6944f 0x203a510c0d31441 0x28ae216845f0782 0x13b446387e50b15)) (q (w 0x25cc16b47e5886a 0x1c12516c2a912e7 0x9ec13b8761031a 0x106c20e83d88e0b) (w 0x55c0ac8274883b 0x28be07383f684eb 0xcb4518c06b0dd1 0xb6c16e838b075e))) (q (q (w 0x54451880fe9467 0x12242af4a358282 0x28e6122825c946f 0x28ee1f1803307c9) (w 0x259a367c6cf01f5 0x207e21988c9103e 0x3ea4b3c43312cd 0x1bc3974a3d828e)) (q (w 0xcb251fc27f01fe 0x50403784810716 0x9fc2b18a3f0e5e 0x11fa520c2db05ba) (w 0x1da43974a438b5a 0x1dc426684d90ece 0xb7425e832b0736 0x1a8c32a82e105b6)))) (q (q (q (w 0xb7c16e8a2e948b 0x2126424825c948f 0x4f2524c51b0b41 0x1d7a525c5a1042a) (w 0x23e41374a4d945e 0x2bc06a82d8949f 0x29461d78480815f 0x1fba529c5130b35)) (q (w 0x3c16c4a558ae2 0x29661d18a578032 0x1da252dc44d0eb5 0x296252ec2e105ba) (w 0x14642d04a598752 0x29862b8885694bf 0x26e235dc6bb0cfd 0x28640e988a10a0a))) (q (q (w 0x16943b687070212 0x13fc4dc4a638ae2 0x4244f3829d03a6 0xf5c33986290faa) (w 0xb6c16f876d0e0e 0x15a436044ff8ae2 0x164a532c2e105be 0x1f5414e8a650b4a)) (q (w 0xf6c33986690c52 0x91416d82df0192 0x299e2b889e694cb 0x2862531ca630ee9) (w 0x20b2534c5b30ae2 0x16cc42b4a6b88a6 0x29be13f872e94db 0x2442538c40b0801)))))) (q (q (q (q (q (w 0x135c39749118b66 0x29d62d286d694e7 0x2be16c80af10c5 0x218e0b282190375) (w 0x237412d82d70302 0x1d1453bc245054e 0x2914037872f147e 0x16c31486450cf6)) (q (w 0x28bc33f85f101fe 0x39c0a382dd05be 0xf1453dc75f14f3 0x1dd45318779015e) (w 0x195c3b340af8ec6 0x18a43228a7694fb 0x19fc2f880ff00b6 0x39c16e82df145e))) (q (q (w 0x1cbc51f874514ef 0x29140a380ff00de 0x28bc33f867b0be2 0x2bc205875f01ce) (w 0x1d8c3bc82df05ba 0x2be083877514c6 0x29fe2d588c70ee1 0x29fa540c4c314b9)) (q (w 0x9143604a7f828e 0x9fc2cd87450ad2 0x1a34540872f14fe 0x1d9c334881d109e) (w 0x101c1c1830d12ce 0x2a0e21982e105be 0x28fa537ca8114dd 0x12fc2504a85828e)))) (q (q (q (w 0x146428f87710ece 0x4cc53f85a10a16 0x213c21982e105ba 0x259c40e868d0cd2) (w 0x1de43b187751506 0x2a0e057875b14c6 0xa9c4e7c9cf05a5 0x14644648770950f)) (q (w 0x20743468a7f0fda 0x1dd4541843312ce 0x1de4057875b0ec6 0x1de2541c75f14c6) (w 0x279c0e94a89903e 0x123c24b855302f6 0x1c1c17b84f909a6 0x2a243b885ab0eda))) (q (q (w 0x3c3ad87630212 0x5ee3b6810705b2 0x5ea544c22905a9 0x2bc3ba810b1506) (w 0x1f5c523417b94c6 0x259c545c6691507 0x1d6c53187790ec6 0x1282057c17b015e)) (q (w 0x1db452c417b8a16 0x298e2d6856694b3 0x159a546c4cd0acd 0x10345264a8f8992) (w 0x2a46262872e949b 0x293616f82dd1499 0x1d7c21480e71481 0x2906206840f13ea))))) (q (q (q (q (w 0x2a4e3ba8a63015d 0x1d6c52380c91021 0xb7c206840f0ebe 0x13243b34a9585b6) (w 0x12842b488f0952f 0xb7c16e884f0d82 0x135c14048f185c2 0x1d1454a8a931533)) (q (w 0x2902549c775015e 0x19ec2f8881d0caa 0x159c526867f0cee 0x22bc5174a418b5a) (w 0x1cbc3b38a5d0d4a 0x290425e84d70992 0x180a520c2df05ba 0x8ac52e818900de))) (q (q (w 0x132439787710ece 0x159c13f84bd09a6 0x2a4c520875f081a 0x2be3ba80af0b5a) (w 0x1561ff80550801 0x193c4278a5d152d 0xb6c16e806f0662 0x11fa301ca73097a)) (q (w 0xc3c2024a4188a2 0x3241ed4a4d81de 0xb7c13f87451527 0x12fc3b84a9585b6) (w 0x10a433488f109fe 0x1d141228a65152a 0x15227fc5a504fe 0x2a02478c3c50816)))) (q (q (q (w 0x1cbc03784c3068a 0x1d6c16d82dd09fe 0xa9c3ea44ff91e2 0x18a413f87451537) (w 0x213c540872f0ce6 0x10343b189670cd2 0x19cc3148a9a953b 0xb6c16f80c907b6)) (q (w 0x27d43358a5c953f 0x1d8c3b884330982 0x9fc39785ad13d6 0x2a742b38a9f0e8a) (w 0x23c43ad84ff0ef2 0x19ae13f874489ff 0x13fe30184ff015d 0x195a52ec1951521))) (q (q (w 0x29763b88a5d0626 0x1224548c5130965 0x297652e8313153b 0x159a54fc0ef080d) (w 0x1012550c40d0b6e 0xc4c25b8053081a 0x2a9627b84909547 0x1de444e82fb0925)) (q (w 0x20740d3896702ca 0x1964328806f0c12 0x101420589ff0eb6 0x1d8c54887710736) (w 0x14c0ca872f1546 0x297424484b70302 0x180c27f87670626 0x2a3a27fc0af0012))))))))) (q (q (q (q (q (q (q (q (w 0x141c0bf46038b5a 0x1d8c27f8a7a94bb 0x2a3c2d287790c06 0x1f663ec8a2e94f7) (w 0x13140378a918662 0xb7c16e827f0e5e 0x2a9e3a28aa385b6 0x2a4a554c14d08fd)) (q (w 0x2782549c2db05be 0x1dc437485131466 0x159451f8aa30286 0x17c4073876d0e0e) (w 0x28bc33d86550cfe 0x1d8a519c2dd05be 0x19fc2f88a33150a 0xb7c16e80e7145e))) (q (q (w 0x7544aa4a3f8ebe 0x6442fc82c10b8e 0x144c2908771120e 0x1dac381876d0e0e) (w 0x19ec32a8499000a 0x19fc31a827703fa 0x39c16e82df145e 0x2a162a9802a800b)) (q (w 0x2914002859d8b3a 0xafc3ad840f0ec6 0x18d440e82771526 0x237433f86770cf6) (w 0x1d1412280e7145e 0x1d7c16f82dd147e 0x28fe27f8a7b0ac6 0x1d1433d86a314dd)))) (q (q (q (w 0x291c33b881d1526 0x1d8c537c40f0eb6 0x2a8e134849094f7 0x1fe4504848b0acd) (w 0xf4c54589f48ff3 0x282603580fe93eb 0x1d8c21489f514b5 0x17c451a847e93eb)) (q (w 0xb740738a2f0cfe 0x1d8c2d689f505be 0x27d63af876714f6 0x27662cd89d90b3d) (w 0x27d651f84ff13e9 0x2a0435288af148d 0x1dc411f8540946b 0xe741cd850b0dd2))) (q (q (w 0xb7419584a10716 0x3fa52dc2e105b6 0x17c4194814701ce 0x1a8c5228a5b0cfe) (w 0xca6523867b0caa 0x9fc3a2814714ed 0x29de2a184f70ef2 0x12fc3b8823f1461)) (q (w 0xe9c08580149463 0x29dc03586e9075a 0x1dc4194832d1462 0x1a8c5228a5b097e) (w 0x1cbc523867b0caa 0xb6c3b682dd146a 0x1d9c27f875f015e 0xcfa057c9f5147e))))) (q (q (q (q (w 0x19542d58771097e 0xb7c16e8a2f0cf6 0x1d9c4fa80af05b6 0x2be27f875f147e) (w 0x21615f80850279 0x152194c30f080d 0x2bc3ba44ff8aaa 0x27d600a8a58815f)) (q (w 0x295a518c3c907c9 0x13dc4d24a35802a 0xe8c3b689f4934b 0x28d63b68a3493eb) (w 0x124a51fc1f10a11 0x21241ed4a578912 0x109a424c2db05be 0xdfc2d04a598aee))) (q (q (w 0x29de26b856694b7 0x11f246fc2a911bd 0x1d9a53dc451029a 0x14ca545c4cd1502) (w 0x120a555c22f073e 0x7bc2844aad829a 0x109e2208426955f 0x2ac63ba85ad1559)) (q (w 0x1dd4521c14d1485 0xf2c02a4ab38882 0x60425d8766956b 0x182442781a91502) (w 0x1b419786590c9e 0x1dc437484c5045a 0x27d41d2837f06fa 0xb6c16e8ab3146a)))) (q (q (q (w 0x29f2559cab10716 0x213c0d48a810302 0xcbc32c864f0c12 0x1ba4262822d00da) (w 0x27d41d2837d0ee2 0xe2c16d82dd146a 0x154c2ac8426845b 0x2ac411680af1566)) (q (w 0x29dc3ba422d8eea 0x1dd42d6822d0e5e 0x1a9447189fe845b 0x2a0450e87668d4b) (w 0x1b4197864f109e 0xcbe43a863e80db 0x131416d82dd00d9 0xe2c3ba8a770e5e))) (q (q (w 0xea43b8835f06b6 0x2ac411683ab0dd2 0x2a9a036c7750b5a 0x28bc33b881d1526) (w 0x10343af82dd05be 0x28ca116c40f0eb6 0x1d9c11687710b6e 0x2074549874514de)) (q (w 0xb7416f8a2f0cee 0x103c3ad840d0ebe 0x2a5a036c77500da 0x2a02116c72f1502) (w 0x12f426487670d4a 0x29cc03687630736 0x91400288dc8d4b 0x1d9c511827f0e8a)))))) (q (q (q (q (q (w 0x2a0c32789ff097e 0x1d8c16f82dd0736 0x2a0c327400580da 0x1cbc1cd84c513fe) (w 0x160368763000a 0x142c4fac22b0a65 0x1af454087671446 0x241c32788e3109e)) (q (w 0x1d8c1cd82dd098a 0x29943bc46bd80da 0x212442582a70852 0x1d1412280c9028e) (w 0xe6c35e872f04fe 0x143af88a70eb6 0x1b43b182db0d4a 0x1a9635c8530800b))) (q (q (w 0x1de235ec2a704b5 0x1d8c00285a514f2 0x135c116484980da 0x12f44ff864f109e) (w 0x102c40f875a845b 0x28ec05682d893ff 0x10a42008055136a 0x218a519c3c514fe)) (q (w 0xffc16b825b008e 0x9fc3a28245054e 0x12fc02d872f0ece 0x21d4195832d120e) (w 0x1a5c34786450c52 0x207c3ad83c51466 0x8b416d82dd028e 0x21243af89ff000a)))) (q (q (q (w 0x1d8c1cd806d0ec6 0x16943bc422d80da 0x292002c005045a 0x2352116c3ad00fe) (w 0x238411f81bb0f9a 0x2fc02d806b0dd2 0xafc0a38a3d01fe 0x91446e82770302)) (q (w 0x1c1c16e827f0e8a 0x1dc42d580af05be 0x17c431a80e7000a 0x291c33d8a450cfe) (w 0x1d9a057c06d0ec6 0x1cbc1d6ca811356 0x291c33d86a3015e 0x1b43b180050ee2))) (q (q (w 0x1f3649c80fc815f 0x207e2b882b9124d 0xeb6334884f0759 0x1dc440f877912ce) (w 0x21260368763000a 0x21243a283ad1525 0x143b888a70eb6 0x2bc3af806d0ec6)) (q (w 0xeb600287710b56 0xeb425e83451515 0x1dc416d82dd00de 0x26dc3af4345800a) (w 0xd1439784d9015e 0x22e21d6c0050ee2 0x2a5433985f10192 0x1b43b183ad0eb6))))) (q (q (q (q (w 0x1cbc33583450e5e 0x263c0ce466b868a 0x29943bd889b14ce 0x246c2b889ab11c2) (w 0xa740dd82a70ef2 0x1d1441887d502ca 0x1ac374823f04fe 0x19cc314866b00b6)) (q (w 0x13641d6875b152a 0x2bc3af83450e5e 0x1d8c3b680050ee2 0xdfc29e400580da) (w 0x169c533406d8a86 0x1dac3818616815f 0xeb628e853c868b 0xffa28ec5190a81))) (q (q (w 0x143ba4617862e 0x19ae1e58400800b 0x15c427b85a70b1d 0x1c0e22583e28dd3) (w 0x9ba3b5c5a90ff5 0xa9c169476d8572 0x212606487ea8ff7 0x198a431c7f504f1)) (q (w 0x1e1400a800f0032 0xa6e162829a8f0b 0x8dc0e988d3121a 0xc4c4ef48b9847a) (w 0xcda46ec4050802 0x159a470c3570836 0xd40bf4967881e 0x124424781e9131f)))) (q (q (q (w 0x13dc419858f0aa6 0x12fc50741e98b62 0x74c450899e93bf 0xb1c2d2859e933f) (w 0x10cc48949ff8ae2 0x39c3fa82769227 0x74a507c7d70fb6 0x164c2c781ef051e)) (q (w 0x1ecc00789cc9467 0x28d622b8445139b 0x149a522c5070929 0xaf210ac215070e) (w 0x1af21c3c1c3039a 0xcd2293c15502b2 0x266407d46bd91ca 0x1bc4a289709333))) (q (q (w 0xe6c43c4a47897a 0x5540ab897a94cb 0x29be115873094cf 0x9e2536c57114d9) (w 0x236c1fa4a7381ce 0x29e60bc893691b7 0x1bc473898b148d 0x9d2523c4d30e42)) (q (w 0xc5253ec2d5105e 0x10343014a7f8c0a 0x9e44c584a49503 0x55c4c5c7db109e) (w 0x25ea541c15b02b2 0x159c25e8a830bfe 0x103454087170b5a 0x9fc37d815502ae))))))) (q (q (q (q (q (q (w 0x55c2b28a4692f7 0x262c2ff4a47828e 0x5640ab822b0e62 0x16ac390473182b6) (w 0x1c4c52385670e62 0x1cc613f86fb12f6 0xafc4c5c50b0b41 0x213c13a84a3148f)) (q (w 0x1bc4b885ff0fb6 0x56c0ab87310ac6 0x1bec261827f0df6 0x1afc299427584fe) (w 0xe6c2628a7d0dd6 0x1bc28987210456 0x9d438b8a230a16 0x1bec4bd8713028e))) (q (q (w 0xd9417d427584fe 0x25c62aa84008e63 0x16dc390822b0629 0x18c4302827f0df6) (w 0x9d438780e704f2 0x194a4bdc15902ae 0x29f60ad81590776 0x8ac38b85130e41)) (q (w 0x15a40d183030b36 0xeec53e806f145e 0x5544bd89670e16 0x1814316827f0df6) (w 0x9e431988af0c62 0x55c13a870f01ce 0x12f453341a382b2 0x9e431886050346)))) (q (q (q (w 0x55c13f86fb01ce 0x68e13a870f02b2 0x25ee0ac815714e5 0x3fc037827f0df5) (w 0x25ec0a386330bde 0x1c3c0d1871301ce 0x10cc3fe41a384ea 0x68e0d1872484eb)) (q (w 0x142c2aa89c70951 0x56c0ab85a10b3e 0x271e27c82fa82b7 0x230a539c39d08e1) (w 0x2a0e25a8a7d8706 0x68c37f88450a4d 0x68c29386fe9517 0x2a4e3028a668a4f))) (q (q (w 0x2a56545862d12f5 0xaa537c4c514dd 0x206c4bd4a978a26 0x68c37f81551062) (w 0xe5e21883969037 0x29d2537ca6f0e41 0x11642c94aa7857e 0xa7412d4ab1853a)) (q (w 0x211422c85710b26 0x5540ac897b0c5a 0x206c38581a30dfe 0x1ca42d28a950e52) (w 0x2a5a0acc725152a 0xafc0ad481b899a 0x3744d58717113e 0x1f6c42785ef01f6))))) (q (q (q (q (w 0x22d40a3861f0c4e 0x2a8438985ab0192 0x68c37f815709b2 0x26120abc1590e1e) (w 0x103438980c9028e 0x68c37f81590e1e 0x56c269856682b7 0x55c37d86270bde)) (q (w 0x16ac0d186ff116a 0x56e26988a682af 0x55c38587178b56 0x1bfa0abc1590e1e) (w 0x299a44fc1a3116a 0x1c4c1cd806f0d7a 0xf9c1f282eb089a 0xf140ab8721017e))) (q (q (w 0x12f40ac870f0816 0x9842b88ab08d7b 0x1c3c0aa88a70d7a 0x1bfc293872902b2) (w 0x149c39485a50346 0x554549862482ab 0x5560ab8721098a 0x3b42148a3b0c95)) (q (w 0x1a3447884011192 0x16b439487131516 0x55c39088a70b4a 0x564387840b078a) (w 0x5560aa86fb09ae 0x1894302815714dd 0x1ca447587128a4f 0x159c06485a50b5a)))) (q (q (q (w 0x55438581a30dfe 0x27fc2b88a328347 0x169438d81530dae 0x232421484330e52) (w 0x1c3c0d1840d0e26 0x1c2c0ab872102b2 0x135c313869302aa 0x1c2a0a9c5270df6)) (q (w 0x54e0a98155113e 0xbea0aac45b0b1d 0x123c22d8157806a 0x249c2a985970922) (w 0x13f41d4854282b3 0x54e0a987248347 0x121a27ec2e10c6d 0xdac51f42e185c2))) (q (q (w 0x149e1e28a70890f 0x238231bc5a7103d 0x15c43bd464b89b6 0x1bee26d87468d7b) (w 0xed237fc2271011 0x1af21dac3b70672 0x134c0f443b78b4a 0xd4621b835083d3)) (q (w 0xcda35ec147137d 0x1232385c42b0862 0x164c2cb891d0aaa 0x123606b82b908b2) (w 0x21ea387c88107ad 0x16bc52847138b52 0x8f611e85428e37 0x1c862b984471079)))))) (q (q (q (q (q (w 0x5662d884f702b1 0x1c963ed87d710c5 0xc0c07e87f1145d 0x55a394c0e700de) (w 0x3841fb474786c6 0x2026181877b8786 0x1f2a40fc41308fd 0x201a3f8c0fb0fe2)) (q (w 0xd1430d483d81ce 0x12821a2c1530462 0x39c07e461b8606 0x227e07083f490c7) (w 0x182e305868708c5 0x101a45ac30307ed 0x93413c48e18796 0x7fc27a48eb81d2))) (q (q (w 0x24760eb816c89eb 0x1bd22ccc5990abd 0x26161cd897b873a 0x21c24dfc5210b45) (w 0x27fe25d887189ca 0x28fe1d484510901 0x7fe0fb81ff0a65 0x14b429981db0df5)) (q (w 0x294615485868df7 0x3a500c1431401 0xfa2533c3ab074a 0x54c1244a6f8ab2) (w 0x16ee0a985ba8493 0x1b222dfc1530b7d 0x54c2e546c982a6 0x23be0a988ee8b97)))) (q (q (q (w 0x214a104c1530411 0x54c30a485382a6 0x24260a989088c2b 0x171a2e2c1530b89) (w 0x54c0e045c782a6 0x1b160a986c48383 0x88241ac1531069 0x54c003422182a6)) (q (w 0x2a60a980a8800f 0x27f2370c1530dc1 0x54c38249fd82a6 0x8242fe819082a7) (w 0x29c630686828e0b 0x2312545c20910a5 0x15342544a938192 0x5ac10485f6952b))) (q (q (w 0x2ac61cd8532952f 0x275e22f842b13ad 0x1a623f8c0e70fe1 0x1e7c00c800f002a) (w 0x2ade2e583369567 0x213c13c854d0945 0x163a55dc6351573 0x7bc0934abd8aae)) (q (w 0x57c4814abf83e2 0x178c34084389207 0x237418b84048873 0x9740128a968bc7) (w 0xc4c25b468184b6 0x117c32f4a97832a 0xbb455b4ac188c2 0x2b1617d84949587))))) (q (q (q (q (w 0x2b1e12280e704ed 0x12ca564c4c70969 0x197a565c4b500ae 0xc4c54f44fd89fa) (w 0x2b3617d8496953f 0x185a567c0c901f9 0x20d2568c8f1078a 0x153430d4ad389de)) (q (w 0x2b56181832a8c37 0x1202392c0e70e49 0xcc17d49ed93da 0x12444c7848e95af) (w 0x2b6620688c2931f 0x168a56dc2c31069 0x1bc4364add857e 0x51c16a486d828e))) (q (q (w 0x15ac217858295bf 0x2b8e03781aa95c3 0xb5a572c50f1069 0x138c248425984b2) (w 0x139442a44e389ce 0x216642c8ac695cf 0xb5431f88870629 0x62456e822b028e)) (q (w 0x1ea4274827f0e7a 0x1e7c27384e50056 0x27142d587b30b5a 0x91456e882489cf) (w 0x5942738753054e 0x16b43cf814709c6 0x2b9c3dd84e509d2 0x266c16b44e3938a)))) (q (q (q (w 0x138c2b089c489cb 0x139e36a88c689c7 0x27f2028c051062d 0x37c07d44e98182) (w 0x1cf60608ab68dab 0x25aa3a9c24704b5 0x1714354479f885e 0x1ece06180fc8f53)) (q (w 0xe4c19a835308e1 0x1842df86188f77 0xfa24b5c23100ce 0x1bc19a499b889a) (w 0x24240c388ee938b 0x2b9e11582d095bb 0x2ba62b5841b0b05 0x11b4237842d0dc5))) (q (q (w 0x38407285ca88db 0x15b4151858495d7 0xaa411382d095db 0x2bc60ed852c95df) (w 0x10c441a4af38a66 0x2bde0a387fa95eb 0x183630686830875 0x1832341c30511dd)) (q (w 0x11c2306c37506a6 0xde42324af98862 0xf401d88b695f7 0xdd419548b781ce) (w 0x10d41cc4afd86e2 0x2bfe16182d48733 0xbea580c0eb11dd 0x78429a4b03805a)))))))) (q (q (q (q (q (q (q (w 0x2a260a48a88960b 0x14ca271c4e30f6d 0x1b5a3dbc37906e2 0x29843d74b078b52) (w 0x2c2e29687b09613 0x6a22b7c56f0d81 0x3f20d3c1a7123a 0xeec1ed83f7063e)) (q (w 0x2c361178534923b 0x280a587c6831581 0x1a6a588c4db09c2 0x53440f4b138032) (w 0x3c00a8b12962b 0x29862d48a609627 0x2c5e29082c70ba1 0x295258cc5af103d))) (q (q (w 0x1d343ac87550b52 0xbbc17f8ab694ab 0xdee00f837a9637 0x2c7600f80250355) (w 0x1b0258fc1510e35 0x16226fc4e109be 0x131c54e40598112 0xbfc18184fc953b)) (q (w 0x13f4308856e89fb 0x10bc32f44fd85fe 0xa8c3a9456f886e 0x2c862a485828ea7) (w 0x2c6e17683051635 0x1b8c19b83550a69 0x10ee20d843a9647 0x2b2624485131591)))) (q (q (q (w 0x2c4a592c189094d 0x1d5421f844f131a 0x138c3a685a914aa 0x29562908712931b) (w 0x1d72589c4c7091d 0x2b243aa475d81d2 0x14140bf4b278e9e 0x2c4e2448b129653)) (q (w 0x223a0e9c4e303a5 0x138c450488f89c6 0x2436271890c9143 0x204a442c4e31109) (w 0x138c15b481389c6 0x25562718954856f 0x52007c4e3001d 0x138c00c401589c6))) (q (q (w 0x26ce27189b28033 0x28ca4f0c4e313c1 0x138c45c4a3389c6 0x267e271899e9173) (w 0x240a533c4e314cd 0x92c36044e389c6 0x5b60ef816c8d83 0x1b020efc1e109e5)) (q (w 0x3c34d41e18ada 0x240e16188528d83 0x1a52595c0190cc9 0x2cb60078019002a) (w 0xcca597c5530b35 0xb6c06180f71636 0x6400a86c09663 0x5cc27d84908d83))))) (q (q (q (q (w 0x13ec24b4b3389aa 0x198259ac4d502e6 0x292259bc00f0032 0x2ce615b8a49858e) (w 0x20aa59dc2c703a5 0x1e401b4b3d8a0a 0x2d06153858a967f 0xb825a1c54904b5)) (q (w 0x132c52b4b458c2a 0x3c00a8b2a94af 0xa7c15288529657 0x2d26064874c968f) (w 0xfda5a1cb430b0d 0xb1c5254b4b860a 0x2ce659c89269497 0x25524dfc2c7137d))) (q (q (w 0x3ac5a54a4b9496 0x2d2e450880c81d7 0x26a5a6c17514ad 0x16a45a54b4f811e) (w 0x17602e80fe96a3 0x2d4e11a823b03a5 0x1f45aac10903a5 0x2d5e45081270242)) (q (w 0x166a5acc5f502d5 0x5434d4b5b8706 0x16bc1f68b1496bb 0x2d8659a88d496bf) (w 0x138c4df855313fd 0x5459b49ff83a6 0x143e2878532966f 0x1d745b1c1fd0321)))) (q (q (q (w 0xbbc5614b6591d6 0x30c06385ca9587 0x2da61d1848096cf 0x5aa5b5c8ef0add) (w 0xd3c1954b6d83ba 0x2a0e54184b696df 0x20408e4b7189a2 0x20362d2880c8103)) (q (w 0x12d25b9c173126d 0x11043574b758a2e 0x120c23f8a3f0746 0xeac3574b778b5e) (w 0x234c14d4b79874a 0x5445bb429b83a6 0xf6c49c87ea96f7 0x282c5174b7d8776))) (q (q (w 0x182c1ba837106f2 0x28bc4f984709417 0x29ca4f9c0e7028e 0x20645174a738292) (w 0x2dfe457891c9033 0x18b4319881d0bde 0x256603889589703 0xbf418189ff0f59)) (q (w 0x1344290802a9707 0x2e1e1b28508970b 0x28ba5c4c6450d7d 0x2d9c19b4b8b8606) (w 0x2e3e0ff8190971b 0x10bc1c780611719 0xf5c1958331086e 0x2bbc0c78152971b)))))) (q (q (q (q (q (w 0x1cc233ec0e70cfa 0xce24984910066 0x1faa398c05b01f9 0x8e44ac4b91925e) (w 0x2e4e45b80fe92b3 0x11841c883090b9d 0x2e56219894a8723 0x2b4a5cbc1070275)) (q (w 0x21d44a74ad389da 0x624a7c6b700d6 0xb525ccc44108a2 0x843e64b9b9712) (w 0x7fc38247cd87b6 0x14d41b9852e973b 0x3ac030861286e7 0xbfc3ec8afc8c27))) (q (q (w 0x2bf61dd860b0fb3 0x2e7e1ea842f086e 0xea424b8b030375 0x207c23e85390a76) (w 0x251a29cc41309aa 0x14e40a08b7d1636 0x10a40ba83ed07a6 0x132c24b4539885e)) (q (w 0x282c33e84eb0f5a 0x2c6c517867f0c8a 0xeec57e82eb05de 0x14e43de842f086e) (w 0x2e0413d87610302 0x5d40738005173e 0x1f6229cc27f0f46 0x1edc16680fb07aa)))) (q (q (q (w 0x19fc33d85f10d72 0xdd458c8a2f0f7a 0xf4c29c860b029a 0x39c00283bb07da) (w 0x10dc214827f0f46 0x50c3f94539885e 0xfb42098b7b0dee 0xc140fa87048a77)) (q (w 0x9bc5c6890d0606 0xeec05f80c707aa 0xec33e8b9c903f 0xf6c033831f064a) (w 0x9dc121881f01fa 0x39c1dd827b0ec2 0xc1417f8b6a903f 0x30c06383d5171a))) (q (q (w 0x156444c4b038776 0xeac27586af092a 0xbac37b8535074a 0x1fc41ed8143059a) (w 0x53423e838b1606 0xfb41e98413103e 0x191421487270776 0x207433f85f10c6a)) (q (w 0x19ec35c86550cee 0xf6a40fc0e70f96 0x1ef2581c0fd0046 0x10a429c8b5f103e) (w 0x5d4002819f07a6 0x2dda29cc27f0f46 0xf4c1f68413029a 0x282c2ac8924903f))))) (q (q (q (q (w 0x249635784191132 0xe941d582eb05da 0x50c07b86f70e1e 0x282e1c587a30776) (w 0x1ae40a98b9d04f5 0x19cc33780610c6a 0x31c06183d70e1e 0x19be49780fe82a7)) (q (w 0x2492497c06b045e 0x24bc37b83a50756 0x1bfc0a982eb05da 0x53423e838b1416) (w 0x67c3d180e70776 0x23e2492c7bd02ea 0x1b7430586c7083e 0x19cc42683950c6a))) (q (q (w 0x1b1e07b83d70e1e 0x23e60dc81b70145 0x156c28482b504dd 0x23e458cc493092e) (w 0xe9404886c705d6 0x15f40ba81430dee 0x5341b780bf0f7a 0x2ba2363c27f0f46)) (q (w 0x1b7430582d50a56 0x19cc42683950c8a 0x54e37f83d702a6 0x23e40a982eb1631) (w 0x24bc37b83a50122 0x5d40cf814d0d8e 0x9fc3de87a30afa 0x1144357836f017e)))) (q (q (q (w 0x39c1dd89250882 0x209a0a9c27f0f46 0x1eb42a484cb0912 0x54c5c0880704ee) (w 0x1e8c0ba80e7103e 0xf4c13f83ed0826 0x214c309820882a7 0x11f2295c0e70dfe)) (q (w 0x5345bb87bd1416 0x1c404e46c78f46 0x4ec05a811301e2 0x1abc1d28091027a) (w 0x1bdc363844108a2 0x30c063852b0286 0x2ddc3de80050776 0xfb420987a3029a))) (q (q (w 0x217c2c540b587a6 0x1eb436e84cb0912 0x252c403884d0596 0xb0416180b507b2) (w 0x141dd8153057e 0x14e40ba827f01ce 0x90c2a48a4e816b 0x2cc41c78ad282a7)) (q (w 0xb2c2c3858b0ad6 0x54c13b82c30a56 0x14ec1eb89750f7a 0x18d440e87e30caa) (w 0x19ec05f80c3018e 0x1f2c365867f0cee 0x141dd83d3016a 0x9fc3d1817501ce))))))) (q (q (q (q (q (q (w 0x1a344f940b58a72 0x19a440e85f10fae 0x184c56141538ce6 0x203c230815307ae) (w 0x30c07383bb028e 0x28ac29ccb9502a7 0xeec05a81470866 0x9ba05ac0e7000a)) (q (w 0x90c26584890066 0x201c13b82b90f5a 0x5d407383d31702 0x1e8c53087c08a77) (w 0x1b1e10f82d48c27 0x22bc1958b0f0f95 0x9dc31886330caa 0x31c1ea826f0486))) (q (q (w 0x10c407380bf0186 0x132c24489208d97 0xbfc35c87ad0df6 0x251c2f682fd0606) (w 0x1ef41cd86cb147a 0x10a4218842b1326 0x39c0a387c102ea 0x203c22f81528d97)) (q (w 0x54e0a380e70776 0x184c15c86cb0a76 0x14942d1453b8f82 0x157444c86af0d97) (w 0x2fc5c189468df7 0xa6c0e686fb04de 0xae42ca85050a06 0x15c40ba87270852)))) (q (q (q (w 0x17c418d89d2839b 0x54c51e89470d9e 0xafc0738147039a 0x2d43e086130a76) (w 0x23ca05ac00504fe 0x2a420a9c0eb060a 0x54c5b3833705fe 0x268c07f41538776)) (q (w 0x25bc0ec8230839b 0x18d416a82d3171a 0x19fc31d864f0cd2 0xbfc3ec8a2f141e) (w 0x2d9c10483370c3a 0x54c07b806b00c2 0xeec06180c707aa 0x54e217843701ce))) (q (q (w 0x2b0c4bb8b9d164d 0x1ae407e8061064a 0x19fc33d85f10d46 0x2bf41778b1b145e) (w 0x14ee0c080e70776 0x1d542fe867d171d 0xc7c192871b0412 0xf6c373806700c2)) (q (w 0x1acc0a0814301fa 0x1fc431d85e70cd2 0x9dc2a6853b141e 0x54c5c0876104f6) (w 0x10a43a680e70776 0x22120a9c42f086e 0xeac533832585f6 0xbfc4a3453b8e36))))) (q (q (q (q (w 0x1fcc0e6860b07aa 0x14ec373806b0286 0x12042a985770716 0xafc2d6859f029a) (w 0x15f421b842f02a6 0x1d3407383bb07a6 0x22820a9c4290eae 0x1d34380882d14d2)) (q (w 0x135c0a987590852 0x2d40cf80050eae 0x17f632a833282a7 0x60417e86570d85) (w 0x18d43eb827b145e 0x184e07386730cd2 0x6043eb88b5164d 0x50c07f87dd0bce))) (q (q (w 0x1d541d786e700d6 0x12244ec461d81ce 0xeac1d288850aa6 0x50c497467d8b5a) (w 0x14a433e86e70d9f 0x120430ec0e70c3a 0x289445a467d8b5a 0x166c3a786c30a16)) (q (w 0x1c6e2a984850912 0x150428c8b9916b9 0x221424981b302ee 0x187433e844108a2) (w 0x16b42be83d705d6 0x135c1dd814d0c26 0x114c1098b508c27 0x1d6436b87130c3b)))) (q (q (q (w 0x1c041dd871b0c26 0x1d343ab85ad01ce 0x2aa2309c153016a 0x2d843aa467d88a6) (w 0x50c387852b05d6 0xe2c29d86e700d6 0x1c0400283bb0902 0xb0c160815307a6)) (q (w 0x1d6426b85770aa6 0xafc2d6859f0ae2 0x184c0a680c70186 0x14ae05a874d0eae) (w 0x1b740758a511515 0x3ae334884d0fae 0xf5c1758b611109 0x31c295845101d6))) (q (q (w 0x1c0400283bb0186 0x154c16182c102a6 0x15c43ac84d70ad2 0x1d3415f85ad0b3e) (w 0x3ae05a87570c26 0x14ae0b98b8512a9 0x3ac40388270e9e 0x154c2b485710eb2)) (q (w 0x184c15f85ad0b3e 0x1c043a684d702a6 0x3ae05a875701ce 0x10cc3ac85a514ed) (w 0x54e05a875701d6 0x159c2d285390eb1 0xeec407845f09ae 0x10440a980e7028e)))))) (q (q (q (q (q (w 0xf4c0758467000a 0x2d605a875707da 0x74a075c9b112a9 0xadc4934153849e) (w 0x14ee244881a8a73 0x184e0e984e316e9 0x9da38dc5530aea 0x19ec31a86a30c36)) (q (w 0x142c30dc8b50cfe 0x1f6653a8855057e 0x168a3f9c06101f9 0x6ea40fc13d042a) (w 0x972413c173112e 0x95c14147f58fea 0x247242fc0b5105b 0x189c3eb85ef109a))) (q (q (w 0x39c3ea88978c3e 0x217a47cc0c911e7 0x39c44b491d8b5a 0x95c1228b4904ba) (w 0x248605a82a7123a 0x9e2492c3d1146d 0x23b4490492f8302 0x10c427e4921816a)) (q (w 0x1f844a585e70582 0x39c424894713ae 0x1de412280c9028e 0x2d41dd89210f4a) (w 0x10bc41a44fd923a 0xa43e64849886e 0x1f362e285f502d6 0x14b23d4c7a909e5)))) (q (q (q (w 0xb1447b491d943e 0x1ac11784e491ef 0x10a458a44e58286 0x2d41f683d30c46) (w 0x23b43e084fd0f46 0x23ca490c7c1016a 0x16f2479c0c9054e 0x1f322dec62d0852)) (q (w 0x20c4563827903fa 0x225c5c082a30556 0xeec12280e711f2 0x1f3605a80c9033e) (w 0x1fc434283530875 0xb2c30a894b16fa 0xa7c5c08ac70586 0x1f3407388f9054a))) (q (q (w 0x2d41dd84670192 0xf4c2088a768877 0x10ec27e892107da 0xa7c1618af48877) (w 0x252c1ba845f054a 0x251c3f888f90fc2 0x17ec56044fd81ce 0xc2c1848ab68d0b)) (q (w 0x52411782d48613 0x248604880a28f9b 0x74a4d1c5a90f45 0x1f2a4d8c2390466) (w 0x208c3e646bb8d76 0x240a4e9c3a10292 0x114c5a849038582 0x164c50c88a093af))))) (q (q (q (w 0x22845a983ac93e7 0x2d4c03642b38566 0x135427b82b3134a 0xf4c209867c80db) (w 0x1f52159c7a307da 0x1aec165867f0c52 0x91406487f10f96 0xa943ea43ad81ce)) (q (w 0xb0416188450c2a 0x1f844a585e90e16 0x1aee0a38a3d08c2 0x1c2e42f85a50875) (w 0x164a3e5ca6913ad 0x20e412e47f19142 0x141dd86ba9073 0x1aee07383ad0192))) (q (q (w 0xf6420e860d145d 0x18cc40e88af07b6 0x1b5c15f8ac70c5a 0x1406483ad0d76) (w 0x10ec2be80b50776 0x2417d43ad8e16 0x295c44e8b71083b 0x20c413c81650302)) (w 0x877 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,25389877416323669033009156),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(21,1121527164670107874),(25,1044959372592316565),(35,1121523314164293729),(37,1044962122310688903),(40,126457663250575),(42,118761685926023),(44,7305658333200229924999),(46,1261025489326317575),(47,153934379614215),(54,9445872508950059229346),(64,6936754982421592703109),(66,87970997067791),(84,25389877416324768745963524),(85,130869245464505973024653331),(87,16980517039),(90,6235476935654773530676),(92,12081062043),(94,14429888659),(117,140753663000738),(134,594278926303732231058777817224),(138,1445708812874547232),(140,176473763921928),(141,270242368068960264),(150,7674638251220450508936),(169,815249950523097250),(170,1153060609606910157),(171,116561924366501),(172,9335174030110970511548),(173,1153058409979502805),(181,1315075283132653572),(182,1315111018065862660),(189,13208945174268498165830),(191,810742502202318980),(200,10847144907794660253702),(204,4169180355983011217428),(205,126455112851590),(206,126455515504774),(209,77380587593332632860598448),(211,732948758678933967724783665156),(215,11879637126),(224,1806001728584532012),(228,633898146676441616215547707565),(230,3837283092687319384072),(231,34155733495849772264980502),(233,102266259734690),(239,1639371844329504829),(240,1860055372158091323),(244,9335174030110164943016),(255,13577312602188096593959),(257,1333122667527872550),(259,7674777877104563585159),(260,1823994134176776196),(263,8560329705973257404550),(264,7047444454062500708488),(266,131957436235919),(272,1819512527466668073),(278,8892253978219376681096),(286,77380144848956864553394321),(292,51177427936563469212387987541813526534),(298,102266662445202),(300,11806154924345126027285),(303,1387155418031472676),(314,12544348973408069525524),(318,26297162157932335048474646),(326,124826092160020613624643610),(328,1135011022027194523),(331,1639378441399271468),(332,124258908332187),(333,846776247426318498),(345,9445872512790900170837),(347,1139514621721690274),(364,80273342496835),(368,27381252195),(369,887298196832829572),(370,896305396087570564),(371,950348591616016516),(372,124804368744580),(376,1459212463857246212),(381,116561924366468),(388,2150190460839210870385628521054212),(394,1333127615330197542),(395,126457663250566),(396,126458200121478),(402,76171182117836391183908996),(404,968389382498336903),(407,2695489),(411,15053020595190753755202),(413,923326993851793540),(415,12101573076292473503812),(416,932334193106534532),(418,18610368442077862137924355328336510980),(419,986377388634980484),(420,119860593524899),(424,14021056788617746849869),(428,128452353245149422426816524),(441,13577312604388730724400),(445,10920940888539839766533),(451,138551150149807),(456,34155954870289456265691158),(459,12987016787981436035104),(460,12987070831176427241489),(470,761166618121920597),(474,131956429430928),(475,139104932700348),(488,981902380739747986),(505,29319919527919614859722784),(526,116561924366471),(531,1126023616599310490),(540,262472305979671137239970709570),(541,231997676605062758462339033690223072527183562672586774),(562,32040039506532928642973762),(565,3449113),(566,8276094665860639745236720700375072),(579,138554573168781),(582,140754468642997),(597,131407277514886),(598,124825649627337670324174870),(599,12101573076290661130248),(600,1333127614860410888),(623,227056332455986),(625,1040433780048076967),(626,62126433665041),(627,4169401060401896128520),(628,421967749342159459622588177011004198264836),(633,1639371844329504812),(634,1648378493358686247),(638,2150175604651971321153911125180436),(639,138003206561927),(644,1135039063399170220),(647,111225344837137533896097839),(648,508966136084504593),(654,9445818460806795878576),(659,136903627808918),(661,77380439974340744617173154),(668,77380587633869974356213922),(669,16712081639),(671,1265544484197122068),(680,1927607717301207090),(695,119688268305299409180672066),(701,1017933926403367090),(708,14020088505352483135548),(716,1157556511042060466),(718,9445854492903960535230),(733,1751936540138848260),(734,1400740985852018708),(735,1769950938648330244),(736,2629913),(737,270242368068960276),(738,1751958533056086060),(739,1769972931565568044),(740,153941762547744),(741,1842008532686258180),(742,7674638264415596716168),(743,29319919505397767626555414),(744,140754468847806),(745,170437120409622),(746,11843318661460032880688),(747,170427859386390),(748,180871810433032),(749,3318029),(751,3481873),(752,3547409),(753,65289927286972264288927876),(757,990910679572709509),(759,3514649),(760,3547417),(765,3252519),(766,1914087021606387720),(769,136904701649112),(770,3481897),(772,3547433),(773,32040076422541273222185026),(775,104464343220247),(776,14942340130748496445506),(777,596757225156504618829234905250),(778,1842030525603495980),(779,8486475169637500305542),(781,33249297426088229769560086),(782,1139542112465313954),(784,15385147558008749203476),(785,68725651447861),(788,3547445),(789,2548009),(791,3449143),(794,3547447),(795,16980517045),(802,3547457),(803,3252549),(804,3318085),(805,15053034108739421585474),(809,1878068121400131634),(810,3481929),(811,136904701427878),(813,1945622115810689074),(814,80273342496875),(815,14610298737421724516418),(816,756685010740740136),(817,954843394345042004),(818,1134987379439861884),(819,1080944183911415920),(821,120411020517526),(822,1400652473018236948),(823,279249567323701256),(824,4612100396326377136148),(826,8117414164280642797713),(828,3449175),(830,140754468741336),(832,6247145584145743035067464222392326),(833,14647106646730057334788),(834,89162190343223924555874370),(836,963850593599782998),(841,3514721),(842,1035908187637710950),(844,1008886589873487968),(845,810728206269186100),(846,3449191),(848,130857454854342),(849,3481959),(850,15680241429891399680048),(855,136354073264332),(860,3481969),(861,477434892654387253),(862,34155991763781452042674184),(864,981897982156111924),(865,1035926876180766772),(866,119998505593084561080893444),(867,1441214007326662688),(868,262468981064678267941168398340),(869,137452846563503),(870,12101573076292473487368),(871,62126567899153),(872,3394583752916426981384),(874,153933775536147),(875,17181941950),(880,218257487486980),(881,123314603042287727034376258),(884,16980517084),(885,130870057179804107303813128),(893,75567014301878964316430511),(895,563012082002665504),(897,9335065929974743187652),(898,252559716987521837668862312452),(900,1441214007192395808),(903,31435465893740974772355080),(905,16980492513),(907,136905372655829),(909,626473528865958842726360621218),(911,1657386792460812336),(912,140754468692149),(914,227055460081702),(916,463918595878232084),(920,153940821983252),(926,2150158270771006118239077111218180),(931,121510263562405),(937,1387177408666705956),(942,170430141284371),(944,20804255763),(946,1153060607593251003),(948,13208337187768711561257),(949,139104060448988),(950,1139510223473770644),(951,990910679573217461),(953,1139529467276443829),(955,136349240836228),(957,188022327394323),(962,981901280825409620),(969,981902380337037398),(975,1531292598890307652),(980,33853944816841031409844268),(985,1261054626384470024),(987,13577312602189103489072),(989,106397573658627413568126984),(993,12618036870511105556559),(994,1139548160517644476),(995,3210102802481169088534),(996,2892057),(997,139104932864162),(998,1441214009675595793),(999,114860497212369227316109380),(1000,1265563178176659478),(1001,3468379737510031573000),(1002,169330495422517),(1003,3383639),(1004,76473745037604994591375382),(1005,3383607),(1006,279244069765562376),(1007,279252316102770708),(1008,382840056743985174),(1009,3416445),(1010,4612194978516762591264),(1011,990895282047819916),(1012,1071984270166614182),(1013,153937466621972),(1014,17181819091),(1015,1153060609606951132),(1016,9445872513898734010530),(1017,153933104447495),(1018,846844077627690166491336065044),(1019,1044959372659425413),(1020,633901773859697305627943149716),(1021,1441220604396478496),(1022,1531274456680013844),(1023,3121521),(1024,309521886228302930912586989648),(1025,139104932954332),(1026,1062970470419103796),(1027,3800443658184345960468),(1028,188023401275411),(1029,1949883),(1030,139104932823228),(1031,29319919527919614859411478),(1032,1544781406935744532),(1033,1153054011261550754),(1034,139104932921560),(1035,3121461),(1036,31435871780660140451610662),(1037,136905372786914),(1038,3416405),(1039,9224453027221933916310),(1040,2892097),(1041,1445708813008764960),(1042,2287666510258040504352),(1043,8560307158836116242568),(1044,1391665617346101280),(1045,140754468831420),(1046,2031669),(1047,2629943),(1048,169330495365156),(1049,1153060609002799292),(1050,262470492037476332793191841836),(1051,119311239487575),(1052,762648444787428037939765329940),(1053,1013430876867567764),(1054,463921344993206292),(1055,175934678630432),(1056,1139529467276443796),(1057,1391681012522254396),(1058,3416373),(1059,1441184868859117585),(1060,2535563671855448907461402672087084),(1061,29319845709414273399390228),(1062,3514709),(1063,3383655),(1064,1139531666702352538),(1065,1819512527466643500),(1066,16980582638),(1067,1153060609606820021),(1068,391847256468660256),(1069,1445688469291941908),(1070,990895283725566097),(1071,9150346227178059522133),(1072,990912327162527892),(1073,153937466523656),(1074,990895282853150867),(1075,127558517137613),(1076,8855482114753982767310),(1077,1400667318371532822),(1078,3837359650583523696678),(1079,1387154318989631508),(1080,1076487317018214562),(1081,1474601),(1082,3449161),(1083,4462662491399397460933783316594696),(1084,31435650392705809076453384),(1085,17181941998),(1086,8117540287063797440645),(1087,7674638256168252801157),(1088,1535784652907249672),(1089,279249567726436374),(1090,9298240004618700030148),(1091,3449129),(1092,37783433305411993916112928),(1093,37783433305410893599178784),(1094,227052506890262),(1095,76171182117836391251017861),(1096,169328817643556),(1097,1261037034869424133),(1098,120411020517574),(1099,1391660119317725204),(1100,14765744338),(1101,16980336855),(1102,1139538264241840292),(1103,1540282755446358035),(1104,139100905914530),(1105,7674638263316085088398),(1106,562984041838854176),(1107,1153058409375523029),(1108,95668787273862),(1109,109413085282471),(1110,3121495),(1112,2810167),(1113,1139534965237235890),(1114,1540287703248683030),(1115,1540401502701559815),(1116,1085467027878199441),(1117,102767254974397362995896402),(1118,37782916796576829731733536),(1119,1376309),(1120,194067963543584),(1121,117661570228358),(1122,2287666510258040471572),(1123,1585329197751697440),(1124,193521630584924),(1125,911201249501394458749705191504),(1126,1044959372122824868),(1127,127558517104804),(1128,972895731307806868),(1129,138000387637410),(1130,1153054008510087330),(1131,1540278906014556182),(1132,4612235516959716245536),(1133,3468379744108309430294),(1134,8523368657781697724548),(1135,1711436586065731629),(1136,120410953269398),(1137,3514697),(1138,2695465),(1139,4169401048307872350216),(1140,238046415061000),(1141,170430141087763),(1142,68725986992181),(1143,1787965337157812228),(1144,136903627808903),(1145,68725315903541),(1146,114860497536637747409420373),(1147,12550668438),(1148,47834460553269),(1149,1044962122310148135),(1150,1017933926738911410),(1151,277331515939624790701357154348),(1152,1531305793096949828),(1153,222108462866476),(1154,12101573072442370629640),(1155,1477242806694625321),(1156,1783483730447679532),(1157,1711498158918287452),(1158,103915996954786),(1159,6641584539998488272936),(1160,1139548161390158012),(1161,15385147560759206117436),(1162,1080956276055875593),(1163,279807698175895011507852148768),(1164,279807093712985204193264795680),(1165,141303955292272),(1166,911199133069215622283706105925),(1167,153940822065172),(1168,7674777876553801015432),(1169,1044959372122628260),(1170,75566387103578757971460242),(1171,1153060609606951100),(1172,936845489248239752),(1173,2531609),(1174,4169401048307872301076),(1175,170435509895190),(1176,11275468809),(1177,1265564827779727392),(1178,3579082725447983857672),(1179,1139538264241578148),(1180,2793753),(1181,1265558230038773780),(1182,12544222866021097775172),(1183,1035945576267300947),(1184,1080981565830127687),(1185,2810165),(1186,163279624388616),(1187,391859901523296276),(1188,1002765588071216758497387053122),(1189,3394583760613008392212),(1190,140753462124734),(1191,1661890391886561297),(1192,1071971074416623761),(1193,170441483182102),(1194,140749166706850),(1195,6494033124651959435400),(1196,779215655006249095),(1197,153934379614230),(1198,12987070831176964505632),(1199,208924121587772),(1200,208915598762076),(1201,1711436584052031547),(1202,136353871487108),(1203,1153058409375604949),(1204,170429872848934),(1205,2271793298505211346592742542278665),(1206,16980517102),(1207,170427591024662),(1208,138003206561942),(1209,114859759342597480693211168),(1210,208915598639163),(1211,13208337187768711766095),(1212,170437120507942),(1213,1080943082923106385),(1214,990910129817288852),(1215,175934544527392),(1216,1477237857751449641),(1217,108312969494662),(1218,131951059804241),(1219,31433842382078812738453512),(1220,990910129817288885),(1221,17181425775),(1222,9334863217407197708340),(1223,8707908162161353261224),(1224,8892262985418631422092),(1225,139104395952316),(1226,194065949966344),(1227,118211795796118),(1228,279256164393467924),(1229,1013427028241186964),(1230,139104865722574),(1231,9335115471767049961634),(1232,238046415077384),(1233,141304224743520),(1235,118210788769939),(1236,1477288986652753928),(1237,136905372786785),(1238,1153052362061701318),(1239,2941239),(1240,837766848812695697),(1241,1153054008443052194),(1242,1121517267924459668),(1243,1121528813937418453),(1244,139104932954300),(1245,31433842382079912250097672),(1246,15975348768584749023240),(1247,16779108527),(1248,1080987069898653895),(1249,12987070831177568526368),(1250,1477237857751433257),(1251,1085497816552874116),(1252,118211593429015),(1253,3579091732647238598664),(1254,1080983771162443888),(1255,279256165601509398),(1256,846779546430898324),(1257,508960090515554321),(1258,31435871618509110637756424),(1259,139103321833634),(1260,1153058959668330702),(1261,1153060608935772366),(1262,1153060609606459485),(1263,1612350795918622799),(1264,77380144857964063808045201),(1265,8117490733720645304465),(1266,7674638264415596716172),(1267,140754267545775),(1268,6493974569610130817159),(1269,136905372795096),(1270,633893309866034219464864678024),(1271,106397573658627413702639648),(1272,959370086871089316),(1273,1153060609606779042),(1274,13577312605488242360361),(1275,118761685925959),(1276,170431214927919),(1277,1396172512689307655),(1278,51509735027119074660946957828498800644),(1279,8523287577046157697186),(1280,175925887344657),(1281,1711436586065690677),(1282,193520556818449),(1283,9335178533710866424028),(1284,153933775552529),(1286,1153058959198314630),(1287,227055460081726),(1288,7674638263316085088392),(1289,1532015),(1290,1085495068713197741),(1291,9187550532977523703905),(1293,129757943226532),(1294,136905037242564),(1296,815243901531111464),(1297,136905171460193),(1299,9445872506202488479932),(1300,1860034480363323414),(1301,4612122917624860639254),(1302,14020966716625668907040),(1303,188022327492678),(1304,990910679572709523),(1305,77380587633858430155210914),(1306,1080985420899663984),(1307,137454457340082),(1308,169328817643540),(1309,990910679573217413),(1310,153938137628692),(1311,1153054010859167904),(1312,1153045214162165920),(1313,136904298954968),(1314,1017926228882333860),(1315,17180778559),(1316,17181843631),(1317,1153016073479782550),(1318,118761685901447),(1320,1711436586065559597),(1321,140754267545831),(1322,139103724904623),(1324,120960977617050),(1325,140751515803838),(1326,8744680027829260558468),(1327,140753663287486),(1328,16980385973),(1329,136904768757976),(1330,34155991763780351859884040),(1331,1013429776952729733),(1332,139104932864175),(1333,16980385980),(1334,139104932864181),(1335,1022438075987951764),(1336,12876304794493026664514),(1337,193520556802065),(1338,16980582590),(1340,1139538264241643693),(1341,123709555343565),(1342,131406002446470),(1343,1914091967260991526),(1344,136904701649111),(1345,8560329705974331129990),(1346,1130540411641463015),(1347,4611965270744698716182),(1348,1441205211233591313),(1349,262463237744553761983627837444),(1350,1153058409979633880),(1351,140754200355032),(1352,3837314625583842885640),(1353,3136225748696426758176),(1354,13208364209364596580390),(1355,8560329705974398263431),(1356,16712016052),(1357,169333179981877),(1358,16175128774),(1359,127008023134343),(1360,1121528813937500375),(1361,1062977070576410805),(1362,1139543212446990500),(1363,16980582463),(1364,140752589652184),(1365,1657386792662138897),(1366,140752589619408),(1367,1135039063399170237),(1368,13577312605488242499632),(1369,1008926177124515936),(1370,120411020517511),(1371,262470492037476332790507159556),(1372,124833028351989302738337814),(1373,130881457479341632779501590),(1374,1153060608667254963),(1375,1067474069577007252),(1376,119687567288493311217205314),(1377,262470492295739758674184388614),(1378,8707881132868618190980),(1379,170430141284405),(1380,16175128742),(1381,1071984270166999175),(1382,8707908154466382413956),(1383,1261054628464869384),(1384,9187514495383337869518),(1385,2535581007852476998544656895000622),(1386,12101532543345400348740),(1387,116561924366485),(1388,9187491977934352736390),(1389,262470492037476332793527484460),(1390,2150098843603384418182525842767876),(1391,175928370511920),(1392,1711436585126027349),(1393,1333122667527872548),(1394,18777597050402363529304283675741339692),(1395,1441214007326769193),(1397,1842020080779714564),(1398,1711436585125765173),(1399,1441220607819104301),(1400,111225344864159681416142893),(1401,13577312605488242360365),(1403,1441220606745362485),(1404,12986944723789992796192),(1405,33551602631941034418470978),(1407,175925082054688),(1408,14647106643978392584196),(1409,102769025226775806978719749),(1410,111225344837124888237309997),(1411,16980385982),(1412,9445768917360791486566),(1413,111230030337156604477898832),(1414,13577312604388730732561),(1416,208915598762037),(1417,132506990731460),(1419,140754468790447),(1422,10920940892388331790341),(1423,132506252443793),(1424,1711436585126035507),(1425,555401969594952438438998576675246869856304),(1426,13208364209916567142441),(1428,9335119953376042066052),(1429,1135026966690889852),(1430,1035947774888738918),(1431,17181819107),(1433,132506319167657),(1434,132504305901737),(1435,981897982156013608),(1436,9445872513900143354018),(1437,105015844110498),(1438,140754468438189),(1439,7231862348606625349765),(1440,1711436585126035509),(1441,114859316620739711664037924),(1442,3911169165218134999084),(1443,1819512527668027438),(1444,1008905279020638229),(1445,1153060607593136290),(1446,127006747828393),(1447,6494042131851214160008),(1449,1085469776657326242),(1450,95669055668379),(1451,76472675441733133845823633),(1452,1747420847360221188),(1453,140754267267271),(1456,9445818441014378307746),(1457,10847144917140509089798),(1458,93702598165064095688187910),(1459,1842018981268070406),(1460,9445818456959310487712),(1461,2535563671855448907461399987404804),(1462,1315084628981489668),(1463,12101532537847171039300),(1464,75264155684703894810968198),(1465,1139538264241578153),(1466,8892375605650314879142),(1468,1117016417277452433),(1471,129669839200694831606317076),(1472,1400667318572466196),(1474,1121523315976298665),(1475,1135039063399112876),(1476,3023169),(1477,188023401275474),(1480,391847255663181844),(1481,103374595819432220926590983),(1482,37782510914158511813476372),(1483,104464343261326),(1484,123709890871443),(1485,202864056467488)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596664,get4 s2596664 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596664 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16f656385bd1465 0x1202306c839100d 0x29f4107470b86fa 0x20e635c8ab0900f) (w 0x22be17e81810cad 0x25524d2c2db1585 0x1b5c16382b7167a 0x2e0444b843a9417)) (q (w 0x32424483ed07a6 0x24c0e9443b848a 0x123c59484929433 0x289602984b6943f) (w 0x19a2527c5210969 0x19a61ec86731576 0x17d44188b6d0fa9 0x29de495826094af))) (q (q (w 0x293a53ec4bf0f59 0x164a271c1d309c6 0xb140e94a4f888e 0x8de11b85cc9577) (w 0x5fa488c9110f35 0xb1459d4ac38012 0x566269815895d3 0x261a57ac4c71435)) (q (w 0x5524c3c0690286 0xbf410741558a06 0x2c3e5538ade95fb 0x2c560a3806f1395) (w 0x228258cc009100d 0x51c4964b1b962e 0x2c6e58d8592925b 0x2d1a50fc2fb143d)))) (q (q (q (w 0x23943664b27843e 0x2d2a472c01f163a 0x14345724b1d88a6 0x208e41182d695cb) (w 0x2ee05d842507a1 0x1b220d1c5b50345 0x102c56842df85be 0xa6e486829a884b)) (q (w 0x2b4a2dac98d0eb1 0xb7418446c989b6 0xc2626e8ae485bb 0x1bea4c6c00316c9) (w 0xb6c59146fb8aae 0x25660a5895895a3 0x2b4237dc2c70df5 0x10a44a5471f8e3e))) (q (q (w 0x1b5c52a8a3295a3 0xd24172820e94ab 0x55400a8019001e 0xac28f84890e42) (w 0x132424485710b4a 0x2b465688a3295a7 0xa02572c06f10c5 0x84c5684ad395a6)) (q (w 0x1c640a388550dae 0x16942b883bb0f36 0x1f6c2e94ad181ce 0x39c51e85e70dae) (w 0x19a428588548ba7 0x19a60c480e70776 0x21543d0851b0a71 0x1c542b886690982))))) (q (q (q (q (w 0x27742d281890ba6 0x14e62d2857115a2 0x14e2334c6fd1415 0xeec2be87291612) (w 0x169433445398b4a 0x14e61408ad30a72 0x19a626284c30f55 0xeec12284df0d75)) (q (w 0x174c24e80b489bf 0x179c26f87510e9e 0x39c0a38a3d128e 0xafc16385bc89bf) (w 0x1d3438a85710dae 0x137e2d283bb09be 0x104426f84d11029 0x16f61f683d308ce))) (q (q (w 0x39c3a6843b09bd 0x244226fc4d70b7a 0x10ec44b829d0c1a 0x135c073824511f2) (w 0x12245c289d68877 0x1c042da84bf0e9e 0x15c42be83ad0876 0x10ee2de84df0b66)) (q (w 0x137c21d871d0f95 0x1ac080443b8a72 0x9fc21d44df8286 0x268c159443b8a72) (w 0x1d5c21d87b50d76 0x1dc1ac42b38876 0xd662a9859480ef 0x1ba42d3806d1339)))) (q (q (q (w 0x26bc252406d8e4e 0x16d621486e88a73 0x169c2b887271671 0x16f621d82b30f7a) (w 0x1eb40c484c10349 0x7540ee829b137e 0x181434b8397106a 0x17b42f882c10586)) (q (w 0x51c51e8b910b86 0x8ac39387750f6a 0x77653087a2834b 0x6921cbc88d0bcd) (w 0xe6c58a846108be 0x39c2de85710566 0xacc0ee843b0e82 0xac44e841a58876))) (q (q (w 0x24dc01981dd89c6 0x12fc3d681750912 0x16f40d2885f097a 0x10ec39387b507a6) (w 0x15343e341a58566 0x19ba158c0e71032 0x282a034c0690286 0x14ba159c5a50e46)) (q (w 0x1ae413d80ff0342 0x18fc32087db08d6 0xafc28582d50c76 0x16941158a7510f6) (w 0x18dc15980e7028e 0x169415c882b09d6 0xace2d28a0a8343 0xa020d0c1a10501)))))) (q (q (q (q (q (w 0x68437e85a51416 0x4543e641a1850a 0x1b2a08ac1490742 0x147c01543a1858e) (w 0xaca21dc4890992 0x6843d182810e2a 0x16f60a684808343 0xa140d08a6d0501)) (q (w 0x1f5c2358b928343 0x18ec31f85d38fb6 0x19be20888148c1b 0x6841e983ed09ae) (w 0x1c045348b1c8d77 0x69435d85b30192 0x68235dc1a104fe 0x1d5a036c6bb00da))) (q (q (w 0x1ca635d81a50192 0x2dcc394817503b9 0x1ef425f87ad0912 0x1c9c0d280bf00da) (w 0x1ed40d0885f097a 0x724271406d8d76 0x1d940e941a196a6 0x144c25a41a5856e)) (q (w 0x240a0eec15f02c6 0x1f4407d42b78c92 0x1aee2d989668c93 0x1ca62b885a51635) (w 0x3ea3b2c2fd1351 0xc41f547cb8f92 0xb523e6c2f90fee 0x49a3e8c2d3164e)))) (q (q (q (w 0x27240cc07901aa 0x4c6085813114ce 0x74a415c0910279 0x17f42f64205840a) (w 0x17f626f806b073e 0x217e24481770fed 0x4c603c814d0261 0x22362b885a914a9)) (q (w 0x2232432c0cf10c9 0x1c3444648978e4e 0x114c26588970d76 0x1164394488d80da) (w 0x28f43d1877f0e2a 0xcb2394c06d01ce 0x644238830506a6 0x242441a85fb0726))) (q (q (w 0xb5a47cc45f08c2 0x2446152826103ae 0x445b88f90d89 0x1448485fb0322) (w 0x2a9c56346c581ce 0x1ca42f387db0506 0x116458d4283911a 0x85c5aa813a8e53)) (q (w 0x764362488d86fe 0x9dc13d89990496 0x17b432a87d7028e 0x1f6c4b785f10d2e) (w 0x1b160738a3d0bce 0x2c3c36282bf0dad 0x28f42f786430b4a 0x1d4426886bb0e9a))))) (q (q (q (q (w 0x67c14187570e92 0xa0403680e70932 0x1b162078a8e8507 0x20d23e4c7c9118d) (w 0x17ec4c648f98696 0x1b1249bc9090412 0x11643f849478b66 0x5400c82e28fe3)) (q (w 0x266617c82f30692 0x1f4a4d1c0610411 0x198a4d4c061060a 0x4840938079020e) (w 0x26a607289a8935f 0x190c12cc2590355 0x3fc2f685ef0c0a 0x50c50449d18456))) (q (q (w 0x2776527878493af 0x225e3d18459112d 0x1dfc20985a90cf9 0x19f603683ed112e) (w 0x85a394c5710e51 0x64c119808f058e 0x225e0a58b570a42 0xafc2d1851f1331)) (q (w 0x13144e84a0b8d9e 0x225c3a049d180de 0x51c50586f713a2 0xf1c39387bd01ce) (w 0xfb420a884107d6 0x11642b88467017e 0x1b43c482830cfa 0x1c9c2d387288cfb)))) (q (q (q (w 0x19f603687890cfa 0x966322860904b1 0x1a5c48383f108dd 0x8ac4e882590cb2) (w 0x1314037839b028e 0x225e38a87289083 0x1bf24e8c51f10a9 0x58c3918b711082)) (q (w 0xfb4394801302be 0x225e4a385a5112e 0x225c26681dd0e51 0xa0e33e82830b4a) (w 0x274445083b713b9 0x16942b8870d162e 0xa0e33e806d0506 0x1d5a33ec4550d81))) (q (q (w 0x1c045a547298506 0x225c221867c912f 0x1ca42d289d1162e 0x19f603682830e92) (w 0x2392394c3c3113d 0x208a44bc4c5004e 0x272411c39b0456 0x134c4f5489f8112)) (q (w 0x3ec4958a3891cb 0x14fe29f80fa928f 0x179c42287d70fe9 0x1bda3fac0fb0bd2) (w 0xf1c2af49d180d6 0x5840b1834913bb 0x282e16282548693 0xcca527ca770201))))))) (q (q (q (q (q (q (w 0x152c29c45d98bb2 0x12da29cc7c704f2 0x206c38c492f925e 0x153c29c4a5582c6) (w 0x92c54542b18562 0xac607382b08a73 0xc0c1584a678312 0xf0455b4a698312)) (q (w 0x29b645a880913be 0x2b1a523ca470959 0x154c551466d8cda 0x13dc3f7883303d2) (w 0x155438141e989a6 0x103c22587f88e07 0x164c24587028ff3 0x103c35d844b144e))) (q (q (w 0x1cfc25f87388897 0x130c534448b8cd2 0x297c5248aba8d77 0xb4c11389028e07) (w 0x29c421e4a2785ae 0x14b450981d2887b 0x15c44df84eb0a0a 0x29c61c983369427)) (q (w 0x23ba074c0e91601 0x13745854a778076 0x8c1784a8b89b6 0x2b02551c3330656) (w 0x24ba55dcaa30c8e 0x289a497c2fd07e2 0x172a568c611168e 0x1282569c0c50182)))) (q (q (q (w 0x22621f7c54b07de 0x3a44fd44a1878e 0xb0448189090412 0x2c06013833093f7) (w 0x213c2568273094d 0x2c261b28594894f 0x24b2585c2f307d1 0x108c22e48419082)) (q (w 0x49c08e835d08e6 0xe6c5454423814a 0xe6c4004a8b8f62 0x1ee43d88433097e) (w 0x138426d85a50b56 0x145435044dd89ba 0x200626484b28d43 0xf62587c3b9080d))) (q (q (w 0x32407d486f90de 0x2b760c18adc962b 0x13ca58bc4eb1405 0x22ac259435586aa) (w 0x21345bf48ab896a 0x2e242984b1b8bde 0x5840b1855e963b 0x1e4c03687849647)) (q (w 0xdf400a83168f0b 0x26560378994964f 0x31c080802307b9 0x1a3440e86970be2) (w 0x128622284a09653 0x12ca56ac4bf15a9 0x1a02598c51f061a 0x7c07d4b3989de))))) (q (q (q (q (w 0xc2c158401f81fe 0x7c2e5430b831e 0x18fc3ed846b0ec2 0x25c2374b3b8c76) (w 0x283c2f3868b01fe 0x29dc07f409781ce 0x17c43b0827b003e 0xcdc1cc86970c6a)) (q (w 0x242430a809708c2 0xb5415482a1043a 0x25e0738a2b05a6 0x3fc1cc803b156d) (w 0x1d8413d8461003e 0x1f6c507846b0d26 0x25c31d863f0c86 0x242204bc0e71456))) (q (q (w 0x119210eca2d12ea 0x11bc23887b70836 0x16562b885948733 0x2b22400c4891001) (w 0x1c6a53bca9d00ae 0x10b419b471b899e 0x20ee06b883a956f 0xffa59ec55d07fd)) (q (w 0x198a5a5c2e505ce 0x2d4621484331312 0xa5e30a86ad052d 0x1b225aac4c90925) (w 0xb425abc56d0ad6 0xc0c0e74b5d854e 0x211e0a18846839f 0x5942a48b17092d)))) (q (q (q (w 0x2c5e153826104ba 0x12da336c2450cd9 0x2e1a5afc15f02c6 0x7142498491102a) (w 0x19825b2c16302ba 0x13dc57a4b6d8456 0x2dee1e28b2296ef 0x2a0a53dc3ab14f5)) (q (w 0x2df60b1815f0026 0x2dea5b7c35316dd 0x15dc1a44b7b8ae2 0x58c0ae84908693) (w 0x57427b849496ff 0xefc1ec4b8382c6 0x2e2626b86fc970f 0x233a5c6c37d062d))) (q (q (w 0x1afa467c16302ba 0x1bc11589f5137a 0x12f40a3839b1712 0x2e6c55849bd8a16) (w 0x124446785089713 0x71426b8855171f 0xb525c8c16302ba 0x51c1158907065e)) (q (w 0x5c0068776920f 0x2db45c44b938026 0x1a5425f87d89737 0xee44de80e716fa) (w 0xfb42b888551646 0x1f66009800d002e 0x58c0ae89bd0925 0x2dec4ed833905f6)))))) (q (q (q (q (q (w 0x1a2429485a510aa 0x3400b87270fb2 0x241c33049bd8026 0x12d425d84d105fa) (w 0x57c009800d002e 0x13445cd415f82c6 0x4c0068017097a 0xfec59144bb828e)) (q (w 0x12ec5af8571102a 0x1a244de815f0a16 0x4c00680170fb2 0x2db456f43fb8e4e) (w 0x4c006801704fe 0x1a5c3228af70e02 0x1f661fd872b0e4e 0x2bdc31d87db158d))) (q (q (w 0x26d2483c3fb0e56 0x241c34485270b92 0x1c9c57b863f08d6 0x231c21986630852) (w 0xfec39581470fb2 0x17260098017001a 0x1c44483ca690cc1 0x1c0406b89b504fe)) (q (w 0x198c21484bf0b92 0x51c3ec88c70866 0x5c00683fb0e56 0x16622e4c7270026) (w 0x12ec5be88a7078a 0x172438c815f0a16 0x1f6446384330cc6 0x5c39383fb0e56)))) (q (q (q (w 0x58c009800d02c2 0x13245c7415f828e 0x5740e2852914ea 0x2e4c38c82bf02c6) (w 0x13245be43fb82be 0x172613f89068977 0x1c04009800d002e 0x23bc3eb88088e33)) (q (w 0x2b4456080670c76 0x28ac2e783910bb2 0x1c1c16180e70616 0x1f94181839b0e3a) (w 0x51c25f8719054e 0xafc5c98a750e56 0x1bf238cc3fb02be 0xe0c2ec806f1722))) (q (q (w 0x10941ff80dd05fa 0x198c20583c50802 0x12fc0a3839b11da 0x1c643448a750e56) (w 0x2e4c0098017001a 0x1264294815f057e 0x9fc38047d987f6 0xe623eccb930fb2)) (q (w 0x196434b86bf0f76 0x1984037822b0dd6 0xe6c38e87070fb2 0x1c641fd84bf028e) (w 0x57c0098017001a 0x5740e28b8e82bf 0x27c4380439982c6 0xd0c19e834887f7))))) (q (q (q (q (w 0xbb427687ce8693 0x3243b687008e33 0x1db60ae8161017e 0x9dc3ddc82f15bd) (w 0x20be4a18a2e8fb3 0x12ec0af8a810e29 0x121c03f8ac48977 0x10a400d8151024e)) (q (w 0xa9c064862309ca 0x14a434d82bd01b6 0x7440b1815d038a 0x1c34395815f0e2a) (w 0x74600b8013001a 0xbec1b3835b0149 0x121c1af80a4920f 0x54448384950a12))) (q (q (w 0x221c0c482029287 0x12ec34a88470c7e 0x250c00d822b097a 0x135c12080750cc2) (w 0x57c38a81cb0732 0x14a40e2815d02c6 0x26f6009800d002e 0x9bc05f81890331)) (q (w 0x6c0a189bd053a 0x5740b081d11286 0x1c5425d869502c6 0x7140e5824102be) (w 0x135c330822b00ea 0x3400b85290732 0xa9c1fd40758026 0x5860ae8161053a)))) (q (q (q (w 0x1d4207844d1551 0x1d60af87150b5a 0x16cc3fc826b0895 0x103c26b8b6482c7) (w 0xa04294815f0e2a 0x57c38a807502c6 0x57c535871482c7 0x54423f41c580ea)) (q (w 0x61442282488397 0x66402285e902ce 0x50c2fe84df130e 0x71414e81cb0036) (w 0x135c330822b08a6 0x1a5438e87070d36 0x159c25e876d0976 0x1c340368689081a))) (q (q (w 0x4c00b800d02c6 0x1d40af87150b66 0x57c38a807514c2 0x8bc0a182d68037) (w 0x57e226883a80eb 0x5c006801b0eed 0x1c2c461401b8026 0x59e20683fe82c7)) (q (w 0x6c17382e50eee 0x6140a38ab2830b 0x6c19d8341068e 0x289c1548902838b) (w 0x95414a86d68397 0x1abc2d2827f0abe 0xba416a822b0cc2 0xcec1a081c505ce)))))))) (q (q (q (q (q (q (q (w 0x7462b8801b068e 0x19845c28a3314e9 0x232426286950852 0x61455982e9097e) (w 0x6c1a3833b0682 0x2762120c5a50ae2 0x23242148abd1426 0xd040c28ab30736)) (q (w 0x1ae429483470676 0xb9c2af85a50c82 0x9042b882e90036 0x1ddc0e886430d26) (w 0x9061228a8683a3 0x135c330424981ba 0x191416a822b110a 0x71417488c70d2e))) (q (q (w 0xb8c5a885290676 0x61455986650036 0xd1c1a086af03a2 0x100a135c01b0676) (w 0x23b433142498492 0x1a6c12483998816 0x71417382e504d6 0x74433281851566)) (q (w 0xcec1a383410d5e 0x30c4d141d18036 0x17c44818a3d01fe 0x231c59486970dfe) (w 0xb6432e840b0cc6 0xd040c28ab3038a 0x2d2c06e83470676 0x6c17382e5080e)))) (q (q (q (w 0xb8c5a8877703a2 0xcec1a081851566 0x1dda0e2c01b068e 0x714124c66514ea) (w 0x2d2a0e2c1d1057e 0xe643bb426b8036 0xd040c28ab304d6 0x1a6c00d83470676)) (q (w 0x74415f8249038a 0x9dc0308538830b 0x18bc07f801f0ec2 0x10dc38c41c588d6) (w 0x30c063820883a3 0x9ae20583e68493 0x221216cc06f159d 0xcec17182e90a52))) (q (q (w 0x10241f143998036 0xfee10c820287c7 0x83a204cb4d0cc1 0x1f408e444b8992) (w 0x131420486948977 0x102600d82e3097e 0x14e63eb884f14d9 0x112a1ccc4d70731)) (q (w 0x9fc172865d85d2 0x172434a47078036 0x6143c984090e0e 0x6c1a383410676) (w 0x172607381ce8813 0x14a42b885a513b1 0x1e4c20483990cfa 0xd1c19d8341030a))))) (q (q (q (q (w 0x29a434a43998036 0x14a42be88850992 0x1e4c26282e305d2 0xcec1cc8661030a) (w 0xcee00d83470682 0x15c42af8a0b14e9 0xba4204833b0cca 0xcee3bb801b05ce)) (q (w 0x15dc2bc81a10965 0x294c28984cf0aa6 0x151c1fb41a18b5e 0xe662bb89dc868f) (w 0x10262a983631611 0x1a2dfc0c10b7d 0x19f6002875d158e 0x1c1e1dd882f0fa9))) (q (q (w 0x1c2e42287e31685 0x1a164c686850e51 0x11c20d5c9450355 0x1c761c98719886a) (w 0x175a350c30d0d41 0xe0404d45d78312 0x1c2c346476d814a 0x24ac07f47f9918e)) (q (w 0x123a417c0e71122 0x209241dc4d309f2 0x13145c44825854e 0x8ac5ae49438456) (w 0x8961128902928b 0x261e230838d0b9d 0x1840c7839701fd 0x1a8c0fd84a8872f)))) (q (q (q (w 0x9f431887d90a96 0x39c0c689f90586 0x9f61e2826a83f7 0xf1401a803104d5) (w 0x18402080fe806b 0x83e512820e8083 0x9ae22b8445001d 0x8c23ecc30d07fd)) (q (w 0x82430c80e500ba 0xb4c0fc88530b8e 0xa44093405d85ae 0xd341784231823e) (w 0xd362448b548523 0x2cfa30cc44507c9 0x3441f2498d85f2 0x122401549a38792))) (q (q (w 0x86e10d8ade937b 0x12fc3a784890fed 0xfe201ac035097a 0x39c3eb872511f6) (w 0xeac1d286c08e4b 0x276e05a874891f7 0x111c360852510a9 0x20144dc81551142)) (q (w 0x1d642d285710e02 0x2154109895482ab 0x1694380850514ea 0x137a0aac1550eb2) (w 0x27d2292c39d1266 0xea436048058736 0x2a642b349338746 0x1461c2805093bb)))))) (q (q (q (q (q (w 0x103420789db0e95 0x253450b43858ea2 0xa6605d8298929b 0x4ea4edc24b15b9) (w 0x88c29a49f18216 0x15c0b14223898a 0x13242448801096a 0x12d402b81ae82c7)) (q (w 0x24e43fe41af8966 0x2b420047fd95ca 0x237405b855e9273 0xf1449c83e50842) (w 0x13e458949398912 0x1f2c2384a0b9332 0x19c03088ee9427 0x2a7453b88c2944b))) (q (q (w 0x26c44ab89fe94c3 0xc1c18089a49363 0x1fb63f683fe93ff 0x1b3a534c4410e99) (w 0x1d5437382bf01ce 0x1b0449988fb14b6 0x1d3423b835d14d2 0xdfc1be87ec9267)) (q (w 0x22543018b8c8fdb 0x1d2c3f686c1156a 0x1d3423b84731266 0x276223bc75706ba) (w 0x2256547856709a6 0x24ce3ab83430842 0xd1204bc147012d 0x3ec4ad80c312de)))) (q (q (q (w 0xbf418388e101ba 0x27e40fb8a9491c3 0x714071834483ef 0x1d443a2876103ee) (w 0x130c4c041f78a52 0x2543a788e103ee 0xec41d985291356 0x142c59488370e96)) (q (w 0xd7423383430b36 0x1a2c42785f10c6a 0x25d416a868f10ea 0x1d2434687e3145a) (w 0x10842cf82bf088a 0x10a423886970c8a 0x55423b89330716 0x25623b81470eae))) (q (q (w 0x7de20583c507fd 0x296c03082bf0cf9 0x39c07d80ff003e 0x11c434b85f10c6a) (w 0x1d2c0a3838b0852 0xf4c360837d03ee 0x11dc233809508ba 0x1d5c0aa857d06ba)) (q (w 0xd163e18834812b 0x2543ab85ab0761 0xece23b846706ba 0x202c4d888090e9d) (w 0x18439680070296 0x256c07d801f00b6 0x1c043a280e701fe 0x1a5c34585f10fae))))) (q (q (q (q (w 0xe2c29483b508e2 0xe041be837f0852 0xecc1a1845d07a6 0x15f41ae847708ce) (w 0x1d5a1d9c75702aa 0xeca210c0950b56 0x11dc2108755028e 0xd0c0fb845c8767)) (q (w 0x16ac1ae83b11382 0x15f423b8467012a 0xecc3a5875702aa 0x1c4c30e8b06812b) (w 0xece28c896c86bb 0x1a82210c2ed1279 0x1cc43f445d898e 0x12242658a9688ef))) (q (q (w 0x120c04a847e8c3b 0x31c16f83d68d43 0x100e18984028e27 0x23c429380ad05c9) (w 0x514504483783ee 0xccc148833090ff 0x28604480a08523 0x25f2470c57713b1)) (q (w 0x15c44f9493385f2 0x28ec41b89b4927b 0x1d5c4b6c3c50816 0xca24d8c7010852) (w 0x289432f432981de 0x27062d689dc936b 0x288c24480b70b31 0x12fc01a874f0d36)))) (q (q (q (w 0x2fc13e82eb0656 0x1a3c2f8887501f6 0x1d54463839b0d2e 0x26c41e2856713d6) (w 0x51c54c80dd0816 0x149c17e89c10e9a 0x1d5c20581f711e2 0x12242658b72806b)) (q (w 0xbc1b382fa8d37 0x16fe06285be93bb 0x79614781e50409 0xca102c3cf0af5) (w 0x2ddc391428f84da 0xb8a1e7c15d0036 0x199a2bdc4930fee 0x15ec0be86678676))) (q (q (w 0x6e00d87228af7 0xda391c3cb1165 0x46438448b381a6 0x27ce0bc8a448233) (w 0xe6628f83990029 0x2826399806d0e69 0x1efc3a188050f49 0x29164cc848e900b)) (q (w 0x26645228a5d0699 0x287252dc4c90912 0x2dda1b3c36b06ce 0xdae27b8b130e8e) (w 0x9e23a3c4c91379 0xf724dec27716c6 0x87c28747138e26 0x5ec2d1450f843a))))))) (q (q (q (q (q (q (w 0x16120bdc5690a8a 0x297615482d103b6 0xeec073886b04f5 0x29a6084813a90d7) (w 0x6a52aca550035 0x2e0c00d41dd83ba 0x217e265885e94d7 0x20aa536c5ab1519)) (q (w 0x136c14b4a87829e 0x263606a898c852f 0x261a525c01b1495 0x8a4034498785fe) (w 0x8a60a589ae80d3 0x22320a2c1450a49 0x38c1cb43818702 0x8764b0821c872f))) (q (q (w 0x8c2292c0c90eb1 0x16f2446c487157e 0x15dc52945bd8882 0xaa450049618b5e) (w 0x28060078666935f 0x161a529c10b020e 0x2d9a54ac56b0836 0x2a5e08080ff01c6)) (q (w 0x1b5254cc39315f1 0x19c03085cb16ce 0x39c40746d5952e 0x9da54bc4330776) (w 0x1e6a144c28b0512 0x2ad63c6828b8d76 0x2af6226840f1485 0x2a82518c0cf1461)))) (q (q (q (w 0xdd43054aa189a6 0x39c3eb8a2f07ea 0x2afe290829a87eb 0x19603280c701f9) (w 0x242214bc2970a59 0xc5c0b34ac5944a 0x13fc30b416789fe 0x1f1227fc5550672)) (q (w 0x265446446179142 0x1fb424147c5828e 0x22542aa81668907 0x59e2d6840d151e) (w 0x19ac1e5812914b1 0x103423d87ed1656 0xce40b341298b5a 0x26563f68aac82cf))) (q (q (w 0x16b420684411656 0x2964094847e94b3 0x4a60b385ad081a 0x59e1dd88111169) (w 0x14940b3832701f9 0x22d433f85f104fe 0x2d1223fc78b0776 0xb041618551054a)) (q (w 0x189c56389530faa 0xeb423f8b1b0c66 0x1ee41e983bb0a4a 0x39c13f8759048a) (w 0x16b43a181290f32 0xeb455e878a875b 0xda61b48a1c875b 0xeb435d87af06c6))))) (q (q (q (q (w 0x1efc0c084b088ff 0x28bc17e8a9d0cae 0x1aec3d7806f0776 0x17b430285e70fae) (w 0x12c4362878a8963 0x12041d586f88963 0x3fa292c1410286 0x11fc2d685250962)) (q (w 0x39c35d806f0f5e 0x2457e447f875a 0x221417582fb1522 0x149629088d28963) (w 0x1efc23f84c50961 0x10ec24484c914c2 0x67c35d806f0f5e 0xeec1e983ed075a))) (q (q (w 0x4a43cc8abd0f16 0xc54315827a8253 0x109e0858426875b 0x1f02225c5590895) (w 0x13143df447f8252 0x11fc3d28a230a26 0x1eba258c7c10e86 0x12c63a184b10986)) (q (w 0x1e922a8c9f913f5 0x1ebc3e0847f1356 0x51c4d086be8c57 0x142c073806f100a) (w 0x1e943d7862b1446 0x12c43a187c108fe 0x12c435d87428963 0xd8e1b18a1c8c57)))) (q (q (q (w 0x1b162d585131299 0x172a3acc5770b3d 0x5cc118416982d2 0x223450e849113ba) (w 0xeec27e48058912 0x1de43dc81470192 0x55223fc47f0f4a 0x1f04315847f04fe)) (q (w 0x18ae3228a8889fb 0xf641de83bf1349 0x2b243d7481187ba 0x26224d0c1810312) (w 0x2b7410149fb88b2 0x1b8c38c4a598442 0x11b4230845f066e 0x1f8c47f858288db))) (q (q (w 0x1c660a3895c8dc7 0x26c621989b10e91 0x2a26150824b139d 0x2ab63498b3b08d9) (w 0x2b7c44186430316 0x62e0a380e7043e 0x2ab60738aad0c85 0x185423681c50d1d)) (q (w 0x39c0a38a8915de 0x1d443a281550316 0x18fc2e98aac959f 0x1d440a38acf0c76) (w 0x174e07381550e8a 0x32a306c0e70c19 0x3ec01d803d10d6 0x400180e701fe)))))) (q (q (q (q (q (w 0x9dc02288d68003 0x179c3ed87d704f6 0x87c0e085e50002 0x2a243068aef05aa) (w 0x1264361400181ce 0x24242fd81910007 0xb542a7821f07ee 0x190c13d827715de)) (q (w 0x179c2f787db0fae 0xf60aa8a890ea2 0x24242fd83030321 0xc8c05a40cb843e) (w 0xb5431d87db0cfa 0x3fc544872d0196 0x401e801f01f6 0xaa407388730ea2))) (q (q (w 0x235c13b40cb82aa 0x1d720e0c7db0fae 0x23bc0c888091162 0xb5410f89090bf6) (w 0x1d1406581c10c76 0x401e801f1512 0xaa407388730ea2 0xf1c47d40cb82aa)) (q (w 0x103c22683e508fa 0x214c0a882490e92 0x220c117821f0dce 0x2a243a282a90196) (w 0x401e80fb017e 0x21cc2e9874d0ea2 0xcda01ec0e702aa 0x1f8c2768375152a)))) (q (q (q (w 0x2cec46c8a0f0382 0xb4c2a4863b0c7a 0x1d44000803d139e 0x607381550e8a) (w 0x2dc401981b10845 0x8e403e895902e6 0x1d3c2448b8512aa 0x1a841c284bd097e)) (q (w 0x15f438085ad157a 0x286a01ec3ed02aa 0x25543a7817303de 0x16b401e8387097e) (w 0x1d4438080b5097a 0x554439872d0afa 0x1b9c0a085d30e9a 0x1d22000c0010286))) (q (q (w 0x174c3a68001157a 0x195c3b2834c8003 0x6a4571818102ca 0xf60378875110e) (w 0xe12065c4d714c5 0x32e3a780cb097e 0x1d6436081731245 0x2e142d6843b12aa)) (q (w 0x1c0406584d10912 0x1cb2000c001057e 0x600080cb90e6 0x27aa0c8c24907b1) (w 0x1d5426c81a9881e 0x14ec3aa41b18002 0x92458141ef8002 0x2974484885311de))))) (q (q (q (q (w 0x194c126824b04e2 0x20740c7818d0936 0x262c25443858fc6 0x9ec13c82bf0a9a) (w 0xe1c4a98384870f 0x17c435181ef0e9e 0x19dc33d86450c6a 0x5543a28a2f0cfe)) (q (w 0xeec00087550b6e 0x1d440d88749016a 0x6843a740b581ce 0x43aa87010006) (w 0x52000c0cb016a 0x10344e040038882 0x214a000c0010e96 0x51c3a640b58492))) (q (q (w 0x158450640cb8002 0x20740bb88ba8343 0x27ac3aa88c70d1a 0x15541dc85590342) (w 0x43a68401080a 0x1b1a0d0c0cb0012 0x2894104821d0396 0x28f407f80c300c2)) (q (w 0x1a3432285f10fc6 0x27aa0d8c8c70d2e 0xe163aa81ef89b2 0x1d240d080dd0362) (w 0x5543a28751006a 0x32c00e80010e9a 0x1d344d881548197 0x32e06581a18002)))) (q (q (q (w 0x23743a784bf0a1d 0x1ae40d880dd0dc2 0x1a4459486450fc6 0xe6c46386970d1a) (w 0x6843a287510e02 0x43a681470196 0xe140aa80350e92 0x32e3158696806b)) (q (w 0x6c201ac0350501 0xe160a3843305de 0x162c19382c91231 0x1a342f887e301fe) (w 0xe6c0a388c70d2e 0x89c15485c2870f 0x10d41f58835017e 0xe143a483870852))) (q (q (w 0x174c16082c30d92 0x261c51581ef0eaa 0x5543a2875101ce 0x1d2c000874d028e) (w 0x21cc39682eb006a 0x18441548076870b 0x1f8c0e5858b0bb6 0x1a5c34686910c8a)) (q (w 0xb04364839b118e 0x51c00f887f0586 0x10cc342800680ef 0x7c0308077086a) (w 0x11ac3178a3d01fe 0x261c3a287510cf2 0x51c0aa80e71456 0x184203bc0010e9a))))))))) (q (q (q (q (q (q (q (q (w 0x1a3c0e588c9086a 0x1da1c3c1470c7e 0x28ac1c3887515aa 0x21cc2e980e7130e) (w 0x5543a287510736 0x1d2c000874d028e 0x23943aa8385006a 0xe1621d8a60806b)) (q (w 0xc7c030877b000d 0x1dc51e801f01fe 0x28ac1c3867908d6 0x39c43985d3130e) (w 0x51c0aa87450ea2 0x1ada03bc0010e9a 0x288c28589f5007a 0xc7e262822b0736))) (q (q (w 0x126440d80770ea9 0x420883d30e96 0xb0c56f4077806a 0x6c43708909043e) (w 0x1a5c32286ff1652 0x231c34687e312ea 0x206c3aa81b1828e 0x1dc20581a10e92)) (q (w 0xd40aa87450ea2 0x1de24480010e9a 0x2d9c36883211095 0xf041f94321860e) (w 0x11a42ec43f388be 0x2bac2e58a251352 0x142c1f78a2e8847 0xe1c2d086790d3a)))) (q (q (q (w 0x117c2b185d3057e 0x1d143a885c908c2 0x1d340a3803502aa 0x2d821f7c4bf0002) (w 0x1c0452f87591332 0x12844cc447d8b56 0x13ec59a853d0a32 0x11f41628ae916a6)) (q (w 0x16ac26987010502 0x1b0c20883ef0eaa 0x1d3c000803507da 0x226436042c580ee) (w 0x150c28c809506b6 0x2cd411d85590a7a 0x29244aa84fb1666 0x29440e240958e02))) (q (q (w 0x1f8c56f896f12a6 0x1a3434786450c6a 0x2520e2c1470d2e 0x1d440d887550b56) (w 0x684000874d0e8a 0xb143a5840b0e92 0x25626b8155006a 0x29244aa84fb0479)) (q (w 0x1b9c26987010b56 0xe2c1cd839d0eaa 0x1cb403784c310f2 0x43a68147012a) (w 0x1d2c0d080770e9e 0x28b42794095858a 0xcdc32286dd15c2 0xc84339884d0d5a))))) (q (q (q (q (w 0x51c1c9831b0e26 0x2b82190c301060e 0xfbe356833709e6 0xfbc210854f13f1) (w 0x28b45b3824910a6 0x20743f1881112ea 0x1a5c34686450c6a 0xc1c0a383210e32)) (q (w 0x68420587490602 0x554000874d006a 0x143a190c7510e8a 0x204406380c311de) (w 0x191440e87e30d72 0x231c34b868d0d22 0xc04190839b097e 0x6843a48095060e))) (q (q (w 0x1d3c162874b0816 0x1d143a8814700ee 0xd40aa80010e9a 0xd62b885b88003) (w 0x11ba03bc9dd03e5 0x7c16e4095871a 0x2724252415587f2 0x153c1dc854b04f2)) (q (w 0xb1616185c48343 0x1a12111c4ef0445 0x3a42e583c3116a 0x160c16186c88643) (w 0x153c2a383c104ee 0xbf4587447d92ea 0xcd603383348937 0x14ba252c0e30fe5)))) (q (q (q (w 0x2382254c58503b2 0xa2448443438686 0xa263b08a2501ea 0x1e4a000c0010ead) (w 0x1a287c43f089e 0x131c50a456191d6 0x111443044c78912 0x20d410f88fe8b87)) (q (w 0x51c46088c88ba7 0x93612689da8bb7 0x17963cc84fd0f15 0x17ee06a80cf0ccd) (w 0xd3424882f30a11 0x5fc315c4c90912 0xc4c10784028c5f 0x194e12a87228807))) (q (q (w 0x1a6c38d836b0fdd 0x7a61b581e88cfb 0x11e41b5c1af0a81 0x12440be898e8d0b) (w 0xce4442850905f6 0x12cc0e181971186 0x65e24488ab096a 0x1cf20e1cb1d05ad)) (q (w 0x2474366469d818a 0x285c285839b098a 0x62350c4c90912 0xbe41b44205840a) (w 0x132424487cd111e 0x974060868086d3 0x1b0e18f87428d83 0x1b1e3df88ed0f0d)))))) (q (q (q (q (q (w 0x1a82366c37f0761 0x1bb2350c6550d72 0x1b9e39987870a22 0x280a17bc2f7001d) (w 0x4a43d247018a92 0x1c6e00783248e27 0x280a396c5110de1 0x534118473d902e)) (q (w 0x2064432833a8e8b 0x30434184228677 0x8bc0e14423818a 0xd861b086cc8d07) (w 0x972366c2a90c29 0xa9c2a785470e7a 0x1c06380825c8e7b 0x197a1f8c3f10231))) (q (q (w 0x30407a8a25130e 0x1d2e27589b88e93 0x100406e89f70bb1 0x49a3a6c39b00de) (w 0x9ac51d474f921a 0x1d5605f891e8ea3 0x29621a8c3511069 0x31c0618249063a)) (q (w 0x1ff41eb8975145a 0x1b427e83bb000a 0x17a43f1881d060a 0x17bc32185ed0c0a) (w 0x914153825c863b 0x1b413a84fc8eaf 0x2e005865284eb 0x40416180df1589)))) (q (q (q (w 0x19142f882d5147a 0x70c35f829f054a 0x51c1cd80050a62 0x1d7613f80008ca7) (w 0x34612880d104dd 0x1723b2ca850b45 0xb5c0eb861508da 0x1a4c31d825b12be)) (q (w 0x1f6c42287e30bde 0x3040a3862d0c66 0x161a02ec2a7018a 0xd1c30a8a030c96) (w 0x11843f187d712be 0x1f4c2f485e703ae 0x11407f882f0236 0x17413c87050076))) (q (q (w 0xa9c42c82c30582 0x9140a380e7000a 0x1a0a01dc0c50182 0x8c40a586f90736) (w 0x13ac283848708ae 0x10ec522850b1656 0x1b143df84890e8e 0x134442c82bf0942)) (q (w 0xfb42f280bf028e 0xa0c24c819f0076 0xfc04c464b84ae 0x8243ed85df04f2) (w 0x21fc48185e70bda 0x51c002806b0d9e 0xe419d403f8736 0x1448182090296))))) (q (q (q (q (w 0x1eec56346838f72 0x1a0c01f86f88d9f 0x147c3b2403f8f72 0x1efc22b803e8d07) (w 0x128434186c51656 0x91407386cf057e 0xfb412b82830bca 0x1be40a589e2807f)) (q (w 0x1efc595822f08ae 0x1b3e25086c50d06 0x20c093812b0249 0x2444ab412b88ae) (w 0x1efc11786f90296 0x2ba40958b2b1356 0x126452a84a10d9e 0x17bc07f805b0432))) (q (q (w 0xfc1648ac70c66 0x1344325829d054a 0x30405f814701ce 0xec1f685e5018a) (w 0x95c1418499033e 0xd2c2508b2a8077 0x1924230845f0c22 0x1a0c2fc89bd008a)) (q (w 0x1ee42f289030b8e 0x13440cf80050932 0x95c141814707da 0xb0c15f824504f2) (w 0x179c3ed8ac70582 0x24443ab80e7147a 0x17a42f788450c86 0x51c073803b147a)))) (q (q (q (w 0x1854161818a8077 0xfe0a3800508da 0x17bc3f1864312e5 0x275a022c2a90bd2) (w 0xfa325c9af0b82 0x183455686930582 0x1b3e0a380050c86 0xb4a3b2c2c11511)) (q (w 0x1b3c002818b0512 0x1a5c31a85f101fe 0x39c0a38765007e 0xb0c49b89028317) (w 0x3fc00f88b70316 0x1a2c31a85f10fae 0x1d94002803f0d2e 0x1d72144c0e7028e))) (q (q (w 0x15b4146403b8076 0x940744105820a 0x1441289cf118a 0xca074c2a7048a) (w 0xa36402895502e6 0x290a2b6c5a51279 0xa5453a46cf881a 0xd8c40142958e46)) (q (w 0x94c51b43638a06 0x11cc0b145758aea 0x2a3c264848906d6 0x11ce207860286d7) (w 0x1413b824d04f5 0x1dee28f85a08e47 0x296a3ddc53b0f41 0x7da3e6c399067a))))))) (q (q (q (q (q (q (w 0xf1c30c41f7861a 0x14840a985988c33 0x1fce466834c82a7 0x200e04782c70275) (w 0x200c14d890d0975 0xb92066c0cd020e 0x1ec411044bb83ba 0x1cfa110c2d70e12)) (q (w 0x886110873b144e 0x12d440cc53716fd 0xb9402384cd151a 0x11e34c82e90cce) (w 0x268c02380d90bd5 0x9fc225887c808f 0x9fc023865d008e 0x4ac2cf40479346))) (q (q (w 0x1cfc144874281b3 0x227a225c73b0e6a 0x2b6c04b45eb8096 0x1b943b289871456) (w 0x39c002873b0e86 0xf9413385988cbb 0xd32133c4890ace 0xe62136c3eb04da)) (q (w 0x99c2ae826d05e6 0x11c26484891002 0xf1c4cc826c8733 0x9b602383990622) (w 0x122426482670969 0x11c1cc805704da 0x2802023c0010c06 0x10ec4cc4057802a)))) (q (q (q (w 0x29b424484c9110a 0x11c22c844508ae 0x2b8c0b68ae0808f 0xe5430486dd066e) (w 0xf5c3878673109a 0x92447785f70ade 0x1bc06380c316ce 0x5b449d8ae482db)) (q (w 0x1454882ff060a 0x15a0b6c3bb00de 0x99e2288b990882 0xc9202bc01900ad) (w 0x9b624481971632 0x1cdc0d8c4330361 0x1cd450484b114c6 0x126439d87330e7e))) (q (q (w 0x27cc55f42ff800a 0xbac244819704da 0x8ac00d800102da 0x1e720b6c5e5098a) (w 0x132417f816d063e 0x5b6000827f008e 0xbfc0b6831f0efd 0x413f80470992)) (q (w 0x5b418f878c82db 0x9fc02384c905fe 0xc74514416d8002 0xeec073895b0bce) (w 0x1e1c3ca81470866 0xbfc0b687a10f62 0x1794000827f0992 0x298c2648815008e))))) (q (q (q (q (w 0x83c20240478992 0x5f417b834c82db 0x83e21d866b11ba 0x17b432a89850659) (w 0x1e8217bc14701fe 0x24c417b87370e5a 0x79c175802d025a 0xd345a584eb090e)) (q (w 0x16640bc82510922 0xc4c06e83fd02a6 0x21a40b6820f05fa 0x6c2d6843b0056) (w 0x1324244856704fe 0x132440a80470002 0x1144001404794da 0x74c14c814d0242))) (q (q (w 0x2df428a8517100e 0x1044147827f098e 0x424484c9008e 0x1224342836a8007) (w 0xd32090c5b70992 0x241348491138e 0x9fc09088070006 0x104426484890002)) (q (w 0x12243f94003808e 0x149451b41218992 0xf44090817904ca 0x445be826d067a) (w 0x1324244827f100e 0x113c1348596825b 0x1e120a9c89d0a06 0x6942c985230ae6)))) (q (q (q (w 0x10fc2c6892482db 0x2874132826902da 0x29e40a982fb069a 0x201c0088009025a) (w 0x9fc2648b7d0912 0x28dc05d813a825b 0x28740b184750b1a 0x199c17d8251029a)) (q (w 0x12d4106820b02a6 0x65c2448acb1156 0x11c2088563025a 0x2ee00084c904fe) (w 0x1b43ca85110ddd 0x2774016809f0dce 0x12441a684eb05d6 0x8341be80bb02fa))) (q (q (w 0x12d40d78a0915b2 0x65c4008acb1156 0x413f8563025a 0x11c20884c90912) (w 0x5e455f40038006 0x1adc29784eb0922 0x1e84262822b007a 0x1c5426484890002)) (q (w 0x1d1c40d850b0e6e 0x1034000827f0912 0x2daa001c003008e 0x147c43d403d8186) (w 0xc20787ba8177 0x158c246412d808e 0x54e02380030002 0x17fc0e088af0759)))))) (q (q (q (q (q (w 0x39c0d58ae30596 0x58e11584c500de 0x17bc13b82cb01fd 0x5b62ff86070fb6) (w 0x148455980d90535 0x12dc25a83830942 0x156c0b683150302 0x59413782430aae)) (q (w 0x158c38a829d02c6 0x35c115806f0aca 0x39c096827f0e6e 0x11c207840b0f1a) (w 0x2aca06cc0010006 0x12dc2e183830242 0x35c2ad82630fd2 0x9bc15a862a82c7))) (q (q (w 0xc540b2818102c6 0x8ac262852915c6 0x58e06b827f0e6e 0x49c48685210b39) (w 0x1a0c559845700fe 0x190416882bf0942 0x50c37881630c0a 0x35c06c81190282)) (q (w 0x159439b806f0456 0x4b40a9827f0ac6 0x102c38a878d01ce 0x11c0008003081e) (w 0x11c4463897a8007 0x4b62aa859e81b3 0x11b421a83211581 0x1f6c002847108de)))) (q (q (q (w 0x13bc29841538fae 0x2454225850b044e 0x1d0c362894d0e7e 0x1acc07d895b01fe) (w 0xfb400184990bce 0xa2407d416381ce 0x1a5c14d85f103aa 0x18439d874302a6)) (q (w 0x39c000806f00ce 0x1d644cc41538736 0x231c214816d87d2 0x54c07f85f10d2e) (w 0x123406b80e70932 0x28d40b641538002 0x2534290851f02a6 0x15940b1812d16fa))) (q (q (w 0xfb4208848d01ae 0x40018467008e 0xc02385650d8a 0xfc1c38aee825b) (w 0x17bc321846b000a 0x1cea0a9c5f10d2e 0x1ae40a98a8b098a 0x158c09641638bda)) (q (w 0x1d740018147008e 0x5b600281b0825b 0xae439083b7166d 0x5b43a185a50176) (w 0x1cec39f840b0e66 0xc02380010e6a 0xedc39089cc8177 0x158c3ac417d8b4a))))) (q (q (q (q (w 0xa6c0bc81210e36 0xc7c3ca840b02fa 0x288c21d8521121a 0x405d84890992) (w 0x29540968003008e 0x1334362412d8932 0x4b63ae8003025a 0x15a0cbca230005)) (q (w 0x6c57484a10256 0x4109890d01ae 0x65c096851f0036 0x1bd406580d88257) (w 0x7c4085811d0296 0x5e409084910e36 0x1efc3c3843315d2 0x51c05d894302fa))) (q (q (w 0x2434285875d057e 0xa3c28f801b0426 0x40cb812d0912 0x11c095841107da) (w 0x14ec264800308ce 0x214c161821a8007 0x2ee06f8a3c808f 0x287a065c28710e1)) (q (w 0x1c4449e400b8016 0xa0c08ec5b301b3 0x4ae208800304ae 0x1044095843b0a1d) (w 0x4ae00182570506 0x195c0d68ac31151 0x1e4c28283830a46 0x110c22a8a1d069a)))) (q (q (q (w 0x103c3c68a2307c2 0xc12b82830256 0x95c14180d88257 0x36609585630006) (w 0x4ae223845b00ad 0x102c2d8867d03d1 0x138a096c3cf01b2 0xf3c26484890d36)) (q (w 0xd8c005805682fb 0x102c001825702fa 0x4b4264848901b2 0x140c14a80568017) (w 0x12240018257131e 0xa520bec1c70992 0x65e06c800b0912 0x5dc17183cd0ae9))) (q (q (w 0x15c2818121143a 0x2c0be861d032e 0x10ec09683cf01b2 0x115402b400b951e) (w 0x169400540d98886 0x4b645f80028017 0x5f630982530409 0xf9a0cbc8ed0ef9)) (q (w 0x24bc39241a585d6 0x1c1c3ea861f0fb6 0x1c1c39a41ab848a 0x2dc0c241ad8e66) (w 0x2a3c2cc88f10a4e 0x2c24483691446 0x2de29483c50816 0x199429b89391489)))))))) (q (q (q (q (q (q (w 0x217c511845d0c3a 0x2a34005872b0912 0x133400182570502 0x7dc3a841858816) (w 0x1efa0d7c3c50816 0x2de0058185016e 0x12240c2c2530b31 0xf344aa81d31446)) (q (w 0x2874248898302e6 0x12245c2861d0992 0x74c28383248363 0x1be40a588f708ee) (w 0x13ac3298219045e 0x32439580dd0362 0x10ec43486c3170a 0x288c28587bf0006))) (q (q (w 0x14ec24487b90f16 0x119c26480b70016 0x277452981248363 0x10a4019834d0242) (w 0x1f544648165053a 0x17c442286971062 0x10ec0d880fb0bd2 0x14ec3df86c30c3a)) (q (w 0x32424484c9028e 0x2c00180b70f16 0x4963e5895c816f 0x6c605b88ed0005) (w 0x24e451884570031 0x7a4289866683d3 0x7a440c801a83d3 0xf1442f88a70fb2)))) (q (q (q (w 0x7c630e84c90816 0x141c2cc825309c5 0x7de2448537064a 0x12440b9818503a5) (w 0x187433183cd03ee 0x122426485210e1a 0x8a437641858016 0x70c45e822f0852)) (q (w 0x142c3c38aaf0736 0x484248881b09d6 0x51c00581770066 0x13242448003054e) (w 0x13e40be41f79446 0x5f6244845d1666 0x8bc0da89290dd9 0x70c090835f0432))) (q (q (w 0x1e1c19284870736 0x51c00584eb02fa 0x288c28584c90912 0x5f630e86630e1a) (w 0x6140be852b0921 0x18740f8870d03ee 0x2dc00182a70362 0xa0451184c90912)) (q (w 0x7a205bc00304ae 0xf140d781f10806 0x5f626484890816 0x95c40281770065) (w 0x1324244800b0006 0x13141398202830b 0x18144a2822b05b2 0x18f431385ef0c4a))))) (q (q (q (q (w 0x6be15387d5108a 0x2c40b9859912a9 0x61433380330166 0x6bc39b861d100a) (w 0x19c437884290296 0x5f43bf80c909ca 0x206c01587a10a42 0x132424482570876)) (q (w 0x1c4c00182a70e2a 0xae05b8a810016 0xc40d81af0f29 0x2c6005802b0f32) (w 0x2b42d681731495 0x614402803301b6 0x54412b86230852 0x189c2f784df0dde))) (q (q (w 0x2c3cc82a70faa 0x1cd426480030192 0xac3be84890162 0x2b6239802b070a) (w 0x52c05287551119 0x8bc31386ef0bde 0x5940e1825b0432 0x4841b3845709d6)) (q (w 0x95c2508793148a 0x1df41538147048a 0x132421d886911da 0xe143ca839b0912) (w 0x2c3cc8a230a16 0xac056878d0006 0x161440b8a388057 0x2c651280fe815b)))) (q (q (q (w 0x1c12059c2a70005 0x18d42f882790082 0x257c05686df0182 0x126427081bf0166) (w 0x39c0058245000a 0xfd2020c02b0006 0xe0c3e640b78ad6 0x18bc0e382550cae)) (q (w 0xc12b800b0012 0xfb426488070022 0x4b206dc4890056 0xaac2e3417d833e) (w 0x17a44228a390196 0x209c2fc85bf01f6 0x12d401c804b137a 0x9e40c081fd16e2))) (q (q (w 0x9140028499158e 0xac07383ed0006 0x1242065c48909a2 0x7540b281210a12) (w 0x30405986811122 0x17bc07f80fb00c2 0x32c3168633108a 0x39c0058245000a)) (q (w 0x134401585290036 0x32e2448003025a 0x10405980c50159 0x32c00184db09c2) (w 0x2ce0a3804182fa 0x16b44b382670519 0x6c005800304ae 0x32e21d84c90912)))))) (q (q (q (q (q (w 0x8c406785eb0d31 0x15c243850708ae 0x1bc442f84a1148a 0x4b4065877f10d2) (w 0x6ac3a3843b0a42 0x122426482a70286 0x2c00182570166 0xac02081410a52)) (q (w 0x2b405b861e8083 0x2ce002873d1472 0x60413c86a10c61 0x9140cf806f01b6) (w 0x179429480e70006 0x1c4c511802b07da 0x1d0a05bc00b0082 0x1c4c01580b70076))) (q (q (w 0xa02020c00b0082 0xac00182570076 0x2e00587130077 0x32458d86271535) (w 0x1e842d689670f0e 0x39c264803b0a76 0xc00580410056 0x2e5ad89d88007)) (q (w 0x14bc29a834f0611 0xf3407684008057 0x10616082c48077 0xbbc31385c514ad) (w 0x1f1c0b38b1b031a 0x11fc06482a30556 0x1ccc50481ad0776 0xc0c07382450e76)))) (q (q (q (w 0x134c4b340b78e6a 0x33e029819a8197 0x2a8a06dc0030685 0xbe4468412189da) (w 0x2bac21180fa825b 0x19c06280fc82cf 0x6340c780b482fb 0x26c0268b8c816b)) (q (w 0x616028807d1146 0x28f20cdc26b1265 0x20f20d5c0e70316 0x143412580b51092) (w 0x634577861b04ee 0xfdc33f86350562 0x6b607383030776 0x3f408180ab1449))) (q (q (w 0x85405a89090276 0x16b40bd85a111be 0x6b415f82c104e2 0x19fc33d81510d46) (w 0xac437283f7031a 0x1ccc18189d70776 0xc20787390916 0x18ec36985e70e82)) (q (w 0x39c39f873b0e5e 0x40e00187408157 0xeec399840f0e81 0x5ee3eb80e7116a) (w 0x27f429c8b6f0dfd 0x54c1c3801f10ea 0x25dc0bd8737028e 0xfe42a7854b0782))))) (q (q (q (w 0x202418188b50616 0x1cbc08187390916 0x1cd4073873f0e76 0xb0442787d70fb6) (w 0x10d437f41538586 0x1a5c0e5803f0c22 0x51c2f785f10c86 0x89c01f417b8582)) (q (w 0xe6c34586b30a6a 0x1b241f6873b02a6 0x51c0738a2b0722 0xb0c39f82c10e6e) (w 0xee40d241538e5e 0x19e443a83f70656 0xc0c1cd83870e66 0x28ac39d872f02da))) (q (q (w 0x54c0a380e70722 0xe440bd80fb017e 0x1cbc39d873f1456 0x54e39b814701ce) (w 0x20d2c2f90cc1 0x35c000415f82be 0x2cda0d8c2a7035f 0x28fc03e81bf9322)) (q (w 0x292414d88b90b7a 0x275c37283af02a2 0x28bc000867f0be2 0xc0c37e80b701ce) (w 0x1ccc1dd80030e72 0xb78e6a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(1,2040039),(2,67),(3,25389877416323669033009156),(5,1153058959668330695),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1966243),(15,153933775552517),(21,500914421643819640010615308132436888911916),(25,1044959372592316565),(26,1157563109588467936),(29,14497276051),(30,2535563671855448907461400188731396),(31,871547570758212266241705852972),(32,213862125658156),(34,1265580220942229536),(35,122113314174719611466252329),(37,1044962122310688903),(40,15436669071),(42,118761685926023),(43,131956026753228),(44,7305658333200229924999),(46,3468108903768523247772356250895059672059150357),(47,153934379614215),(50,1261054627659563013),(52,34087612104721),(54,16979255381),(58,175929444237329),(59,71334445664062866655125668),(64,6936754982421592703109),(66,87970997067791),(74,1585320401457242144),(75,37782843009597785174949905),(80,7674638256168252833927),(84,25389877416324768745963524),(85,1020135136222342430923164409896),(86,4612235516959581970452),(87,16980517039),(88,14647975838707079102482),(89,2535568627545020831637563035262996),(90,262474421304599456974683562005),(91,633900564638729782520611930152),(92,12081062043),(93,153938137612307),(94,14429888659),(101,1153058409979584725),(102,815240603734532241),(103,126455112851607),(104,959370086870974611),(108,1139542661952872654),(109,140754200428763),(116,14647277792311722287136),(117,140753663000738),(129,15503523880),(130,8377333402272549395711853521682450),(134,594278926303732231058777817224),(138,508960090381336593),(140,4169234399178136928264),(141,270242368068960264),(142,9335174021314072199254),(144,6653432572926306143540192748372038),(146,37782510914157412301848596),(148,138555177050236),(149,139104328851662),(150,972895731307413637),(152,8301732974134400450693),(162,53332488126481),(169,4868332952793497330374339776208936),(170,465552803077886752121695516220811076878354),(171,116561924366501),(172,1139547611097366716),(173,1153058409979502805),(175,123709488275508),(176,117108928127037),(177,46694001546235682737799759166547017786),(179,556767920901278362546795398888071069171716),(180,123615100264526885496700934),(181,1315075283132653572),(182,563012082942615637),(189,46691668932952115486338668299196842047),(190,153935184838661),(191,810742502202318980),(194,8486398587000874860689),(197,309519165886895822622163304469),(200,122416283436329226899832838),(203,7896161295394677637173),(204,4169180355983011217428),(205,968391031698653317),(206,126455515504774),(208,108210298805166112460398630),(209,9335137996365679403184),(210,7859200276895636701224),(211,732948758678933967724783665156),(212,1121528813937500373),(213,693284205101117506656231997484),(214,53171655412403580625057691545622822974),(215,14295408692),(216,117107988602941),(223,4888600517998891808923885310672936),(224,1860034479557951510),(226,7160324453171996783954662009585686),(228,633898146676441616215547707565),(229,122113314260296803700695072),(230,3837283092687319384072),(231,34155954870293305093259286),(232,14021056788619625930829),(233,102266259734690),(238,15571148963),(239,1639371844329504829),(240,1860055372158091323),(242,105016045478050),(247,136905372663977),(253,3800466176181476409391),(255,13577312602188096593959),(257,1333122667527872550),(259,7674777877104563585159),(260,1823994134176776196),(264,7047444454062500708488),(266,131957436235919),(270,119697677108564913964826656),(272,122113314778240994331017248),(273,13577366650331427348521),(274,1819512527802212369),(278,8892253978219376681096),(280,76170444013856571874508940),(283,8892267488468502978696),(286,77380144848956864553394321),(288,562984041838805014),(292,1824004582758588422),(294,32038969419713175794016260),(300,1072087508048020365558646218760),(303,1387155418031472676),(307,131956496638158),(314,1531277205459083284),(318,1121514519011033236),(325,1035951066040688681),(328,99143871166979901547937796),(331,61147003104704681136526135748672733228),(333,99517480665250),(344,468430991934406694),(345,139104932503714),(347,178677753569324),(366,262474421489161483201370275844),(367,32039670540121858879045636),(368,27381252195),(369,887298196832829572),(370,896305396087570564),(371,950348591616016516),(372,124804368744580),(376,1459212463857246212),(381,116561924366468),(388,279808000370424893023302664236),(389,57181517570055),(394,1333127615330197542),(395,126457663250566),(396,126458200121478),(404,118211594543239),(407,2695489),(410,1477237857751433221),(411,15053020595190753755202),(413,66498779238544705485586545),(415,12101573076292473503812),(416,932334193106534532),(417,140753596367067),(418,3813571725788089097428966604677465285943738412),(419,1540298698364862486),(420,14698586275),(424,4237604392511168465614293986215336967884095532),(426,1639371844329447468),(428,1139540463332327612),(430,16980385954),(432,1080995317242536077),(441,13577312604388730724400),(445,10920940888539839766533),(448,517521505343009488080813179040),(459,56628204535815),(464,16778911919),(470,4169243410226286477334),(473,16980517071),(474,131956429430928),(497,8302025743299115630788),(503,67798335410198960808242130852264820780),(504,279803164076765046957207191560),(505,3579082731498989207584),(509,1333162803460382758),(516,1139535514053419196),(526,116561924366471),(528,1531277205324841037),(529,67964833658637321769336442117096210453),(530,1121522765482598606),(531,137454054760658),(540,262472305979671137239970709570),(542,307041169708493863709275947074),(558,132506655056079),(562,32040039506532928642973762),(565,3449113),(574,63144617656279801351104209375287853078),(577,9445746394417134690464),(579,138554573168781),(581,131956831748201),(582,140754468642997),(589,118207566995527),(592,1794261),(594,18790645767),(595,124825649627337670324174911),(596,7708226811039982178460666365280301),(597,131407277514886),(598,124825649627337670324174870),(599,12101573076290661130248),(605,8560329691126360490116),(611,132506654777517),(622,9482747909024709877845),(623,18790645777),(626,62126433665041),(627,4169401060401896128520),(628,421967749342159459622588177011004198264836),(633,1639371844329504812),(634,1648378493358686247),(638,138546787311701),(639,1130529964804464845),(644,1135039063399170220),(654,9445818460806795878576),(659,136903627808918),(671,2213848007115335188500),(680,51509735027125421816706388805197905924),(688,6287762404088730903924495429451780),(694,139104932823202),(695,119688268305299409180672066),(701,594281344893407867997734977670),(708,14020088505352483135548),(714,139104060407996),(730,16980516957),(733,1751936540138848260),(735,1769950940997263366),(736,2629913),(740,4169428084752600719392),(741,1842008532686258180),(742,7674638264415596716168),(743,29319919505397767626555414),(744,140754468847806),(745,2211045117290069552543043582042156),(746,11843318661460032880688),(747,1396172512890789910),(748,3837283093786831011848),(749,508960090381336636),(751,3481873),(752,3547409),(753,65289927286972264288927876),(759,3514649),(760,3547417),(765,131955690741894),(766,508963937195294737),(770,3481897),(772,3547433),(773,32040076422541273222185026),(774,176477454991367),(775,104464343220247),(776,14942340130748496445506),(778,1842030525603495980),(779,9335178530960543432866),(780,120411020501140),(781,33249297426088229769560086),(784,15385147558008749203476),(785,68725651447861),(788,3547445),(794,3547447),(795,16980517045),(802,3547457),(803,3252549),(804,3468379737510031573012),(805,68722496815121),(810,3481929),(813,1945622115810689074),(814,5111583211498329400938975348457504),(815,14610298737421724516418),(818,1134987379439861884),(819,131951194325124),(820,131956831232041),(821,120411020517526),(822,391847256468660244),(823,9335174025162631332052),(826,8117414164280642797713),(832,6247145584145743035067464222392326),(836,963850593599782998),(841,3514721),(842,1035908187637710950),(844,1008886589873487968),(846,262470492037476332792856092678),(850,15680241429891399680048),(855,136354073264332),(860,3481969),(861,6912925737),(862,34155991763781452042674184),(864,762591013689665897835383816198),(867,9298239993615932465205),(868,309519165997544756919495245870),(869,137452846563503),(870,15089999660526044921902),(871,136904298954967),(872,3394583752916426981384),(874,1842126184927215648),(875,17181941950),(880,218257487486980),(881,567611759686290798621655510148736522666028),(884,16980517084),(885,130870057179804107303813128),(893,1117013667558613167),(895,563012082002665504),(896,114859316620748507757060116),(897,1153054009650938018),(899,391859901523525685),(900,1441214007192395808),(901,15385147558008749203492),(905,138555176222816),(907,136905372655829),(908,1585335794821406800),(910,1585335794821341216),(911,8276134276314787336632057165553712),(913,93695662009124756369096708),(916,188022797295635),(920,153940821983252),(930,76170628661445692916662412),(932,17614238560737193540154000016945618953),(933,139104932561005),(934,534855084482230039971581206560),(935,66497598583874693809471628),(937,1387177408666705956),(939,169333179719700),(940,17181663422),(942,16711491636),(944,20804255763),(946,68723436421142),(948,13208337187768711561257),(949,139104060448988),(950,7637744768020833730696),(951,990910679573217461),(953,1139529467276443829),(955,136349240836228),(957,140752992198846),(975,1531292598890307652),(980,33853944816841031409844268),(985,1261054626384470024),(987,13577312602189103489072),(993,12618036870511105556559),(994,508960090381164566),(995,3210102802481169088534),(996,1265573624208392224),(999,114860497212369227316109380),(1000,122113314206249756928679968),(1001,3468379737510031573000),(1002,169330495422517),(1003,3383639),(1005,3383607),(1006,279244069765562376),(1007,279252316102770708),(1008,382840056743985174),(1009,3416445),(1010,4612194978516762591264),(1011,990895282047819916),(1013,153937466621972),(1014,1153040266292764879),(1015,1153060609606951132),(1016,9445872513898264248482),(1018,28412966764657727915606036),(1019,1044959372659425413),(1020,309519165554831896453243502624),(1021,1441220604396478496),(1022,414379000178483220),(1023,3121521),(1025,96218006110353),(1028,188023401275411),(1029,1949883),(1030,139104932823228),(1031,29319919527919614859411478),(1032,102762605791365006471888902),(1033,1153054011261550754),(1038,3416405),(1039,9224453027221933916310),(1040,2892097),(1041,4169401061503286976544),(1042,4611965270744698748960),(1044,1391665617346101280),(1045,932349587208978577),(1046,2031669),(1049,1153060609002799292),(1050,262470492037476332793191841836),(1051,9187446939736102576260),(1052,15680241429891131383856),(1053,1121528813534683332),(1054,463921344993206292),(1055,175934678630432),(1056,4169401057655667466281),(1057,1391681012522254396),(1058,3416373),(1059,175925887311889),(1060,2535563671855448907461402672087084),(1061,29319845709414273399390228),(1062,3514709),(1063,3383655),(1064,1139531666702352538),(1065,1819512527466643500),(1066,16980582638),(1067,1153060609606820021),(1068,391847256468660256),(1069,1445688469291941908),(1070,990895283725566097),(1073,153937466523656),(1075,127558517137613),(1078,3837359650583523696678),(1079,102770058275970783923052564),(1082,3449161),(1083,4462662491399397460933783316594696),(1085,17181941998),(1088,1535784652907249672),(1089,279249567726436374),(1091,3449129),(1092,37783433305411993916112928),(1093,37783433305410893599178784),(1096,169328817643556),(1097,1261037034869424133),(1098,1153058960272195790),(1099,4169401036213244305413),(1101,16980336855),(1102,1139538264241840292),(1104,139100905914530),(1105,7674638263316085088398),(1106,562984041838854176),(1107,1153058409375523029),(1108,95668787273862),(1110,3121495),(1113,7231938918596048126085),(1114,1540287703248683030),(1115,1540401502701559815),(1116,1085467027878199441),(1118,37782916796576829731733536),(1119,1376309),(1122,2287666510258040471572),(1123,1585329197751697440),(1124,193521630584924),(1125,911201249501394458749705191504),(1127,15570935971),(1128,972895731307806868),(1129,138000387637410),(1130,1153054008510087330),(1132,4612235516959716245536),(1133,3468379744108309430294),(1135,1711436586065731629),(1137,3514697),(1138,16712081624),(1139,4169401048307872350216),(1140,238046415061000),(1142,68725986992181),(1143,1787965337157812228),(1144,136903627808903),(1145,68725315903541),(1146,114860497536637747409420373),(1147,12550668438),(1148,507587455961990950708201242668),(1150,1017933926738911410),(1152,1531305793096949828),(1153,222108462866476),(1154,12101573072442370629640),(1155,64080337249461892902092932),(1156,1783483730447679532),(1157,1711498158918287452),(1158,103915996954786),(1159,6641584539998488272936),(1160,11807303344999421444116),(1161,15385147560759206117436),(1163,279807698175895011507852148768),(1165,141303955292272),(1168,7674777876553801015432),(1171,1153060609606951100),(1172,936845489248239752),(1173,2531609),(1174,508960088904769556),(1176,11275468809),(1177,990910129816895621),(1178,3579082725447983857672),(1183,1035945576267300947),(1184,1080981565830127687),(1187,270245116848029716),(1188,1002765588071216758497387053122),(1189,3394583760613008392212),(1191,1661890391886561297),(1192,1071971074416623761),(1193,170441483182102),(1194,140749166706850),(1197,153934379614230),(1200,132506655138011),(1201,1711436584052031547),(1202,136353871487108),(1203,1153058409375604949),(1204,170429872848934),(1205,2271793298505211346592742542278665),(1206,1121517267924459682),(1208,138003206561942),(1210,208915598639163),(1211,13208337187768711766095),(1212,170437120507942),(1214,990910129817288852),(1215,175934544527392),(1216,1477237857751449641),(1217,108312969494662),(1219,436896997912608790),(1220,990910129817288885),(1221,17181425775),(1222,959356890315292805),(1224,8892262985418631422092),(1225,139104395952316),(1226,1153045214162247887),(1227,118211795796118),(1228,119861063303365),(1229,1013427028241186964),(1230,139104865722574),(1231,9335115471767049961634),(1232,1135039605570347047),(1234,32039855016569794759639046),(1235,118210788769939),(1236,51682885238791),(1238,1153052362061701318),(1241,1153054008443052194),(1242,32039854985043497655091209),(1243,1121528813937418453),(1245,31433842382079912250097672),(1247,16779108527),(1249,12987070831177568526368),(1250,1477237857751433257),(1252,118211593429015),(1253,3579091732647238598664),(1255,279256165601509398),(1256,16644177929),(1257,508960090515554321),(1258,31435871618509110637756424),(1259,18790662161),(1260,1153058959668330702),(1262,14228693133),(1263,1612350795918622799),(1264,77380144857964063808045201),(1266,7674638264415596716172),(1267,140754267545775),(1268,6493974569610130817159),(1270,633893309866034219464864678024),(1271,106397573658627413702639648),(1272,120409275236494),(1274,13577312605488242360361),(1275,118761685925959),(1276,170431214927919),(1277,1139528917520515253),(1278,51509735027119074660946957828498800644),(1279,32040334654437557770166290),(1281,1711436586065690677),(1282,193520556818449),(1283,9335178533710866424028),(1284,1139528367697362984),(1285,8892371094902989766861),(1288,7674638263316085088392),(1289,3579082725447983874068),(1290,1085495068713197741),(1292,837764099563708551),(1296,815243901531111464),(1298,218257487446025),(1299,14906410425567597264928),(1301,4612122917624860639254),(1302,14020966716625668907040),(1303,188022327492678),(1304,120960776315027),(1305,77380587633858430155210914),(1307,137454457340082),(1308,169328817643540),(1310,153938137628692),(1311,1153054010859167904),(1312,1153045214162165920),(1314,8707908162163903733966),(1315,1022615847539566129260517646358),(1316,17181843631),(1317,1153053457546215574),(1318,118761685901447),(1319,2213847999418753777672),(1320,1711436586065559597),(1321,1080977173958058118),(1327,140753663287486),(1328,132506655047886),(1329,136904768757976),(1330,34155991763780351859884040),(1331,468430991934406697),(1332,104466155307150),(1333,16980148387),(1335,1022438075987951764),(1336,123314344747334449559617602),(1337,193520556802065),(1338,16980582590),(1339,16175128711),(1341,123709555318929),(1342,136354877808745),(1343,1914091967260991526),(1345,8560329705974331129990),(1347,1013423728363749521),(1349,1657456611449176161),(1352,3837314625583842885640),(1353,3136225748696426758176),(1354,1711436584253612092),(1355,4612122919274128515104),(1356,1585320400853245984),(1357,169333179981877),(1358,16175128774),(1359,127008023134343),(1360,136905372737751),(1361,99143871166979902219583558),(1362,1139543212446990500),(1363,16980582463),(1364,140752589652184),(1365,1657386792662138897),(1367,1135039063399170237),(1368,13577312605488242499632),(1370,1035951073959608361),(1371,1010196854899879905402200621122),(1372,124833028351989302738337814),(1373,446468079780826202061856875920495798173762),(1374,16711950549),(1376,119687567288493311217205314),(1380,16175128742),(1382,8707908154466382413956),(1385,1842008535035191302),(1387,116561924366485),(1390,262463237744544753136515039236),(1392,1711436585126027349),(1395,1441214007326769193),(1396,12819202210),(1397,1842020080779714564),(1398,1711436585125765173),(1399,1441220607819104301),(1400,111225344864159681416142893),(1401,13577312605488242360365),(1402,132506990731428),(1403,1441220606745362485),(1405,33551602631941034418470978),(1407,175925082054688),(1408,12101532525199028715525),(1410,111225344837124888237309997),(1413,990909030104408212),(1414,13577312604388730732561),(1416,208915598762037),(1418,1261054628464951318),(1419,114859317102682050759401492),(1423,132506252443793),(1424,1711436585126035507),(1425,16778936483),(1426,13208364209916567142441),(1427,1035947775090065607),(1428,1589821251701178373),(1430,1035947774888738918),(1431,17181819107),(1432,1044962122311327951),(1435,981897982156013608),(1436,419248647526212502388084480795719975976966),(1438,118761685827763),(1440,1711436585126035509),(1443,1819512527668027438),(1444,1008905279020638229),(1445,7969961802832651796612),(1447,6494042131851214160008),(1451,37783470270965980770877486),(1452,1747420847360221188),(1459,1842018981268070406),(1460,9445818456959310487712),(1463,1477237858623922246),(1466,8892375605650314879142),(1468,1117016417277452433),(1472,1400667318572466196),(1475,1531274456545263635),(1476,34156213156237182008426528),(1477,188023401275474),(1478,126457864577158),(1482,37782510914158511813476372),(1483,104464343261326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596664 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25520e1c8ed0e65 0x1b941c58a49047a 0x1bf43468a730e32 0x23d424b41c78866) (w 0x3ac0ea817909e6 0x1bf439786d50d5a 0x20740a384330a52 0x18520f4c1c70fc6)) (q (w 0x150c1f7821915fe 0x1c644e1838b06e2 0x17c402286430d2e 0x1f8c4ba81e90bde) (w 0x51c26984f9038e 0x1ccc21981c30002 0x14a41a5873b0e5e 0x1d0c2d5815b0b56))) (q (q (w 0x1cfc39d816c82b7 0x70a0e3c7330387 0x56e399874302b6 0x56c19c80030849) (w 0x16c45c892882b7 0x437e80e70fa6 0x1cfc372807f028e 0xe2c181839b140a)) (q (w 0x51c001873908de 0x1ca40aa41c38e6a 0x1a5c34585f10fae 0x39c515873b0386) (w 0x51c00187390696 0x1f9c32e41558e6a 0x26cc14d81d50106 0xd2c37e85ab1492)))) (q (q (q (w 0x20e0a3815b0e6a 0x58c0e582a90355 0x115c041873f0442 0x1cec39784610c22) (w 0x51c3b281551456 0x1d0c1a581af01ce 0x20e0ad87350002 0x3fc4c388091369)) (q (w 0x11ac0a380e71456 0x20c31d863f0fae 0xd2c3a1873b0e5e 0xc39c815b0e6a) (w 0x5561dc8b0a8107 0xbcc58b4163916a 0x211432a8331097a 0x293c2f485ed0052))) (q (q (w 0x2bac51280c51126 0x1cec39783370cbe 0x1f0a0e1c2a70696 0x51c0b181c302aa) (w 0x1ce4404830308ae 0x10b41f941558006 0x2bac512889282c7 0x2520e5c3370cbe)) (q (w 0x72c058409588c2 0x17c434980950cbe 0x20240aa86df0dba 0x58c1a5873b0e5e) (w 0xc39c81470606 0x3ec3a480fe82ab 0x72c07081c28397 0x17c43f1868b012a))))) (q (q (q (q (w 0x55433f86770fae 0x1cec397830302c6 0x51c00187390696 0x91c0fc8344812b) (w 0x10b457b82d70a9e 0x1f5c321825d1222 0x179c2f788450c42 0x5560a382a70bd2)) (q (w 0x51c04a80bf0fd6 0xc39c873b0e5e 0xbcc1f540958696 0x25439a41c388ae) (w 0x20e0ad87430106 0xfdc33f85f10161 0x31c06182dd1582 0x39c4a58a2b101e))) (q (q (w 0xd2c39d872f028e 0x10cc1dd80030e72 0x1cd404187330e86 0x51c3f5408382b6) (w 0x1cd413a86730be2 0x2c60778a20812b 0x2cdc202830f1441 0x23b400080b10cd6)) (q (w 0x20da058c0830e86 0x1ccc37e815b81aa 0x43c09e40b18162 0x10d4310410f827e) (w 0x6bc09fc5e902aa 0xc39c873b0e5e 0x25439981b10e6a 0x2fc39a87eb017e)))) (q (q (q (w 0x4440df41b1828e 0x52c04481370216 0x243c37e88b91442 0x10cc0a286e501ba) (w 0x2c420580bf0e66 0x71c3a180830362 0x1d0c0d880b10816 0x17a402286e28217)) (q (w 0x3ec2a383bd071a 0x14a40858b95024a 0x2fc39d872f038e 0x102c3998433028e) (w 0x42e3a181b10162 0x42c17683931095 0x2c420587330866 0x1d0c05f81470362))) (q (q (w 0x28944fc821c8163 0x10cc00187390e5e 0x3fc4e4832c8217 0x10842a783b90216) (w 0x20743f188750186 0x212c32286350be2 0xe4c34b868d0d1e 0x1d0c21982ed1532)) (q (w 0x2c841aa83d68217 0x1b8410e89f90a9e 0x10cc594816d038a 0x1f8c40e86350c8a) (w 0x17c436a86ad0d1a 0x1d6459b41118d2e 0x146459b412594be 0x119437289e10832)))))) (q (q (q (q (q (w 0x270c539838b071a 0x49415f81110e32 0x16ac2b280eb03aa 0x1ce437e872f11ca) (w 0x1cfc21983ed0006 0x1d0c399873b02da 0x1ccc04181470216 0x23c407681a48217)) (q (w 0x2c4085827d0a4e 0x51c0aa81008217 0x15ac21688888223 0x4440338166824b) (w 0x1ce4245842302aa 0x10b419b865f0006 0x55639d84350e5e 0x14642d082bf01d1))) (q (q (w 0xdbc32f81550b56 0x1cec39784a1166e 0x10cc3998435085a 0x22e449040e98e6a) (w 0x16c498838b0296 0x73c3e985cf0e7e 0xe020aac3030dfa 0x26c051807d019e)) (q (w 0xb5c15f82191056 0x202433f864505a6 0x1bf4397805b144a 0x33e04880030e72) (w 0x16ac28c83a713c1 0x33c2ec84bd0916 0xc39c83030dfa 0x1b94325865c819f)))) (q (q (q (w 0x59e08587350e86 0x11a40b3814b019d 0x197c2508b3702aa 0x3a400080e7130e) (w 0xc39c873b0e5e 0x10b408587350106 0x1d0c2198733086a 0xa6c42e8166819f)) (q (w 0x39c4c3883503ea 0xa9c15482a10002 0x1cec39780cf053a 0x2c408587350dfa) (w 0x1d0c21a842d0852 0x16ac44a40cf828e 0x1f5c45b40e98aee 0x1a2c07f82490c6a))) (q (q (w 0xfc0bd89030d2e 0x55607386ff0316 0x11840aa80e90e7d 0x12843998095152e) (w 0x1cec39780e70eca 0x1042074c7350832 0x119c59b80e90942 0x1cbc3b2815481d3)) (q (w 0x5560738a2b0e76 0x55439f841111c9 0xf4c1b78467012a 0x33c0a380e90e6a) (w 0x2563a180830216 0x1cfc0aac5ab14bd 0x30402e85510dfe 0x251c15f82c3018a))))) (q (q (q (q (w 0x39c12288590eca 0xc39c873b0e5e 0x1cd404180e9054e 0x51c3a180cf0216) (w 0x22dc24e856080bb 0x7c23e8a2f02a6 0x1f5c51e81ab01fe 0x1a2c31a85f10fc6)) (q (w 0x1d9401f86970d1a 0x119c39d872f0dfe 0x14a407380030e72 0x20c074805d06de) (w 0x2543a180cf028e 0x264201fc10b0e6a 0x1b940f181eb0296 0x2ba42ab809704de))) (q (q (w 0x5542cd89b3057e 0x1cec39785190b56 0x401f873f0dfa 0x1cd404180e900ba) (w 0x33c3a180b10216 0x224529403f828e 0x2a1c09c813d14f6 0x20e06b874e80bb)) (q (w 0x204ac2b50001 0x9bc000409782de 0x33e06980008163 0x2069c24f0001) (w 0x5d400040d7855e 0x42e0bc800081d3 0xaf20a9c25702fd 0xae4000416784ae)))) (q (q (q (w 0x5d6486800082df 0x205cc2570171 0x2f400041798ee6 0x5ee4c48000817b) (w 0x20bfc9b30001 0x18dc000418b90ae 0x6ae45c8000834b 0x2d220d8c48d0001)) (q (w 0xa6c00041bf84ae 0x71e1598000838b 0x20e5c2570461 0x15ec00041e39166) (w 0x7ae50a800083d3 0x20f8c9fb0001 0x95c3a240d181a2 0x7de263800083eb))) (q (q (w 0x2066c0cd0001 0x20c00041f98ede 0xf6c2a7825e8003 0x1e02010c0230042) (w 0x15a011c7890006 0x125a041c44508ae 0x7f627c854306b6 0x1682102cb2913f9)) (q (w 0x1e3a01ac5a3006a 0x157a106c02300da 0x712107c57901a6 0x2c210dc1750cea) (w 0x2e5a06bc0d301ae 0xa84366421d829a 0x26404282d48443 0x8a62208b1e810b))))))) (q (q (q (q (q (q (w 0x8c642287e30e01 0x13f211ec14d147d 0xf2c213424780da 0x94642683dc849f) (w 0x94e422881d10dd 0x213436f858907b1 0x1e6212ac6270c52 0x1e5a12bc2a708b2)) (q (w 0x47212dc78f0006 0x1045ac411d88a6 0x4ac1d088a08083 0x4ae2b8858f0b22) (w 0x52611781491711 0x7962e881e50a79 0x13dc0f2851b1141 0x15c4388892709a6))) (q (q (w 0x39c4a3425d8b4a 0x13ec085849684c7 0x9a608580b084cb 0x15b2135cabd0e81) (w 0x9ac39b803f08b2 0xfa135c7410dfa 0x9b637e87410ada 0x1fb44ec84ff166d)) (q (w 0x2a84206834308f6 0x9d606484de84df 0x2242127c577049d 0xe3c29641d783ae) (w 0x11ec27f8b2684fb 0x1eda13fc55507fe 0x1d02140c37115e2 0x16b41374283807e)))) (q (q (q (w 0x1d0413687370206 0xc05b848a8207 0x282401f87370b5a 0x2ac554426d84d6) (w 0xc0c05b8a2f0fae 0x1cd41dd82470b5a 0x1cdc00187390e66 0x40c5048741007e)) (q (w 0x120c59b403f84d6 0xc2d683431482 0x12fc0d640ab881a 0x2b8452884f31206) (w 0xf5c17689a50ad6 0x1aac322881d0fc6 0x30c124867f0cee 0xc0c1dd883d145e))) (q (q (w 0x2dc136830a816f 0xdbc397873b0e6a 0x1ce42288441166e 0x114c3a187410006) (w 0x9ac399803f0852 0x2a840a680aa816f 0xa0a055c741016e 0x2de05587370afa)) (q (w 0x1d2a081c4291191 0x142c109852d1142 0xc53a88550916 0x40c34886b90e82) (w 0x2cdc1d9873f0736 0xfc37e844708b6 0x2dc3a180ab0e6e 0x2ae48080b0807f))))) (q (q (q (q (w 0x2cb205bc0bf0161 0x1922081c6af0006 0xf0c45a41ad81ce 0x84e002855104e6) (w 0xfc03980710eed 0x864115809b04d7 0x66e06a819a84db 0x9be06f80e30b75)) (q (w 0x9ce40e87e30f9d 0xfa141c19f117d 0x240c16740e981d2 0x127c41c85ec8513) (w 0x1bc49681990202 0x6660a3822b0982 0x8ac2608aa710d9 0xfc001878f0312))) (q (q (w 0x9743ca811d0f1a 0xbac1288626851b 0x812128c4970faa 0x18d43be876113f2) (w 0x176c34b829f04ae 0x4743c681471192 0x28cc0ea82450852 0x1e4453a82c715d2)) (q (w 0xc3c787110ebe 0x16942b8825d0f2a 0x476146875d154e 0x2bea102c39f1619) (w 0x4544e9842b0862 0x28440e241158292 0xfa0d5c2370356 0x33c058423789ae)))) (q (q (q (w 0xb5c2e0895a84af 0x51c378425d828e 0x199c2698776851b 0x1ddc2d780ca851f) (w 0x233c17d40cb8cce 0x1c9c33384d3052b 0x492065c2e30196 0x7bc3334299952a)) (q (w 0xa5417141ef8816 0xafc0aa4295897a 0x15a40a3816111b2 0xd241ef89991646) (w 0x159c24884eb052a 0x2a9433287270b56 0x260c1748667097a 0xa56065869905c6))) (q (q (w 0x16ac3ac81551331 0x1a640a38859057e 0x7bc34481610196 0x134c552866505c6) (w 0x22fc33382e91306 0xac40c4803e8197 0x1a2418182950eba 0x1a5433384d3136e)) (q (w 0x233c17d80cb0006 0x32e171866709a6 0x244c1ee829d016d 0x1dda05bc433103a) (w 0x199453580cb8196 0x16b406d4161802e 0x7be0a1828c81b7 0x282a146c5af16d1)))))) (q (q (q (q (q (w 0xc4ec42958672 0xaae26d87a88537 0xcea0f4c01b03d1 0x5c06642af8296) (w 0xd60018034819b 0x86a118c2a70461 0x169c0f2421b8296 0x4ae00d812a83cb)) (q (w 0x820edc1db0ba5 0x136401f4021818e 0x8e611c803e8567 0xfa11dc23b007d) (w 0x25c01f417182e2 0xad626a803e812f 0xfa15cc4cb007d 0x8fc01f42bd899e))) (q (q (w 0x8d611a803e847f 0xfa119c233007d 0x1cc01f41b7836e 0x1c6038803e80e7) (w 0xfa0dcc1b9007d 0x65401f41938326 0x5ce0b9803e832b 0xfa0bbc177007d)) (q (w 0x6d401f41b38366 0xb163ae803e836b 0x22a201fc1bb007d 0x67c0a941bb833e) (w 0x67e0cf828482a7 0x124a09fc2a7027d 0x3ac333428581d2 0x123c24981ed0b56)))) (q (q (q (w 0x199c06582e90eee 0x7b40a9428f851e 0x6ea0a9c48f0926 0x134c0a941bb8416) (w 0xba406586670eee 0x5760ae849282a7 0x32c33382b5051e 0x12ca0a9c15305d2)) (q (w 0x199c28981dd05ca 0x77633382bd05d2 0xe4c21a84f11179 0xa3c269815c83db) (w 0x1ddc17480cb0cce 0x57631a89528197 0xfa105c3c91335 0x292147c23b02e6))) (q (q (w 0xb2e03d823900e6 0xd216cc4170809 0x20201ac2c70a42 0x4bc5748133012a) (w 0x2e1c1044081819e 0xc3d340cf8492 0x8d40e941338f6a 0x216c51342358476)) (q (w 0xbd406a83e885c7 0xce44ce8789078a 0x13e4179849685cb 0xbde1e283e285d3) (w 0x3f45018323068d 0x1f5c2f786df017e 0x187c313862903ea 0x1f0415380e71122))))) (q (q (q (q (w 0x121c283816501d2 0x124c26284eb0a06 0xa5424487bd091e 0xbdc3cb84bd067a) (w 0xbfe207844905e6 0x137c188c07f0ded 0xa9c13086270bde 0x98650387c1017e)) (q (w 0x3a4522855314de 0xba427c836d02ca 0x29f426187bd0752 0xce425e82ff0f5a) (w 0x103c22482f3067a 0x1bdc4e884ae85ff 0x1e5c35d87ac8627 0x103c22482f305ee))) (q (q (w 0x59413080e8863b 0x291424b855314de 0xea427c82b506da 0x1124179833d0672) (w 0xc420b2c31d081e 0xcbc03a42618bfa 0x1fc188c6f70626 0xc7e18180e9054e)) (q (w 0x125453780bf04c1 0x1eb418182ff063e 0x5943de831d0f2e 0x1f0422482f305ee) (w 0x17840424261881e 0x176432c80dd0c8a 0x27441898143045e 0xe2c23c8b790dee)))) (q (q (q (w 0xdb43b58260810b 0xc0c0b287bd010a 0xbcc17b87970f5a 0xcf420782ff0892) (w 0x9f6286827c84c3 0x24c3e9809f13a1 0x162c07382e70836 0x6e40db829d03c6)) (q (w 0x74c142855d0162 0x35c53783e90416 0x1c9c50180e9035e 0x15ac20782f70f2e) (w 0x1b4c3eb8a2e8127 0x1e5c18183c10126 0xa42049c40f05ee 0x191c51281011602))) (q (q (w 0x1ae4404827d0cbe 0x1b6c2f887d710ea 0xc0c36f86d30db2 0x19341c78aa2813f) (w 0x18451285cb0cbe 0x6bc09341b780ce 0x6e62c58b41053a 0x6dc199838f0872)) (q (w 0xf4c233831302a2 0x6e20f1c7750f6a 0x9f437b843902a2 0x1ed41e98467040a) (w 0x20240f141b98eea 0x1acc35b87d710ea 0x24c04f81b98372 0xc0c3ba87b507a6)))))))) (q (q (q (q (q (q (q (w 0x103c3e082f70f2e 0x27e18181b88127 0x191c148802710c5 0x6dc13e83310cbe) (w 0x1f5c43a86b91012 0x1b4c36c86db0be2 0x1ed41e9809f0dbe 0x2792013c3030eea)) (q (w 0x1f8c50180010466 0x15ac1e08b8b0cee 0x5040a186f7004e 0x121c28387c10126) (w 0x21413084eb0a06 0x1c9c17f833d0696 0xc743cb87ad0606 0xbdc20781650f7a))) (q (q (w 0x7d2000c44905e6 0x1f041538263017e 0xa1428184870a0e 0x1e5c19c82b9148a) (w 0xa5422482f70912 0xbcc2078001067a 0x2a42013c40f033e 0x12dc32682fd05e2)) (q (w 0xb9c01c81950b96 0x3041f483b90792 0xf4c05f80f7018a 0xe415380b28073) (w 0x1dd43cb87270f6a 0x13ac28181770f82 0xae452282850926 0xcf4179834b0672)))) (q (q (q (w 0xbfc013819f0912 0xbdc207800108ce 0x267a000c44905e6 0x9e281889d02e6) (w 0x2d2a01cc177007d 0x56c46880ed05f2 0x149c1e2871500aa 0x1bc11589d4810b)) (q (w 0x2143d14093897e 0x15344bc85a2810b 0x213c59287690a16 0x1fda04fc1890fb6) (w 0x2ce15c848902ee 0x41c0848a190195 0xcda09cc139027a 0x1b24276875302d2))) (q (q (w 0x596138821282b7 0x27a20b4c3570555 0x8e403e81b780e2 0x3400981608373) (w 0xc5c4cb82d882c3 0xaf40c98b7483c7 0x5400c80ca83eb 0x68c0ab400f801e)) (q (w 0x154c11a848f154a 0x58441987ef0526 0x5615a84f70afa 0xad427d823b0a85) (w 0xad407484968033 0x58635d87ae82af 0x68e0b984fb15e9 0x5cc03e823903e5))))) (q (q (q (q (w 0x14140b984908417 0x7660ec8b048427 0x2ba2130c0250081 0x6c202881f030a) (w 0x1e4039809c84e3 0x3bc29980cb0716 0x168c40f850b042a 0x2760a082bf059a)) (q (w 0x168a148cb110f71 0x154c0758ae90a6e 0xad4142815704ca 0x16a42b8818a8527) (w 0x1fc04680568317 0x15a046c0a10146 0x28604683ab074a 0x4f42aa8051080d))) (q (q (w 0x8cc0e94295903e 0x24400742cd8472 0x3c1d1851c85b3 0x16bc15a80e903fa) (w 0x3400980ca85cf 0x262c253400d802e 0x13ec5664013857e 0x9c64b88270802f)) (q (w 0x82a179c24f00ad 0x1604015420b8a0a 0xd4429a402b885e 0x2aa17bcae106e6) (w 0x125c24882eb0ab6 0x7cc1af83b08157 0xbfe03e80a50eda 0x8e405243178472)))) (q (q (q (w 0x9ca18ec14b00fa 0x26fa139c4eb05d6 0x74a18fc1f50aa6 0x8d40e442ff85fe) (w 0x144c4058813135a 0x7262d78961057a 0xa5a15ec365155d 0x83c0e943218612)) (q (w 0x199c20b8054841f 0x9a604a82688647 0x2712069c0d311f9 0xe6c464819907aa) (w 0x88e1c78222864b 0xe3c199837713e9 0x17d40d3432b80de 0x3d61bd826f01ea))) (q (q (w 0x1f8c48983550b15 0x10dc15541a78866 0x6ea155c5870b0a 0x258a0ddcac914ee) (w 0x92405d42a38546 0xaba05dc0050412 0xf141d088a10652 0x207a124c4590ae2)) (q (w 0x50415f809d01da 0xcbe035896a813b 0xdfc57482391145 0x27642cf859b0122) (w 0x1cc333433b8036 0x25c18b433d80e2 0x6c1638ae902ea 0x47c08381528037)))))) (q (q (q (q (q (w 0x115c03f807100e6 0x6da04bc23f045a 0x66c00780cb00fe 0x5d617c8292823f) (w 0x12407482b5007d 0x14e187840700a6 0x263208fc14b023d 0x140c522419b82ee)) (q (w 0x2e442882c780ae 0x12242b880d9146e 0x1ec11c809a8173 0xe240ee83b500e6) (w 0x4bc09a8ae901da 0xc34203851f0652 0x68c0e9409b801a 0x83a06cc31f1016))) (q (q (w 0x2b2424481f70326 0x272404f412f801a 0x26644be409f8bae 0x8b416c80a2826b) (w 0xe9c00741938296 0x64e11f822d0326 0x20320d1c3591549 0x51c12288c5053a)) (q (w 0x2ec488890283bb 0x19c32285f10c52 0x11bc4e5869700c2 0x772107c1470192) (w 0x1f420eec0c9154e 0x19c32285f10176 0x11bc4e5869700c2 0x8b60a380c90736)))) (q (q (q (w 0x9b4018808f05fd 0x41c08480cb067a 0x8640938123036e 0xde43578b8900fe) (w 0x52c116846506de 0xa7408a86f71136 0x91423383ed118a 0x7743da81470192)) (q (w 0x10a42158431000a 0x742f14031801a 0x242429f80dd0dc2 0x86411382c9036e) (w 0x3416082c3048a 0x2d1c03380ba8213 0x17c416b84a50202 0x42455886bf0c8a))) (q (q (w 0x1abc37b807f0296 0x226c1b783790bfa 0xb0c107846506ea 0x7743da84170062) (w 0x10a41f680c9028e 0x10c421583d308ce 0x15b2018c39b000a 0x4562148109801a)) (q (w 0x1e403e8ae90271 0x4243de4123801a 0x1b82018c4290062 0x20740808b150042) (w 0x1afc35a85f10c52 0xa9416489090a66 0xb0416181470192 0x1ae457982968043))))) (q (q (q (q (w 0xb0c01087d50c4a 0x18a448840218582 0x52c0c941398c8a 0xc20eec05b0327) (w 0x1bda018c4290dd2 0x77626f810103ba 0x226c4df80270d5d 0x342448b310ae2)) (q (w 0x29f425e8429004f 0x4542da87bd0062 0x27441ce88768063 0x86408f420f8dee) (w 0x47e0a48b890dee 0x47c15f810f0269 0x265c0f180510022 0x128402b82e512ca))) (q (q (w 0x51c23387ad0a1a 0x461b787890f7a 0xd402b85030c2d 0x15c423380110942) (w 0x46006836f0f12 0x4425e802714f9 0x1ed42be8429087a 0xc42da87bd0eea)) (q (w 0x122459880b88023 0x1bdc4a78204804f 0x1ef425080570492 0x9c53e4035801a) (w 0x1ef41e28035097a 0x441a5835306ae 0x462da80310f12 0x8cc04580710219)))) (q (q (q (w 0x165430b85fb022e 0x119c19c8503026a 0x9e00687890ae2 0x1ef4013824900ad) (w 0x343c48147041e 0x122459882c6804f 0x106c01384bd14fa 0x1e2421480110832)) (q (w 0x4542da87bd0062 0x1d5c49581dc8023 0x197c1b78134804f 0x30405f80c511de) (w 0x9141cb84a1004e 0x10b421a87750f6a 0x10cc3d681470f12 0x9e21480110f82))) (q (q (w 0x34013851301b1 0x168428f8134804f 0xc404d81348063 0xf142338a9f0bf6) (w 0xe0c09a40318942 0x8542508997021e 0x25942fd8932806b 0xd62d0803501de)) (q (w 0x1f8c4848b3915d9 0x304370818d108a 0x22940ea863d018a 0x2ba43fd88c50482) (w 0x1eb41cb8035057e 0x1dd43da82450062 0x340a387bd054e 0xd615c84908063))))))) (q (q (q (q (q (q (w 0x9c2dc80310f11 0x119c21487c10866 0x344b640278022 0x13a2028c4290063) (w 0x1d5c1608227004a 0x2bdc16b89f91122 0xa9c32286350c52 0x8dc2474057848a)) (q (w 0x9f424282eb09d6 0x11bc232897713de 0x196434b86a70d7e 0x12fc1cd875b0f06) (w 0x10b421a83ed00ae 0x51c3ad87830046 0x9c02884330f0e 0xb8c4a480208117))) (q (q (w 0x91425f839b1526 0x2894474409b8192 0x37c19089090d7e 0x845c487e1043e) (w 0x26c152829f0612 0xe6c3dc87790192 0xc3d78147097e 0x1e2c218842b0f7e)) (q (w 0x4401380510116 0x14615989b68043 0x154c28088670a85 0x5543ac859f001e) (w 0x412045c5ab057e 0x1f6c37089fd0be6 0x18ec06f8025031a 0x90441288a5118a)))) (q (q (q (w 0x9615382450ff6 0x3ac0ea823b0116 0x1d6c3c1842d0566 0x10cc02885ab028e) (w 0x840288023001a 0x125a028c433004e 0x8ec27d817300ee 0x22e159829d00ef)) (q (w 0x19c19782090511 0x17bc31e89f90202 0x189c42280df0fb6 0x22c3ea853f0c3e) (w 0x9141cb80eb03aa 0x1ee43bc80c9028e 0x229c3c580030f5e 0x3415985291236))) (q (q (w 0x44013802100a2 0x7fc060815a8023 0x40429a87b70086 0x11ac35c89050406) (w 0x19044228875110e 0x1c24411863d0c7e 0x1314115839b0232 0x860a3806f054e)) (q (w 0x1a5a008c2830021 0x2a843bf402784b2 0x9fc14d40438062 0x16b406d847b0fda) (w 0xc018877f081a 0xc600884290086 0x54a021c2bb0415 0x28c03c837d00b2))))) (q (q (q (q (w 0x41c19e8211021a 0x8cc0a58137027a 0xe40654051811e 0x14407680ef067a) (w 0x211a01cc2370466 0x269a028c2750b82 0x1cc07e815301ba 0x6140b9803f00b6)) (q (w 0x1d5c31385ef0006 0x1f40db819d037e 0x8ec15980030296 0x16413a86f080b3) (w 0x29243ab86270bde 0x342d581bf01d6 0x16638987a10506 0x1d5c0c48a7f0c49))) (q (q (w 0x6fc11580030f36 0xb3413840738e26 0x22e006814b11ee 0xe401f823911a5) (w 0x32c04e818102ee 0x3bc4a3827704f2 0xec19e808b01ba 0x91429482a70006)) (q (w 0x189435c861f0fb6 0xe600682370eae 0x5dc0da81b3120d 0x2b42758491091e) (w 0xc19d85530ad2 0x43a045c2370296 0x72c0e98ae9011e 0x26e006814b11ee)))) (q (q (q (w 0x12fc01c85630115 0x1bc4001879b07a6 0x1d5c422863d00ea 0x1c4c15381bf0a52) (w 0xc408a805900e6 0xeac00740118022 0x10a43674031874a 0x1e406540118022)) (q (w 0xcf40a8876d0142 0x29403f800e8073 0xcf40a88b790072 0x16bc11e800e8073) (w 0xd7202cc14d051a 0x444164073801a 0x1d61198b4e8023 0x1fe18083070d39))) (q (q (w 0xbc204ec3290195 0xcd2014c32d0052 0xef44ff40a385de 0x210c51c40a5877e) (w 0x82448187d0815b 0x40425280df00ce 0xe6c0a38a130272 0x232434b85f10c8a)) (q (w 0x36600681d28173 0x2552076c00d1141 0x3446a40ef801a 0x416006834081fb) (w 0x712083c00d02fd 0x340e3410f801a 0x45e00687f0822b 0x3aa08cc00d15d1)))))) (q (q (q (q (q (w 0x3410d40eb801a 0x4d600681e4823f 0x1c0a09bc00d0355 0x3411a4139801a) (w 0x54e00682928293 0x722040c00d0101 0x340ba415b801a 0x5d631187a4801b)) (q (w 0x26020bbc88107b9 0x207432a83d9014a 0x1bc0bb85e90bda 0x1e0c3ad80b8814b) (w 0x97a0bfc78702ef 0x7642a785f702d6 0x94c35c83d9019e 0x1841938629103a))) (q (q (w 0xbbc34b868d0d22 0x212c463893505b6 0x141408c40cf8736 0x4ae2d286d70256) (w 0x51c067416b905a 0x44416840b02fe 0x20b4205816b0d8e 0x142c14e88ca819f)) (q (w 0x1b5c15f887b05a6 0x1a5c34886450d72 0x12fc2d281471192 0x1e1c1cd80030f02) (w 0x277c0ed82d682d7 0x1f9444582990a8a 0x213c15182a71682 0x1a3434586450fc6)))) (q (q (q (w 0xc3c088c70d2e 0xe6c06487830eb6 0x5ac3c5817f828e 0x4406780c90f0e) (w 0x5d2067c82d0816 0x33c0b5c77f0256 0x20b4206840b0022 0x6641158026819f)) (q (w 0x1e1c013c1471192 0x139a0bac06f0f02 0x27a0c2c7ab028e 0x20743ed83d90772) (w 0x15c408085e90bce 0x6140a380c900de 0x19a403781750192 0x20fc2e8409f8006))) (q (q (w 0x245c34b850b0c8a 0x102c04f417588e2 0x29418d8768813f 0xf642a587c90f62) (w 0x17a42f3881d109e 0x29603781010da2 0x9e03780270f01 0x9c06481990309)) (q (w 0x102c04f86c700de 0x33c0b580030cd2 0x20b4008840b081a 0x27e11b8566804f) (w 0x33e013882d0b4a 0x3142ed80410ff1 0x51c05c82a70dfe 0x10600287a70f5e))))) (q (q (q (q (w 0xcfa05cc0050171 0x2fc1f382eb13ee 0x1f8c43a82910172 0xf14464868d0d1e) (w 0x5ae0018041097e 0x5de3c5817f02ed 0x5dc06484dd0171 0x4404f804102d6)) (q (w 0x33c4168003004e 0x27e06a812c8083 0x1b1c01d88f10cce 0x20b401380cf0082) (w 0x1c2c13082d28077 0x1a5c34686450c42 0x10615386ff08e2 0xea05cca4d0209))) (q (q (w 0x2d5c5a0403b8506 0x1a7c36f89f913be 0x188431485450c5a 0xa9c1228757015a) (w 0x21411b8a62815b 0x21641680270076 0x1dfa06ac6230f01 0x21411b8a630c46)) (q (w 0x20b400880cf0e26 0x9e141803b004e 0x13ec0b9829d04a1 0xee07580c900ee) (w 0x13dc09a851b01d9 0x216159871702b2 0x33e3c088ed0f5d 0xa741c588290d81)))) (q (q (q (w 0x51c0ea80770032 0x33c1cb80eb048a 0xc0028085048a 0xacc38b81470b56) (w 0x4441680270506 0x134c2d5803a8033 0x1c5c1418aa10efe 0x20b401380110032)) (q (w 0x600081c28023 0x261c19b8ad30fe9 0x122401a40199352 0xd609f80fa804f) (w 0x176419b806115a6 0xc0c0a38163130e 0x289456981108077 0x58c2308ac1066e))) (q (q (w 0x289a042c303028e 0x82433f80ed8c8a 0x2a5445688b4820b 0x19445b741118782) (w 0x13b42df80ad0462 0x444231860b0d0e 0xc0c18582a701ce 0x8bc01c86f6815b)) (q (w 0xb5a01cc7bd0432 0x51c01a41118baa 0x16c0c989d0806b 0x11342508058825b) (w 0x190c488816880b3 0x17bc42286210462 0x40615381010bd2 0x1db401b82f50761))))))))) (q (q (q (q (q (q (q (q (w 0x8e4165807b02e2 0x1061cd8040806f 0xb5a03dc5a70dad 0x4d615387fb044a) (w 0x13ec0ce841d092d 0x4fe15a828f02e6 0xaaa00bc1fd002d 0x4c30f41598fc6)) (q (w 0x1e620b4ca390cda 0x1164084411d823a 0x5c600187af02d7 0x39c14e8aa7139d) (w 0x20b20b9c80d048a 0xd84046416b82d6 0xabc11980750b42 0x12840b380ef0232))) (q (q (w 0xd6c1f441678296 0x1db40db800f0bf6 0x59c03e831d0472 0x128419d85550af2) (w 0xd8410b407d8296 0x3641198075011a 0x2240a5811914d2 0x26a046c14b0372)) (q (w 0x3c41f5802f006e 0x17ec0a58a310196 0x1be403e808d0ac6 0x60402d806b0942) (w 0xc07382b10bb2 0xe6c25f8303028e 0x1c4c008811d02e2 0x1db2017c82d02d6)))) (q (q (q (w 0xafc10c813b0226 0x1f4438f80910296 0x202419f82090b96 0x1f5c43a86b90df2) (w 0x184033806b0c8a 0x1a2c347869100b6 0x29941f9836f0d2e 0xbc21480831192)) (q (w 0x1c4c0a38303097e 0x5c40b587790f72 0xbe008882d023a 0x5ac3d783031081) (w 0x44416811d0006 0xc1454037805e 0x20b4008811d00cf 0x1e2a017c02f006e))) (q (q (w 0x474123802f0256 0x1efa017c011105a 0x11643d0814702e6 0x91c01787870f7e) (w 0xbe008882d023a 0xbc09484530211 0xadc012402f905a 0x143413e82810242)) (q (w 0x1afc21684650602 0x1d7c02b80410cb2 0x1f941cd84bf0f22 0xc3c78147054e) (w 0x20b4008802f07a6 0x11bc02b8696804b 0x1e443c7839b004a 0xbc41680030ebe))))) (q (q (q (q (w 0x2b4a012c011028e 0xa9c1318a270c1a 0x1e9c3f28611066e 0xa9c41680030ece) (w 0x118422f8147005e 0x3940424037804a 0x2a2a01dc03b01c2 0xea020cb110ffe)) (q (w 0xe6c3f28041000a 0x51c01782a7097e 0x6201bc025006e 0xc3b387a701ce) (w 0x4943f28025105a 0xbc1538147006e 0x51c01280370b92 0x82431d8a268033))) (q (q (w 0x143406280c1094e 0x2b413188590616 0xc0c3ce8763054e 0xbc001879b097e) (w 0x20b400c80110f1a 0x1d5c07b8332804b 0x1434256861f0c9e 0xc0c07380ad071e)) (q (w 0xbc0128037897e 0x1d8c41680030f36 0x64008878d0f3a 0x3140608104804b) (w 0x1d8c073826307f2 0xc0c01289a90f3a 0x443c680030f36 0x20b400c802f054e)))) (q (q (q (w 0x19341ca82f08077 0x3dc56983330662 0x18a432a817d0eae 0xfe433f867b0be2) (w 0x12fc18180e70616 0xf4c012803b00af 0x20b4001879b005e 0x4400c878d0ec6)) (q (w 0x173c5698a708033 0x39c0d68397130e 0x7b44844025848a 0x31406088ef010a) (w 0x98c1cb81fb0eca 0x51c153824501ce 0x1eac3d8802f1282 0x443ca882d0006))) (q (q (w 0x51c0b180250ee2 0x1ec43b8802f1282 0x1e5441680030f56 0x6401dc7a10022) (w 0x96436f82988033 0x51c11581990042 0x1d7c017806f054e 0xc3c784c10f22)) (q (w 0x208a010c011105a 0xa9c0a3884107e2 0x299a03ec02f00de 0x1f401040838cd2) (w 0x19c3c640218032 0x6441680110042 0xc04187aa8043 0x20b400187ab1282)))))) (q (q (q (q (q (w 0x6401080110f2a 0x2a8c07686588033 0x191c30882a70606 0x118422f87e51582) (w 0x20b2010c39b054e 0x1e3200cc019157a 0x33c3cd4067832e 0x1d6c01085c880fb)) (q (w 0x12fc47681470082 0x84383877e8043 0x15f403e82a70606 0x64033882d0006) (w 0x8601d8011005e 0x8441685ad0115 0xbc15384e50dde 0x4400c877d0192))) (q (q (w 0xde01b80568077 0x216451380130c75 0x3140608209006e 0x119c18585ad02d2) (w 0x12fc3ad8783054e 0x20b400187810606 0xec01780210032 0x4e01d802f11e6)) (q (w 0xde01881510901 0x16b406d84290dde 0x443be862300a2 0xbc1538019105a) (w 0x1bca01dc0210026 0x10a42d680db006e 0xc3c080d500a2 0x6401d86bb054e)))) (q (q (q (w 0x20b4009802f0042 0x1eac4a087068027 0x643c382a70006 0x4c01780110f2a) (w 0x64c3774013905a 0x1d6408084df00b6 0xafc16082c30bde 0x14a43ab88c50c4e)) (q (w 0x51c12280130b56 0x44416811d054e 0x21d401488908033 0x4d431e863f108a) (w 0x25a010c2a700d6 0x3c01086ef0296 0x1fc19b836f071a 0x2fc3c88435085a))) (q (q (w 0x314104811d0942 0x64569864d0182 0x259c3c68147072e 0x914001878f0b56) (w 0x1df441680130566 0x29ca010c0110ebe 0x2542014c1351042 0xc640078519074e)) (q (w 0x64c0a58071012e 0x82401080290dde 0x2fc06280c10942 0x51c12283970032) (w 0xacc2d589670f1a 0x1e3c3c8875f0026 0x443be811d0006 0x95200cc283105a))))) (q (q (q (q (w 0x2c7c2a1842909d6 0x3bc377823b075e 0x189c2f782751492 0xa9c15980c91536) (w 0x4741e980670b6e 0x20b400880190026 0x39c3ef40198506 0xa605781168043)) (q (w 0x1c74445815d0d2d 0x28ac19b84350726 0x1ea017c0e7130e 0x11644c94037857e) (w 0x51c01b8859053a 0x443cd87af041a 0x64009882d0006 0x15dc47c800e806f))) (q (q (w 0x167c28c81d50f72 0x11842d080fd14ea 0xafc16082c308be 0x4c0a380210c92) (w 0x64073882d000a 0xa62b880288043 0xc0c00980210e26 0x864168019006e)) (q (w 0x1be2014c0290025 0xee02d806b0326 0x3bc13c81d502c9 0x29243ed87d70382) (w 0x128401d80ff0bce 0x51c3dc830301ce 0x8406280290e26 0x20b401b82450026)))) (q (q (q (w 0x19bc3c540218032 0x4c15980110042 0x1cc40c94011905a 0x189c0f785ef0942) (w 0xa9c073875704c6 0x20d40ea80fc8043 0x554007834b0053 0x4c00187a70942)) (q (w 0xde00c8987105a 0x2c4436f86290d81 0xe5c569802f037a 0x1d9415f82c3006e) (w 0x140a38a2b0482 0xa9c00c80e7048a 0x70430f8680805f 0xe5c18180e71206))) (q (q (w 0x7540754037848a 0x9141cb8209006e 0xee3ce80c1018a 0x3c28c83a70a81) (w 0x7bc250823f012e 0xbc3cd803b0282 0x4c1598021017e 0x20b40018019000a)) (q (w 0x11840144021854e 0x3c1a582dd004a 0xafc16181550eb2 0x1d9451580c50182) (w 0x1dfc0a380350482 0x4401087810f06 0x6407380050026 0x52008c82d0006))))))) (q (q (q (q (q (q (w 0x4c159896708a6 0xacc0d44015905a 0xb3a010c82d0026 0x70431d861f03ae) (w 0x9415f80fc804b 0x304104803703aa 0x9141cb8947018a 0xc0c3c182a701ce)) (q (w 0x150428c800e804b 0x8f41d7823f0452 0x1e0401281430dda 0xacc00a87130042) (w 0x20b400180050026 0x4600c801108ce 0x4400c88f3048d 0x46009882d0b56))) (q (q (w 0x4e00789991075 0x702008c2830021 0x154c0094015948e 0x6654f80ca8027) (w 0x16bc53081bb0ef5 0x2664499809c8043 0x8cc2e64025878a 0xbe21a8ab68053)) (q (w 0x12ea01ac01101a5 0xad4059812f0792 0xde0088a77153a 0xee0ca804b007d) (w 0x5bc0bc855d0161 0x119c20a8011035e 0x6bc01281f08083 0x44068889b08b2)))) (q (q (q (w 0xf1417c80188097 0x14605e80ca8033 0x1efa02bc0110589 0xf140a388e50e9a) (w 0xc3d784c30e26 0x19e3e0840b00ae 0x19c00880e90095 0x67c008806702de)) (q (w 0x12c20581788097 0x12e0088067078a 0x4407487c10082 0x1040c587a28083) (w 0x1060cf80110f82 0x58408e406780ae 0x19c02080030096 0x1042d281b08097))) (q (q (w 0x124a020c0110096 0x15f415c8027057a 0x12e00880e90082 0x33408f833d0051) (w 0x440a781af089a 0x24242b588de8053 0x34400c40678cbe 0x122415c804b050a)) (q (w 0x1ae2ad81ea8033 0x12843bb80530d5d 0x35c0a480bd001a 0xad417483c5035e) (w 0x363de801101d2 0xa74525814b0621 0x2c2ab80b104d2 0x3a406e899705fa))))) (q (q (q (q (w 0x14a4020857d0b72 0x440068a7d035e 0x22400d813c8017 0x29c3bb814b12ca) (w 0x1844e880070336 0x3fc07d801f00b6 0x2c294800507a6 0x443d1800d028e)) (q (w 0x5ec05e8024800f 0x17c434b88c90852 0x16e43d18343000e 0x3429480410afa) (w 0x62003c011035e 0x14a4003801101d2 0x443cb815f001a 0x7e42148044800f))) (q (q (w 0xb0c38e83b9106a 0x1f5c0e0869707ee 0x4b407f85e70be2 0x1ed400281af0c32) (w 0x28ac3b283ed082a 0x1e8c0738147130e 0xdc3d683030022 0x2e00380410f7a)) (q (w 0x193c345871d1575 0x1eb418181cf002a 0xe6c3da800514fa 0x79c01d8776801b) (w 0xa141b2850901a2 0xae401380b30096 0x14a42dc800d0912 0x15f41e981470016)))) (q (q (q (w 0x1c07380e90082 0x164005c0110f46 0x27441cf81cc801b 0x125408f82eb0dee) (w 0x2c4243855b0df6 0x1ef4020857d024e 0xa200ac011035e 0xa74188801996f2)) (q (w 0x4250814d002a 0x39c07481af089a 0x29f400383030016 0x443d6800d0f7a) (w 0x8bc28586a48003 0x1bdc25c85ed073e 0x16c19e804d01fe 0x79c0f48195007e))) (q (q (w 0x13ac1b2850901a2 0xae4013804b050a 0x1042be80010912 0x1ef400380e701d2) (w 0x62000c011001a 0x40a186f70942 0x60cf800b001a 0x1e00881af04d1)) (q (w 0x404f88f100a1 0x2e000840b0022 0x3600882c50001 0x2a200ac8e50001) (w 0x239c4dd8897060e 0x6e03780198332 0x130411583d3028e 0x4001878f0f2a)))))) (q (q (q (q (q (w 0x2af43c6401f8022 0x340c48015003e 0xc005878f000a 0x1ac00340158002) (w 0x1e008800109a6 0x43c09c801313cd 0x42d584a1000e 0x8ac00c40078022)) (q (w 0x1bc26180070f2a 0x1e340a3800d0312 0x2c3c78015081e 0x14000800307a6) (w 0x884088400b8022 0x2ae2009c469005e 0x1aec00540158fb6 0x60c0094019801a))) (q (q (w 0x261c4dd86bd0b02 0x1bc3e2839b04ba 0x39c00281470cd2 0x3411581330016) (w 0x400180190f56 0x1e6a003c041000e 0xc00c8007157a 0x156c13440018002)) (q (w 0x2b5a003c01103d6 0x68a005c0b10812 0x10cc3e084f702de 0x3a400087890852) (w 0x2aa006c011056a 0x4440e87e31216 0x440a581368027 0x52c066826a8033)))) (q (q (q (w 0xe2c53986f70032 0x3400087890e32 0x168a00cc0110f7a 0x15a408781190a36) (w 0x69c14e801300ee 0x1f8c51686d50d5a 0x1a5c34686450be2 0xad407481470032)) (q (w 0x43c487bd001a 0x156c005400d8022 0x13dc0b78aa502ae 0x3a415a800d0f82) (w 0x2e00887bd0002 0x2ec4ba8a2d008d 0x19142f887e300be 0x51c34b868d1652))) (q (q (w 0x140cf800a801b 0x160c0ef85868017 0x95c19140138fc6 0x2f4000855b0ab2) (w 0x1b2c00740198022 0x15c444d8119021e 0x2274109801f8022 0x1f043cb816f0032)) (q (w 0x3a40008789048e 0x9cc24840198022 0x140c00f40258926 0x1e5c21485950a0a) (w 0x5bc0008789048e 0x2e200fc0110f82 0x23c03a810d00f2 0xb54143821901b2))))) (q (q (q (q (w 0x289c0ec8903055a 0x824021814b0c72 0x16c19380df0dc2 0x3ec25283dd0dee) (w 0x14a43da8145126a 0x1f041cd8467082e 0x2ca41238797017a 0x191400081470f12)) (q (w 0x1a3440e86970be2 0x4446486910d72 0x12ac04085a2804f 0x100459e832300aa) (w 0x2c42ab855d0032 0x2f400f8027017e 0x105c294800502de 0x1e5c3e084670016))) (q (q (w 0x3a40008789048e 0x5b200cc19f0022 0x6400087890f6a 0x44162800b8016) (w 0x21b410c81f28033 0x154c2cf82bf020e 0x13ec13281eb13ba 0x268426180eb0216)) (q (w 0xc48d81a50f5e 0x4402b800109a6 0x245c6401f8016 0x37400b8543080e) (w 0xafc43687dd0432 0x7ac2a985590b3e 0x16ac075810b09f6 0x130c03781890efa)))) (q (q (q (w 0xc01180570d76 0x440a3800109a6 0x18f44bf80b08047 0x167c05b80bf057e) (w 0xbac2a9855b0da2 0x3ac085826503d6 0x10cc02b806f0b56 0x4426981470046)) (q (w 0x1efa00fc00b003e 0x562011c011022a 0x17a402282c30592 0x256c3b287dd1376) (w 0x9e03781470866 0x9bc30086a90025 0x119420f802701ea 0x1c644e18a99071a))) (q (q (w 0x1aec052800d018e 0x51c00c86690312 0x10cc00187ab0f62 0x1e1c002800b0046) (w 0x360088001003e 0x1694084842902e9 0xc334801a8027 0x51c0c4822b0a52)) (q (w 0x1a5c192401b8022 0x24c03786eb0cb2 0x19a400d822b028e 0x2c00180050032) (w 0x4a00cc00d0a52 0x1ebc02b86690456 0x4cc3c0839b02da 0x2c00180010032)))))))) (q (q (q (q (q (w 0x2e00681470a52 0x252006c0110179 0x4408540138022 0x6e008810e8033) (w 0x7aa00fc0110229 0x440fb40238022 0xa600880cc804f 0x3a2017c01104c9)) (q (w 0x4417340378022 0xfe00881528077 0x8a008c01104d1 0x7ca020c0eb165e) (w 0x1a9c009860907f6 0x142c4ee84850946 0x6427d802f0046 0x16ac26180eb0082))) (q (q (w 0x134c00080570312 0x1e8c001879b0f42 0x1aec02b40138016 0x7f4016813e8033) (w 0xfc524823b002e 0xad401b800101d6 0x5e00984990b5e 0x36427c80350205)) (q (w 0x9c22e81f515ea 0x5c01b87ad0912 0x2a840cf80131542 0x1aec3be40178026) (w 0x8fc114803a8047 0x19fc2f889d70dee 0xeec0ad87ad116a 0x15c3c4879701ce)))) (q (q (q (w 0x843d640278002 0x1a010c7970d76 0x8f4075802f15ae 0x842db84d30002) (w 0x1e0098017004e 0x16b4206899504cd 0x4c3de86cf002f 0x643d54013800e)) (q (w 0x4c3ca87bd0006 0x183c00a4007800e 0x6605a88108027 0x8642486c90951) (w 0x1eca013c7130f81 0x13bc2c1402d81be 0x82447788530ade 0x1e7c1c78020805f))) (q (q (w 0xbbc06380a307ba 0x2b74111802e8043 0x60c0c384c50042 0xcc424d83da8043) (w 0x1d8201ac2ef018e 0xee07380c31702 0x2d4104806301f1 0x1d842a488df10a6)) (q (w 0x1f6c3f1846b04ee 0x18f431f818d031e 0x8bc16a88830c76 0x6a01fc1430eca) (w 0xc4091831d00ea 0x21a020c14d067a 0x1b8418082010bba 0xd418980991556))))) (q (q (q (q (w 0x207443a85df0d72 0xb5431e863f0c82 0x274437b8143073e 0xe406e80e30082) (w 0x10e294800d049e 0x259400d81311005 0xcf40188041063a 0x106127814d001a)) (q (w 0x10437b8043007d 0x14a43da8a7d0f5a 0xac16f8190807f 0xc1c40e86b91206) (w 0x17b415482ed0602 0x7342ec801d0bd2 0x3744b280ff0236 0xfc15f82c1052a))) (q (q (w 0x274437b8143073e 0x53412780390082 0x14a453e87ad001a 0xd94179400d8f6a) (w 0xae424884931662 0x14a4002800d0912 0x1e5c3c48037000e 0x1e8c03980270002)) (q (w 0x212400c400d8016 0x2bbc13b850d0496 0x63418582470c36 0x18d432283030562) (w 0x22d433b881d0cfe 0x6a00cc0e70776 0x284007831d040e 0x3c402789f10062)))) (q (q (w 0x29ec00c82bf00ba 0x19541898029067a 0xc0c45a867b029a 0x14a40028a7d0f5a) (w 0x39c3da83bb07da 0xc1401e8024801f 0x1f1c3168b8106ea 0x90c0c0827911b6)) (q (w 0x2400e80111506 0x124c1b282fb0a12 0x122415c84910066 0x1c2948005001e) (w 0x1b412383bb006e 0xfb420987b50f46 0x4005878901ce 0x4c057001a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,213),(1,2040039),(2,67),(3,112),(4,40),(5,97),(9,1022595902329753477166737973286),(10,15237506058024617558038),(11,1121528263711891671),(15,2072825),(16,2329668623469217689764626260363041343000735346618972561426),(17,963886875402731561),(21,4103507276490550193378779082299520044358828076),(22,153937332297736),(23,34712057849260425024288184236479630463060286685188),(24,123709689569425),(26,841898366564042535343252111365),(29,47834460569619),(50,1261054627659563013),(51,65804493416521889230309797621563605038),(52,34087612104721),(57,2072801),(73,508963386902781984),(109,136905305628891),(207,2031657),(208,108210298805166112460398630),(232,14021056788619625930829),(240,1860055372158091323),(257,1333122667527872550),(266,131957436235919),(270,123707810013326),(272,1842040974185308206),(294,32038969419713175794016260),(301,14362132566),(307,131956496638158),(368,27381252195),(379,284383376888055926244030212271090913694069323976785964),(394,1333127615330197542),(405,13578280881057394450473),(470,4169243410226286477334),(634,1648378493358686247),(759,3514649),(770,3481897),(772,3547433),(794,3547447),(813,1945622115810689074),(820,131956831232041),(860,3481969),(871,136904298954967),(885,130870057179804107303813128),(905,138555176222816),(913,93695662009124756369096708),(948,13208337187768711561257),(1005,3383607),(1009,3416445),(1022,414379000178483220),(1038,3416405),(1063,3383655),(1082,3449161),(1137,3514697),(1143,1787965337157812228),(1183,1035945576267300947),(1193,170441483182102),(1204,170429872848934),(1270,633893309866034219464864678024),(1338,16980582590),(1365,1657386792662138897),(1370,1035951073959608361),(1395,1441214007326769193),(1399,1441220607819104301),(1459,1842018981268070406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596664 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x1f8c35c857f05ed 0x18c431a865b103a 0x1c8c12682e10c5a 0xb4457782a10442) (w 0xf62006c1830456 0x2bbc07982a10056 0x20740498ae704f6 0x19042ff87db0c02)) (q (w 0x80c30486bf0c0a 0x3e0c484c50456 0x19a008c19f0011 0x3c47782c30582) (w 0x1e940e880350656 0x1406e80e3003e 0x18043f1881d0f3a 0x68430486bf11c6))) (q (q (w 0xb42ff884f0fb6 0x130410186070bde 0x44001879b0312 0x1dfc03780070456) (w 0x66004800b0002 0x1da43d28307005d 0x14342a4854d14ea 0x19415f82c30582)) (q (w 0x641d6801504f2 0x1f6c42785ef005a 0x18042ff86070fc6 0x1dfc002806f0406) (w 0x13040c4879d0002 0x8ac00880030f36 0x5600480070016 0x1c3678529002d)))) (q (q (q (w 0x2ad200ac011002a 0x5400880030016 0x25a400740178012 0x62418a85ff0fb6) (w 0x854009400f8456 0x3c15f85a10a16 0x8c18a85ff029a 0x14a433480050312)) (q (w 0x16b403987130456 0x1c0048003002a 0x4400580170002 0x1ae44a98020801f) (w 0x1f6c40e87e310ea 0x18fc32084f503c2 0x1ac4170863b0c7a 0xdbc0638b67001a))) (q (q (w 0x120421482670ffa 0xec03486f30062 0x61c07387a70a52 0x2aac37586be801b) (w 0x4e037822b0286 0x4c379803113d9 0x4ec09e80f10092 0x16842858215043a)) (q (w 0x4e0a68529057e 0x534009800d0759 0x96c3c0893f01ce 0x8ac0398713001e) (w 0x5400580050002 0x5c2d6866901b6 0x14a400880030012 0xe))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h15 h27 h28 h32 h36 h44 h58 h59 h64 h78 h79 h92 h100 h111 h114 h122 h123 h127 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2596664 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1145 21),(R (R Z2219 u111 111) u123 123),Z3509⟩,⟨(R u78 Z290 78),(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96),(R Z2485 u111 111),Z3742⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R u36 Z1771 36),Z2795,Z3984⟩,⟨Z936,(R u101 Z1988 101),Z3178,Z4117⟩⟩,⟨⟨(R u1 Z38 1),(R u32 Z1193 32),(R u101 Z2310 101),Z3564⟩,⟨Z403,(R u32 Z1504 32),(R Z2615 u59 59),Z3787⟩,⟨(R u78 Z720 78),(R u36 Z1825 36),(R u127 Z2850 127),Z4009⟩,⟨Z999,Z2031,(R u127 (R (R Z3262 u111 111) u123 123) 127),Z4137⟩⟩,⟨⟨(R u1 Z102 1),(R Z1230 u96 96),(R u78 Z2359 78),Z3617⟩,⟨(R u12 Z462 12),(R u32 (R u27 Z1554 27) 32),Z2654,Z3833⟩,⟨Z777,(R u101 Z1894 101),Z2910,(R Z4031 u60 60)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2076 57),Z3321,(R Z4165 u60 60)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R Z1314 u28 28) u58 58),Z2387,Z3666⟩,⟨(R u12 Z516 12),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2720 21) 37),Z3881⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1935 101),(R u92 Z3096 92),Z4084⟩,⟨(R u21 Z1085 21),Z2154,Z3399,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1159 85),Z2250,Z3515⟩,⟨(R u79 Z331 79),(R u21 Z1449 21),(R u121 (R u114 Z2516 114) 121),Z3756⟩,⟨(R u79 (R u78 Z647 78) 79),Z1782,Z2803,Z3992⟩,⟨(R u27 Z945 27),(R Z2009 u111 111),(R Z3183 u58 58),(R Z4121 u60 60)⟩⟩,⟨⟨(R u1 Z45 1),(R u32 Z1199 32),Z2329,Z3570⟩,⟨(R u1 Z408 1),(R u32 Z1515 32),(R Z2620 u59 59),Z3810⟩,⟨(R u79 Z751 79),(R u36 Z1837 36),Z2859,Z4013⟩,⟨(R Z1014 u28 28),Z2051,(R u127 Z3293 127),Z4149⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1245 57),Z2366,Z3635⟩,⟨(R u12 Z475 12),(R u32 Z1608 32),(R u114 Z2675 114),Z3854⟩,⟨(R u32 Z797 32),(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57),Z4039⟩,⟨(R u85 Z1064 85),(R u121 Z2100 121),Z3326,(R u85 Z1064 85)⟩⟩,⟨⟨(R u12 Z158 12),(R u92 Z1325 92),Z2437,Z3707⟩,⟨(R u27 Z528 27),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2746 85) 101),Z3904⟩,⟨Z897,(R u101 Z1939 101),Z3105,Z4090⟩,⟨(R u85 Z1107 85),(R Z2168 u122 122),Z3433,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1169 85),(R (R Z2271 u76 76) u100 100),Z3522⟩,⟨(R u79 Z335 79),(R u85 Z1481 85),(R (R u114 Z2589 114) u122 122),Z3761⟩,⟨(R u78 Z702 78),Z1810,(R Z2832 u63 63),Z3998⟩,⟨Z959,Z2019,(R Z3206 u122 122),Z4127⟩⟩,⟨⟨(R u65 Z69 65),Z1205,Z2340,Z3577⟩,⟨(R u65 Z440 65),Z1533,Z2639,Z3825⟩,⟨(R u79 Z761 79),(R (R u36 Z1842 36) u44 44),(R Z2883 u64 64),Z4021⟩,⟨(R u92 Z1023 92),(R Z2058 u100 100),Z3301,Z4154⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1271 121),(R u78 Z2370 78),Z3653⟩,⟨Z495,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2682,Z3871⟩,⟨(R u78 Z818 78),(R u37 Z1908 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4044⟩,⟨(R u85 Z1069 85),Z2112,Z3333,(R u85 Z1069 85)⟩⟩,⟨⟨Z173,(R u27 Z1352 27),(R (R Z2461 u44 44) u64 64),Z3713⟩,⟨(R (R Z562 u76 76) u91 91),(R Z1737 u50 50),Z2773,Z3909⟩,⟨Z921,(R u37 Z1960 37),(R u127 (R u121 Z3132 121) 127),Z4095⟩,⟨(R u85 Z1112 85),Z2188,Z3439,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1182,Z2276,Z3546⟩,⟨Z378,(R u85 Z1493 85),Z2594,Z3769⟩,⟨(R u78 Z712 78),(R Z1815 u100 100),(R u127 Z2840 127),Z4004⟩,⟨(R Z983 u91 91),Z2026,(R u127 Z3239 127),Z4131⟩⟩,⟨⟨Z88,Z1220,(R Z2351 u14 14),Z3601⟩,⟨(R u65 Z449 65),(R u78 Z1545 78),(R Z2645 u123 123),Z3829⟩,⟨(R (R u79 Z773 79) u111 111),(R u101 Z1889 101),Z2899,Z4027⟩,⟨(R u92 Z1035 92),Z2064,(R Z3316 u96 96),Z4158⟩⟩,⟨⟨Z139,Z1305,(R u78 Z2374 78),Z3660⟩,⟨Z505,Z1659,Z2691,Z3876⟩,⟨(R u21 (R u1 Z847 1) 21),Z1931,(R u121 Z2942 121),Z4048⟩,⟨(R u21 Z1078 21),(R (R Z2140 u44 44) u58 58),Z3341,(R u21 Z1078 21)⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R u27 Z1365 27) u28 28) u59 59),Z2479,Z3719⟩,⟨(R (R u12 Z586 12) u28 28),(R u114 Z1758 114),(R u114 Z2791 114),Z3916⟩,⟨(R u114 Z927 114),(R u37 Z1972 37),(R u127 (R u121 Z3144 121) 127),Z4099⟩,⟨(R u21 Z1131 21),(R (R Z2195 u44 44) u59 59),Z3500,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1156 85),(R Z2220 u123 123),Z3510⟩,⟨(R u78 Z293 78),(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96),(R Z2486 u111 111),Z3746⟩,⟨Z618,(R u36 Z1773 36),(R u114 Z2796 114),Z3989⟩,⟨(R u27 Z941 27),(R u101 Z1996 101),(R (R Z3179 u58 58) u64 64),Z4118⟩⟩,⟨⟨(R u1 Z39 1),Z1195,(R u101 Z2311 101),Z3566⟩,⟨Z404,Z1507,(R Z2616 u59 59),Z3789⟩,⟨(R u78 Z721 78),(R u36 Z1828 36),Z2851,Z4010⟩,⟨(R Z1010 u28 28),Z2045,(R u127 (R (R Z3263 u111 111) u123 123) 127),(R Z4138 u60 60)⟩⟩,⟨⟨(R u1 Z103 1),Z1235,Z2361,Z3618⟩,⟨(R u12 Z463 12),(R u32 (R u27 Z1558 27) 32),(R u36 Z2657 36),Z3835⟩,⟨(R u32 (R u12 Z794 12) 32),(R u101 Z1895 101),Z2911,Z4032⟩,⟨(R u85 Z1060 85),(R u57 Z2080 57),Z3322,(R u85 Z1060 85)⟩⟩,⟨⟨(R u12 Z152 12),(R u92 Z1315 92),(R (R Z2406 u15 15) u63 63),Z3668⟩,⟨(R u27 (R u12 Z520 12) 27),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101),Z3899⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1936 101),(R u92 Z3097 92),Z4085⟩,⟨(R u85 Z1103 85),(R Z2164 u122 122),Z3410,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1166 85),Z2252,Z3517⟩,⟨Z332,(R u21 Z1452 21),(R u114 Z2579 114),Z3758⟩,⟨(R u79 (R u78 Z648 78) 79),Z1785,Z2806,Z3995⟩,⟨(R u27 Z953 27),Z2011,(R (R Z3184 u58 58) u64 64),Z4122⟩⟩,⟨⟨(R u65 Z64 65),(R u32 Z1200 32),Z2330,Z3572⟩,⟨Z429,Z1518,Z2626,Z3816⟩,⟨(R u79 Z753 79),(R (R u36 Z1839 36) u44 44),Z2875,Z4014⟩,⟨(R Z1015 u28 28),Z2052,(R u127 Z3295 127),Z4150⟩⟩,⟨⟨(R u65 Z117 65),(R u57 (R u27 Z1248 27) 57),Z2367,Z3639⟩,⟨(R Z484 u14 14),(R u32 Z1609 32),(R u114 Z2677 114),Z3861⟩,⟨(R u79 (R u78 Z805 78) 79),Z1905,(R u57 Z2926 57),Z4040⟩,⟨(R u85 Z1065 85),(R u121 Z2102 121),Z3327,(R u85 Z1065 85)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u92 Z1326 92),Z2439,Z3708⟩,⟨(R u27 Z532 27),Z1712,Z2753,Z3905⟩,⟨(R Z906 u50 50),(R u101 Z1941 101),(R u57 Z3111 57),Z4091⟩,⟨(R u85 Z1108 85),(R Z2169 u122 122),Z3434,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1170 85),(R (R Z2273 u76 76) u100 100),Z3524⟩,⟨(R u79 Z343 79),(R u85 Z1482 85),(R (R u114 Z2591 114) u122 122),Z3762⟩,⟨(R u78 Z706 78),Z1811,(R u127 Z2837 127),Z3999⟩,⟨Z969,(R u36 Z2022 36),(R Z3207 u122 122),Z4128⟩⟩,⟨⟨(R u65 Z70 65),Z1214,Z2341,Z3578⟩,⟨(R u65 Z441 65),(R u78 Z1536 78),(R Z2641 u123 123),Z3826⟩,⟨(R u79 Z762 79),(R (R u36 Z1843 36) u44 44),(R Z2884 u64 64),Z4023⟩,⟨(R u92 Z1026 92),(R Z2059 u100 100),Z3302,Z4155⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1280 121),(R u78 Z2371 78),Z3654⟩,⟨(R u78 Z502 78),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u114 Z2684 114),Z3873⟩,⟨Z830,(R u37 Z1910 37),(R u121 Z2939 121),Z4045⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2117,Z3337,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z179,(R u27 Z1358 27),Z2472,Z3715⟩,⟨(R u12 Z566 12),(R u114 Z1755 114),(R Z2776 u50 50),Z3911⟩,⟨(R u114 Z922 114),(R u37 Z1961 37),(R u121 Z3137 121),Z4096⟩,⟨Z1128,(R (R Z2191 u44 44) u59 59),Z3445,Z1128⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1187 32),(R u37 Z2278 37),Z3547⟩,⟨Z400,Z1496,Z2598,Z3774⟩,⟨(R u78 Z713 78),(R u36 Z1819 36),(R u127 Z2841 127),Z4006⟩,⟨(R Z986 u91 91),(R u36 Z2028 36),(R u127 (R (R Z3258 u111 111) u123 123) 127),Z4134⟩⟩,⟨⟨(R u1 Z91 1),Z1221,(R Z2353 u14 14),Z3614⟩,⟨(R u65 Z450 65),(R u78 Z1546 78),(R Z2646 u123 123),Z3830⟩,⟨(R (R u79 Z774 79) u111 111),(R u101 Z1890 101),Z2905,Z4028⟩,⟨Z1038,(R u57 Z2067 57),Z3317,Z4159⟩⟩,⟨⟨Z141,(R (R Z1310 u28 28) u58 58),(R u78 Z2375 78),Z3661⟩,⟨(R Z509 u76 76),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2710 21) 37),Z3877⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1932 101),(R u121 Z2943 121),Z4081⟩,⟨(R u21 Z1080 21),(R (R Z2141 u44 44) u58 58),Z3378,(R u21 Z1080 21)⟩⟩,⟨⟨Z285,(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z2482 u111 111),Z3721⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),(R Z1760 u100 100),(R u114 Z2792 114),Z3981⟩,⟨(R u114 Z928 114),(R u37 Z1973 37),(R u121 Z3150 121),Z4100⟩,⟨(R u21 Z1133 21),Z2198,Z3501,(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u85 Z1157 85),(R (R Z2221 u111 111) u123 123),Z3512⟩,⟨Z300,(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u96 96),Z2488,Z3749⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u36 Z1774 36),(R u114 Z2797 114),Z3990⟩,⟨Z943,(R u101 Z1997 101),(R (R Z3180 u58 58) u64 64),Z4119⟩⟩,⟨⟨(R u1 Z43 1),(R u32 Z1196 32),(R u101 Z2320 101),Z3568⟩,⟨Z405,(R u32 Z1511 32),(R Z2618 u59 59),Z3791⟩,⟨(R u78 Z722 78),(R u36 Z1831 36),(R u127 Z2852 127),(R Z4011 u60 60)⟩,⟨(R Z1011 u28 28),Z2046,(R u127 Z3291 127),Z4139⟩⟩,⟨⟨(R u1 Z104 1),(R u57 (R u27 Z1239 27) 57),(R u78 Z2362 78),Z3619⟩,⟨(R u12 Z473 12),(R u127 (R u79 Z1595 79) 127),(R u36 Z2666 36),Z3840⟩,⟨(R u12 Z795 12),(R u101 Z1896 101),(R u57 Z2923 57),Z4036⟩,⟨(R u85 Z1061 85),(R u121 Z2093 121),Z3323,(R u85 Z1061 85)⟩⟩,⟨⟨(R u12 Z155 12),(R u92 Z1316 92),(R (R Z2408 u15 15) u63 63),Z3670⟩,⟨(R u12 Z521 12),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101),Z3900⟩,⟨Z883,(R u101 Z1937 101),(R u92 Z3098 92),Z4086⟩,⟨(R u85 Z1104 85),(R Z2166 u122 122),Z3417,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1167 85),Z2255,Z3519⟩,⟨Z333,Z1470,(R u114 Z2586 114),Z3759⟩,⟨(R u78 Z650 78),Z1808,Z2812,Z3996⟩,⟨(R u27 Z954 27),(R u36 Z2016 36),Z3192,Z4124⟩⟩,⟨⟨(R u65 Z65 65),Z1201,Z2332,Z3574⟩,⟨(R u65 Z434 65),(R Z1525 u14 14),Z2630,Z3817⟩,⟨(R u79 Z755 79),(R (R u36 Z1840 36) u44 44),(R Z2880 u64 64),Z4017⟩,⟨(R u92 Z1017 92),Z2053,(R u127 Z3296 127),(R Z4151 u60 60)⟩⟩,⟨⟨(R u65 Z118 65),(R u57 (R u27 Z1251 27) 57),(R u78 Z2368 78),Z3641⟩,⟨(R u78 Z491 78),(R u32 Z1614 32),Z2678,Z3866⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 Z1906 37),(R u57 Z2927 57),Z4041⟩,⟨(R u85 Z1066 85),(R u121 Z2106 121),Z3328,(R u85 Z1066 85)⟩⟩,⟨⟨(R u36 Z160 36),(R u92 Z1328 92),(R (R Z2458 u44 44) u64 64),Z3710⟩,⟨(R u79 Z551 79),(R u36 Z1723 36),Z2767,Z3907⟩,⟨(R Z908 u50 50),Z1957,(R u57 Z3112 57),Z4092⟩,⟨(R u85 Z1109 85),Z2170,Z3436,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1171 85),(R (R Z2274 u76 76) u100 100),Z3525⟩,⟨Z353,(R u85 Z1484 85),(R (R u114 Z2592 114) u122 122),Z3763⟩,⟨(R u78 Z707 78),(R Z1813 u100 100),Z2838,Z4000⟩,⟨Z972,(R u36 Z2023 36),(R Z3209 u122 122),Z4129⟩⟩,⟨⟨(R u65 Z71 65),Z1215,Z2343,Z3579⟩,⟨(R u65 Z443 65),(R u78 Z1543 78),(R Z2642 u123 123),Z3827⟩,⟨(R u79 Z767 79),(R (R u36 Z1844 36) u44 44),(R Z2885 u64 64),Z4024⟩,⟨(R u92 Z1029 92),(R Z2062 u100 100),Z3304,(R Z4156 u60 60)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1282 u91 91),Z2372,Z3656⟩,⟨(R u78 Z503 78),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u114 Z2686 114),Z3874⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1911 37),(R u121 Z2940 121),Z4046⟩,⟨Z1076,Z2135,Z3339,Z1076⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2474,Z3716⟩,⟨(R u12 Z567 12),Z1756,(R Z2778 u50 50),Z3914⟩,⟨(R u114 Z924 114),(R u37 Z1969 37),(R u121 Z3138 121),(R Z4097 u60 60)⟩,⟨Z1129,(R (R Z2193 u44 44) u59 59),Z3488,Z1129⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1190 32),(R u37 Z2287 37),Z3550⟩,⟨Z401,Z1500,Z2604,Z3784⟩,⟨(R u78 Z718 78),(R u36 Z1821 36),Z2842,Z4007⟩,⟨(R Z988 u91 91),(R u36 Z2029 36),(R u127 (R Z3259 u123 123) 127),Z4135⟩⟩,⟨⟨(R u1 Z92 1),Z1224,(R Z2354 u14 14),Z3615⟩,⟨Z455,(R Z1548 u96 96),Z2647,Z3831⟩,⟨(R (R u79 Z775 79) u111 111),(R u101 Z1891 101),Z2907,Z4029⟩,⟨(R u21 Z1048 21),(R u57 Z2070 57),Z3318,(R Z4162 u60 60)⟩⟩,⟨⟨(R u12 Z146 12),(R (R Z1311 u28 28) u58 58),Z2376,Z3663⟩,⟨Z512,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2716 21) 37),Z3878⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1933 101),(R u121 Z2944 121),Z4082⟩,⟨(R u21 Z1081 21),(R (R Z2143 u44 44) u58 58),Z3385,(R u21 Z1081 21)⟩⟩,⟨⟨(R u78 Z287 78),(R (R u27 Z1367 27) u59 59),(R Z2483 u111 111),Z3722⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1765,Z2793,Z3982⟩,⟨(R u114 Z929 114),(R u101 Z1985 101),Z3158,Z4114⟩,⟨(R u21 Z1140 21),Z2211,Z3505,(R u21 Z1140 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1158 85),(R (R Z2222 u111 111) u123 123),Z3514⟩,⟨(R (R Z326 u5 5) u15 15),Z1447,(R Z2511 u50 50),Z3752⟩,⟨(R u79 (R u78 Z645 78) 79),(R u36 Z1775 36),(R u114 Z2798 114),Z3991⟩,⟨(R u27 Z944 27),(R u101 Z2000 101),(R (R Z3181 u58 58) u64 64),Z4120⟩⟩,⟨⟨(R u1 Z44 1),(R u32 Z1197 32),(R Z2325 u111 111),Z3569⟩,⟨Z406,(R u32 Z1513 32),(R Z2619 u59 59),Z3792⟩,⟨(R u78 Z723 78),(R u36 Z1834 36),Z2855,(R Z4012 u60 60)⟩,⟨(R Z1013 u28 28),Z2047,(R u127 Z3292 127),Z4148⟩⟩,⟨⟨Z113,(R u57 Z1242 57),(R u78 Z2365 78),Z3620⟩,⟨(R u12 Z474 12),(R u127 (R u79 Z1599 79) 127),(R u114 Z2674 114),Z3841⟩,⟨(R u32 (R u12 Z796 12) 32),(R u101 Z1898 101),(R u57 Z2924 57),Z4037⟩,⟨(R u85 Z1062 85),(R u121 Z2096 121),Z3325,(R u85 Z1062 85)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u92 Z1317 92),Z2435,Z3675⟩,⟨(R u27 (R u12 Z522 12) 27),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2745 85) 101),Z3901⟩,⟨Z894,(R u101 Z1938 101),(R (R Z3099 u122 122) u123 123),Z4089⟩,⟨(R u85 Z1106 85),(R Z2167 u122 122),Z3432,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1168 85),Z2261,Z3521⟩,⟨(R u79 Z334 79),(R u85 Z1475 85),(R (R u114 Z2588 114) u122 122),Z3760⟩,⟨(R u78 Z698 78),Z1809,Z2813,Z3997⟩,⟨(R u27 Z956 27),(R u36 Z2017 36),(R Z3205 u122 122),Z4126⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1202 32),Z2335,Z3575⟩,⟨(R u65 Z437 65),(R u78 Z1532 78),Z2636,Z3823⟩,⟨(R u79 Z756 79),(R u36 Z1841 36),(R Z2881 u64 64),Z4020⟩,⟨(R u92 Z1020 92),Z2057,(R u127 Z3298 127),Z4152⟩⟩,⟨⟨(R u65 Z125 65),(R u121 Z1268 121),Z2369,Z3652⟩,⟨(R u78 Z492 78),(R u32 (R Z1627 u28 28) 32),Z2680,Z3868⟩,⟨(R u79 Z812 79),(R u37 Z1907 37),(R u57 Z2928 57),Z4043⟩,⟨(R u85 Z1068 85),(R u121 Z2109 121),Z3331,(R u85 Z1068 85)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R Z1339 u122 122),(R (R Z2460 u44 44) u64 64),Z3712⟩,⟨(R u79 Z556 79),(R u36 Z1727 36),Z2768,Z3908⟩,⟨Z920,Z1958,(R Z3129 u63 63),Z4093⟩,⟨(R u85 Z1111 85),Z2181,Z3437,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1180,(R (R Z2275 u76 76) u100 100),Z3545⟩,⟨Z372,(R u85 Z1490 85),(R (R u114 Z2593 114) u122 122),Z3764⟩,⟨(R u78 Z709 78),(R Z1814 u100 100),Z2839,Z4003⟩,⟨Z981,Z2025,(R Z3210 u122 122),(R Z4130 u60 60)⟩⟩,⟨⟨Z87,Z1218,Z2346,Z3589⟩,⟨(R u65 Z446 65),Z1544,(R Z2644 u123 123),Z3828⟩,⟨(R (R u79 Z772 79) u111 111),(R u37 (R Z1888 u5 5) 37),Z2887,Z4025⟩,⟨(R u92 Z1033 92),(R Z2063 u100 100),Z3307,(R Z4157 u60 60)⟩⟩,⟨⟨(R u65 Z130 65),Z1288,(R u78 Z2373 78),Z3658⟩,⟨(R u78 Z504 78),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u114 Z2688 114),Z3875⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1913 37),(R u121 Z2941 121),(R Z4047 u60 60)⟩,⟨(R u21 Z1077 21),(R (R Z2138 u44 44) u58 58),Z3340,(R u21 Z1077 21)⟩⟩,⟨⟨(R (R Z268 u5 5) u14 14),(R (R (R u27 Z1364 27) u28 28) u59 59),Z2475,Z3718⟩,⟨(R u12 Z576 12),(R u114 Z1757 114),(R u114 Z2790 114),(R Z3915 u60 60)⟩,⟨(R u114 Z925 114),(R u37 Z1970 37),(R u127 (R u121 Z3143 121) 127),(R Z4098 u60 60)⟩,⟨(R u21 Z1130 21),(R (R Z2194 u44 44) u59 59),Z3495,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1191 32),(R u37 Z2290 37),Z3563⟩,⟨Z402,(R u32 Z1501 32),Z2613,Z3786⟩,⟨(R u78 Z719 78),(R u36 Z1822 36),(R u127 Z2849 127),Z4008⟩,⟨Z989,(R u36 Z2030 36),(R u127 (R (R Z3260 u111 111) u123 123) 127),Z4136⟩⟩,⟨⟨(R u1 Z100 1),Z1227,Z2358,Z3616⟩,⟨Z459,Z1553,(R u36 Z2653 36),Z3832⟩,⟨(R (R u79 Z776 79) u111 111),(R u101 Z1892 101),Z2908,Z4030⟩,⟨(R u21 Z1052 21),(R u57 Z2074 57),Z3319,Z4163⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1312 u28 28) u58 58),Z2383,Z3665⟩,⟨(R u27 (R u12 Z515 12) 27),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2719 21) 37),Z3879⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1934 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4083⟩,⟨(R u21 Z1083 21),Z2145,Z3395,(R u21 Z1083 21)⟩⟩,⟨⟨(R u78 Z288 78),(R u92 Z1435 92),(R Z2484 u111 111),Z3724⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R u36 Z1770 36),Z2794,Z3983⟩,⟨Z930,(R u101 Z1987 101),Z3167,Z4115⟩,⟨(R u21 Z1142 21),(R (R Z2217 u111 111) u123 123),Z3508,(R u21 Z1142 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
