import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2737644 : Store4 := (node (node (node (node (node (lf 57349) (lf 32988906012708) (lf 1941739) (lf 15301656676)) (node (lf 110510650499205) (lf 11953940561512599404548) (lf 140754468831420) (lf 110510650499205)) (node (lf 101715631349911) (lf 6375989319) (lf 3244369) (lf 101715631349911)) (node (lf 3288637449) (lf 8389402717) (lf 876579) (lf 3288637449))) (node (node (lf 1409359877) (lf 4228341787) (lf 8855504637150434525356) (lf 1925246)) (node (lf 97316511015049) (lf 98531217785703672605851654) (lf 3227907) (lf 97316511015049)) (node (lf 14966595727) (lf 62128917192781) (lf 3252619) (lf 14966595727)) (node (lf 1417261) (lf 69825364451415) (lf 12080472116) (lf 1417261))) (node (node (lf 1105927) (lf 68723570810925) (lf 62129856946225) (lf 1105927)) (node (lf 1220629) (lf 630851) (lf 3227943) (lf 1220629)) (node (lf 6509830161) (lf 132506252353741) (lf 138548129792016) (lf 6509830161)) (node (lf 15906349229) (lf 1013431976714698912) (lf 1597547) (lf 15906349229))) (node (node (lf 7305658333200028598407) (lf 4094042145) (lf 811059) (lf 7305658333200028598407)) (node (lf 47830433718279) (lf 7315529805) (lf 3195205) (lf 47830433718279)) (node (lf 6778298373) (lf 51682885648454) (lf 10201579544) (lf 6778298373)) (node (lf 3288702993) (lf 129757741613220) (lf 13422805064) (lf 3288702993)))) (node (node (node (lf 548883) (lf 103366442524836) (lf 62129722662989) (lf 138553766936676)) (node (lf 112711552868493) (lf 125907571875973) (lf 69826438225983) (lf 112711552868493)) (node (lf 828746454143238280) (lf 7449731087) (lf 3277149) (lf 828746454143238280)) (node (lf 3221520392) (lf 139103322218715) (lf 16107462768) (lf 3221520392))) (node (node (lf 4630683653) (lf 1548349) (lf 62129856897103) (lf 4630683653)) (node (lf 7674638247921714299016) (lf 44535120453641) (lf 3326211) (lf 7674638247921714299016)) (node (lf 999903581619536014) (lf 62128917192721) (lf 9663963152) (lf 999903581619536014)) (node (lf 4094009381) (lf 15101321435) (lf 12080627764) (lf 4094009381))) (node (node (lf 2617368583) (lf 139100905971885) (lf 62129655382064) (lf 2617368583)) (node (lf 3556974613) (lf 1679555) (lf 3162411) (lf 3556974613)) (node (lf 123705863905425) (lf 132505178546321) (lf 98966247473176) (lf 123705863905425)) (node (lf 4228259887) (lf 1153045214430625952) (lf 16912449603) (lf 4228259887))) (node (node (lf 4899020807) (lf 4026925088) (lf 8389615707) (lf 4899020807)) (node (lf 10268893331) (lf 7315628109) (lf 3162439) (lf 10268893331)) (node (lf 125906229502117) (lf 6376104027) (lf 1335363) (lf 125906229502117)) (node (lf 925745) (lf 60480052543526) (lf 876630) (lf 925745)))) (node (node (node (lf 1335429) (lf 846777897163456660) (lf 68726792429645) (lf 16107044966)) (node (lf 13892722831) (lf 1630279) (lf 69826371108926) (lf 13892722831)) (node (lf 119859250946194) (lf 16040714439) (lf 3195245) (lf 119859250946194)) (node (lf 1433773) (lf 16980353229) (lf 1335422) (lf 1433773))) (node (node (lf 11074084997) (lf 68723570860085) (lf 69826438291535) (lf 11074084997)) (node (lf 1204243) (lf 43985364615176) (lf 3326221) (lf 1204243)) (node (lf 270361) (lf 123709085573321) (lf 13087408144) (lf 270361)) (node (lf 11879686309) (lf 53332690051153) (lf 1597526) (lf 11879686309))) (node (node (lf 10134560903) (lf 8523341883) (lf 9445818464107210014928) (lf 10134560903)) (node (lf 12147925139) (lf 1794255) (lf 3309867) (lf 12147925139)) (node (lf 811043) (lf 6107619411) (lf 10201251864) (lf 811043)) (node (lf 7449600047) (lf 59380406698052) (lf 13422477384) (lf 7449600047))) (node (node (lf 1677860873) (lf 680003) (lf 2072701) (lf 1677860873)) (node (lf 1237139) (lf 13758931085) (lf 3162443) (lf 1237139)) (node (lf 1368103) (lf 14967087323) (lf 704547) (lf 1368103)) (node (lf 97318457409680) (lf 16108036324) (lf 1032278) (lf 97318457409680)))) (node (node (node (lf 1597575) (lf 12416622745) (lf 110016824868412175078228012) (lf 16108052592)) (node (lf 1187857) (lf 56629748359175) (lf 17248944352) (lf 1187857)) (node (lf 6241624077) (lf 62127843434569) (lf 3244399) (lf 6241624077)) (node (lf 1925295) (lf 69825498701915) (lf 12080300084) (lf 1925295))) (node (node (lf 13221601413) (lf 8389107765) (lf 110621361574202983892762670) (lf 13221601413)) (node (lf 3025491222364862709779) (lf 1044945627757707400) (lf 3277083) (lf 3025491222364862709779)) (node (lf 794657) (lf 123709085573265) (lf 125353990062096) (lf 794657)) (node (lf 12684992677) (lf 53332622835744) (lf 15302418532) (lf 12684992677))) (node (node (lf 13355835527) (lf 1564847) (lf 1007715) (lf 13355835527)) (node (lf 12147925125) (lf 1053962173398220994) (lf 3211583) (lf 12147925125)) (node (lf 3557138469) (lf 1605780) (lf 10201423896) (lf 3557138469)) (node (lf 1450033) (lf 128108474179749) (lf 13422649416) (lf 1450033))) (node (node (lf 84122371432583) (lf 1613893) (lf 68727664771132) (lf 84122371432583)) (node (lf 17593863946260) (lf 1695823) (lf 3293515) (lf 17593863946260)) (node (lf 95668720124038) (lf 6510321755) (lf 15301640227) (lf 95668720124038)) (node (lf 3959840787) (lf 893035) (lf 15772418144) (lf 3959840787))))) (node (node (node (node (lf 286725) (lf 32988906012692) (lf 1958123) (lf 15301697636)) (node (lf 110511187370117) (lf 13758963909) (lf 140754468700348) (lf 110511187370117)) (node (lf 6789122479188201341064) (lf 7449731143) (lf 3260753) (lf 6789122479188201341064)) (node (lf 3221536804) (lf 8389369933) (lf 1335403) (lf 3221536804))) (node (node (lf 2483101701) (lf 12819341499) (lf 9298240007368015970476) (lf 138554572243056)) (node (lf 97317584773257) (lf 113812943986823) (lf 3252619) (lf 97317584773257)) (node (lf 855771900466610318) (lf 62128917192777) (lf 3187075) (lf 855771900466610318)) (node (lf 3288703013) (lf 69825364418639) (lf 15772057652) (lf 3288703013))) (node (node (lf 1543577607) (lf 8389107765) (lf 62129789829200) (lf 1543577607)) (node (lf 1677893651) (lf 745551) (lf 3260711) (lf 1677893651)) (node (lf 10805780625) (lf 123709085556881) (lf 9664708624) (lf 10805780625)) (node (lf 15906218125) (lf 1153045214564941984) (lf 1925315) (lf 15906218125))) (node (node (lf 1122313) (lf 4161241136) (lf 679987) (lf 1122313)) (node (lf 1252013892092182534) (lf 5436448781) (lf 3227973) (lf 1252013892092182534)) (node (lf 55528894341157) (lf 51682885648406) (lf 12080021539) (lf 55528894341157)) (node (lf 3288702993) (lf 1062977070777794724) (lf 15033172054) (lf 3288702993)))) (node (node (node (lf 9518817198302440767492) (lf 103366442524820) (lf 62129722662957) (lf 15301853284)) (node (lf 112161729912964) (lf 15369609413) (lf 69827176546398) (lf 112161729912964)) (node (lf 828750302635278472) (lf 4058707078566841466894) (lf 3211615) (lf 828750302635278472)) (node (lf 368675) (lf 16980353243) (lf 16912449571) (lf 368675))) (node (node (lf 4630814725) (lf 4094124085) (lf 62129856897071) (lf 4630814725)) (node (lf 7674638256168252850316) (lf 43985364631620) (lf 3350935) (lf 7674638256168252850316)) (node (lf 999903581216882830) (lf 101553310987325458780586000) (lf 10939924496) (lf 999903581216882830)) (node (lf 7315234853) (lf 15101321423) (lf 13422362691) (lf 7315234853))) (node (node (lf 2617434119) (lf 103916332548268) (lf 141303419314385) (lf 2617434119)) (node (lf 3556941829) (lf 1794253) (lf 3195179) (lf 3556941829)) (node (lf 303139) (lf 132506252353681) (lf 10201096216) (lf 303139)) (node (lf 7449485359) (lf 6913040483) (lf 16913031292) (lf 7449485359))) (node (node (lf 1677795333) (lf 1597507) (lf 8389615675) (lf 1677795333)) (node (lf 10268893319) (lf 6241755149) (lf 3211591) (lf 10268893319)) (node (lf 125906229436549) (lf 6241869907) (lf 1597603) (lf 125906229436549)) (node (lf 7583703057) (lf 56631426072614) (lf 1925206) (lf 7583703057)))) (node (node (node (lf 1597573) (lf 12819308711) (lf 68726792429613) (lf 16912449638)) (node (lf 13892706439) (lf 47834058006599) (lf 141304224686305) (lf 13892706439)) (node (lf 6241394709) (lf 16040714383) (lf 3309933) (lf 6241394709)) (node (lf 1417379) (lf 1135030266232520908) (lf 12080144436) (lf 1417379))) (node (node (lf 13221568645) (lf 8389107771) (lf 69826438291503) (lf 13221568645)) (node (lf 1543675923) (lf 1044949476249747652) (lf 3211543) (lf 1543675923)) (node (lf 6509830169) (lf 132505178595529) (lf 109960827043856) (lf 6509830169)) (node (lf 12685025453) (lf 53332555735073) (lf 15033172035) (lf 12685025453))) (node (node (lf 11208302727) (lf 8523341871) (lf 8892402629997261095088) (lf 11208302727)) (node (lf 99516071190661) (lf 1925327) (lf 3326251) (lf 99516071190661)) (node (lf 1351843) (lf 5839151123) (lf 123155503644696) (lf 1351843)) (node (lf 11879702695) (lf 59380406698020) (lf 123158724870216) (lf 11879702695))) (node (node (lf 4899086345) (lf 811075) (lf 68727731888189) (lf 4899086345)) (node (lf 1237127) (lf 15906611405) (lf 3195211) (lf 1237127)) (node (lf 6912598055) (lf 14832853147) (lf 1335382) (lf 6912598055)) (node (lf 131953275027628) (lf 15638233288) (lf 125359358771296) (lf 131953275027628)))) (node (node (node (lf 1335443) (lf 1531963) (lf 139104396091621) (lf 16912449643)) (node (lf 44532435656713) (lf 56630687948871) (lf 3162371) (lf 44532435656713)) (node (lf 270233571573268492) (lf 62128917192783) (lf 3285391) (lf 270233571573268492)) (node (lf 1532067) (lf 53332690001999) (lf 123157382692916) (lf 1532067))) (node (node (lf 11074183301) (lf 499757) (lf 132507191861423) (lf 11074183301)) (node (lf 10134659219) (lf 1044949476249747592) (lf 3178789) (lf 10134659219)) (node (lf 2214797329) (lf 132505178595473) (lf 9664512016) (lf 2214797329)) (node (lf 11611185293) (lf 53332488618016) (lf 835651) (lf 11611185293))) (node (node (lf 11208417415) (lf 4228358193) (lf 1007699) (lf 11208417415)) (node (lf 810731505810817156) (lf 1679437) (lf 3277119) (lf 810731505810817156)) (node (lf 6778363941) (lf 14765555860) (lf 15771828248) (lf 6778363941)) (node (lf 401455) (lf 129757943210180) (lf 15772221512) (lf 401455))) (node (node (lf 110510650499207) (lf 55530505183301) (lf 68726725247036) (lf 110510650499207)) (node (lf 13745371906056) (lf 5436465223) (lf 3342667) (lf 13745371906056)) (node (lf 3288653861) (lf 8389369947) (lf 15302156388) (lf 3288653861)) (node (lf 11289668610479358230546) (lf 909419) (lf 131956428636256) (lf 11289668610479358230546))))) (node (node (node (node (lf 155655) (lf 29140413874196) (lf 1941613) (lf 15772450916)) (node (lf 110511187435657) (lf 15369576645) (lf 139104060407996) (lf 110511187435657)) (node (lf 720660063086346376) (lf 5302181903) (lf 3293521) (lf 720660063086346376)) (node (lf 2550431752) (lf 12839492374438441861196) (lf 1925283) (lf 2550431752))) (node (node (lf 1409392645) (lf 12685107355) (lf 1957999) (lf 16107159664)) (node (lf 6493974569610265067656) (lf 113263053914246) (lf 3260675) (lf 6493974569610265067656)) (node (lf 999887088542466190) (lf 53331750363153) (lf 3219847) (lf 999887088542466190)) (node (lf 4094042157) (lf 12913153249393756520526) (lf 131953475846196) (lf 4094042157))) (node (node (lf 2617319431) (lf 8389107757) (lf 62129789829168) (lf 2617319431)) (node (lf 3556941843) (lf 12175328519692063703106) (lf 3309863) (lf 3556941843)) (node (lf 15100813465) (lf 132506252353737) (lf 10200834072) (lf 15100813465)) (node (lf 1433647) (lf 9445746397716005126304) (lf 16107044931) (lf 1433647))) (node (node (lf 1677795335) (lf 4161241120) (lf 67076786634802) (lf 1677795335)) (node (lf 1252047976952643590) (lf 6241755205) (lf 3293509) (lf 1252047976952643590)) (node (lf 55528894275589) (lf 47834259308566) (lf 12080930868) (lf 55528894275589)) (node (lf 7583703085) (lf 61029808136231) (lf 15301640278) (lf 7583703085)))) (node (node (node (lf 1106053) (lf 101167217803412) (lf 68727060930637) (lf 876646)) (node (lf 9731956871) (lf 15369543813) (lf 69827176546366) (lf 9731956871)) (node (lf 828750302635262088) (lf 14966989007) (lf 3318163) (lf 828750302635262088)) (node (lf 483373) (lf 15101305037) (lf 16912769148) (lf 483373))) (node (node (lf 9463472261) (lf 499771) (lf 69826572574799) (lf 9463472261)) (node (lf 7674638256168252850312) (lf 40136872591368) (lf 3178761) (lf 7674638256168252850312)) (node (lf 1318945) (lf 101553901283135817486237712) (lf 98965710602256) (lf 1318945)) (node (lf 7315365933) (lf 123160269373646) (lf 13423370312) (lf 7315365933))) (node (node (lf 4764917767) (lf 138551150198956) (lf 141303419314353) (lf 4764917767)) (node (lf 99516071190675) (lf 1925325) (lf 3244331) (lf 99516071190675)) (node (lf 319523) (lf 8855378520966094717072) (lf 13087473688) (lf 319523)) (node (lf 4228243495) (lf 1876069) (lf 1032259) (lf 4228243495))) (node (node (lf 40133852209157) (lf 565315) (lf 8523833435) (lf 40133852209157)) (node (lf 1253527) (lf 14832771277) (lf 3293511) (lf 1253527)) (node (lf 810742502000967812) (lf 8255152219) (lf 13422362659) (lf 810742502000967812)) (node (lf 132503030849681) (lf 60480052314150) (lf 16107044950) (lf 132503030849681)))) (node (node (node (lf 1204359) (lf 1564857) (lf 110016382146554406048989228) (lf 1032294)) (node (lf 13892968591) (lf 56630687899719) (lf 17249042672) (lf 13892968591)) (node (lf 6241624097) (lf 1712209) (lf 3342701) (lf 6241624097)) (node (lf 1925293) (lf 1826911) (lf 13087703092) (lf 1925293))) (node (node (lf 10000375941) (lf 4094074925) (lf 110620845065368920025317422) (lf 10000375941)) (node (lf 3422724115) (lf 936859236700815496) (lf 3277079) (lf 3422724115)) (node (lf 270353) (lf 114912858284177) (lf 9664380944) (lf 270353)) (node (lf 11879686285) (lf 53332622934096) (lf 15033983072) (lf 11879686285))) (node (node (lf 13355786375) (lf 1432213954964701230) (lf 9445818464107209818288) (lf 13355786375)) (node (lf 10268876933) (lf 1794243) (lf 3227955) (lf 10268876933)) (node (lf 1368227) (lf 1802436) (lf 125354526933016) (lf 1368227)) (node (lf 11745419407) (lf 55531914428452) (lf 125357748158536) (lf 11745419407))) (node (node (lf 4899151881) (lf 1614019) (lf 68727664902236) (lf 4899151881)) (node (lf 1253401) (lf 14832738445) (lf 3244363) (lf 1253401)) (node (lf 6912532487) (lf 1810525) (lf 15033172003) (lf 6912532487)) (node (lf 3959857203) (lf 16108036296) (lf 15033221216) (lf 3959857203)))) (node (node (node (lf 1597587) (lf 4228358203) (lf 139104127590605) (lf 16913358972)) (node (lf 2951695242168969052168) (lf 56630687883271) (lf 3187075) (lf 2951695242168969052168)) (node (lf 414348759649124364) (lf 53331750395977) (lf 3309935) (lf 414348759649124364)) (node (lf 1925307) (lf 69825498701911) (lf 125356405981236) (lf 1925307))) (node (node (lf 13221666949) (lf 8389107757) (lf 1974385) (lf 13221666949)) (node (lf 10403094675) (lf 1044949476249731208) (lf 3309861) (lf 10403094675)) (node (lf 53328528744465) (lf 123709085556937) (lf 15771762704) (lf 53328528744465)) (node (lf 15906218149) (lf 123710025212113) (lf 1597542) (lf 15906218149))) (node (node (lf 13355901063) (lf 4228358177) (lf 1007667) (lf 13355901063)) (node (lf 1237015) (lf 5436448837) (lf 3350935) (lf 1237015)) (node (lf 3557072901) (lf 14765555860) (lf 131951596797976) (lf 3557072901)) (node (lf 7583703087) (lf 129757943210148) (lf 131954818023496) (lf 7583703087))) (node (node (lf 110511187370119) (lf 55530236715013) (lf 141304224522429) (lf 110511187370119)) (node (lf 17593863946248) (lf 6376005711) (lf 3178833) (lf 17593863946248)) (node (lf 2617548809) (lf 68725987057741) (lf 835619) (lf 2617548809)) (node (lf 1482805) (lf 876643) (lf 138553498501216) (lf 1482805))))) (node (node (node (node (lf 286727) (lf 32988905898004) (lf 68727060930661) (lf 131956697071716)) (node (lf 9887797121270329483268) (lf 13490495621) (lf 1153060608667254972) (lf 9887797121270329483268)) (node (lf 828750302635278484) (lf 7449862223) (lf 3342673) (lf 828750302635278484)) (node (lf 3221536776) (lf 15101305051) (lf 16107044899) (lf 3221536776))) (node (node (lf 2483200005) (lf 12819325083) (lf 69826572574823) (lf 16912466044)) (node (lf 7674566190327676371080) (lf 1646665) (lf 3293443) (lf 7674566190327676371080)) (node (lf 999903581619568790) (lf 62127843385361) (lf 83572547584016) (lf 999903581619568790)) (node (lf 7315267629) (lf 12913288357932669026382) (lf 138550545711156) (lf 7315267629))) (node (node (lf 4764803079) (lf 139100906021045) (lf 62129789599792) (lf 4764803079)) (node (lf 1677893637) (lf 1695949) (lf 3326247) (lf 1677893637)) (node (lf 15100813457) (lf 123709085524113) (lf 10939990040) (lf 15100813457)) (node (lf 3288719399) (lf 1153045214564843680) (lf 16107724912) (lf 3288719399))) (node (node (lf 40133852209159) (lf 4161142816) (lf 8523849851) (lf 40133852209159)) (node (lf 10268893331) (lf 7315497029) (lf 3342661) (lf 10268893331)) (node (lf 88255274414894044026257412) (lf 51682885550102) (lf 548899) (lf 88255274414894044026257412)) (node (lf 401425) (lf 60480052543558) (lf 835670) (lf 401425)))) (node (node (node (lf 1204357) (lf 103366241058964) (lf 68727060930605) (lf 1925222)) (node (lf 11745239183) (lf 8412634141899923931268) (lf 69827176415294) (lf 11745239183)) (node (lf 1270064576834265106) (lf 16040730831) (lf 3178861) (lf 1270064576834265106)) (node (lf 10994736881380318609442) (lf 16980386013) (lf 1032227) (lf 10994736881380318609442))) (node (node (lf 10000343173) (lf 8389107771) (lf 69826572574767) (lf 10000343173)) (node (lf 7674638256168252833928) (lf 43985364631560) (lf 3244301) (lf 7674638256168252833928)) (node (lf 2214797329) (lf 101553901350691461298487312) (lf 9664225296) (lf 2214797329)) (node (lf 7315234829) (lf 1843297) (lf 704579) (lf 7315234829))) (node (node (lf 4765048839) (lf 1564735) (lf 132506789224625) (lf 4765048839)) (node (lf 10268876947) (lf 1695939) (lf 3260715) (lf 10268876947)) (node (lf 417827) (lf 8855446076609906966672) (lf 109961363914776) (lf 417827)) (node (lf 7449468967) (lf 59930162274341) (lf 1597566) (lf 7449468967))) (node (node (lf 4899020805) (lf 581699) (lf 8523833403) (lf 4899020805)) (node (lf 10268893319) (lf 15906513101) (lf 3342663) (lf 10268893319)) (node (lf 1026915284114751620) (lf 6376087579) (lf 13423108168) (lf 1026915284114751620)) (node (lf 132503030833297) (lf 132506789388489) (lf 16912449622) (lf 132503030833297)))) (node (node (node (lf 1335431) (lf 104465954029718) (lf 110016824881924623630434348) (lf 16107044971)) (node (lf 927837190414786694) (lf 47833655336967) (lf 17249042656) (lf 927837190414786694)) (node (lf 4093812749) (lf 53331750412361) (lf 3211631) (lf 4093812749)) (node (lf 1532079) (lf 53332690034775) (lf 109963242962996) (lf 1532079))) (node (node (lf 11074117765) (lf 499765) (lf 110621361578709332567638062) (lf 11074117765)) (node (lf 1812127763) (lf 8560226109437932765320) (lf 3326231) (lf 1812127763)) (node (lf 6509830161) (lf 132506252353743) (lf 123154966773776) (lf 6509830161)) (node (lf 15906250925) (lf 53332622934048) (lf 15301640259) (lf 15906250925))) (node (node (lf 11208351879) (lf 1564859) (lf 9445818464106941382832) (lf 11208351879)) (node (lf 12147957909) (lf 1925339) (lf 3277107) (lf 12147957909)) (node (lf 1351717) (lf 1802388) (lf 10201382936) (lf 1351717)) (node (lf 16040452263) (lf 59380406452260) (lf 13422608456) (lf 16040452263))) (node (node (lf 79791760533807327459983364) (lf 1630403) (lf 68727664902204) (lf 79791760533807327459983364)) (node (lf 13745439023113) (lf 8707854109071898083468) (lf 3260747) (lf 13745439023113)) (node (lf 10847144907794593103878) (lf 68725987057755) (lf 15033720928) (lf 10847144907794593103878)) (node (lf 3557187603) (lf 1925227) (lf 15033262176) (lf 3557187603)))) (node (node (node (lf 873787397950718084) (lf 4228341811) (lf 139104127590573) (lf 1032299)) (node (lf 2951695242168969035784) (lf 98530627489893313900199942) (lf 3195139) (lf 2951695242168969035784)) (node (lf 414364152811913228) (lf 62127843418185) (lf 3342703) (lf 414364152811913228)) (node (lf 1053944579064430754) (lf 69825498701903) (lf 12080431156) (lf 1053944579064430754))) (node (node (lf 13221798021) (lf 1024061) (lf 62129856946257) (lf 13221798021)) (node (lf 84672462880915) (lf 647245) (lf 3211559) (lf 84672462880915)) (node (lf 6509830169) (lf 132505178579145) (lf 131951059927056) (lf 6509830169)) (node (lf 12684992653) (lf 1153045214564942032) (lf 1925187) (lf 12684992653))) (node (node (lf 13356032135) (lf 4228259873) (lf 811091) (lf 13356032135)) (node (lf 47830433718291) (lf 6241787981) (lf 3178821) (lf 47830433718291)) (node (lf 6778429477) (lf 52232641372183) (lf 138548666662936) (lf 6778429477)) (node (lf 401453) (lf 127558718357668) (lf 138551887888456) (lf 401453))) (node (node (lf 84122371432581) (lf 11953832472922519257092) (lf 140754468831452) (lf 84122371432581)) (node (lf 17593863929864) (lf 7449747535) (lf 3211601) (lf 17593863929864)) (node (lf 3288653833) (lf 6510321741) (lf 1335398) (lf 3288653833)) (node (lf 33538661720085) (lf 1007723) (lf 15033417824) (lf 33538661720085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd82314c29506c1 0x123a315c29b0736 0x116c247462d88ce 0x18c614a83668c5f) (w 0xa3a319c4270919 0xd541ab841b007a 0xea416c403d88fe 0x118c1b146358756)) (q (w 0x39c075801e8c6f 0x36414383588c73 0x8dc064820281b3 0x146c261463b88c6) (w 0x18f60a2810a8987 0xd5a31fc3cb07cd 0x1494279464181ae 0x191622d848a8c87))) (q (q (w 0xa0c1aa464786c2 0x12ce25980e28c93 0x121a325c3450791 0x35c2d4464d8836) (w 0x134428684f88c9f 0x82a328c18f058a 0xc24323465381a2 0x12ac2694305860a)) (q (w 0x11841ea4309831e 0x12de25584b689a7 0x123a323c405090d 0x13440c7465588da) (w 0x15cc2d8863889a3 0x18e62e786388caf 0x11e232cc2370405 0x57c103465b8486)))) (q (q (q (w 0x11ea32fc2370cbb 0x2140824661880e 0xc5403182bc8cc7 0x199e23384788ccb) (w 0xf7a334c15f0401 0x117423c466b850a 0x19be1ce83608cdb 0xd52338c3230771)) (q (w 0x8fc134467386ea 0x19de11b82688ceb 0x128233cc0730a4d 0x19ee00584cd0a42) (w 0x60a124c249033d 0xdd41ad467d82be 0x91e12382488cff 0x11da124c3810775))) (q (q (w 0x44409546818472 0x1a0e0f484488257 0x12a2342c15f07a9 0xc8c1dd44a98956) (w 0x1a1e03a82ae8957 0xeea344c40f08ed 0x1284005468b862a 0xc5422b44a18946)) (q (w 0x128e03880fc88af 0x147a346c0750559 0xb9c23a468f8612 0x19ee33d818e8d23) (w 0xf42266c4cd031d 0x13d4162469388b2 0x1a560f4867c89eb 0x123a0dcc1b90415))))) (q (q (q (q (w 0x126c005469788ba 0x4cc1db449b893a 0x10d4128868e893b 0x1a3e245848f03a2) (w 0x61234cc06d01fd 0x7ac134469b82be 0x1a7e33682028d3b 0x19b406482390405)) (q (w 0x9a2350c2390702 0x1d407f46a383d2 0x1a9e22e82028d4b 0x11da05ec0bd0249) (w 0x9a2354c40f0482 0x3741b246ab83ce 0xb14321850a8d5b 0x25e0ea80968c87))) (q (q (w 0xd720eac075030d 0x4c413446af84f2 0xf4a359c23f0d63 0x1ade10286b588c2) (w 0x1ae61b2845f07cd 0x122a35dc08f0159 0x1c429946bd884e 0xf2c1f4453380ea)) (q (w 0x138629284e08d7f 0x10cc32846c189fe 0x117c1f546c38862 0x1b1e21383e88d8b) (w 0x34c08680310419 0x1b2e21283ec8d93 0x832366c45907cd 0xcf41e446cf81ae)))) (q (q (q (w 0x1b4e233848a8da3 0x18d62ca85a30c69 0xd6236ac40708ed 0x35c10546d78066) (w 0xf5236dc2290db3 0xc410846dd84f2 0x106c240402f805e 0x1b7e06b83588423)) (q (w 0x2a370c4270da5 0x119c23a44a98952 0x1b960cb824c8dc7 0x11120dcc1b90419) (w 0x79c29f46e7884e 0xf2c1f5453f83d2 0x5ba375c2950dd3 0x1bb61068359050a))) (q (q (w 0xd5a377c42707d9 0x3b408346f1871e 0x1bd6233848c8de7 0x177a37bc23f0c25) (w 0xe3c32046f9847e 0x1bf6200847e8df7 0x1bfe01b81bb02dd 0x1bfa04bc057012d)) (q (w 0x9dc15246ff82a6 0xa3e13a828e854b 0x10820aac15502f1 0x100421141798802) (w 0x5be0a9816e8843 0x10620b6c15302d9 0xfe420b441987f2 0x10561fc8414882f)))))) (q (q (q (q (q (w 0x7ea0bbc14d02ed 0x9b414041fb829e 0xa7e137829e8503 0x10da150c26f0541) (w 0x9b413f442387f6 0x10de1fd843884ff 0x59a21ac3fb0869 0x164431c41678296)) (q (w 0xf616a803c8873 0x1b0a182c3a30609 0x129c005463987f6 0x127e24f800a894f) (w 0x63a005c4a50015 0x132c0c744a58992 0x63e267818e8993 0x7ea265c4d503f5))) (q (q (w 0x13c416241fb89ae 0x135627982c4899f 0xb1226bc4f70589 0x13ec16244f189f2) (w 0x13a629184e8858b 0x133a252c5230949 0x149428844cf8a46 0x127e292849e89e7)) (q (w 0x1352264c5250991 0x148426044d58a4a 0x138e29084e28983 0x140a265c5210995) (w 0x146c00544f78a36 0x63e28d818e8017 0x139226bc51b09ad 0x143427644e58a1a)))) (q (q (q (w 0x13e6286850489db 0x13c2253c50d094d 0x137426344f18a1a 0x12c626e84b0898f) (w 0x7a26ec5c3003d 0x9d400f42cf859e 0x13ee2e0801e84eb 0x7a135c26b003d)) (q (w 0xb2400f427784ee 0xb5616a801e8593 0x7a281c5b9003d 0x172c00f45058b5a) (w 0x14462e7801e8a1b 0x7a28dc5c7003d 0x16f400f45218b62 0x14962a6801e8a47))) (q (q (w 0x7a2a6c5b5003d 0x14c400f45958b2a 0x7600e82d8803f 0xb62298c56b05b1) (w 0x6416c40138026 0xb662c285308033 0x13ea26ec58509b9 0x15a413544fb8b06)) (q (w 0x140e2bd850284d7 0x1432282c56f0a09 0x1644288450d8b1a 0x146e2c4851a8a23) (w 0x148a290c5730a41 0x151c29245238afe 0x14c62bb854c8a4b 0x7a2a6c5650b29))))) (q (q (q (q (w 0xb2c01e401f8a56 0x14ae0af86b6807b 0x15ae0af84d30401 0x16160fb81f50cf5) (w 0x1656103820302ba 0xd141f782850579 0x6e4018816e8b5b 0xa2415e45b1841a)) (q (w 0x9d22dac3ef068a 0x8022dcc0ef01d2 0x70424145bd8d6a 0x93410541c182f2) (w 0x69c17386508b83 0x170e1e983d507f2 0x171e2cb82950b3d 0xd9c1a982970941))) (q (q (w 0x109c2cf45cb86c6 0x7ac13345cf8b4a 0x7060e0847e8d6b 0x9a2255c13f0955) (w 0xec10446b78452 0x58426f827e8d87 0x1c061e983d1099e 0x1c0e1e9845908e9)) (q (w 0x19ea382c15707a9 0x2ba33dc17302ea 0xe6432a470780c6 0xc6c19082c48cab) (w 0x1c2e06380fe8e13 0x1c361fc83fb0889 0x1c3e0a6814b0305 0x394388c00b0969)))) (q (q (q (w 0x106238ac04b0e27 0xeda38bc4f10a26 0xdd432347198732 0x2aa38dc3bb0892) (w 0xde438c471d8122 0xbc6178808a8e33 0x61c06180c70e29 0x9fa38ac0ff01fa)) (q (w 0x1c7e1e883d302c2 0x94c184472188b2 0x12c4043811b043a 0x1c8c11d82688e47) (w 0x12a406180f9016e 0x1c3c38a806b00ca 0x1c6438483210652 0xebc2f884990e36))) (q (q (w 0x99c2d7870d087a 0xa8c15a471b827e 0x1c961c886488e47 0xf9a393c0c3094d) (w 0x1122394c3cb084e 0xc8c1588189079e 0x4fc35b472b80ea 0x6428846b78e36)) (q (w 0x15e238dc6210026 0x1cb60a5815107a6 0xf4235bc1e90d6d 0x9cc2db85c9080e) (w 0x11dc30d472f84da 0xee2398c3f907fe 0x1c241628447060e 0x11a438047338e1a))))))) (q (q (q (q (q (q (w 0x3041ab470188b2 0x1cde1ff84748e6b 0x6241eb806b04fd 0xc2410e862c8e73) (w 0x7441334437886e 0xf2c39c815b086e 0x135426f85170e3e 0xecc1d88733099e)) (q (w 0x1c0436a847506ee 0x1124222831b0642 0x1c3438784070e56 0x10de23584788767) (w 0x7a41d942338466 0x1adc39785e50bde 0x10ac0b983e88767 0x7240e5848c8893))) (q (q (w 0x3f402581848d6f 0x143c20b470180ca 0x69c170872b899e 0xfe4395472f87f2) (w 0xf5a399c1a70e57 0x133c27e473b8052 0x171439ec32d09fb 0x9cc38f473f8c2e)) (q (w 0xcb427f84e109aa 0x1d0e0d384168e83 0xa413f84a909cd 0xff438f474584da) (w 0x138427987430e82 0x1a32270c32d09fe 0xf4a3a0c26f04da 0x9f4388474787fa)))) (q (q (q (w 0x1d0438083d701ca 0x1d407e80ff0166 0x87c26584cc81cb 0x1d2621a848c8e23) (w 0x194239bc3f90e6d 0x109422a85c50b0e 0x96c1178497091a 0x119c35b847103b2)) (q (w 0x11d42028411034a 0xebc23386670732 0xbf418a87370766 0x69423d474b8776) (w 0xb7434984748e9b 0x1b04196474f8822 0x1d460ab820e8d83 0x1afa3a9c04d07d5))) (q (q (w 0xf4a3aac1cb038e 0xc1c1f347578796 0x12c3a947598602 0x58401483d48ea7) (w 0x1d7616e827e8eb7 0x6123afc3cb07a1 0x58439d476180ea 0xb9417483d68e77)) (q (w 0x13d406184a08ec7 0x1d9e17487328ecb 0x135412885170e91 0x1d5c22c83fd0ca2) (w 0x14521fec76307a6 0x1d0e1fc87430612 0x1d261ff83fb0915 0xbfc38f84590915))))) (q (q (q (q (w 0x139c1bc8651062e 0x99412887430612 0x3fc060820f0452 0x76c0ab814b0302) (w 0x4fc1dc82df03be 0x94432a47698e92 0x1a3a3b3c7430ece 0x1d9c1e9875708b2)) (q (w 0x1d0c1e947678e92 0x1244245825108b2 0x1d9e16f876705fe 0xabc21a83cb0e3d) (w 0x944237804d091a 0x19443b2851709c6 0x123a38fc4d509ea 0x1d9a3b5c25108de))) (q (q (w 0x1d4a3b3c3b90ed2 0x1d5c0bb47698796 0x1dbe202847e8edb 0xe7c1dc82ff0915) (w 0x1d1e1fc87468ee3 0x11da3b9c25104c9 0xfc13a46938d26 0x7400c85028eeb)) (q (w 0x69c3a647778026 0x60c380876c8e9b 0x1324261815b035a 0x130e38784d909b6) (w 0x105c03a87210ee1 0xde41bf871509e2 0x129426884df0a1e 0x87426182550e1e)))) (q (q (q (w 0x139a261c26704d2 0x1d5c39c8177098e 0x60c3b1870101ca 0x9a4261815b035a) (w 0x1ac0c440e58e1e 0x9e41aa44c382c2 0x62406087508e03 0x54c3ba472181fe)) (q (w 0x1c3c3a087148e73 0xb74360471580ea 0x13040bb46c18eba 0x73426683cb0983) (w 0x1c3c0c1874707aa 0x12c4283476384ce 0xb8e1718087065a 0x13dc00582c10659))) (q (q (w 0x2dc1b7810f0972 0x30407c82e3023a 0x8ec3b18157041e 0x1c8403280710d82) (w 0x9a41338229043a 0xedc17e84c30e1e 0x11bc246400b8776 0x13c42898414821f)) (q (w 0xb0628f8434823b 0x2cc25487190589 0x1d2c1cc872e85c7 0x11641e5868f0762) (w 0x130c39d83d503be 0xbec18e82e302c2 0x17c415682b1009a 0x3fc060835d04f2)))))) (q (q (q (q (q (w 0xecc2e8807501fa 0x17942f485af0ae2 0xdbe117877285c7 0x12c60ed81df09a1) (w 0x99c11e82530ca1 0xdbc25882690973 0xdf41bb877109e2 0x76c3b344f788ce)) (q (w 0x1c7c07f450783be 0xff40c0816101fa 0xe7c0ef81db0e66 0x13dc28383b106d2) (w 0x99c12980e487fb 0x15c427b837f07fa 0x12e2072c5e90b5e 0x199c119874f0e96))) (q (q (w 0xbf42f485af0ae2 0x17941db83990776 0xf441e585e687fb 0x1cbc25cc4e105ba) (w 0xe641fe800b03ce 0x3941db83bb05fa 0x17942d783b30be2 0x10d2072c2e3054e)) (q (w 0x1474128810f0ed2 0x194405980c70942 0x3f407f84f509e2 0x77c0ed8075063a) (w 0x15c40f3872f0972 0xeec17e85e90b5e 0xb8e1ba83b70732 0xdd417187150015)))) (q (q (q (w 0x3941ba85f107fa 0x1482005c5e50766 0x17ac00e80130032 0x2e099800a81cb) (w 0xac2171c4db04a9 0x6e437643b380ea 0x99206cc0d901a2 0x1dac32843fd845a)) (q (w 0x136e13e82ac8973 0xe4a270c2e108e9 0xdfc39e44f785a2 0x56c1eb450786f2) (w 0x1bb61ba83b68d83 0x13c238ac381076d 0x13d238fc39f0732 0xee2390c39f0732))) (q (q (w 0x7438d472f862e 0x8fc132471b8c42 0x1d2e11e82688e77 0xd623a7c3490575) (w 0x1b0c105476381a2 0x1afc0bd84448d87 0x6c4052476787a6 0xf2c2138766814b)) (q (w 0x1db63aa82668ecf 0x1dce13d841107a1 0xa7a3acc7590771 0xbec1f34775809e) (w 0x1d663ac877985fe 0x16aa3bdc5170845 0x1df6137826d0556 0xfa20f1c1e304d1))))) (q (q (q (q (w 0x116c23c477f884a 0x1e0e142816e8f03 0x22a25ac4b501c5 0xb605580ad005a) (w 0x22a3c2c08b015d 0x2b40da803505ea 0x101c2224035814e 0xbd6249847e836b)) (q (w 0x11fa3c3c38f06b9 0x10141f147898836 0xfc1ec816e8f17 0x1e0e14387828f1b) (w 0x12123c7c1b902dd 0x1b143144791883e 0x1ce639c835a8d8b 0x122a3c9c171042d))) (q (q (w 0x3842544795885a 0x13d416285cb01be 0xc16182830a8b97 0xd52185c42d0526) (w 0x1d341344797850a 0x4cc1dd474d847a 0x1e6e09c83b68f33 0xf16249834b0789)) (q (w 0x1ab23cec46708c9 0x19ba3cfc27104de 0xf023d0c27104de 0x9bc1b247a3862a) (w 0xcc08247a584e2 0x8fc333403386ba 0x9b413782ac8f4f 0x9cc13686848f53)))) (q (q (q (w 0x1eb614283588f57 0x16ca331c1430cc5 0x79c13347af8f42 0x1ece1c6835c8f63) (w 0x1ed6138826f06c1 0xaaa3dbc3ab077d 0xa141ed47b9862a 0x1ef606082028f77)) (q (w 0x8fc3dfc13104c9 0x1e963d285ae8f83 0x9a23e1c28506b9 0x20c2da47c5826a) (w 0x1f1e1d583c08b6b 0x9bc1ca83610b5d 0x9c43ce47c984e2 0xe341e4479d84e6))) (q (q (w 0x1a2611e86888f97 0xf9a33ac1e90ce9 0x111a3e6c27304de 0x1f323e7c1eb064e) (w 0x7a422347cd884e 0x1f4e3a085aa8fa3 0x199607f86650775 0xf7a3eac13904c9)) (q (w 0x30411b820702ae 0x8642c983590faf 0x9bc33785cc8fb3 0x1f762d787db84e2) (w 0x16ca3efc7a90b55 0x1e7c31e47dd8fba 0x18f63ee85af0fb2 0x1f740a287d7020d)))))))) (q (q (q (q (q (q (q (w 0x79c297479f8fb2 0x8a4096814904d2 0x164c06b820b020e 0x1e7e3ee87d90f3e) (w 0x3a413580830fbd 0x18f4031879f00a2 0x3a606787ac80a3 0x3be077807d0215)) (q (w 0x7a431ec23704c5 0xfac0b88217049e 0x164a3cfc27304de 0x1ab42dd879f0dbe) (w 0x17142d7827104de 0x14ba3cfc05107de 0x18c039810b0286 0x1e7c085c5ab0f52))) (q (q (w 0x9c413785af0d5a 0xf9c21385cc8d5b 0x9bc1f785c50b76 0x16ea028c05104e6) (w 0x8dc103817d07d6 0x14bc0a181050182 0x16ac3d4806300e6 0x164c139826f00a2)) (q (w 0x1e92028c6ad0432 0x146028852f81ba 0x16da356c1cf0845 0x1e96028879f8f56) (w 0xd523d4c2390ad5 0x1c1436747d7871e 0x16dc3d285930432 0x146139826d00a2)))) (q (q (q (w 0x16e4139c145020d 0x15a406b86cf007e 0x5142d945b980a2 0x1c16138826f0cde) (w 0x9b410c87a90b25 0x1f6c2dc85b28f4b 0x1e943d585930b5e 0x144142810a8f4b)) (q (w 0xf02085c7a50b6e 0xdd42d987a9872a 0x199c33783610e0a 0x9c413785cd0b5e) (w 0xa143be83150472 0x164c02887a50b6e 0x1e7a085c10b0432 0xf0418a877d050a))) (q (q (w 0x1f241c78051028a 0x16e2028c10b0b92 0x1442c9410b8432 0x14629787dd0216) (w 0x5b2085c5b10211 0x1d042a542718376 0x20415a452f80a2 0xc4402a82a48b73)) (q (w 0x1492188c2b3057a 0x156c0098019003a 0x2ee05d80bc8e0b 0x95c1238791033d) (w 0x89c08840bd84b2 0xcc419e80188223 0x16162c28202844f 0x1922088c1110249))))) (q (q (q (q (w 0x7a43874649871a 0xa541f547418b0e 0x1e460a181028efb 0x1d860a5814d0ec1) (w 0x1df60a8814d0ef9 0xfbc2c386c70af9 0x199a363c151029a 0x8a41ad879f86ea)) (q (w 0x1b3c10583d90f4b 0x82a1ecc21901ae 0xf5413c80d70f4a 0x52c10c83d90af2) (w 0x1d842b643d982a2 0xa7a363c6c70f4b 0xfac21884cf06a2 0x137c274857d07d2))) (q (q (w 0x1cb41ea841104fe 0x53436384650af2 0x52c0038003029e 0x119c2c0856702a2) (w 0x1e941ec8545054e 0xe2c783d90a8a 0xeda003c1390e29 0x1e342b8839d0cfe)) (q (w 0x35c36781b90272 0xa7e2c785450432 0x15f427c87590659 0x7a41dc84170a26) (w 0x1c3c0c58151027e 0x5340c280710ec2 0xf4c1ce82e70296 0x1b1c2bc800b07aa)))) (q (q (q (w 0x5440a5829f0b1e 0x1dfc22a418b8006 0x15e41e984050afa 0x5440a5814d0d8e) (w 0xa7c37d8544853f 0x7640f385290696 0x162c249858f0e1e 0x1d040c585750006)) (q (w 0x62e36e835a8007 0x161c0f3874f0a51 0xfa42b68291084e 0x15c42be877d07d6) (w 0x1c3c00181510b1e 0x52c0a6818500c6 0x53632283628007 0x1af20a8c2e70555))) (q (q (w 0xe74245429f872a 0x4bc07f432d88ce 0xf661148646825f 0x802274c0c10d5d) (w 0xc2b1814b046e 0xc341e44003829e 0x53e1ce849c8297 0x1dc417d845b0cdd)) (q (w 0x146028854a893b 0x36201ec38b0079 0xfe438b40d98036 0xb1e16384f68a53) (w 0xc2e18c83a30615 0x1c9a27bc3cb0d09 0x153a2a2c003018e 0x812299c5330cf2)))))) (q (q (q (q (q (w 0x1940c2454b82ca 0xc54157456382ea 0x109621284568acf 0xd9222bc3470791) (w 0xa542b6c35301be 0x15d614a83e68ae3 0x18143bb45798796 0x99412884b08afb)) (q (w 0x1514107822904d2 0xc09880ff0182 0x161e1a283be8b03 0xe9a2c5c0df06c5) (w 0xd921d3c4d50a16 0x68c0b3450b852a 0x35c3c786ce82cf 0x191609b83ba8b1f))) (q (q (w 0xf541e881ab082d 0x52c1e1441788be 0x191e22d87948297 0x19420f1c13b03c5) (w 0xf541e982e70816 0xa1c2dc46798006 0x11b41d0848a8b73 0x13be27782a08d0b)) (q (w 0xc1d083a30ca1 0xee416f83b68d5f 0x1a3e001868e8d8f 0x165231cc0030c71) (w 0xc33d45958006 0x170e00185c28cf7 0x127a24dc0030935 0xc254449f8006)))) (q (q (q (w 0x128600184a08953 0x1342253c003094d 0xc18444d18006 0x133600184cc8613) (w 0x1322252c0030949 0xc0c744c98006 0x1b760018712831f 0x194225cc0030971)) (q (w 0xc38846518006 0x12c600184b08e1f 0x1d92388c0030e89 0xc3a147138006) (w 0x172e00185ca8e2b 0x1842001c0030b09 0x13422c2c42d0862 0xc942a04717894e))) (q (q (w 0x126c25647278bbe 0x1cb61918446895b 0x7400980190a61 0x12a416247418bf2) (w 0x1d160af82048e87 0x10b424582fd0885 0x12ce24f84b28e9f 0x65e0c881970495)) (q (w 0x13d2171c18f05c5 0xd723b0c39b072e 0x18ca3b2c28701aa 0x1004240477788ce) (w 0x1dfe25284de8efb 0x18723c7c0750bb5 0x10043dd47958efa 0x1eee20786508f4b))))) (q (q (q (q (w 0x13ba3e4c08b014d 0x8242d144ef8952 0x33406984dc8fb3 0x16c02b812a819b) (w 0x1cd4101405b802a 0x8a411f87948e6b 0x1b3a3edc1d904d2 0x8642c747dd8432)) (q (w 0x8a411c87948fbf 0x1f86098855a8f2b 0x1f8e0d481ad07a5 0x19ea3f2c23904c5) (w 0x99a3f3c1f503ee 0xf2c3bc47e9827e 0xf8c2808605065e 0xac13c82dd0942))) (q (q (w 0x624156817502ae 0x1d42b88687030e 0xa540ec85bf0802 0x57410045018c1e) (w 0x1d4c25985a30472 0x117c1a982170432 0xd9c1b0824f08c6 0x156c30785bf0c5a)) (q (w 0x1fb61ba87a68fd7 0xd2c3f583950782 0x7c42ad814303e6 0x156c0768199032a) (w 0x183c2f582950a02 0x1144249861d0bb6 0x17e420184010696 0x7c404c81f3087a)))) (q (q (q (w 0xada04cc199032a 0x3404082a5050e 0x16042d1450185a6 0x55c3d2860509ee) (w 0x61c0c4855b02ea 0x9e415d8063010a 0x183c0ec85bf07ee 0x160616982a50566)) (q (w 0x160403d808d0f91 0xd2c04c81470a02 0x7cc0f882cd0bf2 0x19ea04cc199032a) (w 0xfdc33786e906a6 0x3cc03045018b7e 0x1332030c07b011a 0x19ec25086bf0866))) (q (q (w 0x18414e84dd0162 0x56c0b085010522 0xa1c30283cb07aa 0x7c42df83f70f4a) (w 0xe743b58199032a 0x140613c80990c1e 0x13740a780bb0cfd 0x28405180810ab6)) (q (w 0xd2415b8061010a 0x6640ca81f303e2 0xebc16b82d3075a 0x1862f585010132) (w 0x234317824f0255 0xa9402e866f002a 0xeb41ce80610522 0xb5c169819d0bd6))))))) (q (q (q (q (q (q (w 0xebc0cc819503e2 0x5740c440618132 0x86403785a30143 0x28e2df855b0966) (w 0x3fc0c480270b95 0x28c09f80750d8e 0x122c1278431042e 0xd4c31780dd0ea6)) (q (w 0xd9c22d845f06a2 0x17ac1ce82950c52 0xfdc04c80610bb6 0x18630781d90b7e) (w 0x1da04cc2950d89 0x1843104077895a 0x28e359855a80c3 0x99a05dc2290d61))) (q (q (w 0x1d40c4412b8262 0x76436d8262895b 0x6241f7878e8a03 0x1b0c0f9815702de) (w 0x156c13182290412 0x65410b824f0a02 0x140603081d90332 0x3c426e80bb0d85)) (q (w 0x14040ec855b01e6 0x1f6a078c50101da 0x7cc2ad844d0262 0x6640ca80f10432) (w 0x4e42fc40f180c2 0xe3c333861c81e7 0x4b407983c906ea 0x1e5431081d904d2)))) (q (q (q (w 0x3c42d1844d089e 0x6640ca81f300c2 0xe3c125848480c3 0x14e029815481e3) (w 0x8dc0ab82130fb1 0x60c02b81290452 0x7c40aa814704c6 0x3741ca84890bf2)) (q (w 0x117c28583610cde 0x65414a83eb07da 0x1840b881d90332 0x17ac30785db0c42) (w 0x3ce09f87da81bb 0x3cc2fc81470f91 0x13dc2d187df0ab6 0x9e4142844d0c0a))) (q (q (w 0x14c16682b50576 0x6540f981f10692 0x55402b805f001a 0x183c030819901ba) (w 0x15e0ab820080a7 0xfdc395842b0ca1 0x7fc134405f8b7e 0x3760f487e880c3)) (q (w 0x1702079c46708ed 0x7c60ce819501ae 0xf52109c2950e51 0x55215dc16104fa) (w 0xa1c2c7405b80b6 0x9e433f41558dbe 0x113e0f482628857 0x922280c1f50401))))) (q (q (q (q (w 0x139c1404249827e 0xebc24b45818952 0xe841b0449788e2 0x1c5a2c7c29506a2) (w 0x13c12980270166 0xdbc07e80ff047a 0x9a40ea82670312 0x1a1c29e81e70276)) (q (w 0x16fc1fb83150696 0x129428745c180ea 0x69c20a86b70d87 0x199c23b826905d2) (w 0x1b161b7846707ee 0xa437a83e50559 0x6140c4867b04b6 0x8f42d1820f02ae))) (q (q (w 0x30436282290472 0xdbc07e80ff0166 0x156c03a85bf07ee 0x7dc36e425b879a) (w 0x1e5633d83ea8f1f 0xa9c1f9813104b5 0x17e431085c108a6 0x100c30c80530ab6)) (q (w 0x129c258425b8802 0x56c0ef81888f4b 0x13f627e832e8f93 0x96e24b825b0c1d) (w 0x9261a282490bf1 0x129c33d84b1030d 0x2cc3ad85bf07ee 0x3f407f87c90ed2)))) (q (q (q (w 0x16e4045475b8796 0x23415282cd032a 0x14f40a380af015a 0xdbc3ad806300e2) (w 0x156c307805305a6 0x5d414e86e8859b 0x17e409882cc8b73 0x18841f786050ab6)) (q (w 0x125c2fc834508a6 0x1004201825b0bb6 0x14f212dc61900a6 0x4fc09d85f90696) (w 0xc5412485da859b 0x14c200840308aa 0x11542e086208493 0x92402984010806))) (q (q (w 0xdf418084f4892f 0x17e41dd83b906ee 0x2cc01484a1092e 0xac407e80ff009a) (w 0xfdc124868700ea 0x115416683150b7e 0x186402984010806 0x141a026c55b04b6)) (q (w 0x1dac1dc875b00e2 0x16fc1fb839d029e 0xfbc30283cb0eb2 0x100c02984530c1e) (w 0x4fc30c85db0802 0x124c2fc86210bd6 0x156c30c804d0c3a 0x9417587128493)))))) (q (q (q (q (q (w 0x27c0c380ff0092 0xe7c0f38071013a 0xeec1dc853d06d2 0xfdc12483150692) (w 0x17e409f86210b7e 0x1864026861d0926 0xab2012c5db0ab6 0x12614a814f0856)) (q (w 0x17aa04ec25107f9 0x3fc06086210092 0x156c09f802500ea 0x13430e84930bf2) (w 0x27a012c60f0c32 0x79c13480ff022e 0xd141a5853d0a66 0x9422a82cd062a))) (q (q (w 0x186402984010806 0xdd437e40498ab6 0xb3402485f90776 0x100c0128455062a) (w 0x156c30c80530802 0x43a012c04d0c3a 0x191c1b0404984a2 0xe3c242404d85f6)) (q (w 0x1f8413482290802 0x43e01281e90bf2 0x7a408780a30c39 0x5ec3ab40a3804a) (w 0x1ac253410f8d7e 0x126437e411781fe 0x9421e83b706ea 0x156c30e8133075e)))) (q (q (q (w 0x96e1ce85ea8493 0x183a124c0a30492 0x96c23380250d7a 0x11d2012c0a30492) (w 0x1882051c46906d2 0x3842544025804a 0x8c423b424981be 0xdf4328425b88d6)) (q (w 0xdd41148486859b 0xff60d2865085d7 0x110a24bc27b0555 0x141e206847505be) (w 0x14ce129825109a1 0x176c07780cd020d 0x3360128219052a 0xd2c1de80970251))) (q (q (w 0x186424982f508aa 0x183c2f580cd0dde 0x3b40a2821702e2 0x10041698403049e) (w 0x25e012821900a6 0x33421386cd0c65 0x940a280ed0c1e 0x4d413240cd812e)) (q (w 0x1df41a582290a7a 0x33430c849308aa 0x25c02984010806 0x85a04bc61d0bd6) (w 0xb5c0ce819900b6 0x16e01280ed0432 0x9410c847103e1 0x56433d4097812e))))) (q (q (q (q (w 0xfdc0c4818702ba 0x65407840cd8b7e 0x17e404b8401033a 0xdec16240ef8c3a) (w 0x1abc184848b085a 0xfdc131825304a2 0x1aba078c4670b7e 0x1104245848d04a2)) (q (w 0xfdc34480f103ba 0x11dc33382e90b7e 0x33c01240f188ce 0x944066860e832b) (w 0xf341f940cd84c6 0x18b412f86c50333 0xd2c22983c1072a 0x3340f3853d0cc6))) (q (q (w 0x2c40ca810500c6 0x14c200840309ba 0x3b411c866706ea 0x9404b85a3028a) (w 0x5642ca40cd8c32 0x16fc1fb8195840e 0x9a413182530226 0x1e4082419d8082)) (q (w 0x79c2ca853d0182 0x1040ce81df0d6e 0x119c2df83f7019a 0x51407682390cce) (w 0x33601280970b46 0xdd406680d50065 0x51407682390cce 0x3c401280970b46)))) (q (q (q (w 0x3bc04b85a30472 0xce31085eb0bf2 0x4e4133824f00b5 0xebc1d6803303d2) (w 0x25e01982d705a6 0xd241dc81410a79 0x552066c033062a 0x100c066845307de)) (q (w 0xcc1ce80530802 0x3be01282190c32 0x183a078c5b10205 0x93c0aac62f0c52) (w 0xb4c1d783ad00b6 0xcc310839d05ae 0x25c31080ef0bb6 0xedc175826880b7))) (q (q (w 0xcc09c80330802 0x1aa421682cc812f 0x8e4196866706ee 0x94c04b861d08ce) (w 0x10f40f484990c7a 0x168c1d785bf07ee 0x18841ce876b00b6 0xa403b40978066)) (q (w 0x804103818903ee 0x16fc0a0825d04be 0x96019802501ea 0x8dc13481df0e29) (w 0xa9c3b58253004a 0x57c3ab82e70b72 0x183c1f7860509ee 0x14c1ce80cd08a6))))))))) (q (q (q (q (q (q (q (q (w 0xcc30c84010806 0x80411a805e804b 0x1a5c24886550c56 0x1d5c17380250c5e) (w 0x183c302815f09ee 0x100c066845307de 0xe743b580530802 0xca012c6190066)) (q (w 0x18a434740538272 0x77c328846d06a2 0x1b1c18b823704d2 0xfdc12980530772) (w 0xcc1ce876b0b7e 0x25c23880250bb6 0x14e310805b0b46 0x14c019839d02a9))) (q (q (w 0x188423880250bb6 0x9604b805b0b46 0xe7401280070c39 0x19da012c0330c42) (w 0x11641f4403383ce 0x16e09c83ba80a7 0x17e0e681d107d1 0x802012c0250bd5)) (q (w 0x5043d8407782f6 0x33602c8124812f 0x3be03280e101f5 0x3ee18382fd088d) (w 0x14ca0aac13b0d69 0xa741b2419d8476 0x11920f8c2490952 0xe843b541fb83f6)))) (q (q (q (w 0xdb4232425f858a 0xb360a383c8853b 0x5da169c41308ed 0xb5e0c28189038e) (w 0x11da175c04f0309 0x110c30b42f588d6 0x6140b3818686db 0xeb611b820682cf)) (q (w 0x1afa169c23d05a5 0x1f428643bd82f6 0x10060f4870c87ef 0x100e14d81730ca1) (w 0x622220c4c10999 0x157a010c021004e 0x12fc16b40278432 0x56411a82068983))) (q (q (w 0x14f60d3818889bb 0x123a248c42f0921 0xf8a237c46f043a 0x14022adc41b07de) (w 0x131c0bb45018462 0x131e1498295058a 0x612175c04705d5 0xbac1b2804b0086)) (q (w 0x9c601b827085d7 0x12a22d1c23504c5 0x1a415645b183ee 0x6ac0c445bf852e) (w 0x21e043811a8b83 0x67a08dc41f02d9 0x94123419f804a 0x4e0128012848f))))) (q (q (q (q (w 0x7200cc0250031 0x9405e401d804a 0x960128226817b 0x89e02880b30965) (w 0x612073c0e70a19 0x4c2a6441f8f26 0x17ae10c820a8bb7 0x148a2fcc01d0a19)) (q (w 0x1816009801d0032 0x176e00e80190bb5 0x4a2307c043055d 0x24e07580930222) (w 0xb12088c45d0401 0x642fc461985ba 0x8d426845f98026 0x44423c461d8456))) (q (q (w 0x188611782648223 0x95e12c8257033d 0x96619c83430bf1 0xab22fcc42f0919) (w 0x18ae14b83650086 0x98a317c1ab0401 0x10bc22246338d6e 0xb7e16f82aa885f)) (q (w 0x18fa139c0ed04e5 0x124c3c4463d8b8e 0x1a5e09880f88c8f 0x332354c40d0f75) (w 0x94c319405d80ba 0x7760ee842e819b 0x1e2a073c0eb01cd 0xa5c3a1442f84f2)))) (q (q (q (w 0x1ad636184148c67 0x3fa34ec13b0d39 0x8c10346c38262 0x4f609e84a28047) (w 0xf6610383d90a55 0x46e1ed811b07bd 0xa26144816b07bd 0x1af2251c071025d)) (q (w 0x6428246c588b2 0x1aea366c01d0026 0x7d43ca46bb83da 0x18e2377c46103ee) (w 0x1bf6247848b04a2 0x1872386c0ed0209 0x94c2ca461d894e 0x1d6e17085288e2b))) (q (q (w 0x129a3bec06501f9 0x7d4328478b81be 0x70617781c08f27 0x11fa111c2230495) (w 0x1d6c3e841c18382 0x11fe0ac820085df 0xbc23adc069030d 0x14425940398072)) (q (w 0x12ce13784ee85e3 0x1aa2049c0150125 0xa5c26344ef87f2 0x100e1378402898f) (w 0x1a3a026c2fd0099 0x1d1c33c468f8e92 0x24e16880928cf3 0x1a92137c26f098d)))))) (q (q (q (q (q (w 0xe241df44c78262 0x1bc3a146a98752 0xc4618884508e87 0xada228c1ad0889) (w 0x3c215bc0fd00c6 0x514078c21901da 0xfb402582f08f2b 0xcc43e347b18d72)) (q (w 0x1f1e12384828f77 0x99a1ecc15f07b1 0x37c07c47d98a66 0x12fc02281768fb7) (w 0x8ac11a81cd0992 0x19760f4865d04ce 0x149a3f0c3390781 0xec1ae4137826e))) (q (q (w 0x1f6625887d88077 0x12ca3f4c49d0771 0xd1c16647eb8606 0x17fc2f08543071e) (w 0x1fbe24985fe859b 0x4a23f8c2530bf1 0x172a3f9c3ab0122 0x8ec26845cb862e)) (q (w 0x9f426947f5845a 0x18720b2c1650a96 0x97422e81f70bf2 0x149a102c207040a) (w 0x125a12ec3c5026a 0xd7c1d084f1063e 0x125e0fa8202878b 0x8d410381a304d1)))) (q (q (q (w 0x134e0af85bc846b 0x9d22a5c1e70311 0xa2c16c8019003a 0x4fc13245bd851a) (w 0xabc13d86328bf3 0x127c260461d8562 0x18ce16e82ac8983 0x53403a80650fd5)) (q (w 0x1df20a6c0fd06ce 0x1840c4477d81c2 0xe841a8836280c3 0x976096825c8fd7) (w 0x1c5626e871504c5 0x1fc23fbc15d05e1 0x104101819508ba 0xb6413a87d68ff3))) (q (q (w 0xd0400c8013003a 0x192c1e4814b007a 0x5140a5c493071e 0xf64274856a8793) (w 0x15ac274820687b3 0xc2416044e982be 0x50c0f385368583 0x7dc38847fb84d2)) (q (w 0xe2c1aa4711840e 0x18de31b87348ffb 0x65239ac45f06c1 0x32407c80c901c2) (w 0x62e22f818a8fff 0xf64400c2290905 0x20041c783d89007 0x109434343d9871e))))) (q (q (q (q (w 0xfcc2cf85c70af2 0x182a1f9c5970b3a 0xcec29b442587b2 0x20060ec81e708aa) (w 0xb32402c6fb0ac1 0x30407f807500e2 0x170a166c1310de2 0xe443a0417b82f6)) (q (w 0x15e42a747418716 0xcdc3db48078aae 0x9ec3f1872a8f6f 0x57c27b86690eae) (w 0xbac25348098796 0x7d40fb80290962 0x19a42b5820708c6 0x20223a3c15f0e8e))) (q (q (w 0x15e423183510862 0x16c4404480b8c52 0x19da2d8c3a1058a 0x4e4404c2370e8e) (w 0x2032407c7a1101b 0x13c425848118b9a 0x203c4084813862e 0x12243a38262901f)) (q (w 0x17d44058579046e 0x203c2d985d30bfe 0x204a408c43d08e2 0x19dc1dc86c70e32) (w 0x182c1ce876b0272 0x17cc30185b70baa 0x7b401648119022 0xdfc1dd41ed8322)))) (q (q (q (w 0x76c1334813863a 0x99c0ce8268902b 0x67638c84f10962 0x205e1dc86c7062e) (w 0x164c1ce876b0b42 0x185240cc5a90272 0x206e0e284230af2 0xde426a85170f8e)) (q (w 0xee41db831706ea 0x164430f852f087a 0x206a40ec1391026 0x50c078481b887a) (w 0x31c12440f181ae 0x158403a86a501fa 0xeec192854301e2 0x145c40d87c706ea))) (q (q (w 0xe6c1cb84d5058a 0x164409c8813103a 0x205a40dc52f0c3e 0x1dac09c839d0a5e) (w 0x206440d839d0e92 0x12740ce48179022 0x2066363819d8772 0x17841ce876b0272)) (q (w 0x205e40b85ab0bb2 0x14dc0ab80730a95 0x152e10c80f10d9e 0x3843e485450fb1) (w 0x154c03a86a501fa 0x2742fb85b30a96 0x17fc2a585530262 0x204440b85d30b36))))))) (q (q (q (q (q (q (w 0x1f663fa8268813b 0x13c43e384b1038a 0xedc38c831706ea 0x4e43b586c70772) (w 0x17542ce860b073a 0x17cc301857b0b6e 0x1f7a04ec811013a 0x18fc30a47658eca)) (q (w 0x1aaa408c2ff05f6 0x2044278873d0fea 0xee41db86c706f2 0x71409c85cd0c3e) (w 0x1ccc08786149023 0x145c3fa842304d2 0x187c21e84d509e2 0x1852087c1c50b9a))) (q (q (w 0xb7417083d10796 0xe5c087837f0776 0xa9c21e88110736 0x17c3fa410f8272) (w 0x1cf40f3809704d2 0xf4204bc13909e2 0xf2c04b82dd05c2 0xe5c1e8c615012f)) (q (w 0xdd41db83bb0736 0x16a409c810f0f8e 0x203c30f85cd0b22 0x274153843d08e2) (w 0x194411d81e2821f 0x1f220f1c49d0e7a 0x1e8440c480f80d6 0x1e861ce876b0e92)))) (q (q (q (w 0x43e08788118272 0x1c6413481e70e79 0xee4363849d046e 0x16dc30182a7087a) (w 0x78a24ec39d0272 0x1dac1dc86c70e32 0x1d942aa81c5073a 0x16dc2bd86030f8e)) (q (w 0x167421e82a70272 0x182c1ce86ed093a 0x43e04e810f0272 0x45e2a287db022d) (w 0x5320f1c4b10fb1 0x42dc814d81c2 0x1dac0f18117000a 0x12241de85c283c7))) (q (q (w 0xf2c134826504a2 0xd7c0be86e8877b 0x101407c80ff0eae 0x8a43fa84870a8a) (w 0xe841d185b9077a 0x154c2fa817d83c6 0x166c3e381c50eca 0x17dc2d9809d1006)) (q (w 0x43c2ff85f30aee 0x3b410c810a893b 0x94c40a46ed81ae 0x15141af80f88ecb) (w 0x170a3ecc5b90c7e 0x122407f82670302 0x8b43fa87d90a8a 0x17d41e585b9077a))))) (q (q (q (q (w 0x154c3b281e30742 0xbe4404859b0dda 0x17dc2d9849d0e82 0x60608785ff0be6) (w 0x166c09886410aa5 0xd4386449d9006 0x154c29b8091010a 0x1d041998131026a)) (q (w 0x17cc0c0812d093a 0xb204ec09d021e 0x48a016c0ab037e 0x2ae1258223044a) (w 0xb43ff81430ac1 0xc4c30f85cd0a86 0x79c18a84550e36 0x9a41dd81d903b6))) (q (q (w 0xe2c20d81390452 0x8443c483750722 0x48e1ce879a821f 0x43e3c48375021e) (w 0x60621d8591048d 0x9a40ec868b08a9 0x106c2d4871b0302 0x8a41c8838b06ea)) (q (w 0x4e41088789021e 0x2743c483750246 0x48e3c4809c821f 0xb40a187ff0aa5) (w 0x200429b830f0626 0x19dc3b281d903ce 0x60611485f70b66 0x3b401681b30155)))) (q (q (q (w 0x14dc2a9833b0122 0x60409681350262 0x7b2055c41b0b36 0x4b409a85370676) (w 0x10ec400809504d2 0xe443a080ab048e 0x27420d82290246 0x84408785ff0aee)) (q (w 0x7a43124095813a 0x254114809d84d2 0x120a055c8110272 0x1202087c3b706ea) (w 0x19440e88445080a 0xe5c19081e90b9a 0x87411d84010736 0x43c24183750776))) (q (q (w 0x18940f4826904ce 0x2ac09c87a10272 0x6cc0f940ab812a 0x1af422d8628821f) (w 0x60611486a28247 0xd6a0d9c1d105c5 0x2ac2ff41ed81ae 0x8463b786e683e7)) (q (w 0x31406581750951 0x14a40ac84dd0306 0x1a1422382e1058a 0x17d2111c4270dce) (w 0x17ec0f981e90422 0xb2108c0ab012a 0x4a40cb830d021e 0x98c12780ed01e2)))))) (q (q (q (q (q (w 0x4d42a985370122 0x8a4134812d0262 0x17d2016c5fb03d2 0x11c42cd80f18446) (w 0x17ec0f485f70b66 0x1d0401683cd05f2 0x2ac0f982110722 0x864083402d812a)) (q (w 0x4c42a980d701da 0x7a40168269025a 0x25405585fb0452 0x4d438e8536805b) (w 0x19ec2fa410f825a 0x102c0fa81f70052 0x134c334856b040e 0x57c33e85f70b66))) (q (q (w 0x5cc3428678832f 0x65a125c4270796 0x2ac2fd81e9046e 0xc540874197812a) (w 0x5e434181b70386 0x154a087c5fb080a 0x824244821903c6 0x77422281bd04ce)) (q (w 0x16cc2028179021e 0x17cc2fd81e90bee 0x8441c887410902 0xb42f981970b36) (w 0x43e055809503e6 0x7cc20286e70be9 0x25405585fb03d2 0x1d0417c80f082f3)))) (q (q (q (w 0x16cc2388179090e 0x7a40f9802d0bee 0xf3405580950bf6 0x35c2f540f1821e) (w 0x14000814c821f 0x1b9c3fa8489022e 0x99c3b28269088a 0x101408785530262)) (q (w 0x12040f485f70b66 0x7cc01680f10b36 0x1605580950bf6 0xb608a8113040d) (w 0x57c33487110ad5 0x2ae0358248812b 0x3e407e80650e25 0x1ac38540f18492))) (q (q (w 0x10a414d863e821f 0x15e435686ea822b 0x135428b8615012e 0x203432085a8812f) (w 0xedc1ba80f500a2 0x1dac0ce41178272 0x4e43638749029b 0x3d4028811702f3)) (q (w 0x65e21e8498822f 0x185a0cec7490c3d 0x3b433141b78802 0x3439c820c8387) (w 0xdd43ef8219001e 0x14430f8096801f 0xc741e8409781ea 0x16a400783bb012e))))) (q (q (q (q (w 0xe7421e861f0c9e 0x4e408b83970736 0x126407a8051101a 0xb12007c3af000a) (w 0x1d7420b409781e2 0xd9c12484e70a2a 0x25c17d831706c2 0x6742b08379021e)) (q (w 0x5e436383b70772 0xeea078c1390f6a 0x25c1bf881307a2 0x15842e6861f021e) (w 0x3c41ce839b072e 0x4e40078471087a 0x3e1d780050932 0x53204bc40b0d81))) (q (q (w 0x180c078c139073a 0x45e007860b0b6e 0x9a20a6c39d0fd1 0x1b1a0bcc23b03be) (w 0x182c08b839d0272 0x1264002400f801e 0x122c0e88434822f 0xaac037828083bb)) (q (w 0x1940f884b283e7 0xd9407c80fd0186 0x137a032c10f0492 0x1c0415642098936) (w 0x5cc2114211852a 0xa5404c845f07ce 0x147407886150c52 0xde418b819d09e2)))) (q (q (q (w 0x1441db83b90ce2 0xfb204cc81301ea 0x12c421181f500ee 0x147411b867703b6) (w 0x5c421183ec80ef 0x2f41238217038a 0x193c2d482190416 0x164430f829500ee)) (q (w 0x13c430a80ed0a3a 0xe5c24c861f087a 0x1404c839d0736 0x3d4028800f075e) (w 0x76c3fa40779026 0x4a4127826504ce 0x13c4048814301da 0xe5c30f871b0a86))) (q (q (w 0xc9418b8395073a 0xe2c1c883bb076e 0x144409807706ea 0xde41db407781ea) (w 0x3c42f04099872e 0x178205ec5d90d8e 0x14403b80bd073a 0xdd43cb407781ea)) (q (w 0x193a186c3b702e3 0x1eb40ab80c1075a 0xe7414284990ab6 0xebc0028077061a) (w 0x172c05e4077801e 0x6740788561021e 0x1ed436383b90132 0x1cfc124813c817b)))))))) (q (q (q (q (q (q (q (w 0x1842078c617058a 0xbec1b0845f0eb2 0x2642ae810f01e2 0xa9c3da86c70772) (w 0x106c1f783da81e3 0x2f414280f1027b 0x3f205ec077001e 0x1d408782c50492)) (q (w 0x17342b0861f1026 0xe6c1ce80990bc2 0xa441af82b681e3 0x126409e80f08523) (w 0x1405e80f1050a 0x65c03b800f075e 0x3e09c83af000a 0x1a1203bc0cb02c9))) (q (q (w 0x15e430640bd884e 0xfec1b640f187f6 0x73c3bd413d87f2 0x3c42bc86eb09aa) (w 0x65e0f982ae82cb 0x1d5a0f9c7930405 0xade24284050ea2 0x3fa186c2850ab5)) (q (w 0xf642aa40238046 0xf642ea430f8926 0xc3c2a443138926 0xc7614a868c861f) (w 0x202c13e83a30b61 0x16e42fb85b30ba6 0x13dc0af875705ce 0xa9c11b8094864b)))) (q (q (q (w 0x16e43ab82e7064a 0x10f4238815f09ee 0xd4c1784325801e 0x14c21b6c6290c62) (w 0x4a43d8808d0162 0x2c61ca824f0912 0x7640bf86cb08a5 0x14dc1b680b104c6)) (q (w 0xab418a806f00e6 0x9e414685bf0556 0x106c1ed85d3052a 0x2c600783250be6) (w 0x95c0cf8225024d 0x2bc05681bf011e 0xdb429b8395011f 0xab4031806f00e6))) (q (q (w 0x49e14a85770b7e 0xd4c3a987f70401 0x18a4318846308be 0xa040f380a0837f) (w 0x13d427f84e3065e 0x28615782dd09aa 0x18c039808f0a6d 0x113422581270142)) (q (w 0x17dc2d9843d0162 0x3b414a83250aee 0x6fc1d083a3072a 0x1fbc2e980f50452) (w 0x4b43fd408f801e 0x23e0078229011e 0x1212050c0a10559 0xc942f9841b011e))))) (q (q (q (q (w 0x3c002859b0fde 0x4a40f78256811f 0x50c19d8091015a 0x28403180730a6e) (w 0x8dc0df83950742 0x3b4047874105f2 0x17dc2d9843d01ea 0x174c14a83250aee)) (q (w 0x3c00287ef0b36 0xe8c1d080a0811f 0x2c431d86288163 0x23c2a9812780ea) (w 0x16cc21e85d3052a 0x1fbc2cd83250bee 0x1eb2047c00f000a 0x55c11b82070182))) (q (q (w 0x17cc04782850ab6 0x143f7859b064a 0x1ee4229408f801e 0x74c0eb82790f1a) (w 0x11f4123821706b6 0x6e4105841b04ae 0x35c36780ed0a96 0x3c00285770432)) (q (w 0x6fe06084c68253 0x1d4156827906b2 0x174c14a81290aa6 0x1e0a094c08f001e) (w 0x35c36786df0372 0x1f6c25341d38432 0x94425881d78a8a 0x7be098826504d2)))) (q (q (q (w 0x158c2f981570619 0x1fd2105c00f0b72 0x43c3b281ef03ae 0x74c2a9820b0262) (w 0x143f7808f0252 0x3c2d985f70bea 0x14b41ec8538800b 0x1de4050408f8926)) (q (w 0x2c4314845f06a2 0x180c14a81268143 0xf6418984250b6e 0x2c6249843d001e) (w 0x98c2d482510cf5 0x1f2434681d904fa 0xfcc03a85710dd2 0x16842cb85c70b3a))) (q (q (w 0xc3c24980b10b26 0x2c611480050792 0x124c2cf83d90c01 0x49c0588482824f) (w 0x191c0028493071e 0xef2058c005071e 0x1441ca83a104ba 0x99c116817a824f)) (q (w 0xe84244812704ba 0x10c415d836d072a 0x16e440386eb038a 0x155440287c70796) (w 0x1442a3854f0aae 0x2c437d8493071e 0x12a412f4127800a 0x1f2413e87790cf6)))))) (q (q (q (q (q (w 0xf2c2dc86eb01e2 0x38410440f185ba 0x4c408780fd0502 0xc7434382dd01e2) (w 0x14bc14a80750ae2 0x4c40e2817c8253 0x17542b785d90f8e 0x1a320bdc1290b56)) (q (w 0xd7c124861d0c32 0x3f405983a30742 0x43c0e286a503c6 0x18043e380750262) (w 0x16ec306857f0bae 0x3c09382cd02f6 0x140588493071e 0x2c6002838f0c8e))) (q (q (w 0x106c14283ef0621 0x79c0a3808e824f 0x4b4241822904d2 0x23e1c784930c96) (w 0xe3c3db86a90e09 0x78c2be417b8926 0x1ed40ce87b70d52 0x1c940bd82cd0eca)) (q (w 0xe54093808f0df6 0xd143258587025a 0x141c784930162 0x23e08b8005801e) (w 0x147413481e90845 0x5cc33d84a7045a 0x1bac3e4827d0ef2 0x4c41e585b90af2)))) (q (q (q (w 0x15c418e86870c16 0x14bc14a812900ea 0x169405086248163 0x92427340a1852a) (w 0x4c408780fd0502 0xc7434382dd022f 0x168c395412780ea 0x16141d084890e66)) (q (w 0x15e4405875704f6 0x181c312815f09ee 0x3043a241298b4a 0x9e420587870fce) (w 0x57c27b82bb0eae 0x182c2d486950796 0x5143d1417b80a2 0x48c3e88555072a))) (q (q (w 0x4a40bd84270426 0x6dc1c7847100a2 0x23c00281b70162 0x92c21380488253) (w 0x7a433e815f022a 0x17742cb85d50bc2 0x4a600281290b56 0x1a1a0bdc0d70f29)) (q (w 0x15c403a831d01e2 0x181c312817b0aba 0x1582078c2950a5e 0x4a40db86fb0162) (w 0x1552058c005011e 0x14a437d81ab095a 0x1b9c3e8868505c2 0x2c421382130616))))) (q (q (q (q (w 0x11c429780f103d2 0x2c6094808f000a 0x1a14078c0490805 0x102c204872907d2) (w 0x17841e584270ece 0x2c42ee85d90baa 0x1ea431440b1800a 0x150c22f83150292)) (q (w 0x4a63e785750fa2 0xaac202827907b5 0x1d4c3a1417b8d06 0x84422f835106a6) (w 0xf041ca86290c62 0xc7c19385430292 0x4a4214817b062a 0x1602094c295071e))) (q (q (w 0x62418f81750056 0x1d418e868703aa 0x1582015c2950ae2 0x18940f4802b0252) (w 0x4a629781b7079a 0x5f615582790fad 0x1bc034839506d9 0x5f418a80a10782)) (q (w 0xa541e6838f001e 0x15740a2852f036e 0x35c10c82728143 0xf34093855d0142) (w 0x47a050c52f052a 0x38c1c280b3016e 0x12dc28481ad035e 0x5d416284d70a52)))) (q (q (q (w 0xfb434287d105c2 0x109c373802b0d72 0x4a405081e90616 0x11c414a81b70a5e) (w 0x622015c3cd001e 0x6ac19582690136 0x135429484ff035a 0x1b9c3e882e1009a)) (q (w 0x13621381e90d0a 0x16ac2ee85d90bc2 0x11c405883cd0056 0x23c00283f5001e) (w 0x180411b856a8057 0x304102865c8137 0x1a404d82790f0e 0x19f40af818900de))) (q (q (w 0x18540f4860d0b76 0x26e30885d70c02 0xac04d86fb0b3d 0x1fd204dc005011e) (w 0x1d9407e81e3078a 0x7a4185813104d2 0x185404d855700ea 0x184430685bb0c02)) (q (w 0x26e002802b0bae 0x18dc38a8021044d 0xa5c11b82630912 0xe3c0f487d102f6) (w 0x16ec2eb86150c1a 0xf8c01b816c8143 0x16f420e82f70112 0x14ec1d583a90c0a))))))) (q (q (q (q (q (w 0x28418a83270782 0xe3c1fa859f028a 0x1430885d70136 0x1904047802b0aae) (w 0x23c015838f0aae 0x1a0c21783b28143 0x2de2a287f48163 0x1a9413487650b7e)) (q (w 0x2c418f8131022e 0x28403a818902ae 0x7a404d83cd0c2a 0x16ec30686110bae) (w 0xae00283f50056 0x14cc27f81550655 0x102c20484f109aa 0x25204dc445088e))) (q (q (w 0x13dc11b875705ce 0x1b143bc40a182be 0x109c11184470746 0x654230805e8163) (w 0x7a411b820304c6 0x1bec05085a481c7 0xa9c303855d0b72 0xcc401282a48143)) (q (w 0x18c3fe82bd0572 0x57c27b818904f2 0x102c20480f0823f 0x1b9c39486bf0d0a) (w 0x7a42d485cf01e3 0x109c0784127836e 0x47c09386fb0ac2 0x23c002802b036e)))) (q (q (q (w 0x7a405840f183d2 0x19042ce40b18c06 0x3c42aa860b0162 0xe3c23880510142) (w 0x141f8802b011e 0xaf402a82b28143 0x1fd424487d880ab 0x7bc3b281e304ce)) (q (w 0x17140db84c30262 0x78a058c6070b72 0x51c1e083950262 0x2c429f81db068e) (w 0xe3c2e286070c4a 0x1401580a1036e 0x17c38b40b1811e 0x99c06f822d0476))) (q (q (w 0x304098869704d2 0xf2c2e680bb056e 0x109c342809a8177 0x47c09380bb0f9a) (w 0x3c2dc81150986 0x2840db838f054e 0x23c002802b07e2 0x182a04dc0b103d2)) (q (w 0x2c404d85b7009a 0xa9c0078471036e 0x1582026c0050056 0x1e5c026409b8c9e) (w 0x136015808f071e 0x30432f80d70b3d 0x1e2c3fa408f8de2 0x4c40f786970eca))))) (q (q (q (q (w 0x130c37880c101de 0x7a430a808f0aae 0x184430685bb0c02 0x3c02685f5000a) (w 0x1342fa838f0f2e 0x136a002c00f0056 0xd4c2c5400f80da 0x13622c85748057)) (q (w 0x1a62047c427091a 0x12fc262849f0a8a 0x2c63e980508143 0xffc1fc86810c35) (w 0x3c634085a08177 0x4561d483870781 0x177a08fc3ab0fc1 0x49e2fe86090b5a))) (q (q (w 0x4a63bc82fd0e69 0xd320aac3810cc1 0xf616582d1007a 0xf41a287970381) (w 0xf0c0a383bf0712 0x1b43c7403d8712 0x3e407f82030086 0xce09a803282f7)) (q (w 0xf20bec0050ae5 0x46404f403d8752 0x4660ef874a813f 0x65611e822f0d5d) (w 0x9a411f82370b4d 0x6be120847e833b 0x70626e80cd0b29 0x53c36383770589)))) (q (q (q (w 0x9542338771073a 0x4fc18484c909b2 0x11402383ea838b 0xf02023c76901fa) (w 0x98c1ba817f0ace 0x145420c41d388f2 0x4ec35541e38612 0x5c60b884788277)) (q (w 0x60a102c0050b31 0x56e0ad8757034e 0x8261a8836906c1 0xe92105c2e505bd) (w 0xdd423d42118c86 0x57c281421386ba 0x80c103845d02e2 0x6c06080d70a9a))) (q (q (w 0x159210bc0170022 0xf2c1ea815f0fbe 0x1f0c1ae850304f2 0x4400d847906ea) (w 0x9341074223802e 0x140cd81530326 0x1eb43348502848f 0x88c22e82470a9a)) (w 0x16342bf823f042e 0x5c008801b000a 0x42f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2150098844208105591415719610859524),(2,2072663),(3,8389402718),(5,1026920227353051161),(7,454903699236659205),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(16,3221397509),(17,2213847997219260760069),(18,1013429776953188487),(19,1135008823070654488),(21,51682885181459),(22,51130847756321),(23,846777897163235461),(25,434193),(26,66800826099900788803485832),(28,13221855373),(29,120959433744517),(30,140754468741339),(35,3800484196624749502471),(36,8523726907),(38,554003234219024457),(40,548888),(41,67627347927078),(42,1044949476249731207),(43,90713736257586),(45,6510313552),(46,999908529421893767),(47,56631426015279),(48,238717170677358600),(50,1012661249297635031498182885401),(59,55530236583941),(67,5435873958800129803247055141994500),(71,4685981958110806876222),(73,999912927468396679),(74,3726584616047455150086),(75,62129185521709),(76,53332421566496),(77,81922072412184),(78,131949851541536),(79,28110477059837889536466952),(80,89160972718468832499482630),(81,68726725271643),(82,52292129844532700460974216),(85,15089828501747556081673),(88,1638467),(91,32038969464750270505459718),(93,16912310325),(94,572019281995980887),(102,69827176136751),(108,110513268105363),(110,62128917037081),(113,34156065577763949670203398),(114,119860593524822),(115,1134991228871409788),(116,125907571515539),(119,47830433693703),(120,810716660591591531),(121,69827377856572),(125,62128782958640),(133,8412544059459062907028),(135,2147688453),(136,563000534983155748),(138,123709756670112),(139,30226355566146064090341384),(140,8388976672),(141,9335097462317819265156),(142,2271899778577775274351287710793772),(143,1013430876330262673),(145,4685981958111276752969),(147,76171218578922891765350472),(148,463918595811434566),(149,4161142809),(151,13745237663752),(155,684626314707345432),(157,4026736657),(158,16107003984),(165,139104395993248),(166,572010484829118496),(167,572010485164728345),(168,490936345016475718),(170,563012082607071292),(173,56631627194406),(178,20937612818534210775861838628795260994),(179,10773348927598967717892),(182,98967590576260),(183,125355869642884),(184,1031434823976042556),(187,1324114368627269638),(188,368672),(189,212947752088533837111596621844),(190,2072739),(192,12684501024),(197,990873288660639780),(199,1806001728584532012),(202,2576175536713622981926657091674158),(203,11953940563712092479558),(204,15638003813),(206,138550545088544),(207,102266259734690),(215,68723033915437),(217,4649079464411789738028),(218,563012083211083824),(219,1966187),(220,101167217877140),(223,9999818777),(224,314473646126991850204943253510),(225,110511187460241),(226,20771337609743961784381291635606388761),(233,37389040472561365600772690234596360231),(234,40135395950617),(235,122406949266705198671249412),(238,906210496653181138927253831743),(241,307042076882518952194490089516),(246,120959433875609),(247,314468809722737116885402304516),(248,1012666085185398941849200246788),(249,17614096554156082120646062487361650708),(253,120897083408414749952999442),(258,16980017204),(260,51133398310982),(261,51132458672198),(264,262472306053458114634320543810),(265,882786899214565436),(267,110511858589783),(275,108099036849946628),(281,8389361723),(282,29140078297108),(292,15089828501747556081668),(299,12819202210),(300,9298172442926566744188),(301,68726724976693),(309,80273342496835),(311,262470492369517729969126883367),(312,12080947341),(313,123707407409300),(314,887298196832829572),(315,896305396087570564),(319,1459208065542299652),(320,1459221259950268420),(324,1044961021121699973),(327,1026932878649892996),(328,4706034071859284243751928628248601),(334,441403896880578610),(335,1004372544080191591),(336,12027736546106405347334),(338,13826056326),(349,55531914469381),(352,277332120402588641210264829996),(354,15053020595190753755202),(355,138553499295951),(356,923326993851793540),(359,932334193106534532),(361,68727664844845),(362,986377388634980484),(363,1324114367955927046),(364,119860593524899),(369,4649056922773817245740),(373,47834259030023),(375,2515298598551167508531403343544364),(376,108099036648620036),(378,68726724984891),(386,38387453479846891496267846),(388,1842030525603495980),(389,572019280922140745),(398,463918595274473497),(406,572025879535558743),(438,31133308234815860010696708),(439,69827377455136),(467,311992929976338370547801489474),(473,43985364615193),(484,139104395993241),(507,76169742915970285777748092),(510,2150158270771006118243477641109550),(522,13429734148748914294828),(527,855785094336774152),(528,1135039063399170220),(529,13503584177088541343790),(533,9932873797),(539,68725651243067),(540,84122774044798),(544,32040297616812779986280454),(548,62129319985199),(551,7583809596),(552,508967235126427693),(555,9445746396615218036881),(567,69825297096763),(584,572019281391763503),(587,32989308690452),(589,1751936540138848260),(591,1769950938648330244),(592,1787965337157812228),(593,1677885457),(594,1751958533056086060),(595,1823994134176776196),(596,1842008532686258180),(597,508960090381426713),(598,40135395934233),(600,222108462825521),(602,1801453046631383046),(604,2576128491365168170659189658861612),(608,30830043532530256342728708),(609,55528558632965),(613,1787960941393371154),(614,1783483730447679532),(615,14352044320389790793794),(616,1819512527466643500),(618,14499618272979467206722),(619,14794766178158820032578),(622,3557138452),(624,563017029805285453),(625,3252549),(626,3318085),(628,120953057542197),(630,3318087),(631,309519165997544756919495245870),(632,14942340130748496445506),(633,3219821),(634,14610298737421724516418),(635,56631627382837),(636,3318097),(637,80273342496875),(638,2271892347914856037619194541916176),(640,68723436593188),(641,1026900988382969956),(642,900800198816596040),(643,563017031214809165),(645,463918595878494230),(646,1134987379439861884),(648,80273342496894),(653,1080944183911415920),(656,80273342496854),(657,80273342496870),(658,684627416702812184),(661,59380406329364),(663,598083),(664,1008886589873487968),(665,1819524075560099884),(670,59926403907592),(674,1823994134646661126),(678,810728206269186100),(694,47833453633555),(696,463918595274121235),(698,495452590436966473),(700,495452590638293065),(702,1026940575633997924),(711,572013783632502857),(714,262463237818372264577114210310),(726,1085493419378811016),(730,8892362091551219982469),(734,125908712800453),(735,47833655312391),(736,59926605307912),(737,2048766033420227578026672261546020),(739,900818887359651892),(743,1080962875139153972),(749,981897982156111924),(764,53330475188249),(775,360328107061862407),(784,68723637968928),(788,463922444504809545),(789,391858252457476103),(790,69827377741886),(791,490925348289396781),(792,463922444504735766),(793,364833905914200072),(794,1013432525396541492),(796,314470321470415540720478142508),(798,60452932304050584812183604),(799,60480052568134),(800,14765432985),(802,53332488618001),(804,15101173961),(806,9445872508951536042172),(808,262470492037476332793191841836),(809,103366442524819),(810,69825498669118),(811,84122774044758),(812,3557179412),(813,68727664771125),(815,6778429460),(818,574464933982412659306904363028),(819,69827377725500),(820,55529364168754),(821,127558718398628),(822,68725651243059),(823,572010484829143110),(824,508960090515644448),(825,1605725),(826,8389533728),(827,3557163040),(829,262474420603587145679784525828),(830,55528894365734),(831,13154549853),(832,68727664902197),(833,7584186448),(834,69826371084375),(835,43985364631577),(836,68727664943149),(839,38387896282777701094899756),(840,563017029805252677),(841,563009333827764284),(845,55528894283784),(846,62126433706001),(847,563000534983155732),(848,68725986730009),(849,7583793184),(850,40134322102292),(851,67623992074260),(853,4026794001),(854,13503584177088541343783),(855,2576128491667288936085707345477676),(856,4026925081),(857,8389001241),(858,277331515939669825596911108140),(859,69827176046639),(860,495452589698629654),(861,8892267488468502978696),(863,60480052568102),(865,1677885448),(867,53332622811168),(868,828761847977156741),(870,981897982156275784),(872,9445746396615486808224),(873,69827377872990),(874,563017031214735420),(875,9933234309),(876,103366442524825),(877,101167217713213),(878,3173137230899041058820),(879,13154820249),(880,572025879736934494),(881,69827377856604),(882,138551150108844),(883,572019282331623472),(884,56631627399206),(885,463926292795432998),(887,262474420751197132015087747076),(888,16980385940),(889,101165808427156),(890,69827377872958),(891,16912269373),(892,138551887462461),(894,314473646016437503046470615084),(895,15302172813),(897,563009333827960868),(899,7674638256168252833801),(900,123314603042287727034376258),(902,87971199090824),(903,32038858743756181790359570),(907,262463237744553761983627837444),(908,69825498669088),(909,119860593524862),(911,122408425186410819356295234),(912,119688342092277903713206338),(913,7674777890300112208007),(914,16980222153),(915,9298059812248247607377),(918,508967237542551600),(919,436900846203641888),(920,16912310332),(923,8389484636),(925,8389115936),(926,2271892346101135253292025345753104),(931,3726634152344821342257),(932,8523702366),(934,68725651120160),(935,572024230469533775),(937,56631425687559),(938,56631627227183),(939,59380540940324),(941,40135395950599),(942,1459210814321369092),(943,59380540940356),(944,119687567288493311217205314),(945,13154820243),(946,8523210784),(949,8523595835),(950,463926291117498400),(952,572024229395554336),(953,563005485335814217),(954,12027664488512367419431),(955,572025879736934462),(956,56631426162767),(958,47830903496711),(959,1463728156904374316),(960,68725651431484),(962,515044718053547161498277707908),(968,6789090952341408063624),(971,15369732297),(972,53332488618009),(974,69827377520690),(975,121504558719036),(978,32038969451241120420904964),(979,8523849820),(980,1013430876397371487),(981,6778544181),(982,15369576596),(983,123153825849411),(985,123708817047700),(987,1153054010859290831),(989,1013430876330598560),(990,81917643235378),(991,4161241113),(992,8389115929),(993,125908846977172),(994,4026925073),(996,6778363912),(997,1153045213625295008),(998,69826572509251),(1000,7584202832),(1002,6510067772),(1005,391830761445163027),(1006,12148048025),(1009,55531914371117),(1010,68723637919792),(1011,262474420603564631530274086916),(1013,69825095983126),(1014,14832099453),(1016,69827176570927),(1017,8301967182756507205777),(1018,222108462850094),(1020,334282198171267017205831082004),(1031,55528357306373),(1033,53331481927712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2737644,get4 s2737644 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2737644 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74a111c15307b9 0x12243108577025a 0x12e431c8395073a 0x1bac20984330862) (w 0x101411185030af2 0x199c23b820905d2 0xa542c1856908ce 0x5c002858d047e)) (q (w 0x5c28880110036 0xe9a0e9c0110036 0x137c21181970646 0xc1c27884cf0a3a) (w 0x15d41f58361039e 0x116c23384690416 0x15a423b847b08b2 0x142c682950b06))) (q (q (w 0xdb424485108447 0x1140bf806f04c6 0x10141f08279055a 0x15ec0a9823f0446) (w 0x142c6857f052a 0x442a382170a0a 0xf02022c01b002e 0xec41ca8577028a)) (q (w 0x117c23c836106ea 0xaac18a83e708b2 0x88c20283e104f2 0x16342bd8153047e) (w 0x13f2037c295000a 0xd8403982090762 0xfac22c845f08f2 0x4a4037843f008a)))) (q (q (q (w 0x9e415582ad05c2 0x15ec111840507c2 0xa542c1856902a6 0x1414002858d047e) (w 0x4400d857f042e 0x74c0cc8547002e 0x4400d82170a0a 0x1162a3857f002e)) (q (w 0x1be13c83cf0425 0x5c008801b0a41 0x74e18086508333 0x19aa022c0450331) (w 0x1b420ccc15307de 0x12242c84213871a 0x15a438f8532842f 0x79417485910b06))) (q (q (w 0xc8c10b872d0886 0x114255813f0ce2 0x79406e804483cb 0x796002852081bb) (w 0x85e1f4877507cd 0x5560be81550b19 0x15940aa8229041d 0xf5a0aac0c102a6)) (q (w 0x1a4a111c7030856 0x55411181ff00de 0x3040be858d080e 0x108417987c280df) (w 0x54c0c9828507c2 0x10f4037857b0182 0x1be0be80dd0ade 0xc6c38480650ae5))))) (q (q (q (q (w 0x11d41dd845b08d2 0xf8420283810266 0x160c2b48153050a 0x5f42c680dd0ade) (w 0x712032c0450af6 0x6d4117823d03a2 0x4fc0f486a304ce 0x15a429585650016)) (q (w 0x101c02283cd0b06 0x5f42c6806f00ca 0x1be0f486b280cb 0x93206ec3870785) (w 0x5560c9819b02fa 0x83c06b806f0a49 0x5f42c6815502a6 0x55600b801b0022))) (q (q (w 0x141413c862b0381 0x12540a9845707c2 0x1b542bd8375087a 0x7c2bb8147080a) (w 0x32410184630d3a 0x199c2c1846708ee 0x8e42b480650b22 0x1534002858d008a)) (q (w 0x5c00d801102aa 0x54e08f82d880cb 0x6c00880650a41 0x1a9c0b84065802e) (w 0x5563d680c10486 0x14ac38180c10cfd 0x554281840702be 0x7a0aac06504ea)))) (q (q (q (w 0x5542864171868e 0xb2416780e5000a 0xb54366806505aa 0x55603282c9059e) (w 0x5f6032827506a9 0x18c03881710569 0x149406083930d86 0x9d416a86df06b2)) (q (w 0x153436682c904ee 0xb24167847102aa 0x1b343cb806505aa 0x19416482cf05aa) (w 0x101c371851080e3 0x9d433980710a06 0x14286407180ca 0xb3c16a80e500e2))) (q (q (w 0x3f2038c0650592 0x1fb41ad41558262 0x1c42928275037e 0x394002850d0a22) (w 0x19416a82c9059e 0xd44051836080e3 0x5f41ba865a82e3 0x143413a86df0a9a)) (q (w 0xb2416780e5000a 0x5f6038806505aa 0x101c2be805707c1 0x9d4121847b080a) (w 0xb3c07280050a1a 0x117403282d50592 0x1b7c2a6405782fa 0x194038827500ae)))))) (q (q (q (q (q (w 0x19413a867f00af 0x11cc0f6854d0f7a 0x5f422e805706ea 0x394002850d00e2) (w 0xb5413a82cf0592 0x514049405780ca 0x10b436940718756 0x1244268409381f6)) (q (w 0x170423b40fb8a66 0xd620bec24503c2 0x17c3b6419381aa 0x19b4334419b8796) (w 0x5060a086aa836b 0x6fe19c83430e35 0x1f9201dc03f0075 0x12c07e403f83d2))) (q (q (w 0x484057404b80ce 0x69c13440a98152 0x12b404a4121835a 0x1dfa0e0c2390e8e) (w 0x130c13f81cd043e 0x716256818304c6 0x137c25281f90935 0xa436141e184fe)) (q (w 0x173430f81e100d6 0x118c0ab85f105d6 0x78638787be80d7 0x1d40f080df02a9) (w 0x187c0e281db00d6 0xbac0e0846107aa 0x17c4002862708c6 0x104411f85cd02ae)))) (q (q (q (w 0x17c400286270826 0x87c0e682e280d7 0x55c30f81830256 0x8bc10f87be8257) (w 0x187c20a850f094a 0x1ac2f880050c4e 0xac148836482ab 0xa141a483ef01be)) (q (w 0x8e413085e10996 0x8cc23c83b3099a 0x55417482e705c2 0x7a40ed85430c4a) (w 0x189c30f812b03ce 0x118c22e85f1000a 0x17fa095c06b0c16 0x4fc2f080630b5a))) (q (q (w 0x48425681890c4a 0x55c09581df0d12 0x11742f880050c4e 0x11da035c06b0c16) (w 0x189c22e806b047e 0x189a035c5f1000a 0x1ac42f88005047e 0x10540c582ea8257)) (q (w 0xb5a0aac4f3093e 0x119405783cb00c6 0x10541e6818b0dfe 0x55425f85450a26) (w 0x12bc04381570182 0x30c05c40878942 0x1df404380df06a6 0xe042ff81470696))))) (q (q (q (q (w 0xbd4110837505d2 0x1894171823308d6 0x7a40ef810f0a86 0x7642e6861f03ce) (w 0x8fc09882650392 0x1ac09580050c4e 0x81c04d406b8be2 0x21e03581570182)) (q (w 0x16d42d6807d0a21 0x214057409b81d2 0x7640f385430292 0xd1404d86ff04d2) (w 0xb8439e409b813a 0x11ec00383bb0736 0x9a423c81e708d2 0xa9c04d85ff0702))) (q (q (w 0x27421e85cd0c3e 0x26e0028627047e 0x1c11982fd0ca1 0xe041dd88130132) (w 0xbec17e83608173 0x1c1a095c2e1065e 0xa4c1e682af0dfe 0xc2428a8651082a)) (q (w 0x5a4031878482ab 0xb9c30582b102d6 0x4ac0aa82db0ee6 0x11a42d484b109f2) (w 0x1e04119847b08b2 0x173430f84790222 0x77c0ed81d902ae 0xe2088c1e70a86)))) (q (q (q (w 0x9bc15640398376 0xe40578063030a 0xe0c1bd835d04f2 0x5241a5811106ea) (w 0x150c04380b90bfe 0x7640f381db03be 0x10f404d85e104d2 0x173430f823f013a)) (q (w 0x1ac2b0862702ae 0x44201cc5f1000a 0x7a41ba8387037e 0x1444067818906ae) (w 0xc404280790bc2 0x189c11f815700c6 0x22a043c5ff000a 0x2b405381b1006e))) (q (q (w 0xe1c38d81bf0122 0x2340524037871a 0x35c288827102da 0xec21c8105019e) (w 0x150c2ff8087006e 0x15842f881350272 0xde01c812d00d6 0x1f1201cc2dd0501)) (q (w 0xa1c0c9403b847e 0x21e068835680d7 0xa2c141863d0b39 0x1c2d3408b8b3e) (w 0x26e14587b28123 0x2761a183390bb5 0x176a006c00d01b5 0x1d5a052c3370682))))))) (q (q (q (q (q (q (w 0x29e20586e70346 0x1b603680670941 0x16a052c3870149 0x166c02dc375062a) (w 0x2360468124815b 0x27429681eb0075 0x169c02d859b070e 0x294056405b840a)) (q (w 0x65a02dc05b0b4a 0x171c155409d89c6 0x2b60ee848e814b 0xc5c24583030555) (w 0x16c1e140af873e 0x35436b405b878e 0x11bc11e86508173 0x119c24786d303a2))) (q (q (w 0x3600a800c81a3 0x1c5a00ac1a504cd 0x36e1e58755008e 0x6ba088c2fb0251) (w 0x1542092c68908ba 0x142e441298192 0x55602b851a8257 0xf6a032c0650b11)) (q (w 0x79c01d41698b7a 0x6260a281148307 0x11ec0e482e10ca1 0x1d34119826904ca) (w 0x4be064812e8317 0x64e087877d0941 0x68e37486ad0c7d 0xbfc20a827d0555)))) (q (q (q (w 0x6c61fd84f10616 0x82c37182e102a1 0xbfc30784a082a3 0xd441a986510362) (w 0x1454369836706c2 0x134418484cd0d5e 0x18b40e886d28363 0x1960cc80648377)) (q (w 0x78a0ccc1470fe5 0xfec16041bf87f2 0x45e13681168383 0x62a068c74901a1) (w 0xfe4078418b8e6e 0x716009815481e3 0x13ba0c8c1910dc9 0xe8c1d080f30fe2))) (q (q (w 0xbf436941dd88ce 0x7441f641e185fe 0xe415641d1839a 0xea406e4039855e) (w 0x78e1c3879681bb 0x7b606981430219 0x15040f386db04d1 0x4320f6c5a703da)) (q (w 0x169c06981ed025a 0x8a40a040d383fa 0x34c03f802f0a82 0x1fe04183f6805f) (w 0x67a041c15d0951 0x194c0dc82250322 0x1b2407340bf817e 0x27c1dd40d3820e))))) (q (q (q (q (w 0x150439381e70282 0x2fc09c850d00f2 0x34a03cc0630b1a 0x8642fe80d7028a) (w 0x86406b80d2813f 0x42406c807e817f 0xbc073407f81ae 0xbe05f809f0202)) (q (w 0x42403f80b900f1 0x27c06b80f5004e 0x2ac07f4027805e 0x1f8c079402f81f2) (w 0xe740dd40798826 0x13f40be811c80ff 0x344157800f01e6 0x13d4070806d0942))) (q (q (w 0x16840a884310c62 0x116c10285a70b26 0xa541f3835306a2 0x18cc157400f88be) (w 0x145c28c84d500da 0xbfc343406d8846 0x164c2d0800f00da 0xf9c0e7835306a2)) (q (w 0x3e22f829507d6 0x54421884d70969 0x1b61a98351052a 0xd1c29681eb0339) (w 0x16e02d83bf025a 0x3ca04fc39b0e5d 0xe7404840ab8242 0x1192048c599040a)))) (q (q (q (w 0x94404740b5816a 0x16a047c12303ba 0x8fc04785970f3e 0x8142d385990b26) (w 0x169c233859f053e 0x16e10284950b4a 0x166a047c5cf0659 0x169c2cc808f00b6)) (q (w 0x1d4c036405b840a 0x18c4314845f001e 0x14b2007c5930b42 0xc541a582af00e6) (w 0x1f042a481450782 0x12240ca866706ea 0x171c0a8800f072a 0x10f42c985a10b2e))) (q (q (w 0x166410285a7075e 0x1bf2007c59f0866 0x94c0d3806d8d5e 0x16843e086b304a2) (w 0x3a047c4670b26 0x16641aa808b0c92 0x166c11f866706ea 0x8142d3805b0122)) (q (w 0xd140528596801f 0x3c31a83c1062a 0x15240a2835504f2 0xdd41bd8383011e) (w 0x166c11f866701e6 0x16642cf805b0122 0x3e2d482050b4e 0xeea02dc1110589)))))) (q (q (q (q (q (w 0x22e1c0823f0316 0x99c0e381cb07d9 0x13841da408f83a2 0x4e4045409186fa) (w 0x29617286908117 0x10da05cc0050ba1 0xdd40da40bf8462 0x34e15182b281a3)) (q (w 0x81a06cc24301e5 0x39e12080f30356 0x179a080c0270abd 0x142f14109800a) (w 0x48e00285e4821b 0x5f6101845d0d01 0x8e4068c0d109d1 0x2e005800e8317))) (q (q (w 0x64634782930361 0x14d20cac39d000d 0x35c007419d8276 0x7400c81c481af) (w 0x6d61c583910357 0x11da0ddc33d0355 0xa920e2c2410c5e 0x2ac299405d80ba)) (q (w 0x8e41c0869e8157 0x72411a81f2839f 0xeda0eec26504d2 0x118c0e241eb86ee) (w 0x7b6002861a838b 0x7ce09880c90469 0x3a0fcc20d001d 0x5ac00741ff8432)))) (q (q (q (w 0x5b60fe816c82d7 0x3a102c641001d 0x6e4007420d8dbe 0x42e085800e8373) (w 0x3a08dc1fd0235 0x1b64007420f8512 0x21e043800e8433 0x3c210fc763001d)) (q (w 0x7f400640f183fa 0x9e013800e801b 0x3a0fec7dd001d 0x564103400f8202) (w 0x87435b83fc8203 0x3cc3a784450146 0x119c28386d30dea 0x6ee19881ba8147))) (q (q (w 0x3a110c2430d3d 0x56429e42238cce 0x5b60de816c844b 0x14d20dec2e90829) (w 0x5140a185e30282 0x86411480d7020e 0x35c0fc816b0cae 0x96c0af81bc820f)) (q (w 0xe4a0a0c18d0a02 0x1184224416b85da 0x90c26e82030b2a 0x6f62fa85fb0bee) (w 0x17b2083c1ff020d 0xb1c002810901c6 0xc54176813d069e 0x1504194864481c7))))) (q (q (q (q (w 0x17f209ec1cf0c46 0xa8c0da813d037a 0x1041ba80e3056a 0x9439181aa8083) (w 0x1e5c14281e3071a 0x1ac074815500fa 0x38e19a8722804b 0xd615a80590069)) (q (w 0xdc41b980eb0119 0x6d40a1803502d6 0x3d4028804101c6 0x1eb4106807d0182) (w 0x1ac0748155004a 0x9da012c2850f2e 0xd615e82b300fa 0x1061dd812d00b9))) (q (q (w 0xe2c0208221024d 0x6415c837106e6 0x30415383cd00fa 0xbb418a83750f5a) (w 0xfbc01a83330f2e 0x9403280e900d6 0xe4a020c285041a 0xd1402082d50236)) (q (w 0x941f7803505da 0x3a4106879700d6 0x5a2012c28500ca 0x157a01ac3930836) (w 0x154a020c541025e 0xeea02cc537025e 0x94350805d826e 0x16403180250082)))) (q (q (q (w 0xd2419980350716 0x18c18a82ed068a 0x9414282b90566 0xa92020c37507de) (w 0x1040028059858e 0x4cc332406b875e 0xa1403581290aa2 0x1ae1ba83ef004a)) (q (w 0x10203ec38f0219 0x106035807d00b2 0xf7c1ed803102d9 0x1042d683ef050a) (w 0x10400687ac8083 0x361428355004a 0x10600c833301a5 0xacc1aa83450069))) (q (q (w 0x19413b82c9059e 0xa14006821f07de 0x10419f8054806b 0x341078285006a) (w 0x1742a9403587de 0x1e6425185368083 0x15418a83490082 0x1eb41aa80c106ea)) (q (w 0x83c01a81e305aa 0xa14032800d043e 0x5f2006c3ef004a 0x30c01740358472) (w 0x2ac132402f8326 0x15623381908083 0x1a02cc39903d5 0x11a41dd808b05fa)))))))) (q (q (q (q (q (q (q (w 0x125a003c38108f2 0x54132405d8456 0x1ad41838048802b 0x71c029406b823a) (w 0x10cc37a40538d6e 0x1f52045c53309a2 0x7fc085408d8a66 0x94c35740ab81ae)) (q (w 0x1ddc37085070092 0x34e2338689084e 0x15842ac80510aae 0x1bf40a387a881c7) (w 0xd241c0837b0aa6 0x3a61ba846700a2 0x4d41bd836f00d9 0x1044074852708ce))) (q (q (w 0x8fc11180f3019a 0x342aa83cb00f2 0x157c233855900a2 0x5fc157406d8aae) (w 0xe8c03584fd0dd2 0x1ae14a81a70dfa 0x1e627a84fd0139 0x78421883a30609)) (q (w 0x98c1698532813b 0x10409a806b00f2 0x8241c0809d09e2 0x8fc33380f3019a) (w 0x1b42a7829502a2 0x1574233855900a2 0x157c071855f0aae 0x1542020c0050ac2)))) (q (q (q (w 0x8a41e48147033a 0x52c249838f0c9a 0x7cc0e4800280d7 0x3e4134804304ca) (w 0xe064823701fe 0x6e40ab8257083d 0x3d4022806303f2 0x3b40ff810303fe)) (q (w 0x1542021c0d7025a 0x10602181310082 0x10e20880a50ebd 0xe6c3b0802f0589) (w 0x11a423d83b705c2 0xe0409983bb08f2 0x6c414a8054805f 0x4c41b740558ed6))) (q (q (w 0x3cc06680550d5e 0x114233823f05a6 0x11418e852280ab 0x13ec02b805480db) (w 0x143428182db04d6 0xa0c1458505000a 0x9d42c882750a42 0x9d413c806c80ab)) (q (w 0x51c08a815280af 0x199c1ba813b003e 0xd1413a8045047e 0x7e02a828f02aa) (w 0x144400f80050b19 0x141200fc2750a42 0x148413a806500ae 0x11413a401f803e))))) (q (q (q (q (w 0x1dc402c84b8808b 0x143411f802e80ab 0x148413584fb000a 0x7e022801f0a62) (w 0x5ea017c1e50a19 0x6ea022c2370262 0xffc0784057868a 0x1960a3811e80b3)) (q (w 0x472036c3f90d69 0x72c02940a587f2 0x33623380cc80a7 0x11a04ec29b0139) (w 0x89407940478796 0x62c01740e38482 0x13740ae86ee81d3 0x90c06082070406))) (q (q (w 0x1414291829506b2 0x55427d826b001a 0x3ae290802f003e 0x3a607580e90a05) (w 0x862075c0690f49 0x3a410640f183fe 0x118c175401f803e 0x147a04ac201012a)) (q (w 0x5940d1835103e2 0x1a1c3bc8571052a 0x3fe14a87730576 0x1abc1a8802b03f5) (w 0xf2c04e804309e2 0x148c0c784d108ce 0x1043b2836f05a6 0x149407484fb04d6)))) (q (q (q (w 0xbc2338521003e 0x45a017c5030a22 0xc7415782dd00ea 0x1d41e68523052a) (w 0x554017800d0a0a 0xbe290801f0a4a 0x32411b80230005 0x172430d80038262)) (q (w 0x1a6c075867c8047 0x3ae27380388087 0x40e2f780f30be1 0x157a085c37b09dd) (w 0x5040204117800a 0x1e208dc36f0466 0x22c25882d30076 0x54427885130236))) (q (q (w 0x27423382950b1e 0x17f42fb85b301a6 0x62c055403b821a 0xec2e980250be6) (w 0x17d408685fd01da 0x8c424b403b8bfe 0xd9418083628117 0x140404182c48157)) (q (w 0xa02041c4ef081a 0x13d400085bf09c6 0x6203840d0106 0x74a041c0410ce9) (w 0x123431f86d300be 0x17e23383cb0c72 0x436209816307a5 0x3a207fc3cb01fd)))))) (q (q (q (q (q (w 0x3a6009801d0032 0x7400c8013005d 0x6606e83ab0027 0xf1c1e1838700ad) (w 0xee01d85e2803b 0x157a02bc36b0539 0x1b401a411b8046 0x4e404c40358116)) (q (w 0x47601d85528133 0x157a08fc1750eb5 0x57c04a41278106 0x4a62728196812b) (w 0xba003c23f000d 0x4600d8011002e 0x96a003c139000d 0x1a9200bc18d014a))) (q (q (w 0x1a00dc07500c2 0x35400f406180a2 0x73433d8440803f 0x99c010821d0352) (w 0x7a435181d5095a 0x6cc01f40d58d4a 0x5d40c2412f8fa2 0xa04057406980d2)) (q (w 0x144c0ae80a509ca 0x8c40a085010cd2 0x119c0c681f504b6 0x402057c37706fa) (w 0x440cf41018482 0x4600882568267 0x14e0b98053030d 0x7a09ac19309e9)))) (q (q (q (w 0x94304401f819e 0xbbc37340cf8abe 0x4de0f48427017a 0x182a09dc7b70025) (w 0x165209ec5e1001a 0x9240754143819a 0x1f243f3866881d7 0x153c00685548297)) (q (w 0x33e06785de82a7 0x55611c80d102a5 0x184a0abc1a508a1 0xd441d341098212) (w 0x7a4098801a82c7 0x46e002811a8037 0x3aa098c0050c4d 0x185c00140eb81ee))) (q (q (w 0xa00dc01b0b8a 0x74437a40f78b8a 0x54407386390ca2 0x22c14a809d0b1e) (w 0x39e00d85508117 0x34e2ac805101a5 0x89c1b2816306cd 0x7340c3875b0552)) (q (w 0x4bc1718319063e 0x8401f812500a2 0x6c2ab416383d2 0x6c08b80e682cb) (w 0x744059800082d3 0x109c3bb80a30d72 0xa54185858f0116 0x5940b480e70ac2))))) (q (q (q (q (w 0x6c028855d0ab2 0x2c406480448003 0x2b200dc11b054e 0x2fa022c5190e42) (w 0xcb42fb408b815e 0x16400140a387f6 0x6e153801b0162 0xe2056c0050bf9)) (q (w 0x12f424d84e500ce 0x1cbc27840398976 0x4e440987190e3e 0x23611b808d00cf) (w 0x19ba057c3cb0219 0x1542073c467038a 0x6c2ab410d8036 0x1fc04584d08237))) (q (q (w 0x1cc02986508117 0x5e0a88079002e 0x5c0af850100bd 0x2740a884f10116) (w 0x16a00bc2950b1e 0xa54036819702e2 0x4a2029c30909ce 0x50405285130222)) (q (w 0x2fc12d820b0412 0x1cc03c405b852a 0x5c05780e301ce 0xa542c7809d02a2) (w 0x76c0e88262802f 0x11e4211804c80e7 0xc2415f820b0a3e 0x5c14a805b00a6)))) (q (q (q (w 0x19a413e87e6802f 0x5e00b84f70dd6 0x7dc01082f10a15 0x6bc0ef806908c6) (w 0x1cc00b81590202 0x45c08d82950472 0x6c0288559021a 0xa000c001087a)) (q (w 0x7b42f4401b8b66 0x142d780030043 0x14e03585ec809b 0x62011c04d0045) (w 0xa8200cc01d0426 0xd443f5836101c2 0x6200ec2c30742 0x12540f48269025a))) (q (q (w 0x62c2f2800d0bda 0x174401184710472 0x1a8400d40198002 0x6601180190bd2) (w 0xd200dc2390285 0x1f342dd40358202 0x1eac2db800d0b8a 0x6a026c0590006)) (q (w 0x16ac2ec80ef0202 0x8c00c80c9009a 0x3407b40198002 0x3430b401b8c16) (w 0x6e0c5860b0036 0x6c2ec85ab0005 0x1bc00c80230002 0x55408b40038046))))))) (q (q (q (q (q (q (w 0x600180010aa2 0x45c00080d30ab9 0x158400185570aa2 0xf242f740018006) (w 0x5e404640038076 0x407a80510272 0x1784012860a8033 0x400185ec8037)) (q (w 0x9400c85d08047 0x96000803b0bd2 0x174406081c30a69 0x400c865f0066) (w 0x17bc01281230bd2 0x662f880010076 0x1bc406087f9003d 0x42f480f500a2))) (q (q (w 0x8dc1d780230bde 0x18200cc5f10032 0x8e00c800101ea 0x624060809b01c9) (w 0xdd41c1803500ca 0x641218667019a 0xcc29a834b079a 0x17b400080230076)) (q (w 0x62c2f240258be2 0x3ea012c019004a 0xdec10884f100ba 0x24c206840f0226) (w 0x17c408182690cce 0x17a400080f500a2 0x7a400c824308e2 0x170a00cc023004a)))) (q (q (q (w 0x19a415f846103ea 0x33c0ed815f012a 0x8dc09c80070cee 0x407a80510132) (w 0x401d8019000a 0x19a414085be8047 0x32c06281f50952 0x13d40ee865109c6)) (q (w 0x5e404f81db058a 0x4e405d86771026 0x3d40288099046e 0x64000803b000a) (w 0x21438640238046 0x197c2a080c10292 0x3d406785df0066 0x8c0008019000a))) (q (q (w 0x5e41b7806c804b 0x3341c180350226 0xd612180d90cce 0x9412180d10036) (w 0x944085403b8002 0x36433380cd0126 0x90c00080f500a2 0x6c026c1e9007e)) (q (w 0x90c01d800101a2 0xe341aa4025804a 0x9ca01dc0130b7a 0x1c40cc801f042a) (w 0xd2c0c480ed0076 0x6400280330a82 0x130200fc0010046 0x10c17580630296))))) (q (q (q (q (w 0x31423181f5020a 0x1dc32f86690182 0x3b400f860902be 0xcc11b85410292) (w 0x8c00280f500a2 0x8400c80250002 0x7e00c80050c46 0x6840ed80170c29)) (q (w 0x144127801104c6 0x14398802501ea 0x90c00080d1006a 0x662008c01f0032) (w 0x62401d801101da 0xcc2a1860b0696 0x401180d1006a 0x1892008c01f0486))) (q (q (w 0x90c0688011006a 0x1f2c0744011803e 0x66424a80dd04b2 0x1504096824f01da) (w 0xcc11b86a3089e 0x40118019000a 0x58a00bc011087a 0x407a869f017e)) (q (w 0x90c3988023075e 0x1340128019000a 0x128200fc011002e 0xc640e684f50eb6) (w 0x196409782e303ee 0xb4089815d00ba 0x13400f837b0706 0x14401f81e90d46)))) (q (q (q (w 0x494012800101ea 0x5c12187310022 0x41a000c019000a 0x460008027000a) (w 0xa5407e802901d5 0x5e03a831d0d4a 0x6b42238111026d 0x189c0f486e7084e)) (q (w 0x177c00686230d46 0x17bc0208109002e 0x1724008855f079a 0x55c0df40198002) (w 0x1d9435186e70642 0x1040f480490fa2 0x17e200fc001084e 0x19c0bc87f50a66))) (q (q (w 0x4fc3b282a70162 0x2e401080050aa2 0x17c4008800d0032 0x422011c019000a) (w 0x8c2f683cd003e 0x17c200fc019000a 0x7e00c801f000a 0x1a94061811f01a9)) (q (w 0x1e5c0f485af0172 0x1f402980410212 0x1544010801f0bc6 0x400c80050022) (w 0x6625e81668023 0x7e00081070aa1 0x8a41ba86670035 0x441e680f1040a)))))) (q (q (q (q (q (w 0x49c2ae401b8002 0x11c41e6801b02a6 0xda00dc0010022 0x8a410283750cce) (w 0x8e00081fd01e2 0x163c0a8836f0ca1 0x158414a808f013a 0x156402880410232)) (q (w 0x6c01185570002 0x1b200dc01f0022 0x199c07983830242 0x8e00685d0803f) (w 0x8c008806f0bd9 0xa6401c81668047 0x43c2f386dd0096 0x10435280fd0166))) (q (q (w 0x415380b100ea 0x8e00d83cd0046 0x1be408781ef0279 0xf3400685ab0bb2) (w 0x36008877d08e2 0x8fc08781ef0c49 0x340db877d0b8a 0x44020806f0022)) (q (w 0x36011801b0002 0x15140ed81770031 0x1bdc13480a1021e 0x1df407e801701be) (w 0x1d423880410d4a 0x8c00680010a5e 0x3600d8011079a 0x4603d8081005d)))) (q (q (q (w 0x132a00bc0010371 0x438740198002 0x2e000800a8037 0x7f2011c001010d) (w 0x400740258002 0x9e00080d6801f 0x102014c00103fd 0x4102402d8002)) (q (w 0xce00080f0805f 0x70a000c0010105 0x1e4429a4035804e 0x9a401881e701da) (w 0xa400b822902de 0xb401380250066 0x2c2a84017801a 0x5e2f1800d002e))) (q (q (w 0xb42a881810065 0x3e002800e8063 0x56c00d4033802e 0x1a1402b836107ca) (w 0xf2c1ce83510caa 0x4fc36381348073 0x70440784a08077 0x11b43428039008a)) (q (w 0x5340a786c70076 0x1d943be802b0ed6 0xe74304861b0b92 0x5c002800d027e) (w 0x46402a40338066 0xe74233809100fe 0x5c051802d0073 0xe201fc03300a2))))) (q (q (q (q (w 0x4fc00b87af0146 0x5a019c033007e 0x48c3044039832a 0x2f400e403f801a) (w 0x53424f803b09d6 0x19c43be84c30056 0x7a43a4803f0b92 0xb40078005073a)) (q (w 0x7601c80170066 0xce00e80ad002d 0x130c23283510b85 0x66253801902c2) (w 0x37c1a980b501f1 0x16cc1e5809d0032 0x1334268811d0efa 0x17cc23382d30eca))) (q (q (w 0x74016836f0bee 0xa8200cc00d002e 0x15b407e80ab00ea 0xe63be80df06a6) (w 0x133427680190326 0xb41b7876509a2 0x16cc08e85f305a6 0x7401984670bee)) (q (w 0x7a00bc00d002e 0xfc016836f047e 0x6601f823f019a 0xebc2f680030aa1) (w 0x15443f6802e8007 0x4ea001c0170006 0x124c01e838f0e4a 0x179a00ec0170bde)))) (q (q (q (w 0x31c06186dd008e 0x174403a86a501fa 0x16bc00c8003003a 0x17c2f34003805a) (w 0x8fc333838306f6 0x16bc00c836f05a6 0xc233802d0bd2 0x9c37940038bda)) (q (w 0x3c001401d828a 0x2dc3ed80da803f 0x54133810f045a 0x1df409581ed04ca) (w 0x75c2994015805a 0x7b400a8179021e 0x1d9400f877d0256 0x560018019005a))) (q (q (w 0x1fd42768039094d 0x7b400a810f03de 0x1d9400f877d0256 0x155a00ac003005a) (w 0x1e9c1c1837b00be 0x7e016855906de 0x5423382d30052 0x7a013c0510032)) (q (w 0xb4c00b8027003a 0x14400c801508ce 0x2400d879c802f 0x1f04087873103de) (w 0x1d943be8471047e 0x6423382d3005a 0xe00a80170006 0x1a9410b40098062))))))))) (q (q (q (q (w 0xbec29984ed0a8a 0x111c05386bf009e 0x2421383cb07ce 0x179413385e90b5e) (w 0x34016800303d2 0x400140098bce 0x139c3ae80968003 0x128425480d5099a)) (q (w 0x1a0c22284890056 0x8743b281ed0256 0x3c3be84c30d46 0xc01681e904ce) (w 0x129a00ac009007e 0x102429986af0056 0x130c3be80150816 0x1a8c133821d001e))) (q (q (w 0x4ac016876503d2 0x2401f800303da 0xd42a140018002 0x17842f881310306) (w 0x189a001c0010ac2 0x17340058005000e 0x16001800d0002 0x2a435d80890265)) (q (w 0x1eec1e080110026 0x8cc08a83750046 0x76417181470436 0x60c35981c90a86) (w 0x4c401681190e76 0x17c431283450c3e 0x142ff80010bc2 0x1582001c0010006)))) (q (q (w 0x160008037004a 0x17c409880ff0c29 0x34000860b0b9a 0x422001c0050006) (w 0x87411d82e30336 0x7a4010826704d2 0x401f8003005a 0x1680030cea)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h20 h27 h28 h32 h44 h52 h58 h59 h64 h78 h79 h91 h96 h106 h108 h122 h123 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2737644 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 (R u85 Z2736 85) 101),(R Z4141 u115 115)⟩,⟨Z180,(R Z1737 u42 42),(R (R Z3206 u122 122) u125 125),Z180⟩,⟨Z597,(R u37 Z1969 37),Z3691,Z597⟩,⟨(R u20 Z1001 20),(R u14 Z2345 14),Z4005,(R u20 Z1001 20)⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1461 21),Z2802,(R Z4161 u127 127)⟩,⟨Z385,Z1788,Z3321,Z385⟩,⟨(R u79 Z759 79),Z2025,Z3854,(R u79 Z759 79)⟩,⟨Z1076,Z2394,Z4044,Z1076⟩⟩,⟨⟨Z88,Z1518,Z2863,Z88⟩,⟨Z459,(R u37 Z1874 37),Z3501,Z459⟩,⟨(R u32 Z797 32),Z2051,Z3916,(R u32 Z797 32)⟩,⟨(R u85 Z1111 85),(R Z2483 u108 108),Z4093,(R u85 Z1111 85)⟩⟩,⟨⟨Z139,(R u32 Z1620 32),(R u57 Z2927 57),Z139⟩,⟨Z521,(R u37 Z1908 37),Z3633,Z521⟩,⟨(R u20 Z899 20),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3939 u127 127),(R u20 Z899 20)⟩,⟨(R u20 Z1194 20),(R (R Z2592 u113 113) u122 122),(R Z4113 u127 127),(R u20 Z1194 20)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R (R Z1336 u89 89) u122 122),Z2765,Z4146⟩,⟨Z289,Z1754,Z3231,Z289⟩,⟨(R Z615 u108 108),(R u37 Z1974 37),Z3746,(R Z615 u108 108)⟩,⟨(R (R (R (R u20 Z1015 20) u28 28) u52 52) u148 148),Z2358,Z4010,(R (R (R (R u20 Z1015 20) u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z44 1),Z1500,Z2812,(R u1 Z44 1)⟩,⟨Z402,Z1825,Z3327,Z402⟩,⟨(R u79 Z775 79),Z2031,Z3898,(R u79 Z775 79)⟩,⟨(R u21 Z1081 21),(R u79 Z2412 79),(R Z4049 u127 127),(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z100 1),Z1544,(R (R (R Z2885 u52 52) u64 64) u184 184),(R u1 Z100 1)⟩,⟨(R u14 Z471 14),(R u101 Z1890 101),Z3517,(R u14 Z471 14)⟩,⟨Z821,Z2056,Z3923,Z821⟩,⟨(R u21 Z1131 21),(R Z2487 u108 108),Z4099,(R u21 Z1131 21)⟩⟩,⟨⟨(R u20 Z151 20),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u57 Z3111 57),(R u20 Z151 20)⟩,⟨(R u91 Z541 91),(R u37 Z1913 37),Z3642,(R u91 Z541 91)⟩,⟨Z927,(R u37 Z2278 37),Z3991,Z927⟩,⟨(R u32 (R u20 Z1200 20) 32),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z4127 u107 107),(R u32 (R u20 Z1200 20) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1340 u122 122),Z2770,(R Z4150 u115 115)⟩,⟨(R u79 Z335 79),Z1765,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u79 Z335 79)⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1996 101),Z3811,(R (R Z669 u69 69) u78 78)⟩,⟨(R u85 Z1060 85),(R u106 Z2372 106),(R Z4016 u127 127),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z64 65),Z1507,Z2823,(R u65 Z64 65)⟩,⟨Z406,(R (R (R Z1844 u44 44) u52 52) u164 164),Z3380,Z406⟩,⟨(R u32 (R u14 Z789 14) 32),Z2042,Z3905,(R u32 (R u14 Z789 14) 32)⟩,⟨(R u85 Z1103 85),Z2437,(R Z4084 u107 107),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1557 32),Z2906,(R u65 Z116 65)⟩,⟨(R u106 Z495 106),(R u101 Z1895 101),Z3524,(R u106 Z495 106)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u57 Z2076 57),(R Z3930 u107 107),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1144 21),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z4104 u107 107),(R u21 Z1144 21)⟩⟩,⟨⟨(R u20 Z158 20),(R u37 (R u1 Z1677 1) 37),Z3158,(R u20 Z158 20)⟩,⟨(R u91 (R u79 Z550 79) 91),(R u101 Z1938 101),Z3661,(R u91 (R u79 Z550 79) 91)⟩,⟨Z936,(R u101 Z2304 101),(R Z3997 u107 107),Z936⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z2695 u84 84) u115 115) u124 124),(R (R Z4132 u107 107) u127 127),(R (R Z1229 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u91 Z1423 91),Z2778,Z4155⟩,⟨Z353,Z1775,(R (R (R Z3315 u96 96) u124 124) u127 127),Z353⟩,⟨(R u14 Z691 14),Z2017,Z3821,(R u14 Z691 14)⟩,⟨(R u85 Z1068 85),Z2385,(R Z4040 u107 107),(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1513 32),Z2832,(R u65 Z68 65)⟩,⟨(R Z429 u137 137),(R Z1868 u108 108),Z3446,(R Z429 u137 137)⟩,⟨(R u32 (R u14 Z793 14) 32),Z2046,Z3910,(R u32 (R u14 Z793 14) 32)⟩,⟨(R u85 Z1107 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4088,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u91 (R u79 Z1596 79) 91),(R u57 Z2923 57),(R u65 Z127 65)⟩,⟨(R u106 Z505 106),(R u101 (R Z1904 u69 69) 101),Z3608,(R u106 Z505 106)⟩,⟨(R u20 Z894 20),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3934,(R u20 Z894 20)⟩,⟨Z1182,Z2583,Z4108,Z1182⟩⟩,⟨⟨Z172,Z1712,(R (R (R Z3181 u58 58) u64 64) u190 190),Z172⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1958,Z3668,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R (R Z985 u84 84) u115 115),(R u14 Z2333 14),Z4001,(R (R Z985 u84 84) u115 115)⟩,⟨(R u57 Z1254 57),(R u37 (R u21 Z2710 21) 37),Z4136,(R u57 Z1254 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 (R u85 Z2742 85) 101),Z4142⟩,⟨Z182,(R u106 Z1749 106),(R (R Z3207 u122 122) u125 125),Z182⟩,⟨Z612,(R u37 Z1970 37),Z3692,Z612⟩,⟨(R (R (R (R u20 Z1011 20) u28 28) u52 52) u148 148),(R u14 Z2349 14),Z4007,(R (R (R (R u20 Z1011 20) u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1475 85),Z2803,Z4163⟩,⟨Z396,Z1798,Z3322,Z396⟩,⟨(R u79 Z771 79),Z2028,Z3866,(R u79 Z771 79)⟩,⟨(R u21 Z1077 21),Z2399,Z4045,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u14 Z1519 14),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u1 Z90 1)⟩,⟨(R u14 Z460 14),(R u37 Z1879 37),Z3503,(R u14 Z460 14)⟩,⟨(R u79 Z808 79),Z2052,(R Z3917 u127 127),(R u79 Z808 79)⟩,⟨(R u85 Z1112 85),(R Z2484 u108 108),Z4094,(R u85 Z1112 85)⟩⟩,⟨⟨Z141,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u57 Z2928 57),Z141⟩,⟨(R (R Z533 u15 15) u27 27),(R u37 Z1909 37),Z3635,(R (R Z533 u15 15) u27 27)⟩,⟨Z901,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3983,Z901⟩,⟨(R u32 Z1196 32),(R Z2593 u122 122),(R Z4124 u107 107),(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1337 u89 89) u122 122),Z2766,(R Z4147 u127 127)⟩,⟨(R (R Z298 u69 69) u78 78),(R u106 Z1755 106),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R Z298 u69 69) u78 78)⟩,⟨(R Z616 u108 108),(R Z1983 u167 167),Z3752,(R Z616 u108 108)⟩,⟨(R u21 Z1045 21),(R u106 Z2361 106),Z4013,(R u21 Z1045 21)⟩⟩,⟨⟨(R u1 Z45 1),(R u32 Z1501 32),Z2813,(R u1 Z45 1)⟩,⟨Z403,(R (R (R Z1839 u44 44) u52 52) u164 164),Z3328,Z403⟩,⟨(R u79 Z776 79),Z2033,Z3899,(R u79 Z776 79)⟩,⟨(R u21 Z1083 21),(R u79 Z2417 79),Z4079,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1547 u78 78) u96 96),Z2902,(R u1 Z102 1)⟩,⟨(R u14 Z476 14),(R u101 Z1891 101),Z3519,(R u14 Z476 14)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2057,Z3926,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1133 21),(R u57 Z2490 57),Z4100,(R u21 Z1133 21)⟩⟩,⟨⟨(R u20 Z155 20),Z1659,(R u57 Z3112 57),(R u20 Z155 20)⟩,⟨(R u79 Z543 79),(R u37 Z1914 37),Z3644,(R u79 Z543 79)⟩,⟨Z929,(R u37 Z2281 37),Z3992,Z929⟩,⟨(R u32 Z1202 32),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z4128 u107 107),(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u91 Z1372 91),Z2771,(R Z4152 u115 115)⟩,⟨(R u79 Z344 79),Z1770,Z3304,(R u79 Z344 79)⟩,⟨(R u14 Z684 14),(R u101 Z2000 101),Z3816,(R u14 Z684 14)⟩,⟨(R u85 Z1061 85),(R Z2379 u78 78),Z4036,(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u14 Z1510 14),Z2824,(R u65 Z65 65)⟩,⟨(R u1 Z408 1),(R Z1865 u108 108),Z3424,(R u1 Z408 1)⟩,⟨(R u14 Z790 14),Z2043,Z3906,(R u14 Z790 14)⟩,⟨(R u85 Z1104 85),Z2450,Z4085,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1562 32),Z2908,(R u65 Z117 65)⟩,⟨Z499,(R u101 Z1896 101),Z3525,Z499⟩,⟨(R u85 (R u65 Z862 65) 85),(R u57 Z2080 57),Z3931,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1156 85),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4105,(R u85 Z1156 85)⟩⟩,⟨⟨(R u20 Z160 20),(R u37 (R u1 Z1678 1) 37),Z3168,(R u20 Z160 20)⟩,⟨(R u91 (R u79 Z555 79) 91),(R u101 Z1939 101),Z3663,(R u91 (R u79 Z555 79) 91)⟩,⟨(R u20 Z943 20),(R u101 Z2311 101),(R Z3998 u107 107),(R u20 Z943 20)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R (R Z2697 u84 84) u115 115) u124 124),Z4133,(R (R Z1230 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1447,Z2790,Z4158⟩,⟨Z371,Z1782,Z3317,Z371⟩,⟨(R (R u14 Z692 14) u142 142),Z2019,Z3823,(R (R u14 Z692 14) u142 142)⟩,⟨(R u85 Z1069 85),Z2387,Z4041,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u32 (R u14 Z1514 14) 32),Z2842,(R u65 Z69 65)⟩,⟨(R u65 Z434 65),(R Z1869 u108 108),Z3488,(R u65 Z434 65)⟩,⟨(R u32 Z794 32),Z2047,(R Z3911 u115 115),(R u32 Z794 32)⟩,⟨(R u85 Z1108 85),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4089 u115 115),(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1608 32),(R u57 Z2924 57),(R u65 Z128 65)⟩,⟨(R Z506 u78 78),Z1905,Z3610,(R Z506 u78 78)⟩,⟨(R u20 Z896 20),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3935,(R u20 Z896 20)⟩,⟨(R u32 (R u20 Z1187 20) 32),(R (R Z2588 u113 113) u122 122),Z4109,(R u32 (R u20 Z1187 20) 32)⟩⟩,⟨⟨Z174,Z1724,(R (R (R Z3184 u58 58) u64 64) u190 190),Z174⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 Z1959 37),Z3670,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u20 Z990 20),(R u14 Z2339 14),Z4002,(R u20 Z990 20)⟩,⟨(R Z1256 u27 27),(R u37 (R u21 Z2716 21) 37),Z4137,(R Z1256 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2753,Z4143⟩,⟨Z185,(R u106 Z1752 106),(R (R Z3209 u122 122) u125 125),Z185⟩,⟨(R Z613 u108 108),(R u37 Z1971 37),Z3694,(R Z613 u108 108)⟩,⟨(R (R (R (R u20 Z1013 20) u28 28) u52 52) u148 148),(R Z2350 u42 42),Z4008,(R (R (R (R u20 Z1013 20) u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z40 1),(R u85 Z1481 85),Z2806,(R Z4164 u127 127)⟩,⟨Z400,(R (R Z1817 u107 107) u115 115),Z3323,Z400⟩,⟨(R u79 Z772 79),Z2029,Z3868,(R u79 Z772 79)⟩,⟨(R u21 Z1078 21),(R Z2404 u15 15),Z4046,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u14 Z1520 14),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u1 Z91 1)⟩,⟨(R u14 Z465 14),(R u37 (R Z1888 u5 5) 37),Z3505,(R u14 Z465 14)⟩,⟨(R u79 Z810 79),Z2054,Z3920,(R u79 Z810 79)⟩,⟨Z1129,Z2485,Z4095,Z1129⟩⟩,⟨⟨(R u20 Z149 20),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u20 Z149 20)⟩,⟨(R (R Z538 u15 15) u27 27),(R u37 Z1910 37),Z3639,(R (R Z538 u15 15) u27 27)⟩,⟨Z903,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3984,Z903⟩,⟨(R u32 Z1197 32),Z2613,(R Z4125 u107 107),(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R Z1338 u89 89) u122 122),Z2767,(R Z4148 u115 115)⟩,⟨(R u79 Z331 79),(R u106 Z1758 106),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u79 Z331 79)⟩,⟨(R Z617 u108 108),(R u101 Z1986 101),Z3756,(R Z617 u108 108)⟩,⟨(R u21 Z1046 21),(R u106 Z2366 106),Z4014,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z62 65),(R u32 (R u14 Z1503 14) 32),Z2814,(R u65 Z62 65)⟩,⟨Z404,(R (R (R Z1842 u44 44) u52 52) u164 164),Z3351,Z404⟩,⟨Z777,Z2034,Z3901,Z777⟩,⟨(R u21 Z1085 21),(R (R Z2429 u107 107) u127 127),Z4080,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1550 u78 78) u96 96),Z2903,(R u1 Z103 1)⟩,⟨Z488,(R u101 Z1892 101),Z3521,Z488⟩,⟨(R u21 (R u1 Z842 1) 21),Z2060,Z3927,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1140 21),Z2541,(R Z4101 u127 127),(R u21 Z1140 21)⟩⟩,⟨⟨Z156,(R u37 (R u1 Z1666 1) 37),(R u57 Z3117 57),Z156⟩,⟨(R u91 (R u79 Z544 79) 91),(R u101 Z1933 101),Z3649,(R u91 (R u79 Z544 79) 91)⟩,⟨(R Z930 u84 84),(R u37 Z2284 37),Z3993,(R Z930 u84 84)⟩,⟨Z1218,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z4129 u107 107),Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u123 (R u91 Z1374 91) 123),Z2776,(R (R Z4153 u115 115) u127 127)⟩,⟨(R u79 Z346 79),Z1773,(R (R (R Z3312 u96 96) u124 124) u127 127),(R u79 Z346 79)⟩,⟨(R u14 Z687 14),Z2011,Z3817,(R u14 Z687 14)⟩,⟨(R u85 Z1064 85),Z2382,Z4037,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z66 65),(R u32 Z1511 32),Z2829,(R u65 Z66 65)⟩,⟨(R u1 Z414 1),(R Z1866 u108 108),Z3427,(R u1 Z414 1)⟩,⟨(R u32 (R u14 Z791 14) 32),Z2044,(R Z3908 u107 107),(R u32 (R u14 Z791 14) 32)⟩,⟨(R u85 Z1105 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4086,(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1579 u15 15) u27 27),Z2909,(R u65 Z118 65)⟩,⟨(R u106 Z500 106),(R u101 Z1898 101),Z3557,(R u106 Z500 106)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3932,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1167 85),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4106,(R u85 Z1167 85)⟩⟩,⟨⟨(R u20 Z161 20),(R u101 (R u65 Z1692 65) 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u20 Z161 20)⟩,⟨Z565,(R u101 Z1940 101),Z3665,Z565⟩,⟨(R u20 Z946 20),Z2329,Z3999,(R u20 Z946 20)⟩,⟨(R u57 Z1242 57),(R (R (R Z2698 u84 84) u115 115) u124 124),(R Z4134 u115 115),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1449 21),Z2796,Z4159⟩,⟨(R Z378 u136 136),Z1785,Z3318,(R Z378 u136 136)⟩,⟨(R (R u14 Z693 14) u142 142),Z2022,Z3824,(R (R u14 Z693 14) u142 142)⟩,⟨(R u85 Z1073 85),Z2388,Z4042,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1515 32),Z2859,(R u65 Z70 65)⟩,⟨(R u65 Z437 65),(R Z1870 u108 108),Z3495,(R u65 Z437 65)⟩,⟨Z795,Z2048,Z3913,Z795⟩,⟨(R u85 Z1109 85),Z2463,(R Z4090 u115 115),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1609 32),(R u57 Z2925 57),(R u65 Z129 65)⟩,⟨Z512,(R u37 Z1906 37),Z3613,Z512⟩,⟨(R u20 Z897 20),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3936,(R u20 Z897 20)⟩,⟨(R u32 Z1191 32),(R (R Z2589 u113 113) u122 122),Z4110,(R u32 Z1191 32)⟩⟩,⟨⟨Z176,Z1728,Z3200,Z176⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 Z1960 37),Z3689,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u20 Z992 20),Z2343,(R Z4003 u115 115),(R u20 Z992 20)⟩,⟨Z1288,(R u37 (R u21 Z2719 21) 37),Z4139,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2764,Z4144⟩,⟨(R Z270 u5 5),(R u106 Z1753 106),(R Z3210 u122 122),(R Z270 u5 5)⟩,⟨(R Z614 u108 108),(R u37 Z1972 37),Z3696,(R Z614 u108 108)⟩,⟨(R (R (R (R u20 Z1014 20) u28 28) u52 52) u148 148),(R u106 Z2356 106),Z4009,(R (R (R (R u20 Z1014 20) u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1487 85),Z2811,(R Z4167 u127 127)⟩,⟨Z401,Z1818,Z3325,Z401⟩,⟨(R u79 Z773 79),Z2030,Z3895,(R u79 Z773 79)⟩,⟨(R u21 Z1080 21),(R Z2406 u15 15),Z4048,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1533,(R (R (R Z2884 u52 52) u64 64) u184 184),(R u1 Z92 1)⟩,⟨(R u14 Z470 14),(R u101 Z1889 101),Z3506,(R u14 Z470 14)⟩,⟨(R u79 Z812 79),Z2055,Z3921,(R u79 Z812 79)⟩,⟨(R u21 Z1130 21),(R Z2486 u108 108),Z4096,(R u21 Z1130 21)⟩⟩,⟨⟨Z150,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u57 Z3106 57),Z150⟩,⟨(R u79 Z539 79),(R u37 Z1911 37),Z3641,(R u79 Z539 79)⟩,⟨Z908,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3989,Z908⟩,⟨(R u32 (R u20 Z1199 20) 32),(R (R (R Z2615 u52 52) u59 59) u179 179),(R (R Z4126 u107 107) u115 115),(R u32 (R u20 Z1199 20) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1339 u89 89) u122 122),Z2768,(R Z4149 u115 115)⟩,⟨(R u79 Z334 79),Z1761,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u79 Z334 79)⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 Z1987 101),Z3810,(R (R Z644 u5 5) u15 15)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u106 Z2367 106),(R Z4015 u127 127),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z63 65),(R u32 Z1504 32),Z2815,(R u65 Z63 65)⟩,⟨Z405,(R (R (R Z1843 u44 44) u52 52) u164 164),Z3375,Z405⟩,⟨(R u14 Z788 14),Z2035,Z3904,(R u14 Z788 14)⟩,⟨(R u21 Z1086 21),Z2435,(R Z4083 u107 107),(R u21 Z1086 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1553,Z2904,(R u1 Z104 1)⟩,⟨(R u106 Z489 106),(R u101 Z1894 101),Z3522,(R u106 Z489 106)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2061,Z3928,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1142 21),Z2560,(R Z4102 u127 127),(R u21 Z1142 21)⟩⟩,⟨⟨(R u20 Z157 20),(R u37 (R u1 Z1672 1) 37),(R u57 Z3118 57),(R u20 Z157 20)⟩,⟨(R u91 Z546 91),(R u101 Z1934 101),Z3651,(R u91 Z546 91)⟩,⟨(R Z932 u84 84),(R u37 Z2291 37),Z3994,(R Z932 u84 84)⟩,⟨Z1224,Z2685,(R Z4131 u107 107),Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u91 (R Z1388 u89 89) 91),Z2777,Z4154⟩,⟨(R Z349 u69 69),Z1774,(R (R (R Z3313 u96 96) u124 124) u127 127),(R Z349 u69 69)⟩,⟨(R u14 Z688 14),Z2016,Z3820,(R u14 Z688 14)⟩,⟨(R u85 Z1066 85),Z2383,Z4038,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z67 65),(R u32 (R u14 Z1512 14) 32),Z2830,(R u65 Z67 65)⟩,⟨(R u1 Z417 1),Z1867,Z3430,(R u1 Z417 1)⟩,⟨(R u14 Z792 14),Z2045,Z3909,(R u14 Z792 14)⟩,⟨(R u85 Z1106 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4087,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u91 (R u79 Z1591 79) 91),Z2910,(R u65 Z126 65)⟩,⟨(R u106 Z501 106),(R u101 Z1901 101),Z3559,(R u106 Z501 106)⟩,⟨Z883,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),(R Z3933 u115 115),Z883⟩,⟨(R u85 Z1168 85),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z4107 u115 115),(R u85 Z1168 85)⟩⟩,⟨⟨Z163,(R u101 (R u65 Z1698 65) 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z163⟩,⟨Z567,Z1957,Z3666,Z567⟩,⟨(R Z962 u27 27),Z2332,Z4000,(R Z962 u27 27)⟩,⟨(R u57 Z1245 57),Z2700,Z4135,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1458 21),Z2797,(R Z4160 u127 127)⟩,⟨(R Z379 u136 136),Z1787,Z3319,(R Z379 u136 136)⟩,⟨(R (R u14 Z696 14) u142 142),Z2023,Z3825,(R (R u14 Z696 14) u142 142)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2390,(R Z4043 u115 115),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u32 (R u14 Z1516 14) 32),Z2862,(R u65 Z71 65)⟩,⟨(R (R Z455 u89 89) u105 105),(R u37 Z1873 37),Z3500,(R (R Z455 u89 89) u105 105)⟩,⟨(R u32 Z796 32),Z2049,Z3914,(R u32 Z796 32)⟩,⟨(R u85 Z1110 85),(R Z2482 u108 108),Z4092,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1614 32),(R u57 Z2926 57),(R u65 Z130 65)⟩,⟨Z516,(R u37 Z1907 37),Z3632,Z516⟩,⟨(R u20 Z898 20),Z2188,Z3938,(R u20 Z898 20)⟩,⟨(R u32 (R u20 Z1193 20) 32),(R (R Z2591 u113 113) u122 122),Z4112,(R u32 (R u20 Z1193 20) 32)⟩⟩,⟨⟨Z178,(R Z1734 u42 42),(R (R Z3205 u122 122) u125 125),Z178⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u37 Z1961 37),Z3690,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u20 Z995 20),(R u14 Z2344 14),(R Z4004 u115 115),(R u20 Z995 20)⟩,⟨Z1305,(R u37 (R u21 Z2720 21) 37),(R Z4140 u127 127),Z1305⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
