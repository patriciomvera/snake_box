import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2504370 : Store4 := (node (node (node (node (node (lf 155655) (lf 5839118407) (lf 2056439) (lf 155655)) (node (lf 792713258540826760) (lf 132506252353743) (lf 3227941) (lf 792713258540826760)) (node (lf 155035032051730) (lf 1567305453124927564) (lf 116558433779736) (lf 155035032051730)) (node (lf 1958065) (lf 1892455) (lf 1958065) (lf 1958065))) (node (node (lf 1105927) (lf 5369282628) (lf 16577650871) (lf 1105927)) (node (lf 10182981044251920580612) (lf 14698602707) (lf 3309873) (lf 10182981044251920580612)) (node (lf 158331889188880) (lf 69825364451415) (lf 117661971955796) (lf 158331889188880)) (node (lf 1466419) (lf 132506789404841) (lf 1466419) (lf 1466419))) (node (node (lf 22541666164743) (lf 14027432133) (lf 1153061709118619870) (lf 22541666164743)) (node (lf 10256632912558071889926) (lf 1761367) (lf 3260747) (lf 10256632912558071889926)) (node (lf 56628540137479) (lf 140202699579599) (lf 1867876) (lf 56628540137479)) (node (lf 828762948696850582) (lf 69826438291535) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 756683911430455428) (lf 14027448463) (lf 3326211) (lf 756683911430455428)) (node (lf 14429642887) (lf 123709622493337) (lf 3309933) (lf 14429642887)) (node (lf 26391030841352) (lf 1153045214430691536) (lf 26391030841352) (lf 26391030841352)) (node (lf 1515697) (lf 62129789599792) (lf 1515697) (lf 1515697)))) (node (node (node (lf 1409359877) (lf 5839052807) (lf 2056419) (lf 1409359877)) (node (lf 936845489248239752) (lf 123709085556881) (lf 3211559) (lf 936845489248239752)) (node (lf 1794203) (lf 15101305051) (lf 131951596797976) (lf 1794203)) (node (lf 130853696225422) (lf 60480052543526) (lf 130853696225422) (lf 130853696225422))) (node (node (lf 2617434119) (lf 647245) (lf 1702429936633724986) (lf 2617434119)) (node (lf 10268876933) (lf 46734814781461) (lf 3326271) (lf 10268876933)) (node (lf 3020234789) (lf 123710025195735) (lf 139652204838996) (lf 3020234789)) (node (lf 3691405331) (lf 131957033566376) (lf 3691405331) (lf 3691405331))) (node (node (lf 1677795333) (lf 14832738445) (lf 141304358904033) (lf 1677795333)) (node (lf 100615582834835) (lf 51682885648406) (lf 3277139) (lf 100615582834835)) (node (lf 12282306727) (lf 1843297) (lf 2080894) (lf 12282306727)) (node (lf 1107986675685179542) (lf 140203907735783) (lf 1107986675685179542) (lf 1107986675685179542))) (node (node (lf 112159850864772) (lf 16040714383) (lf 3178773) (lf 112159850864772)) (node (lf 18143619768341) (lf 123159866671256) (lf 3285391) (lf 18143619768341)) (node (lf 6789194545579406164104) (lf 15504023779) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1613893) (lf 1007715) (lf 1613893) (lf 1613893)))) (node (node (node (lf 4630683653) (lf 12027736550504854511622) (lf 1859763) (lf 4630683653)) (node (lf 7748434236364146507923) (lf 6107603027) (lf 3162411) (lf 7748434236364146507923)) (node (lf 120956615032972) (lf 15101305037) (lf 123156577386536) (lf 120956615032972)) (node (lf 1369155862660481040) (lf 9076870068535266394310) (lf 1369155862660481040) (lf 1369155862660481040))) (node (node (lf 11208302727) (lf 14631420108) (lf 69827243532351) (lf 11208302727)) (node (lf 1237015) (lf 46734747664404) (lf 3293509) (lf 1237015)) (node (lf 6778298373) (lf 140202833862871) (lf 1753174) (lf 6778298373)) (node (lf 3355738132) (lf 62129722466349) (lf 3355738132) (lf 3355738132))) (node (node (lf 79790579942186610048679940) (lf 6375989319) (lf 141304291786976) (lf 79790579942186610048679940)) (node (lf 14429659287) (lf 8191327264458147414166) (lf 3342685) (lf 14429659287)) (node (lf 127004935774343) (lf 53332622934096) (lf 127004935774343) (lf 127004935774343)) (node (lf 101717107875993) (lf 17114734831) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 13892722831) (lf 7583965263) (lf 3244315) (lf 13892722831)) (node (lf 13745371906056) (lf 6376087635) (lf 3219847) (lf 13745371906056)) (node (lf 8560118009301034107016) (lf 59380406698020) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5704818693) (lf 811059) (lf 5704818693) (lf 5704818693)))) (node (node (node (lf 13221568645) (lf 117661570228358) (lf 17114783959) (lf 13221568645)) (node (lf 1677893637) (lf 12470404365078758055954) (lf 3326251) (lf 1677893637)) (node (lf 14899429526) (lf 69825498701915) (lf 126456051843126) (lf 14899429526)) (node (lf 11879653521) (lf 9076870068535266164902) (lf 11879653521) (lf 11879653521))) (node (node (lf 13356032135) (lf 6241755205) (lf 69827176415294) (lf 13356032135)) (node (lf 47830433718279) (lf 9003002018649834406036) (lf 3342663) (lf 47830433718279)) (node (lf 1368103) (lf 17114603743) (lf 131956428636256) (lf 1368103)) (node (lf 34088551858214) (lf 1957999) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 84122371432581) (lf 7449731087) (lf 3227907) (lf 84122371432581)) (node (lf 12282159251) (lf 9076798001593970114710) (lf 3162467) (lf 12282159251)) (node (lf 1384489) (lf 1013431976714764496) (lf 1384489) (lf 1384489)) (node (lf 8254906427) (lf 16040911055) (lf 8254906427) (lf 8254906427))) (node (node (lf 1187857) (lf 62128917192781) (lf 3244321) (lf 1187857)) (node (lf 972861642219094152) (lf 1810525) (lf 131951059927056) (lf 972861642219094152)) (node (lf 7315267629) (lf 8707908163813707907236) (lf 7315267629) (lf 7315267629)) (node (lf 125908377247941) (lf 2056437) (lf 125908377247941) (lf 125908377247941))))) (node (node (node (node (lf 141838207991812) (lf 6912860231) (lf 2023651) (lf 141838207991812)) (node (lf 936828446616682632) (lf 123709085573265) (lf 3309861) (lf 936828446616682632)) (node (lf 155037179535378) (lf 1567303803656110156) (lf 117657945423896) (lf 155037179535378)) (node (lf 1368207) (lf 56631493189671) (lf 1368207) (lf 1368207))) (node (node (lf 1543577607) (lf 4698177544) (lf 8523833435) (lf 1543577607)) (node (lf 10268876947) (lf 14430134419) (lf 3326257) (lf 10268876947)) (node (lf 158336117121048) (lf 69825364418639) (lf 123159530176596) (lf 158336117121048)) (node (lf 450611) (lf 132506789388457) (lf 450611) (lf 450611))) (node (node (lf 1677795335) (lf 14832771277) (lf 1153061709118554334) (lf 1677795335)) (node (lf 10256777027746147745798) (lf 47834326425623) (lf 3293515) (lf 10256777027746147745798)) (node (lf 1324087979945549830) (lf 14967038159) (lf 131956831289446) (lf 1324087979945549830)) (node (lf 1107986675685277862) (lf 1648379043718676558) (lf 1107986675685277862) (lf 1107986675685277862))) (node (node (lf 9731940485) (lf 14966972615) (lf 3350935) (lf 9731940485)) (node (lf 14429905047) (lf 123159866687700) (lf 3342701) (lf 14429905047)) (node (lf 26391030824968) (lf 1859683) (lf 26391030824968) (lf 26391030824968)) (node (lf 2105529) (lf 62129655382064) (lf 2105529) (lf 2105529)))) (node (node (node (lf 2483101701) (lf 6912794631) (lf 2056403) (lf 2483101701)) (node (lf 1204243) (lf 132505178579089) (lf 3227943) (lf 1204243)) (node (lf 1269901) (lf 14832853205) (lf 1245208) (lf 1269901)) (node (lf 62125695672361) (lf 56631426072614) (lf 62125695672361) (lf 62125695672361))) (node (node (lf 4764917767) (lf 745549) (lf 17114816731) (lf 4764917767)) (node (lf 14295441557) (lf 51132995510293) (lf 3350935) (lf 14295441557)) (node (lf 2751766533) (lf 140202833862875) (lf 125358687682646) (lf 2751766533)) (node (lf 12282388627) (lf 1941613) (lf 12282388627) (lf 12282388627))) (node (node (lf 1677860873) (lf 5436465223) (lf 17249067249) (lf 1677860873)) (node (lf 118207768879251) (lf 47834259308566) (lf 3178845) (lf 118207768879251)) (node (lf 15503532199) (lf 53332690051105) (lf 15503532199) (lf 15503532199)) (node (lf 1107986125593821334) (lf 132507192058063) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 148439304364038) (lf 8781650092566125265038) (lf 3211543) (lf 148439304364038)) (node (lf 13745439023113) (lf 6376104027) (lf 3342703) (lf 13745439023113)) (node (lf 8560118009301034123428) (lf 55531981545509) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5704884293) (lf 1007699) (lf 5704884293) (lf 5704884293)))) (node (node (node (lf 4630814725) (lf 127008023109831) (lf 1728691) (lf 4630814725)) (node (lf 1220629) (lf 5704933395) (lf 3195179) (lf 1220629)) (node (lf 14966546583) (lf 14832804045) (lf 1376296) (lf 14966546583)) (node (lf 1450153) (lf 9076870068535266394278) (lf 1450153) (lf 1450153))) (node (node (lf 13355786375) (lf 1679437) (lf 69826438225983) (lf 13355786375)) (node (lf 30238247673875) (lf 50583239688212) (lf 3342661) (lf 30238247673875)) (node (lf 10773348923201055662084) (lf 15101321431) (lf 139652339056726) (lf 10773348923201055662084)) (node (lf 294932) (lf 1639370194458083372) (lf 294932) (lf 294932))) (node (node (lf 84122371432583) (lf 7449731143) (lf 3162371) (lf 84122371432583)) (node (lf 100615582834823) (lf 9076798002144061571222) (lf 3211615) (lf 100615582834823)) (node (lf 15503646887) (lf 53332622934048) (lf 15503646887) (lf 15503646887)) (node (lf 12416524441) (lf 16175194319) (lf 12416524441) (lf 12416524441))) (node (node (lf 1171591) (lf 62128917192783) (lf 3326235) (lf 1171591)) (node (lf 17593863946248) (lf 8255168603) (lf 3342715) (lf 17593863946248)) (node (lf 483373) (lf 55531914428452) (lf 483373) (lf 483373)) (node (lf 6778560517) (lf 679987) (lf 6778560517) (lf 6778560517)))) (node (node (node (lf 13221601413) (lf 126457663250566) (lf 17114783927) (lf 13221601413)) (node (lf 46730922074117) (lf 14430150867) (lf 3178801) (lf 46730922074117)) (node (lf 14899429518) (lf 53332690001999) (lf 131953610063926) (lf 14899429518)) (node (lf 16174686377) (lf 9076870067985174806694) (lf 16174686377) (lf 16174686377))) (node (node (lf 7305658333200028598407) (lf 7315497029) (lf 69826371108926) (lf 7305658333200028598407)) (node (lf 47832447000599) (lf 9002984002601856041108) (lf 3162443) (lf 47832447000599)) (node (lf 30239321546759) (lf 140202699612375) (lf 1835104) (lf 30239321546759)) (node (lf 34088551858198) (lf 69826572574823) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 92918464454789) (lf 4058707078566841466894) (lf 3252619) (lf 92918464454789)) (node (lf 14429642899) (lf 123709622509781) (lf 3195235) (lf 14429642899)) (node (lf 26940786663461) (lf 1153045214564942040) (lf 26940786663461) (lf 26940786663461)) (node (lf 549473243359494170) (lf 1974385) (lf 549473243359494170) (lf 549473243359494170))) (node (node (lf 26940249612297) (lf 7584096337) (lf 3277089) (lf 26940249612297)) (node (lf 972878684850667668) (lf 53332555817045) (lf 1179664) (lf 972878684850667668)) (node (lf 3020201997) (lf 9003056068993060733092) (lf 3020201997) (lf 3020201997)) (node (lf 117111747289221) (lf 2007267) (lf 117111747289221) (lf 117111747289221))))) (node (node (node (node (lf 1204357) (lf 5302181895) (lf 2023635) (lf 1204357)) (node (lf 936845489248256140) (lf 132505178595473) (lf 3326245) (lf 936845489248256140)) (node (lf 155037179789339) (lf 1567305453124878412) (lf 123155503644696) (lf 155037179789339)) (node (lf 1958055) (lf 61029808136231) (lf 1958055) (lf 1958055))) (node (node (lf 2617319431) (lf 5369282568) (lf 8523833403) (lf 2617319431)) (node (lf 117108257235091) (lf 1744981) (lf 3162431) (lf 117108257235091)) (node (lf 158336117121040) (lf 12913288357932669026382) (lf 131955623329876) (lf 158336117121040)) (node (lf 483379) (lf 131957033582820) (lf 483379) (lf 483379))) (node (node (lf 2751537159) (lf 15906513101) (lf 1153061708850118878) (lf 2751537159)) (node (lf 10256777044238822162438) (lf 52232641372183) (lf 3342667) (lf 10256777044238822162438)) (node (lf 1324114368224616454) (lf 17114587351) (lf 1884262) (lf 1324114368224616454)) (node (lf 1107986675685277846) (lf 1648386740367253582) (lf 1107986675685277846) (lf 1107986675685277846))) (node (node (lf 13758505101) (lf 16040714439) (lf 3178761) (lf 13758505101)) (node (lf 118209782145159) (lf 119311374647448) (lf 3211631) (lf 118209782145159)) (node (lf 128104447402121) (lf 6913040483) (lf 128104447402121) (lf 128104447402121)) (node (lf 2105521) (lf 9445818464107210014896) (lf 2105521) (lf 2105521)))) (node (node (node (lf 4630585349) (lf 56630687948871) (lf 2056371) (lf 4630585349)) (node (lf 1543675923) (lf 1728595) (lf 3309863) (lf 1543675923)) (node (lf 1810587) (lf 123709890928845) (lf 139648178307096) (lf 1810587)) (node (lf 62125695639569) (lf 60480052314150) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 4765048839) (lf 745551) (lf 2089087) (lf 4765048839)) (node (lf 117108257235077) (lf 50583239802948) (lf 3178821) (lf 117108257235077)) (node (lf 6778331173) (lf 15101321435) (lf 126458199326806) (lf 6778331173)) (node (lf 409636) (lf 62129722662989) (lf 409636) (lf 409636))) (node (node (lf 2751602697) (lf 6376005711) (lf 17249067233) (lf 2751602697)) (node (lf 10268893319) (lf 51682885550102) (lf 3244381) (lf 10268893319)) (node (lf 100616656707719) (lf 53332689952801) (lf 100616656707719) (lf 100616656707719)) (node (lf 12416639145) (lf 16175194343) (lf 12416639145) (lf 12416639145))) (node (node (lf 9731956871) (lf 1712209) (lf 3227927) (lf 9731956871)) (node (lf 18143619751945) (lf 6241869907) (lf 3252619) (lf 18143619751945)) (node (lf 8560081976655523119240) (lf 59930162274341) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6778626117) (lf 1007667) (lf 6778626117) (lf 6778626117)))) (node (node (node (lf 10000343173) (lf 118211393151111) (lf 16443547861) (lf 10000343173)) (node (lf 1677893651) (lf 6107619411) (lf 3244331) (lf 1677893651)) (node (lf 14966513807) (lf 1826911) (lf 117659958689846) (lf 14966513807)) (node (lf 1450129) (lf 8781695141208057757862) (lf 1450129) (lf 1450129))) (node (node (lf 13355835527) (lf 5436448837) (lf 69827176546398) (lf 13355835527)) (node (lf 47830433718291) (lf 9003002018649834406084) (lf 3211591) (lf 47830433718291)) (node (lf 125905424130181) (lf 140202833862863) (lf 125359358771296) (lf 125905424130181)) (node (lf 1499191) (lf 16108069068) (lf 1499191) (lf 1499191))) (node (node (lf 92918464454791) (lf 5302181903) (lf 3187075) (lf 92918464454791)) (node (lf 118207768879239) (lf 9076770979996205891734) (lf 3318163) (lf 118207768879239)) (node (lf 15503515783) (lf 53332622835744) (lf 15503515783) (lf 15503515783)) (node (lf 101717040758936) (lf 140203773452495) (lf 101717040758936) (lf 101717040758936))) (node (node (lf 13892706439) (lf 6510223437) (lf 3178785) (lf 13892706439)) (node (lf 17593863929864) (lf 4501428942933745877018) (lf 100065222246416) (lf 17593863929864)) (node (lf 19998916652) (lf 59380406452260) (lf 19998916652) (lf 19998916652)) (node (lf 55531042086981) (lf 67076786634802) (lf 55531042086981) (lf 55531042086981)))) (node (node (node (lf 11074183301) (lf 5436399685) (lf 16577781975) (lf 11074183301)) (node (lf 5704458261) (lf 14698586323) (lf 3211569) (lf 5704458261)) (node (lf 14899396750) (lf 69825498701911) (lf 1490998) (lf 14899396750)) (node (lf 132503030800529) (lf 132506789404901) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 1122313) (lf 7315628109) (lf 9445881521099734106334) (lf 1122313)) (node (lf 47832446984211) (lf 9003002017000365523092) (lf 3195211) (lf 47832446984211)) (node (lf 56628540153895) (lf 14967070935) (lf 139653010145376) (lf 56628540153895)) (node (lf 30239925518358) (lf 62129856897103) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 92919001325701) (lf 14027448519) (lf 3260675) (lf 92919001325701)) (node (lf 118209782145171) (lf 119311441764505) (lf 3309923) (lf 118209782145171)) (node (lf 22542605918217) (lf 1153045214564942032) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823216705591) (lf 62129789829200) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 2951695242168969052172) (lf 6510223377) (lf 3326241) (lf 2951695242168969052172)) (node (lf 972878684850667656) (lf 53332555767885) (lf 92369177608216) (lf 972878684850667656)) (node (lf 7315234853) (lf 9003074083391570215076) (lf 7315234853) (lf 7315234853)) (node (lf 125908377182341) (lf 2007251) (lf 125908377182341) (lf 125908377182341))))) (node (node (node (node (lf 9798992004) (lf 6912925767) (lf 2023603) (lf 9798992004)) (node (lf 936845489248256136) (lf 132506252353741) (lf 3162407) (lf 936845489248256136)) (node (lf 1269907) (lf 123709890978005) (lf 126454038577176) (lf 1269907)) (node (lf 1958031) (lf 60480052543558) (lf 1958031) (lf 1958031))) (node (node (lf 4764803079) (lf 5369266184) (lf 8255135803) (lf 4764803079)) (node (lf 14295408787) (lf 51132995625029) (lf 3211583) (lf 14295408787)) (node (lf 1351717) (lf 12913288357382577635406) (lf 1736788) (lf 1351717)) (node (lf 417811) (lf 131957033582760) (lf 417811) (lf 417811))) (node (node (lf 22541666164741) (lf 13758931085) (lf 1148555360443678942) (lf 22541666164741)) (node (lf 10268893331) (lf 51682885648454) (lf 3162451) (lf 10268893331)) (node (lf 1324114369164140550) (lf 17114587343) (lf 1966192) (lf 1324114369164140550)) (node (lf 9076626847213796245654) (lf 1648386740300070990) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 13758472325) (lf 13893165199) (lf 3244303) (lf 13758472325)) (node (lf 1253401) (lf 123159866687640) (lf 3244399) (lf 1253401)) (node (lf 101716168319113) (lf 194620404039779) (lf 101716168319113) (lf 101716168319113)) (node (lf 17181376688) (lf 9445818464106941382832) (lf 17181376688) (lf 17181376688)))) (node (node (node (lf 2483200005) (lf 56630687883271) (lf 1859795) (lf 2483200005)) (node (lf 3025491222364862709779) (lf 5839167571) (lf 3326247) (lf 3025491222364862709779)) (node (lf 1220749) (lf 15101305045) (lf 100066832859176) (lf 1220749)) (node (lf 1369121227708629008) (lf 131407143297191) (lf 1369121227708629008) (lf 1369121227708629008))) (node (node (lf 10134560903) (lf 181425459019852) (lf 69827243663455) (lf 10134560903)) (node (lf 14295408773) (lf 50583239802900) (lf 3227973) (lf 14295408773)) (node (lf 6778363941) (lf 123710025162959) (lf 131955757547606) (lf 6778363941)) (node (lf 409620) (lf 62129722662957) (lf 409620) (lf 409620))) (node (node (lf 2751668233) (lf 7449747535) (lf 17248952545) (lf 2751668233)) (node (lf 12282175639) (lf 9076798002144061571270) (lf 3277149) (lf 12282175639)) (node (lf 127005875314855) (lf 53332555735073) (lf 127005875314855) (lf 127005875314855)) (node (lf 12416639129) (lf 140203907735759) (lf 12416639129) (lf 12416639129))) (node (node (lf 1187983) (lf 6510223439) (lf 3277079) (lf 1187983)) (node (lf 17593863946260) (lf 8255152219) (lf 3187075) (lf 17593863946260)) (node (lf 8560118009301034123400) (lf 59380406698052) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6778691653) (lf 811091) (lf 6778691653) (lf 6778691653)))) (node (node (node (lf 11074084997) (lf 127008023044231) (lf 17114783975) (lf 11074084997)) (node (lf 5704425491) (lf 5839151123) (lf 3309867) (lf 5704425491)) (node (lf 10335993998) (lf 53332690034775) (lf 123157516910646) (lf 10335993998)) (node (lf 1974449) (lf 9076843046387410583718) (lf 1974449) (lf 1974449))) (node (node (lf 13355901063) (lf 6241787981) (lf 69827176546366) (lf 13355901063)) (node (lf 30238247673863) (lf 8117540287063797563540) (lf 3227975) (lf 30238247673863)) (node (lf 11275640964) (lf 15101321423) (lf 126458870415456) (lf 11275640964)) (node (lf 34638307581975) (lf 15906668748) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 92919001325703) (lf 7449862223) (lf 3195139) (lf 92919001325703)) (node (lf 118209782161559) (lf 9076798002144061472918) (lf 3342687) (lf 118209782161559)) (node (lf 127005875298439) (lf 53332488618016) (lf 127005875298439) (lf 127005875298439)) (node (lf 4228341787) (lf 17114718439) (lf 4228341787) (lf 4228341787))) (node (node (lf 1695887) (lf 7583965261) (lf 3211553) (lf 1695887)) (node (lf 828746454143238280) (lf 9224371956933029675162) (lf 123154966773776) (lf 828746454143238280)) (node (lf 3288703013) (lf 9003074085041039229092) (lf 3288703013) (lf 3288703013)) (node (lf 11953940565911115702276) (lf 2023669) (lf 11953940565911115702276) (lf 11953940565911115702276)))) (node (node (node (lf 13221798021) (lf 4765294601) (lf 16577781943) (lf 13221798021)) (node (lf 5704425477) (lf 14295916691) (lf 3260721) (lf 5704425477)) (node (lf 53328528744465) (lf 69825498701903) (lf 139650191573046) (lf 53328528744465)) (node (lf 16174686353) (lf 128108608659625) (lf 16174686353) (lf 16174686353))) (node (node (lf 1140924423) (lf 6241755149) (lf 1153061709118619886) (lf 1140924423)) (node (lf 47832446984199) (lf 9003002018649834291348) (lf 3244363) (lf 47832446984199)) (node (lf 56627600613383) (lf 17114587355) (lf 131956697071716) (lf 56627600613383)) (node (lf 100617327796375) (lf 69826572574799) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 92919001391241) (lf 16040730831) (lf 3293443) (lf 92919001391241)) (node (lf 12282159239) (lf 123709622509721) (lf 3342691) (lf 12282159239)) (node (lf 22542538801160) (lf 1153045214564909264) (lf 22542538801160) (lf 22542538801160)) (node (lf 174826577150006) (lf 62129789829168) (lf 174826577150006) (lf 174826577150006))) (node (node (lf 2951695242168969035784) (lf 7583965201) (lf 3178789) (lf 2951695242168969035784)) (node (lf 972878684850651272) (lf 1567305453124927572) (lf 100065759117336) (lf 972878684850651272)) (node (lf 1450151) (lf 9003074085041038983332) (lf 1450151) (lf 1450151)) (node (lf 1630279) (lf 2007219) (lf 1630279) (lf 1630279))))))
set_option maxRecDepth 65536 in
private def p2504370 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7222a5c207058d 0xb220e0c1c1080e 0xfac21c41c9851e 0x1a612380688a9b) (w 0x68c123c09d035d 0x10641a082ce8a9f 0x154e10382cc8aa3 0xde61bc83fb06fd)) (q (w 0x116c1bfc49502e9 0xe4a24ac00308b2 0x10f22aac4070822 0xb222abc4050816) (w 0xff415b455987e6 0x68c0dd42b7857e 0xff614782ae857f 0x3442adc41905a5))) (q (q (w 0x31c06680068abb 0xb4420282d68abf 0xb5e1b2838685a3 0xd6a2b0c4f10979) (w 0xfbc1b94563889a 0x159e20d81c48acb 0x15a60e781d30a1d 0x15a427f81cd09f9)) (q (w 0x15b621081c48ad7 0x10d22b7c1a30361 0x15ce163857187d6 0x30a2bac46b0181) (w 0x242b7446b88d6 0x135426145778016 0x15e60ba822f092e 0x95612a82590ae5)))) (q (q (q (w 0x9660ba84630931 0xdca24cc14d0381 0xd142ae457387e2 0x11b6276846c8abb) (w 0x10e2048c1070121 0x104c0e3457b8846 0xfcc158457d880a 0x125e24b81748aff)) (q (w 0x16061b283bb070d 0x3fa2c1c3390239 0xfcc0d745858152 0x12fc27684588b0f) (w 0x6b22c4c22f0006 0xc74163458b8346 0x163e0d181b88b1b 0xb1a230c46308c1))) (q (q (w 0x4b41b94463851e 0x164613d835686e7 0xab22c9c0bb0599 0x1164001459583de) (w 0x9141db445988b6 0x88a1dbc3e507ce 0x9ec112445b809e 0x8ba2ccc04f0b2f)) (q (w 0x7bc11044bf897e 0xcfc08482f68b37 0xfb421c459d8856 0x168617e82ac8b3f) (w 0x114e22a84530005 0xb3222ac1070231 0x2dc07945a38162 0x169e0d181bc8b4b))))) (q (q (q (q (w 0x3d22d4c1fd06f5 0x4b40af45ab8132 0x29c04845ad809e 0x16be02c80828123) (w 0xb4a2d8c0b101ed 0x158426945b38536 0x16ba193c327045e 0xa6c15d456180c6)) (q (w 0xf9c12283e48b5f 0xf960278160848b 0xb2c2dac3ef070d 0x16e613f82248b6f) (w 0xb3a2ddc3bb0869 0xca416745bd865e 0xce422045bf8542 0x170e1b283888b83))) (q (q (w 0x79a2e2c3ef0715 0xccc1af45c7832e 0xa04197835e8b93 0xca4184835a8b97) (w 0x173e0ff839a8b9b 0x5407d45d18772 0x9fc113401581fa 0x79a2eac04d0ba7)) (q (w 0x1714165417f82fe 0x176620d81c28baf 0xb1a2d9c2db0b65 0x176e10385c58b8a) (w 0xe9a2eec2070595 0x7a411345df8736 0x79c0c0843e8bc3 0x118623080028bc7)))) (q (q (q (w 0xf8a2f2c04d044d 0x5fc0e145e784fe 0x17a60ab81c682ff 0x7022f5c06f0239) (w 0xeec1ef45ed8272 0x7040c1811c87bf 0x17c61b483908bdf 0x105c1e8c3d10889)) (q (w 0x110c20084448be7 0x11160f785408887 0x16a200dc01b00d1 0xc8c12a4069882a) (w 0x117e22f800284ab 0xa22bc4570005 0x12440ba400388ba 0x5d6249817488bb))) (q (q (w 0x8ba248c4bb045d 0x13041174493897a 0x12f6261822e8977 0xa62117c4c5045d) (w 0x131c14c44c18992 0x130e26f83668533 0xd9a262c4db06cd 0x13641b344c789ba)) (q (w 0x10a6279842886cf 0x121a252c4ef0949 0x13bc22e448789de 0x1246277849088bb) (w 0xd9a14cc4ef0531 0x13c422b436789de 0x5d6278817488af 0x1312249c4f10925)))))) (q (q (q (q (q (w 0x13b424044c589e2 0x122e276848a8903 0x12da257c4ed095d 0x13a424f44b789da) (w 0xe2748002893f 0x12c225dc4e90975 0x135422f44b189aa 0x12f626a84bc88bf)) (q (w 0x1212254c4ab0951 0x12ac23944858956 0x123e255848e88e7 0x128a23ec4ab08f9) (w 0x54c0e044a38956 0x13261f881b08957 0x135609685730359 0x13660d381a50929))) (q (q (w 0x136e0d981af0256 0x137606980c9000d 0x53c26fc41f072d 0x13b60d181ae89d3) (w 0xb3414b820908b1 0xa7c00344ef8592 0x79c0c0844289e3 0x6b22d4c34509e7)) (q (w 0xa442c445f5825a 0x9ec11342918526 0x15fe2bf81ae8bef 0x11622fcc13f0929) (w 0x13c07a45fb8166 0x21613680848bfb 0x8ba2ffc3190af5 0xbd2139c27304f2)))) (q (q (q (w 0xeb41ee42f58846 0xc23780c4875b 0x180e26383f48c03 0x138625e84e10765) (w 0x2cc302c1a90375 0x18261f981ba8c0f 0x182e24884cb0605 0x13c0b1460d85d6)) (q (w 0x184609d81bc8c1f 0x17ea309c2e905a1 0x13c07945fb816e 0x185e13d83e08c2b) (w 0x111a30cc34305a1 0x117424d461b8832 0x8ba30fc1910c3b 0x12c425046218946))) (q (q (w 0x1896015838a8c47 0xe1a313c36506e1 0x1892314c25104ae 0xd142a446258052) (w 0x8e411e83748c57 0x18be0ef84368c5b 0x1522318c4250871 0xdba319c5470896)) (q (w 0xd94312423d847a 0x18d614d82bc86df 0x89231bc04f0449 0x9bc1aa463984de) (w 0x18f627383c28c77 0x9aa31fc425086d 0x1c414283cb0426 0x54c1c9426b8686))))) (q (q (q (q (w 0xa6c16c4641879a 0xf4622583d08c87 0x12f2322c28d0559 0x12fa323c31f0632) (w 0x159a324c31f0632 0x994223464b81c6 0x193e13e83548c9b 0x194605881ff05b1)) (q (w 0xd52151c2a3000d 0x194e137822104a2 0xd5232ac04301e5 0x5040de46578c52) (w 0xdfc22f85fb0cb3 0x92c1c3465b892e 0x195e32b824f849e 0x86a32ec4e50789))) (q (q (w 0x47c327465f84ca 0x17a620f85e88c9f 0x3fa330c27b06a9 0x722331c0fb005e) (w 0x61c22346658162 0x1712334c40d0ccf 0x154c05881c10272 0x19ae13d83508b8b)) (q (w 0x79a336c29b05a9 0x274157466f832a 0x2d405c84608ce3 0x12fc11784ef0ce7) (w 0x80412a825a8ceb 0x12c2dc4255877e 0x44e089811084b7 0x16e617582f1055d)))) (q (q (q (w 0x10f233bc0bb0595 0x157233cc4170792 0x110a2aec29b05ba 0xf3e1e78335866a) (w 0xb5233dc41d05a9 0xb4a16ac2d304c6 0xb6233ec2cf006e 0x12c079467f81c2)) (q (w 0x1a0e04981ae8d03 0x19f210ac21505b1 0xd7233ec4010816 0x19404446858672) (w 0xcf416946878516 0x9b41ae42a18542 0x1a2e20d84468d13 0x6ba346c1390715))) (q (q (w 0x15640de468f8342 0xb4c10b82a28ab3 0x1a151c41d05a2 0x70a348c0a30152) (w 0x105c1c84693883e 0xe5420e82188d2b 0x105c1cc46978726 0x7742bc46998792)) (q (w 0x1a760a1838a8d37 0x16a2274c36909d1 0x27c230469f889a 0x13640d746a1812e) (w 0x1a8e06680f889b3 0xd42171c2e301f5 0xe7c274421d843a 0x2fc308813289d3))))))) (q (q (q (q (q (q (w 0x125c1bf845f0902 0x1a9617984288903 0x11342f1840d02fd 0x178e20d81cf02ff) (w 0x2fc0de802d0595 0x15c62b882c88d4f 0x1aa6223840b05b1 0x1a5e1ca825d0d2d)) (q (w 0xaf2355c0cf01ed 0x108c1fa46ad8816 0xb342e885708d5f 0x7040e180b10822) (w 0x1ac618e85d1883e 0x952359c1cf0b8d 0x100c1cc42558646 0x9c412a4395872a))) (q (q (w 0xbec17e822e84ab 0x100e096858a8733 0x6c235ac4c307e9 0x1040af46b78262) (w 0x4f40de46b9827e 0xa5c05a82ca8d77 0xb941ad46bd840e 0x1afe103838685cb)) (q (w 0x2ec07846c186ca 0x1b1605a82c88d87 0x354363c0cb000d 0x124c26983248d93) (w 0x2f40d481bc89a7 0x1b2e05d85588353 0x13e2366c2e101fd 0x111a27cc27b04fa)))) (q (q (q (w 0xf5c1cd46cf87ae 0xc441ae46d1882e 0xbc41a846d3850e 0x5e427046d585da) (w 0x130236bc3dd07c2 0xa406142f185e2 0xa8a260c1bb0372 0x16002833301b6)) (q (w 0x1b6621183210869 0xd4a123c1a5048d 0x51236dc355046e 0x71a246c45f091a) (w 0x9f427d46dd8aaa 0x4cc22f84828dbf 0x1b8616f83608907 0x35c0e2c1cf0389))) (q (q (w 0x120a202c413080a 0x120e0d681af001e 0x1b8e1918201058d 0x81c10486a10985) (w 0x15d622b85748dcb 0x12fa373c12f0359 0x702374c31b062e 0x7ac2c446eb8292)) (q (w 0x1bbe09c85ce8ddb 0x1bc60d180bb0375 0x3ea019c0330431 0x13c36146f38156) (w 0x19fe10b867e8deb 0x3c237bc2190735 0x2b436646f9813a 0x10fe20b843e8d9b))))) (q (q (q (q (w 0x168e0e581ff0b45 0x19da37dc41f0736 0xfd237ec1bd07e6 0x5740d646ff852e) (w 0x3dc04984ec8e03 0x1c1605e82c88e07 0x19da383c30f06b9 0x3da304c0bb0c12)) (q (w 0x38c0e0470981a2 0x12e623084b88e17 0x175a235c45708d5 0x176a2ebc20f017e) (w 0x35c0e0470d827a 0x1c4604b85748e1f 0x1c4e13d831d06a1 0x1c5606880150545))) (q (q (w 0xac238bc0350435 0x69c0d7471983de 0x164a38ec6010e37 0x2540d94593863a) (w 0x7c414882ae8e3f 0xf0421a429183d6 0xb6c1ac4721863e 0xc8416347238666)) (q (w 0x1802392c207052a 0x3640484727834e 0xd5a048c29f0356 0x36613a82270472) (w 0x9d40f6823d06ad 0x8bc23e8124847b 0x1ca6027822688fb 0x1cae1bf813b08b1)))) (q (q (q (w 0x110a396c0bb0391 0x5e41ee472f889a 0x133c180473187c2 0x2e432a44bb8976) (w 0x195611c84ba899f 0x16ca082c1d70209 0x1a8a0ebc42101c6 0xc3c15b46a380a6)) (q (w 0x1cd60bb81ac8e67 0xe2239bc1ef09a9 0xe261dd85bb07d2 0x175a386c3150e19) (w 0xc23745d78282 0x13241b944c18982 0x1592264c12d03de 0x27c22c456583de))) (q (q (w 0x10405c80f08e73 0x118410782ca8e77 0xbbc1fa473d8ce6 0x8b611683008e7f) (w 0xab23a0c28f0e31 0x51c0af41f583ea 0x3bc3398398828f 0xa3c157834b0636)) (q (w 0x1d16016815e8e87 0x19cc31b824d045d 0x7ac1174747858a 0xb2c10f80f08e93) (w 0xd2c00680f48e97 0xa3c15882af0e86 0xa3c3a582b0801b 0x8bc10484608697)))))) (q (q (q (q (q (w 0xfd40d284968e87 0x51c094830105de 0x1d0410f8207098e 0x19cc268845f0176) (w 0xb1c05a84570912 0xac411c81c90172 0x8ba10fc28f055e 0x27410f47418402)) (q (w 0x26c0f882b0843f 0x87e147821f0137 0x8e42dc87470695 0x87c14782af0562) (w 0xa3c04d421f813a 0x19cc3a0409b843e 0x87c00981b2843f 0xabc15882fb05fa))) (q (q (w 0xa3c0e482c7013a 0x87c04e800c843f 0xb9204dc5130136 0x8042c4421f889a) (w 0x73c0e042e583e2 0xe262f683888697 0x51a2c4c157072d 0xac2ba45ed8912)) (q (w 0x1d060e4828f058e 0x8ba388c09f0e21 0x10ec21c82530846 0x5e60bc81628873) (w 0x125417281dd0af5 0xac05e856f0252 0xac411c81c9058e 0x1aba2bdc28f055e)))) (q (q (q (w 0x7bc0f582e50dca 0x15ea3a3c097051e 0x15d22bdc56f0256 0x774318474b813e) (w 0x125609484948c63 0x1d023a6c12b0365 0xac388874d0e36 0x1c460e4828f058e)) (q (w 0x6b201dc06d0075 0x15ec04f8631092a 0xac38881a3017a 0x26c14781c9058e) (w 0x71620d81c48af7 0x6842a4851d0a16 0xb9426382ef07ea 0x4ac096845f040e))) (q (q (w 0x2c40d98239051e 0xb1c01582af0562 0x1242388c1c9051e 0x8e418084cb0402) (w 0x1d3625e84c68e83 0x15ec04d871b0e21 0x62e0c5837e8e23 0x1d2a114c2290459)) (q (w 0xac388808d0136 0x8b60e4828f058e 0x1cfa2bac08d0ae9 0x4b411c82e5098e) (w 0x68c2b782af0562 0x89a388c207051e 0x15ba3a5c58f02ba 0x1c423a7c09f0256))))) (q (q (q (q (w 0x1d2a388c74f08be 0xc04214823703b2 0xbbe26882ab05de 0x7ac11784270901) (w 0xa3c09482ef055a 0x68c0d682010346 0xa3c0d186e507ea 0x1c443a784610e6e)) (q (w 0x1a12177c0bd017e 0xbbc1634427889a 0xa3c11681c90af6 0x87610e82ac845b) (w 0xac4177c71b05c9 0xbec17e83990d42 0x8742bdc201051e 0xa3c0e482c70056))) (q (q (w 0x824177421d845a 0xbbe0138744845b 0xb2c014802302bd 0x8ec1f142ef85de) (w 0x17ba139c273045e 0x142c28e80cf039e 0x1a1610e83150136 0x132c16580bd08a5)) (q (w 0x1c4611c83010e82 0xb2a047c0bd011d 0x1ba422c822d017a 0xac42dc82390e22) (w 0x68c353874f055e 0x764214422d851e 0x163c1c684c307ea 0x95c11287010346)))) (q (q (q (w 0x68c1928251049a 0x1cbc29d442989ae 0x4f41c683b90a92 0xbcc1fa86e5098e) (w 0x117c35083150852 0xbce14781a3012e 0xbcc19083230e91 0xa3c21442f38d42)) (q (w 0x10c435a44298d42 0x131e0de81bb027a 0x10a426382c50441 0xab41758301046e) (w 0x8b435084d105e6 0x68c353874f043a 0x10fa179c685051e 0x7ac15644298792))) (q (q (w 0xbcc18d86e90732 0x8b404b86a108b2 0x68c353874f043a 0xc02116c685051e) (w 0xa3c2ca862d05d6 0xbce35084d1025a 0xc6c374839903e9 0x25c350845905e6)) (q (w 0x1a9c116812d0ade 0xa3c34281a30e9e 0x30416541f5843a 0xc117846f04a2) (w 0x25c04f828f0d42 0x82402282228183 0x8b609e838c843b 0x180a179c31b0a75)))))))) (q (q (q (q (q (q (q (w 0x1812180c42f0776 0xee4221442f817a 0x8822dcc22d098f 0x8241654603846e) (w 0x11342794605817e 0x18b606f81c089e7 0x7d22cac28f0b29 0x26c27e41f582b2)) (q (w 0x64c0f344fd83ea 0x1a9e30286a08d0b 0xff435ac09d0a15 0xfe01f82248dcb) (w 0x79a380c1f50a25 0x151c225819b03a6 0x1baa388c6e50e02 0x5dc139472f819e))) (q (q (w 0x18140d686a10906 0x25c0fa828f0346 0x1d04397851c8e83 0xc5c14782ad03a6) (w 0x165437287010636 0x13cc29d45958e22 0x1c042ca81d3062a 0x13ce1fe85490dca)) (q (w 0x159e2b386690239 0x1a9a2cac41b019e 0xe0c0a24669851e 0x1c4604e85048d4f) (w 0x1b3a397c09d0a11 0x19c11846cf882e 0x11343424741800e 0x1d1603780808d0b)))) (q (q (q (w 0x23a24cc0d30931 0x4c22c842f020a 0x68c33481b10562 0x23e239828f0c0a) (w 0x3635a800d0a15 0x8e417582f30975 0x34388828f0562 0x15a42ca400d89e6)) (q (w 0x12fc047851c820b 0xbac18d839905fa 0x23c0fa810509e6 0xc6c1cc82fd097e) (w 0xc5400684f305d6 0x1a84158400d8a76 0x134c192823909ae 0x23c266410585d6))) (q (q (w 0xbac082822909a2 0x87a082c28f0c0a 0xbe418a82c1054a 0x110a10fc00d09e6) (w 0x8a62268583030e 0x15a42f186850a1d 0x87e006821f03ea 0x13ca175c6a707e9)) (q (w 0x87c0068349020a 0x4161b2869c801b 0x142a006c00d0a91 0x2e4172421f8ce2) (w 0xac405a828f058e 0xa3c285809d0392 0x3437282fd05f6 0x416244810485cb))))) (q (q (q (q (w 0xa941fe809305c5 0x72405883490582 0x2c4375851c85e7 0x144c073856b0392) (w 0x74c179432583ea 0x2fc2bd82c685e7 0x1c04179828f0392 0xb9600682e5064a)) (q (w 0x14d2179c1450b1d 0x81c0f7853709d2 0x145c15882c703fe 0xa3c28287110e5a) (w 0xb940fa8511001a 0x74c34882e2864b 0x74c16082a50932 0xff633281f50a22))) (q (q (w 0x145c0d1868305c5 0xa940e9866507fa 0xc940fa85110582 0x8a2171c2e5001a) (w 0x340e480b10672 0xa24118400d85c6 0x342a442298506 0x6a60a281a8801b)) (q (w 0x6ec0de843105d5 0xa2606384548507 0x7c415880090445 0xb960f886ec85c7) (w 0x82416580230445 0x50e0a185c285d7 0x1aaa192c4c30d5d 0x30411b8227007a)))) (q (q (q (w 0xa3c17582b10126 0x39c0e8800d0642 0xa3c35a82b08673 0xff419c851c87fb) (w 0x3da19cc28f055a 0x8dc113803d0ad2 0xab404982eb0182 0x13f428780cf0562)) (q (w 0x7d414783390136 0x171a04dc00d0642 0x33c2f740c1889e 0x1952175c31503a2) (w 0x3418e83230642 0xbae175851c8673 0xa3c10f83390135 0x15a42f7409b85d6))) (q (q (w 0x13f418a850f019e 0x151204dc1f50136 0x81c0e681c1029e 0x87e14782c70162) (w 0xbae0ba84a703bd 0x147404d821f0391 0x130a04dc1f50a26 0x7740ba83f50dce)) (q (w 0x6ec244848f0862 0xa3c16282070506 0x180c11741758346 0xb8c05e846105ca) (w 0x18140fa81750596 0xc8c190809b051e 0x4bc1ba4175801a 0xf0c1bf84c3075e)))))) (q (q (q (q (q (w 0x108c36c81dd07ea 0x13ac0d184bb0872 0xdfc39a807c843f 0x14417981dd00d6) (w 0x87c11b823f044e 0x11e423284890246 0x1164229845708ce 0x7d4158809f0cd2)) (q (w 0x3410386e30346 0x2f4147860508c6 0xc92028c09b0392 0x7c40f782e508c2) (w 0x34371820700a2 0x118c14786050346 0x14604d81c9017a 0xbf417d808f097d))) (q (q (w 0xa3c37180510732 0x5d404d872d001a 0xc8419182e480a3 0x25c30282ad001a) (w 0x26c1478051055e 0x1ac3a3846280d7 0x68c02882ad055e 0x26c006828f0c0a)) (q (w 0xc241888230801b 0x1ae1dc839480a3 0x47203ec2070b01 0x4c2bf408f8cce) (w 0x2f609c81bc8137 0x442091c28706c1 0x7fc03541758212 0x2e410785b680d7)))) (q (q (q (w 0x7d609584948393 0x1b7210fc27d0bc9 0x4e40354237883e 0x8fe06780fc80d7) (w 0x72a020c04101e5 0x1142cb428382a6 0xb8e09481ac851f 0x582141c41f0505)) (q (w 0x61c37b42f3808a 0x17020c3c07700e6 0x107c3204323889a 0xce61998714864b) (w 0x6a20c3c183030d 0xb7c19c40018002 0x100420681ca8353 0xd8608481188673))) (q (q (w 0x72a1bac12b0361 0x7fc05883970822 0xc7420f858d0592 0x7600e82b68787) (w 0x121c0a3c12b028d 0xff623b847508ae 0x492200c0710239 0x5dc1f143fd87fa)) (q (w 0x15542d1443982fa 0xfac21a83b9072a 0xf0e20f831d0786 0xbd6190829505e9) (w 0x4c435b81f30ae5 0xb2414b848c8263 0xb320f9c0bb0ab2 0x2fc0de8463805a))))) (q (q (q (q (w 0x119e0fc823088cb 0x89c11281ed0e85 0x13bc129863c88e7 0x17b2243c2cd0ae2) (w 0x8d4111448f88ae 0x10605c8040892b 0x120609681290901 0x2ec2ac846303e5)) (q (w 0x118e0d1848083e7 0xfa05ec1a30179 0xa54164403f84fe 0x28224cc3210903) (w 0xdfa050c45308d2 0x62c13b83e30762 0x3c0d6418b897e 0xa5c38243b18142))) (q (q (w 0x15d414b82c888d3 0x1b404142c98142 0x20e05f861080db 0xec60d183b109d9) (w 0xb1a25dc1a30d75 0x2ec25d44d187de 0x152c1f786be89af 0x2ec26385b689d3)) (q (w 0x131c18a82cc898f 0x6dc2a644c78176 0x6de2ed85530a96 0x152a277c4690141) (w 0x19ca1f5c5bb07d6 0x11c2d544f3808e 0x13f61f985f4808f 0xdf41bc8369074d)))) (q (q (q (w 0x58c0f483ab024e 0x63402685e507c6 0x1b04249865c86fb 0xe6e204839a874f) (w 0x1182263c207098d 0xe32287c099012a 0x81c22d451183fe 0x156633984b28a9b)) (q (w 0x72a14ec29d0b39 0x5dc1ef456981be 0x2e410782cc8ae7 0x15d614b86c4841f) (w 0x18242a984330b6d 0x55c2b4457b8176 0x23604680a08ad3 0x110422181850671))) (q (q (w 0x102419241858836 0x10fe22583c9087e 0x15fe14d82db059d 0xb621e5c3cb0be1) (w 0xa6c1744581851a 0x16562c382ae8b07 0x1676196830706b1 0x936127824d09a1)) (q (w 0x26439585fb0379 0x892127c1a3012a 0x1c9a268c0f30ca2 0x6bc01180490346) (w 0x72a011c0ef01ea 0xee42ef40398072 0xefc21d45a383fe 0xc2c14e443b863e))))))) (q (q (q (q (q (q (w 0xf541098694853b 0x39406e80068b83 0xb2627782c88b87 0x3cc01280270715) (w 0x9fc1be402586de 0x9e613c83ac86df 0xd7a1c5c31d07d5 0xc3c1ac43ad85be)) (q (w 0x8e611c860286b3 0x68c04b809f0981 0x99c13486a887d7 0x1ce2134c11d0832) (w 0x82c1c644c1812e 0xa4c15741418282 0xfa439042af812e 0xe1e1e08203070e))) (q (q (w 0xe3622683310759 0x24c07685e10c69 0x13be30e818e875b 0x13222edc1dd0c7d) (w 0xcc42d945df813a 0x178e121835a8bc3 0x72a2f2c30706b5 0x1be22f6c42101c6)) (q (w 0x167c0d745ef809e 0x180e1dd86be8be3 0x115a304c2e10e65 0x15941564611812a) (w 0xf2e10983ca855b 0x20200ec01f0039 0x123200fc08904c2 0x3840034081812a)))) (q (q (q (w 0xc2c118426181b6 0x1876093858a8acb 0x18f6021802901e5 0x159231fc04f09a1) (w 0x84c2de45658626 0xc1c11845bd883a 0x7600e830d060f 0x1692091c30d0245)) (q (w 0xda426f45a58086 0xf9e34b83e689bf 0x119a320c23503ed 0x2ac3044655867a) (w 0x19760bb81b28c13 0x3fc15c801909e1 0xae618786090cc6 0x1c5a130c2610545))) (q (q (w 0x5dc31344f184ce 0xf42331c3af07be 0x9ec1ee43d1868a 0xede1e683b68ccb) (w 0xf2a333c1090235 0xc4c15a43cb883a 0x38c21082d88cd3 0x12402184588ce3)) (q (w 0x6f424481448ce7 0x19e62258678828b 0x97c12e85570aa1 0x97e312865884bb) (w 0x6fe20981bf05b1 0xf2a2a8c1eb0b41 0x94c11043cb873a 0x94e18f826f086a))))) (q (q (q (q (w 0x842036c05300d9 0x8461108227004e 0x155e18f826f06a1 0x71a2d0c2170cf5) (w 0x37621081ab01ba 0x5d20e3c19f0111 0x47c34041758616 0x196621584408617)) (q (w 0x19ee20a81fd0c69 0x852340c44b0be5 0x264308421581c2 0x111c20681c28c23) (w 0x92c12641c38836 0x264005856e8497 0x98c326400b8b56 0x34298424d8432))) (q (q (w 0x8ac17f42638a4e 0x85c2c4422b860a 0x107c2b442ff883e 0x15a607285e8860b) (w 0x8c22c4c4130cd1 0xfcc30245ab861a 0xb5e1e282d68bd3 0x173a2f0c4190bc1)) (q (w 0xccc0eb436386c6 0x15b6071856c83af 0x9a212ec34104b9 0x7bc1564269868e) (w 0xdbe0ac836e855b 0xbd21aec44d06b9 0x1d341fa41018202 0xccc2f185c885eb)))) (q (q (q (w 0x173e21085188b93 0x88a2f1c0e10239 0x1792302c2250c82 0xc2417b45e5865a) (w 0x47c27d42f78212 0x15c61c285708613 0x1b42320c1d90d49 0x19362068411049a)) (q (w 0xcfe215833f0881 0x5541ca80350311 0x14c0034035873a 0x944306405980b2) (w 0x81c18e85c482ab 0xa4614882b284a3 0x3d607784f301e9 0x124c33984950449))) (q (q (w 0xf161e284e509ce 0xada24ac2010c71 0x133c23044e583f6 0x10fe1ce843e899f) (w 0x612279c1ab0389 0xe3c223418581c6 0x73c25545c585b2 0x19a604987328c73)) (q (w 0x1602161c2c307e9 0x16062cd871903fe 0x57a2cdc3d70885 0x11640c5468381d6) (w 0x1a5620b86588d0b 0x19022f4c5e90105 0x7660ec843104b2 0x1d12232c4650591)))))) (q (q (q (q (q (w 0x1bc08b4195832a 0x1a085c10b022f 0xc3427246418b42 0x1a7606a85a08d2f) (w 0x1a32cc33b0cb1 0xeda352c0af014e 0x1a0c2b741e183c2 0x77405980b703ea)) (q (w 0x2ce09e858f0976 0x111a05bc32d05ed 0x69c37f413d8736 0xc401781c083eb) (w 0xc60fc83b4805f 0x7e60d780950905 0x133a17bc32b0d29 0x1682195c099012a))) (q (q (w 0xcac07a432d81c2 0xcae2e1864081eb 0x15f21cdc5df0a81 0x55e195800702ae) (w 0x1b4c18880670225 0x123a033c0b70462 0xc5c24040b78c7a 0x8c42b284e48227)) (q (w 0x9861a282608657 0x6ec0dc802907d5 0x35400341b98346 0xcd61ea8334876b) (w 0xa8a1dac3b50545 0x1a151c3b50196 0x34430c43b5814a 0x541da80fa876f)))) (q (q (q (w 0xa6c068832d076b 0xfae3068354865b 0xdfa08dc06f0235 0x68c17184ed049e) (w 0xb8e23382b4849f 0x1152233c0d101f5 0x12061a2845581b6 0x1002241c58305a1)) (q (w 0x102c15d4347868e 0x26407842bb87f2 0xfe435640498092 0x7ec0ba823087f3) (w 0x5d62b280630c6a 0x15ea200c31b0c75 0x5f41ef44cf840e 0xe34226825c87bf))) (q (q (w 0x58e0c6816284bb 0x6ca061c46f0185 0xde204dc09f0136 0x8941fd81390b46) (w 0x7a409383ab07c2 0x179c13f836f02c2 0x63402685d302c6 0x8920b1c15907b6)) (q (w 0xdd21bcc1610dde 0x105417143758132 0xae2171c2db0536 0x106432142b985c2) (w 0x10ac19d843c8757 0x1b6c25f433b8832 0x10f604c80e908b2 0x75e29881d70a39))))) (q (q (q (q (w 0x1396293846f8a76 0x158a0bcc12902f1 0xe36198838d0486 0x142a2b1c0d105b1) (w 0xdc01c43098612 0x164c2b881f28073 0x7ce18e80bb0d96 0x16d416345718132)) (q (w 0x83618d83bd041a 0x1182163c449079d 0xc5426843bd804e 0x6a40f1835a879f) (w 0x3da268c2df0666 0x6e2029c05301aa 0x9d411041b9813a 0x84148457b83d6))) (q (q (w 0x163c01482be8afb 0x9c04f84b88053 0xacc2fb82110526 0x9ec0f585510af6) (w 0xa4626082908527 0x17720e9c1d30a25 0x2bc0ba4297852e 0xdf41fb816282eb)) (q (w 0x241de42b382b2 0x1802004c2270442 0x5c4289437d8056 0x15e02b851282e3) (w 0xa1e18882870dc1 0x19e215cc0ab0571 0xc461a085c10812 0xe4c0ff81390df9)))) (q (q (q (w 0x1c3a1a0c0bb0722 0xb7c12e43bd839e 0x236007808c84bb 0x6fa1fbc09d0b29) (w 0x106432c41bf880e 0xcae057832a880f 0xd21c6c2df0719 0xffc2c44035879a)) (q (w 0xcb616e832c8973 0x55a2a8c4170b89 0x4ac23141578b86 0x1d603a85e28257) (w 0x920f0c1e303c1 0x64c289402586ca 0x6660cc85128327 0x144a0cdc19b0a25))) (q (q (w 0xe7c28943a38746 0xe861d08512873f 0x144a0e6c1cd0a25 0x17c289419d833a) (w 0x17602e851280bf 0x144a02dc05b0a25 0x744289405580aa 0x5960b2851283a3)) (q (w 0x144a0a4c1490a25 0x544289414b8296 0x53e0a7851282a3 0x144a09ac1350a25) (w 0x534289416782ce 0x5ae0b58512829b 0x144a0b4c1690a25 0x5b4289416f82de))))))))) (q (q (q (q (q (q (q (q (w 0x4de0ac813682db 0x1821d4c1590751 0x5640ea406182b2 0x7561ed836e82b3) (w 0xdea159c3db0565 0x66c0b74137826e 0xe5e0a7839686df 0x69c00882ef0141)) (q (w 0x17d426a81b307e6 0xe5a177c0e7025a 0x7340e04397883e 0x5240e04463829e) (w 0x79a0a4c1cd01c6 0x13aa26ac19b039a 0xe9c16b82950e7a 0x123216bc6bd040e))) (q (q (w 0xe9e01682070092 0x5c0b380dd000d 0x59e0e6836e802f 0xd2c0e2840d0aa1) (w 0x13c42b141c5880a 0xd14047811d0816 0x17621b7c0d10832 0x12aa202c14f039a)) (q (w 0xe5c0e68219006e 0xe5e25986048433 0x2ec33b83830b4d 0x17436644ab87de) (w 0x8fc017800689d7 0x3fc00c84dc805f 0x73c30480ab0de6 0x9c425f401985c2)))) (q (q (q (w 0x874113845904ee 0x24c04a82b703d2 0x876024804f01e2 0x5aa11fc14f0ba1) (w 0x3940e044bf826a 0xac07840e5829a 0xee430d4027804e 0x5341a5422d845a)) (q (w 0x66c0f340d381a6 0x1a21a5c1d30896 0x1a61cf8369026a 0x4d602b81d301f9) (w 0xb4426ec4f10239 0x53c1d0816e89e3 0x4c008856e8a27 0x34c0a7864c8023))) (q (q (w 0x13ca2b1c417080a 0xe7c26f44f38192 0xc7410744df829e 0xf4620c83d0841f) (w 0xeae10d83ab0c25 0x160e103870d0b71 0x162616e86c90ab5 0x8c22c9c12702d5)) (q (w 0x142a203c407071a 0x8c21cdc5270736 0x9741c682f785ee 0x165612e8406871b) (w 0xc8a17bc33505ed 0xcd620b8405081a 0xc1a1afc2e106bd 0xd7c091835b0502))))) (q (q (q (q (w 0x172c118428185c2 0xc1e16d85c90bca 0x19d21adc1cd0181 0x152c1f9829506ea) (w 0x179419b823086bf 0x17341438230866f 0x48c19b42878b96 0xf9a091c2e10502)) (q (w 0xe841e6814b006a 0x2bc033403586d2 0x104420780070396 0x61c03b80730812) (w 0x2441e681530312 0x19e28e8307083e 0x1a01ac19b0069 0x23a02bc05700ba))) (q (q (w 0xeaa039c41b068a 0xb4420982650072 0x106c1a282d30d16 0x6161a28184811f) (w 0x72e04b82ab0011 0x102c33e865f059d 0x99620c84410886 0x8c2140c2ed0e7d)) (q (w 0xb1e22482c7067e 0x23a176c0710461 0x7342b680e3081a 0xcde1b782e90a3a) (w 0xcdc19fc54f0a15 0x153c283433786de 0x11340c2851c8757 0x5fe0e6817e87cf)))) (q (q (q (w 0xf9c2268595067d 0x15dc2fb4337866e 0x11340c240118022 0x98c19b8526830b) (w 0x3360668690866f 0x5c21f3c19303cd 0x66c28941718c3a 0x74411b80c900ae)) (q (w 0x3261e483a1029e 0x8de0e6814f0e15 0x101619b83f38a3a 0x64c0e9861d02d1) (w 0x103e22285f7007a 0x1602221c0110919 0x2c431587090126 0x4e40b28541037a))) (q (q (w 0x68c20b842d081e 0x9ec0e98337073e 0x18ac16741658a8e 0x88415881ff051a) (w 0x10b413d84450d6a 0xba42a3839f082e 0x596202833702ca 0x7940b8848100ad)) (q (w 0x74c0b285a903a6 0xcfc2024165880a 0x596131853b02ca 0x3ec07f80c700ad) (w 0xcec1888230818f 0x91413183c90896 0x66c22583c90742 0x166a07fc33702ca)))))) (q (q (q (q (q (w 0x3fc131844d0662 0x52c0b740ff866e 0xea0b2c3a10336 0x85c0a8805501c2) (w 0x8f41dc83628077 0x158a0a8c2790472 0xfa0b7c14f077a 0x422c403f8412)) (q (w 0x3fc29341718916 0x1bc0cc818881ff 0xbca0f2c3d70296 0x82c1474217827e) (w 0x23c205855a848b 0xdbc28e82e901c6 0xce2047c42d0c56 0x38c039811d0306))) (q (q (w 0x23e047826280e7 0xb4420581ff0459 0x18ac174841905a6 0x2c41b780ff085a) (w 0x60e04780ff0976 0x23c0c1836f0755 0x914008846a811f 0x23c13141838976)) (q (w 0x9742268406811f 0x9160ac869e845b 0x8b41228185011d 0x23e131808f01fe) (w 0x13620e2c0d70389 0xd140e2422d8982 0x13ea0e2c08f0a3a 0x17d42a0816300de)))) (q (q (q (w 0x34408e81a301fe 0xd140e2808f082e 0x7042098550823b 0x111c1c785ec838b) (w 0xb44169840b0826 0x105c174851d01c6 0xcfc08e808f068a 0xe3208ec547023a)) (q (w 0x23e08e808f089a 0x192c071840d0389 0x4740c28244838b 0x23e131808f01fe) (w 0x1aa07fc04502bd 0xf9431b83e10752 0x1ae0c6827f02c6 0xba047c08f0a4d))) (q (q (w 0x56c2c54015802a 0x341e88530805f 0x114172411d811e 0x47608e852682c7) (w 0x16c00341858aba 0x41c003418d80aa 0x19402a805b0222 0x1960ce86870626)) (q (w 0x1612122c55d0a15 0x74c2c4805d80ba 0x47414d850b05ba 0xb6c226826484bb) (w 0x7e031801e84cb 0xde10d803709b9 0xa740c687410329 0xc2c27a80db01c2))))) (q (q (q (q (w 0x86e08e80b10a2e 0x11040f185930b15 0x7ec33d83f9074a 0xa740038231015e) (w 0x169c09c80db01c2 0xb6405885650436 0xa6c12e8193006e 0x65201bc419023a)) (q (w 0x63400f40e180b6 0xc2c27d801f8332 0x120413480070162 0xa6c20c853b042a) (w 0xde08e803704ba 0x2c4185801f09e9 0x8542408269000e 0x47414d84190a2e))) (q (q (w 0x4741328036803f 0x38c20c8566806f 0x110a01bc037039a 0xa6303858f0052) (w 0xb740e9805d0545 0x13d202ec037023a 0x7fc112804b03ca 0x9ec00f821b05b2)) (q (w 0xa6c20c851b09fe 0x7e02e811d006e 0x2c42d381390279 0x10641ea821305b2) (w 0xfe202ec11d0536 0x120400380af03f6 0x1b3a0c6c67f027b 0x4f614e8231027a)))) (q (q (q (w 0x7c02e867f0aca 0x47401b829b0832 0x78e3678036803f 0x78c215818d0461) (w 0x7c28b805d0aca 0x47401b829b0832 0x98414e832a803f 0xa6c16d85bd023a)) (q (w 0x7e08e801f006e 0x7120c6c3eb06ad 0xf4400f8037039a 0xde057867a803f) (w 0x151c25d86510b31 0x14ec285851d0a8a 0x61408e829b0832 0x4341fc41c5803e))) (q (q (w 0x13d405786cf0236 0x12040f4811f000e 0x9ec394863f0cfe 0xa6c20c851b09fe) (w 0x4740e2801f030a 0xa6c33f813c815f 0x17602e85650832 0x2be0e280af023a)) (q (w 0x714057805d0a2d 0x1761e88073023a 0x3c2039c2450239 0x116c02781e90cd2) (w 0x2c416d801f00e6 0x1742bf81ff0bc2 0x7e1a2811d0832 0x1a6202ec0ad000d))))))) (q (q (q (q (q (q (w 0x3441b04073829e 0x142c2a38661062a 0x2a403a8006815b 0x74c14480570e12) (w 0x142c33080a9862a 0x1c42b08006815f 0x13e41a1828900ea 0x1c6054835504da)) (q (w 0xd5c03ac1cb09d9 0x2bc03885088153 0x1522038c0ad0462 0x27401140ad803e) (w 0x4361608527015f 0x1cbc011407180e2 0x52428f40238a4a 0x138c24281330ade))) (q (q (w 0xaac1ee87310766 0x194c12b81f103de 0xbec11982c1064e 0x198400f827b06ae) (w 0x46e038801f0a52 0x4761dd81430dad 0x9ec08e80e50a31 0x1a44276802103a6)) (q (w 0x15c11981d30e12 0x8434840e58512 0x15ac0d380f708c2 0xa9c36b80a90602) (w 0x1074108858103e2 0xa2402b80e50702 0x191c18a82c101a2 0x72c32484b70916)))) (q (q (q (w 0xc64117827b06ae 0x142c330831f0466 0x132c18180710236 0xd5c18f83190922) (w 0x8cc13d811b0cc2 0x632054c54700e2 0x198408d80af063e 0x1c411982c104f6)) (q (w 0x2a407380230152 0x52428e40238582 0x15a054c4ed00e3 0x2a404987090512) (w 0x2a6285831503a6 0x18c364810f01ed 0x74c27d805f038e 0x142c1aa826d015f))) (q (q (w 0x8c054835504fa 0x1a1c17680868047 0x8e0868022810f 0x2a6049857d0d21) (w 0x46408380570e12 0x3960e9831501a2 0x8c2086c45103cd 0x6743438087050a)) (q (w 0x860108006821f 0x123400180c30b4d 0xaac1108203040a 0xe642768097013e) (w 0xb041a7807100ea 0x155c07240238046 0x14c03186c680eb 0x6640e9808901ee))))) (q (q (q (q (w 0xd4413684f900be 0x2b42ab80a900ea 0x7bc15482f480a7 0x1a84004814103d6) (w 0x9f405740098346 0x14c03a835104da 0x8e2858023015a 0xe6425481df0be1)) (q (w 0x1c2029c247013a 0x8e29380230a9e 0x176c0ee83bb0051 0x1d607684ec8053) (w 0xacc27d81cf0cdd 0x7c438e408984f6 0x166404fc7290056 0x22428586b50bde))) (q (q (w 0x7c13d84510a3a 0x151c16080230692 0xfa412983988113 0x13241b982ad0396) (w 0x9ec2a08445025a 0x2a604480ad0046 0x8c05487370a7d 0x58c11240898112)) (q (w 0xb9432240a98442 0x30e09682ac815f 0x396022813f02bd 0x7c4105871b08c1) (w 0x72c026821f044a 0x85c116404d84fa 0x26e0b981910136 0x6ac08580590329)))) (q (q (q (w 0x13427d81cf0ada 0xe1c28e80d70732 0xb62026c023015a 0x2be0ff820b015e) (w 0x85c07281770321 0x192413e84a10522 0x2bc2bd80a90c8e 0xabc1c383150632)) (q (w 0x17fc04d81de8153 0x11e424984a5093e 0x48423b847508f6 0xd441a9827d04ea) (w 0x8c1c3804d0152 0x1084056808907b6 0x13628e80d701ce 0x2261b4839d0649))) (q (q (w 0x18e42a2409b8a8a 0x136026851d01ae 0x17f41a7809f0c6d 0x27e285809d0bde) (w 0x13404f83f70a15 0x3fa026c2c10046 0xe6409484610276 0x27e17e82fb0d36)) (q (w 0x48402284c108f1 0x27c1378653044e 0x25c0dc82ab043e 0x15243a784ed013a) (w 0x134011801f0582 0x1b5c0c18292808b 0x13b404e81b90866 0xc642ab80c3055e)))))) (q (q (q (q (q (w 0x8ba04bc27b06a2 0xc6421984310012 0x151a004c55706a2 0x25e16080ad012e) (w 0x87c13e81eb0011 0x41c02c80868013 0x67c06881170212 0x8c418a8360810f)) (q (w 0x9b4142828b06a2 0x1ad427d80d1010e 0xb0427681b90012 0x11404b80ad055e) (w 0x149c004c04d0046 0x1361a18654808b 0x1a009c01303ed 0xa6c20e867f00d2))) (q (q (w 0x18e03180e080d3 0x29c083810b0221 0x4c04c81b0810f 0xcbc171401383ee) (w 0x60425f40978652 0xbfc06e8393000e 0xe7c2108369029e 0xb7c2278286813f)) (q (w 0x2a630f8160814f 0x15a016c02d0449 0x34407e8467014a 0x3ec0518056815f) (w 0xee41bc40a381fa 0x38619984f08187 0x862072c4b90461 0x107c0a7839307b2)))) (q (q (q (w 0xfe207dc369073e 0x103412083050d4a 0xbdc20b8323084e 0x1ec27740fd889a) (w 0x1ee097836d07c6 0x105c3678409030d 0xaf400d811081ff 0x3da00dc107053e)) (q (w 0x29402e410780ae 0x33c048810680bb 0xed2052c0ab03a2 0x53431640cf826a) (w 0x4260318091000e 0xf4025810f09f5 0x44605580c6821f 0xda41bd803106ed))) (q (q (w 0x150420a8545073e 0x6f2018c58b024e 0x17ec3398459005a 0x68c014827b06fe) (w 0x25400785470a92 0x162c09781a3035e 0xb6285853b0062 0x7ca018c57109d9)) (q (w 0x6bc2908529001e 0x8c0d1854f0b16 0x153c2914117805a 0x140a08bc02d022e) (w 0x1414280800d0012 0x196a004c02d022e 0x9ec01483bb0e62 0x6bc04a858b001e))))) (q (q (q (q (w 0x17ec23840298346 0x76c18c82bf0206 0x3c212863103ba 0x68c0d780950b16) (w 0x15240148546805b 0x196c0be85728053 0x162c0d7800f012a 0x40e1dd85db0346)) (q (w 0x2401485390a7a 0x9c06240098a16 0x19cc18e80f1044a 0x9ec0d781a70b3e) (w 0x63c139402788da 0x19cc06c85f7023e 0x10ec25e8027012a 0x1174175849b0bfe))) (q (q (w 0x9e1bf849704b2 0xdb4185818f07c5 0x127413d82110c02 0x8fa014c457096a) (w 0xc7428e8545039a 0x3c01481f8818b 0xa60d78095035a 0xd9c1fa86d50531)) (q (w 0x188208bc13308fe 0xf8c1fa818f0daa 0xc2c0f6836d06d6 0x10c2fb82250056) (w 0x3c04a81170052 0x69412381ad035e 0xa613d8027084a 0xae1df831f0869)))) (q (q (q (w 0x109401580c50051 0x9e41174029804e 0x6b4007846103f2 0x14aa015c1af012a) (w 0x1c4296851501f6 0x45c1d78370822f 0x10e40d683f1018a 0xf9a014c27b0052)) (q (w 0x45e0e680c588a2 0xa600480290a36 0x27e07d81cd013d 0x2407dc1170a3d) (w 0x10c11240298052 0xaa08cc20b0087 0x6942dd87210632 0xeec3988027084a))) (q (q (w 0x14ba013c27b0232 0x146c0e682510292 0x2401480fb004e 0x2408b8516804f) (w 0x14440df4027804e 0xe240e083150272 0xa61dd856d01c6 0x118c35880e30a05)) (q (w 0x53c28685050ad6 0x141c004802709fe 0x15ac014402b804e 0xac1c5850309fe) (w 0x9c28485050a1a 0xb412740098012 0x182a013c51d0012 0x36404e8319063e)))))))) (q (q (q (q (q (q (q (w 0x13c2fe86610b22 0x38c24186708053 0xffc1d681ae8057 0xbe402282830342) (w 0x38c01583150cd6 0xae2cc81ff04f6 0x24c352868f0609 0x98c38982f9056e)) (q (w 0x151401582e70a62 0x13c2fb81e90052 0x552013c0270012 0x19842c880d9013a) (w 0xa62cc804f0bfa 0x9e2a380270a91 0x19ac02984230c15 0x2cc2cc82030b76))) (q (q (w 0x17dc1dd86650476 0x6942fa402b809e 0xac18c857909c2 0xeec33287310476) (w 0x80c027827b0bee 0x2401385490b32 0x26285853b0a8e 0x6f422183a70085)) (q (w 0x68c27680bb012a 0x9ec00f851d0a62 0x7fc26f8540804f 0x10040c6823902a2) (w 0xae0a7827b0b22 0x14c401581e50611 0xa94013841b0a8a 0x9e004801f011e)))) (q (q (q (w 0x151a015c1cd0211 0xbc1394027804e 0x1b0c28781bd0226 0x17a424a81a30176) (w 0x13c2fb85310a3a 0xf5415d868a805f 0x87407885650126 0x23c18a8317058a)) (q (w 0x13c2fb81e90b2e 0xc141a380e48087 0xbe415b86a501be 0xbc14e80430cd6) (w 0xa418485450a62 0x2400f82e7011e 0x9c02785f703d2 0x7c29840278a8e))) (q (q (w 0x83411c818c8053 0xa42c8827b040e 0x9c004808f054a 0x147403a8224805f) (w 0xc240158029040e 0x24047827b005e 0x151a017c547004e 0xbc01482070b32)) (q (w 0x512004c009004e 0x13b405d85a50c22 0xa5426940278346 0x19dc166827104ee) (w 0x3b42d383a7044a 0xbe27680bb012a 0x10e10082710c6d 0x2628580090a75))))) (q (q (q (q (w 0x2c407780810b4d 0x151420e83330b66 0x173a029c5a50016 0x170c28e4075883a) (w 0x8c407780930d2e 0x15fc336832f0162 0x5a2040c2db0b7e 0x66406e8157003a)) (q (w 0x13ec2de814f039a 0x89401e85450a3a 0x1d404081ff04b6 0x7614d82db00a6) (w 0x16f4391859d0b55 0x14e14d82db0a8a 0x7600e807584da 0x774076807b0add))) (q (q (w 0x7fc11081bb044a 0x16cc2bf85410162 0x1074002833300d2 0xb6c0d185490a8a) (w 0x7400481d700ea 0xcfc29340058012 0x741f98544803b 0x16fa002c531000a)) (q (w 0x9b4114863703fe 0x1ac27d82db00a6 0x762a28531083a 0x17bc05883330bd5) (w 0x1ac27d801d0a4e 0x142a28531083a 0xf7c0d940058012 0x25c1ac401d8cba)))) (q (q (q (w 0x198c1368541061e 0x14e16d83bb0e62 0xfb40d282eb086d 0x1a61dd8103035e) (w 0x2741a4810309c9 0x274293406980d2 0x14c40348053003a 0xa42a480050012)) (q (w 0x7620d817e800b 0x53c0e6868f0d25 0xa62a284ed0a3a 0x14e245814708b1) (w 0x2d420f806b07f9 0x1bd439d80f10a3a 0x1514014804f0bfa 0xa600280090692))) (q (q (w 0x180c034c3f1035d 0xa600280290a92 0x89401f827708f9 0x169c076848d074e) (w 0x26405d80270932 0x11ca03ac255012a 0x8fc13f804b0642 0xac0e6854109f6)) (q (w 0x26403a851d013e 0x98c2a28255012a 0x774342402b8582 0x2ec37885e90932) (w 0x1d612a80950132 0x82416584fd0c09 0x3425780530172 0x14e02780950132)))))) (q (q (q (q (q (w 0x1ee23881010315 0x4b430284c30585 0x10940d2848f0966 0x1ec02080f501e6) (w 0x11e426681250456 0x147420f806b00a6 0x34015804f00ea 0x151412a80950132)) (q (w 0x242a480290692 0x3ac1cb402b800a 0x1f40e485b70a1e 0x152401582070776) (w 0xa404c8005001a 0x9e01780268053 0x1472015c5590c09 0x4c4247402f866a))) (q (q (w 0x131c00e851c8083 0x9c017401d889a 0x9e2a2842d0692 0xbe0da81590cdd) (w 0x113401780fd0a39 0x9c03584fb061e 0x23c2a284170012 0xd72013c0050052)) (q (w 0x9b413b835f062a 0x81c00e80430c6e 0x23c004830f004e 0xaa002c0050052) (w 0x142a3400981d6 0x10741e740058a16 0x1b7c184864f0536 0x12c03c853b0a62)))) (q (q (q (w 0x1c19e8454803b 0xec03280630462 0x7427d853104d6 0x142a284ed0126) (w 0x148c0118520804f 0x9e28e80270a9e 0xa622783070a61 0x149a013c005004e)) (q (w 0x1474013802b8a9e 0x145400f851e804f 0xbe0568530803f 0x5c17f84110ad1) (w 0x66c0e6816702d6 0x88a00bc14f0742 0x151201dc0f306fa 0x14c40138005002e))) (q (q (w 0x14740a783c2802f 0xd2013c5450062 0x9c29d8545089e 0xf9a018c5450742) (w 0x9c29d844f03c2 0x1401885450742 0x18cc2144027802e 0xe841ed83410812)) (q (w 0xc62a283c9082e 0x155420480390499 0x14740a780730726 0x152420b83c90062) (w 0x9c16085450742 0x2da00bc005002e 0x1c7c2d6804f008e 0xf341c84027825a))))) (q (q (q (q (w 0x4dc0f4845b03fe 0xe7420a8565006e 0x107400283cb06d2 0x14c429d80450a8a) (w 0x100c28e4031802e 0x842474035802e 0x6841ff837502ea 0x6d413580910bda)) (q (w 0x4b409c871f006a 0x13ec01885410b5a 0x1429d8045003a 0x15142988017009e) (w 0x113c183802a803b 0x14c404480218a3a 0x11bc1cd4031800a 0xd2401081b50062))) (q (q (w 0x142988545003a 0xdd4243401d802e 0xf0a010c1a30176 0x121a018c39d02a6) (w 0x3a402040358092 0x4b401380350172 0x8428e80310a82 0x13c1ed831d0aea)) (q (w 0x56406040218a8a 0x65c0334027800a 0x8429d8263089e 0x9c1608545036a) (w 0x5c00280210a76 0x18cc2e34021803a 0x9e00283db02b2 0x10342d681390df5)))) (q (q (q (w 0x10a42a083150812 0xf6c319843f0d02 0x1401385490792 0x740108545002e) (w 0x7606d8086802f 0x8bc324828106a5 0x13b404a850f08b2 0x97c0058657047a)) (q (w 0x1fa005c1a306ca 0xd52010c04b04fa 0x2c4324810b010a 0x9e03780f301b2) (w 0x9c087833d0ccd 0x116401084fb00de 0x72010c19b0b4a 0x16c1e980070aca))) (q (q (w 0x4e40b6818900aa 0xc24074806f0b4e 0x49c0bb817b0042 0x68c016858b0cb6) (w 0xe8c011819b002e 0x13b404a8099000a 0x196c097858a803b 0x25407482bf03ba)) (q (w 0x68c00584ed0132 0x2c00e85408017 0x2e29d8531002e 0x2e00580710a61) (w 0x147200ec0290055 0x1400e802186b6 0x1812005c02f0016 0x117c339820b004a))))))) (q (q (q (q (q (q (w 0x7624b837f0962 0x9e10385870b19 0x9c010c0210a75 0xf0421e4027899e) (w 0xc7410784e90aa6 0x9c01087250d7a 0x135428e4021899e 0x841ed863309da)) (q (w 0xa5431483c4804f 0x12ac33b85530b6e 0xa635e82070176 0x16dc14a82570789) (w 0x1af410385530bba 0x2430881048057 0x264014802b0172 0x81c1ed8021004e))) (q (q (w 0x5c002800b001a 0x136c03486248017 0x4a432e860e8043 0x9c01080f0804f) (w 0x860058017009e 0x9400986230321 0x180401d827d042e 0x7406c81a5031a)) (q (w 0xe1c059804f0c2a 0x762fc80a88027 0xe0c21a82f107e9 0x12740c88161070a) (w 0x27410586110006 0x25400e8425034a 0x85a001c04f0132 0x12cc22984a30322)))) (q (q (q (w 0xc2fa8605095a 0x4c08f801d034a 0x13c04a8099013a 0xc04e84e48007) (w 0x18ba001c0b307b6 0x129c1f68605070a 0x143c30881ad0966 0x5e435c815f0c4e)) (q (w 0x27400181730252 0xbc02780b30132 0x2c00b80050042 0x113c38385268007) (w 0x9b4006831d0a76 0x153411a835f062a 0x4e10386370496 0x1a2420d830d058d))) (q (q (w 0x147431985490a4e 0xd3400683db0a76 0xd7c18a84d70bfa 0x18dc125854d046a) (w 0x2200ec013040e 0xac00e809905ae 0x18dc12582350026 0xc103854d001a)) (q (w 0x141ed80170016 0x74c15c40038a16 0x74c0d440058006 0x161400340098006) (w 0x28c06580d500ae 0x113c091400b83a6 0x14ec29782630027 0x7600480178006))))) (q (q (q (q (w 0xc00e80a70a85 0x14c200bc53b002e 0xcb2004c5450012 0x13da00ec00303a6) (w 0x8601e805f0ba6 0xa012c7030005 0x7bc010802501a2 0x8dc28b801d0a46)) (q (w 0x2429b853503a6 0x2600180170a62 0x2413184150009 0x260058002800b) (w 0xc00282df0015 0x74c08840058a76 0x149c001853b05c2 0x1522002c005001a))) (q (q (w 0xa005c0030192 0x29428a4017819e 0x294001401d8006 0x6b404681ae8043) (w 0x22012c00301ce 0x26001853105ba 0x3dc0b480b10179 0xc0e9805f0332)) (q (w 0x9e426281f4804f 0x41e3848903b2 0xc6c37484e7085e 0xfc16481710142) (w 0x49c21c802709f6 0x9ec0d181ad035e 0x1400180e70022 0x1524055834b0a8e)))) (q (q (q (w 0xe0400482a50006 0x68c05f80248003 0xc07384648023 0x68c0d781ad001e) (w 0x2c1a5851e801f 0x6c083400b8006 0x3fc1fd8565022a 0x2ac0c381e500ee)) (q (w 0x52c0c484170006 0x39c2b583d70326 0x64c08680030582 0xe0400283490016) (w 0xc07380010ad6 0x5bc11b85328017 0xc000800b003e 0xa9418e800e8003))) (q (q (w 0x2e1c08001000a 0xe5401982670311 0xb040b283cd0296 0xc073800b0ad6) (w 0xd24062819b0742 0xe040028001085a 0xc073800b0ad6 0x2e16e80ae8003)) (q (w 0x31a000c0010011 0x98a004c0a3019a 0x24001401b8002 0x14011801a8013) (w 0x1514000c0010702 0x4414b83b0800b 0x6e2eb800301ce 0x1629882a5000a)))))) (q (q (q (q (q (w 0xfbc1dc868d0385 0x154c2ee85b7062a 0x15c2d8401f840e 0x34c279801f00ba) (w 0x42a2851d0a92 0x7e00181d3000a 0x1600f80050039 0x5a00ec31d036d)) (q (w 0x14ec17084eb0abe 0x74c2a2851d003a 0x8400280010006 0x74c00440018a62) (w 0x413140058006 0x400580228003 0x14ea004c00303a6 0x4001800505be))) (q (q (w 0x100c2a040018012 0x1b436f40058002 0x924121805d06a2 0x8c415a85af05f2) (w 0xd0c19e804d0a76 0x105427883150666 0xa6c00180d1000a 0x114070853a800b)) (q (w 0x16002800301a2 0xb7416f80450a75 0x147400280098006 0x2e10983b6800b) (w 0x1594003808700c1 0xa8416a80f90656 0x17420e800101a2 0xb74002829b0d3a)))) (q (q (q (w 0x134200bc0450006 0x2429d800b00a2 0x160018017000a 0x15b40d580090029) (w 0xc00280d7039e 0x11a4095858a800b 0x14c4000831d0c62 0xc542f94009800a)) (q (w 0x151c2c18545001e 0x152415280010c66 0x2e00285310012 0xda430b84170185) (w 0x15040ad815d0a8a 0x100c2c5801b0b4e 0x4005827b0022 0x15240028531054a))) (q (q (w 0x1a004c51d0012 0xec42a0808b03fa 0x175427d86a30806 0x39c055860903d2) (w 0x20c00182e1054a 0x4c2a380010346 0x1429880030a76 0xa003c51d0012)) (q (w 0x98a004c00105de 0x14c2003c007000a 0x94404d4005800a 0x151c0e786b30c66) (w 0x14ec0018005000e 0x40ea84fa8017 0x1643554001882a 0x73c337845109e6))))) (q (w 0x400180ab000e 0x1502000c00b07b6 0x4002800d0012 0x400c80068003) (w 0x1400685270006 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2504370 : (runProg 5 (evenMask 217) (s2504370,get4 s2504370 0) p2504370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h33 h36 h44 h52 h53 h58 h59 h60 h62 h64 h78 h79 h94 h96 h100 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u81 := (R (R Z4014 u62 62) u126 126)
  have u26 := (R (R (R Z4048 u62 62) u90 90) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u87 := (R (R (R (R u85 (R (R Z1075 u69 69) u81 81) 85) u86 86) u93 93) u117 117)
  have u23 := (R u87 Z1129 87)
  have u95 := (R u96 (R u87 (R u79 Z1587 79) 87) 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2504370 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u36 Z1770 36),(R u121 Z2935 121),(R u1 Z9 1)⟩,⟨(R Z400 u80 80),Z2045,Z3491,(R Z400 u80 80)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R (R Z2353 u14 14) u62 62),Z3929,(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R u87 (R u85 Z1159 85) 87),Z2594,(R u87 (R u85 Z1159 85) 87),(R u87 (R u85 Z1159 85) 87)⟩⟩,⟨⟨Z88,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u121 Z3041 121),Z88⟩,⟨(R Z481 u14 14),(R u121 Z2102 121),Z3550,(R Z481 u14 14)⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z2394,Z4114,(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨Z1235,Z2680,Z1235,Z1235⟩⟩,⟨⟨Z149,(R u101 Z1932 101),(R Z3260 u95 95),Z149⟩,⟨(R Z533 u15 15),Z2170,Z3666,(R Z533 u15 15)⟩,⟨Z956,Z2425,(R (R Z4146 u62 62) u126 126),Z956⟩,⟨(R Z1388 u95 95),Z2823,(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R Z190 u100 100),(R u101 Z1988 101),Z3327,(R Z190 u100 100)⟩,⟨(R u79 Z556 79),Z2262,Z3816,(R u79 Z556 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z2487 u80 80),(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u36 Z1774 36),(R u121 Z2939 121),(R u1 Z37 1)⟩,⟨(R Z405 u80 80),Z2052,Z3500,(R Z405 u80 80)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u78 Z2359 78),Z3936,(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R u87 Z1180 87) u95 95),(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R u87 Z1180 87) u95 95),(R (R u87 Z1180 87) u95 95)⟩⟩,⟨⟨(R u1 Z102 1),(R u37 Z1873 37),(R (R Z3129 u53 53) u62 62),(R u1 Z102 1)⟩,⟨(R u78 Z496 78),Z2126,Z3612,(R u78 Z496 78)⟩,⟨(R u26 Z894 26),Z2409,Z4123,(R u26 Z894 26)⟩,⟨(R u57 Z1251 57),(R (R Z2699 u100 100) u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u36 Z156 36),(R u101 Z1940 101),Z3298,(R u36 Z156 36)⟩,⟨Z541,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3703,Z541⟩,⟨(R u87 Z967 87),Z2435,(R (R Z4167 u62 62) u126 126),(R u87 Z967 87)⟩,⟨(R Z1392 u95 95),Z2837,(R Z1392 u95 95),(R Z1392 u95 95)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R u101 Z2000 101),Z3412,(R (R Z296 u69 69) u86 86)⟩,⟨Z566,(R (R Z2275 u100 100) u124 124),Z3823,Z566⟩,⟨Z1036,(R u121 Z2516 121),Z1036,Z1036⟩,⟨Z1712,(R u57 Z2923 57),Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1791 u33 33),(R u121 Z2943 121),(R u1 Z44 1)⟩,⟨Z455,(R u57 Z2070 57),Z3517,Z455⟩,⟨(R (R u78 Z719 78) u80 80),(R u78 Z2370 78),Z4025,(R (R u78 Z719 78) u80 80)⟩,⟨(R (R Z1206 u23 23) u32 32),Z2641,(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩⟩,⟨⟨(R u65 Z117 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3227,(R u65 Z117 65)⟩,⟨Z512,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3639,Z512⟩,⟨(R u26 Z903 26),Z2414,(R (R Z4131 u62 62) u126 126),(R u26 Z903 26)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2769,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z162,(R u37 Z1969 37),(R (R Z3311 u124 124) u126 126),Z162⟩,⟨(R u79 Z545 79),Z2218,Z3749,(R u79 Z545 79)⟩,⟨Z972,(R (R (R Z2456 u44 44) u64 64) u176 176),Z972,Z972⟩,⟨Z1428,(R u87 Z2841 87),Z1428,Z1428⟩⟩,⟨⟨(R u79 Z335 79),(R u36 Z2017 36),Z3445,(R u79 Z335 79)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 Z2287 37),Z3868,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z1041,(R (R (R Z2563 u52 52) u58 58) u178 178),Z1041,Z1041⟩,⟨(R u36 Z1727 36),(R u57 Z2927 57),(R u36 Z1727 36),(R u36 Z1727 36)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1813 u97 97) u100 100),(R u121 Z3037 121),(R u65 Z65 65)⟩,⟨(R u26 Z473 26),(R Z2086 u33 33),Z3525,(R u26 Z473 26)⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),Z2385,Z4058,(R (R (R u79 Z773 79) u80 80) u95 95)⟩,⟨(R u96 Z1225 96),Z2645,(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨(R u65 Z130 65),(R u37 Z1910 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u65 Z130 65)⟩,⟨Z521,Z2166,Z3651,Z521⟩,⟨Z936,(R u79 Z2418 79),Z4137,Z936⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2806,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z178,(R u37 Z1974 37),Z3321,Z178⟩,⟨(R u79 Z550 79),Z2222,Z3765,(R u79 Z550 79)⟩,⟨Z989,(R Z2483 u80 80),Z989,Z989⟩,⟨(R u21 Z1462 21),(R u87 Z2851 87),(R u21 Z1462 21),(R u21 Z1462 21)⟩⟩,⟨⟨Z353,Z2025,Z3471,Z353⟩,⟨(R Z613 u80 80),Z2329,Z3914,(R Z613 u80 80)⟩,⟨(R u21 Z1080 21),Z2590,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1755,(R u121 Z2931 121),Z1755,Z1755⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u36 Z1771 36),(R u121 Z2936 121),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R Z401 u80 80),Z2046,Z3495,(R Z401 u80 80)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R Z2354 u14 14) u62 62),Z3930,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u87 (R u85 Z1167 85) 87),Z2610,(R u87 (R u85 Z1167 85) 87),(R u87 (R u85 Z1167 85) 87)⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u57 Z3117 57),(R u1 Z90 1)⟩,⟨(R u78 Z486 78),(R u121 Z2106 121),Z3551,(R u78 Z486 78)⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),Z2399,Z4115,(R (R (R Z800 u14 14) u15 15) u32 32)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2686,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u36 Z150 36),(R u101 Z1933 101),(R Z3261 u95 95),(R u36 Z150 36)⟩,⟨(R Z534 u15 15),Z2185,Z3668,(R Z534 u15 15)⟩,⟨(R (R Z957 u17 17) u23 23),(R u79 Z2426 79),Z4150,(R (R Z957 u17 17) u23 23)⟩,⟨(R Z1389 u95 95),(R (R Z2829 u23 23) u53 53),(R Z1389 u95 95),(R Z1389 u95 95)⟩⟩,⟨⟨(R u78 Z284 78),(R u101 Z1995 101),Z3328,(R u78 Z284 78)⟩,⟨(R u79 Z557 79),(R (R Z2270 u100 100) u124 124),Z3817,(R u79 Z557 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2488,(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u96 (R u94 Z1645 94) 96),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u36 Z1775 36),(R u121 Z2940 121),(R u1 Z38 1)⟩,⟨Z406,Z2053,Z3501,Z406⟩,⟨(R u94 (R u78 Z705 78) 94),(R u78 Z2362 78),(R (R Z3938 u62 62) u126 126),(R u94 (R u78 Z705 78) 94)⟩,⟨Z1195,(R (R (R Z2618 u52 52) u59 59) u179 179),Z1195,Z1195⟩⟩,⟨⟨(R u1 Z103 1),(R u37 Z1875 37),(R u121 Z3143 121),(R u1 Z103 1)⟩,⟨(R u78 Z498 78),Z2135,Z3613,(R u78 Z498 78)⟩,⟨(R u26 Z897 26),Z2411,Z4125,(R u26 Z897 26)⟩,⟨(R u121 Z1277 121),Z2753,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u36 Z159 36),(R u37 Z1959 37),(R u96 Z3299 96),(R u36 Z159 36)⟩,⟨Z542,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3742,Z542⟩,⟨(R u87 Z969 87),Z2439,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1393 u95 95),Z2838,(R Z1393 u95 95),(R Z1393 u95 95)⟩⟩,⟨⟨(R (R (R Z326 u5 5) u15 15) u23 23),Z2009,Z3424,(R (R (R Z326 u5 5) u15 15) u23 23)⟩,⟨Z567,(R u37 Z2278 37),Z3825,Z567⟩,⟨Z1037,Z2551,Z1037,Z1037⟩,⟨(R u36 Z1723 36),(R u57 Z2924 57),(R u36 Z1723 36),(R u36 Z1723 36)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1808,(R u121 Z2944 121),(R u1 Z45 1)⟩,⟨Z459,(R u57 Z2074 57),Z3519,Z459⟩,⟨(R u79 Z763 79),(R u78 Z2373 78),(R (R Z4032 u62 62) u126 126),(R u79 Z763 79)⟩,⟨(R u96 (R u87 Z1213 87) 96),Z2642,(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩⟩,⟨⟨(R u65 Z118 65),Z1905,Z3231,(R u65 Z118 65)⟩,⟨Z515,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3641,Z515⟩,⟨(R Z906 u17 17),(R u79 Z2415 79),Z4132,(R Z906 u17 17)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R Z2778 u53 53) u62 62),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨Z172,(R u37 Z1970 37),Z3317,Z172⟩,⟨Z546,Z2219,Z3752,Z546⟩,⟨(R u87 Z980 87),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u96 Z1437 96),(R u87 Z2842 87),(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z2019,Z3449,(R u87 (R u79 Z343 79) 87)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 Z2290 37),Z3872,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1046 21),(R (R (R Z2565 u52 52) u58 58) u178 178),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u36 Z1728 36),(R u57 Z2928 57),(R u36 Z1728 36),(R u36 Z1728 36)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1814 u97 97) u100 100),(R u121 Z3038 121),(R u65 Z68 65)⟩,⟨Z474,(R u121 Z2093 121),Z3545,Z474⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),Z2387,Z4061,(R (R (R u79 Z774 79) u80 80) u95 95)⟩,⟨(R u96 Z1226 96),Z2646,(R u96 Z1226 96),(R u96 Z1226 96)⟩⟩,⟨⟨Z139,(R u37 Z1911 37),(R (R (R Z3236 u59 59) u64 64) u191 191),Z139⟩,⟨Z522,Z2167,Z3661,Z522⟩,⟨Z944,Z2420,(R (R Z4139 u62 62) u126 126),Z944⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2811,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z179,(R Z1983 u167 167),Z3322,Z179⟩,⟨(R u79 Z551 79),Z2250,Z3767,(R u79 Z551 79)⟩,⟨Z990,(R Z2484 u80 80),Z990,Z990⟩,⟨(R (R Z1470 u30 30) u157 157),Z2859,(R (R Z1470 u30 30) u157 157),(R (R Z1470 u30 30) u157 157)⟩⟩,⟨⟨Z370,(R u36 Z2028 36),Z3472,Z370⟩,⟨(R Z614 u80 80),Z2330,(R (R Z3916 u62 62) u126 126),(R Z614 u80 80)⟩,⟨(R u21 Z1082 21),Z2591,(R u21 Z1082 21),(R u21 Z1082 21)⟩,⟨Z1756,(R u121 Z2932 121),Z1756,Z1756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u36 Z1772 36),(R u121 Z2937 121),(R u65 Z21 65)⟩,⟨(R Z403 u80 80),Z2047,Z3496,(R Z403 u80 80)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R Z2355 u14 14) u62 62),Z3931,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u87 (R u85 Z1168 85) 87),Z2613,(R u87 (R u85 Z1168 85) 87),(R u87 (R u85 Z1168 85) 87)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u57 Z3118 57),(R u1 Z91 1)⟩,⟨Z489,Z2117,Z3606,Z489⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R Z2406 u15 15),Z4120,(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z2694 u100 100) u124 124),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u36 Z151 36),(R u101 Z1934 101),(R Z3262 u95 95),(R u36 Z151 36)⟩,⟨(R Z538 u15 15),Z2188,Z3670,(R Z538 u15 15)⟩,⟨(R (R Z959 u17 17) u23 23),(R u79 Z2427 79),(R (R Z4152 u62 62) u126 126),(R (R Z959 u17 17) u23 23)⟩,⟨(R Z1390 u95 95),(R (R Z2830 u23 23) u53 53),(R Z1390 u95 95),(R Z1390 u95 95)⟩⟩,⟨⟨(R u78 Z288 78),(R u101 Z1996 101),Z3351,(R u78 Z288 78)⟩,⟨Z558,(R (R Z2273 u100 100) u124 124),Z3820,Z558⟩,⟨Z1025,(R u57 Z2490 57),Z1025,Z1025⟩,⟨(R u96 (R u94 Z1647 94) 96),Z2907,(R u96 (R u94 Z1647 94) 96),(R u96 (R u94 Z1647 94) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1782,(R u121 Z2941 121),(R u1 Z39 1)⟩,⟨(R u1 Z408 1),Z2064,Z3505,(R u1 Z408 1)⟩,⟨(R u94 (R u78 Z707 78) 94),Z2366,Z3939,(R u94 (R u78 Z707 78) 94)⟩,⟨Z1201,(R (R (R Z2619 u52 52) u59 59) u179 179),Z1201,Z1201⟩⟩,⟨⟨(R u1 Z104 1),(R u37 Z1879 37),Z3211,(R u1 Z104 1)⟩,⟨Z500,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3632,Z500⟩,⟨(R u26 Z898 26),(R u79 Z2412 79),Z4126,(R u26 Z898 26)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2765,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u36 Z160 36),(R u37 Z1960 37),(R u96 Z3300 96),(R u36 Z160 36)⟩,⟨(R u79 Z543 79),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3745,(R u79 Z543 79)⟩,⟨Z970,Z2444,Z970,Z970⟩,⟨(R u96 Z1425 96),(R u87 Z2839 87),(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩,⟨⟨(R u79 Z331 79),Z2011,Z3425,(R u79 Z331 79)⟩,⟨Z576,(R u37 Z2281 37),Z3854,Z576⟩,⟨Z1038,Z2560,Z1038,Z1038⟩,⟨(R u36 Z1724 36),(R u57 Z2925 57),(R u36 Z1724 36),(R u36 Z1724 36)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1809,(R u121 Z2980 121),(R u65 Z63 65)⟩,⟨(R u26 Z462 26),(R u57 Z2076 57),Z3521,(R u26 Z462 26)⟩,⟨(R u79 Z768 79),Z2382,Z4055,(R u79 Z768 79)⟩,⟨(R u96 (R u87 Z1216 87) 96),Z2643,(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩⟩,⟨⟨(R u65 Z127 65),(R u37 Z1906 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u65 Z127 65)⟩,⟨Z516,Z2164,Z3644,Z516⟩,⟨Z925,Z2416,Z4133,Z925⟩,⟨Z1341,(R (R (R Z2803 u86 86) u117 117) u126 126),Z1341,Z1341⟩⟩,⟨⟨Z173,(R u37 Z1971 37),Z3318,Z173⟩,⟨Z547,Z2220,Z3756,Z547⟩,⟨(R u87 Z981 87),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R (R Z1444 u90 90) u124 124),Z2849,(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z344 79),(R u36 Z2022 36),Z3469,(R u79 Z344 79)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z2299 u173 173),Z3902,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u23 23) u53 53),(R (R (R Z2567 u52 52) u58 58) u178 178),(R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u23 23) u53 53),(R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u23 23) u53 53)⟩,⟨Z1729,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z1729,Z1729⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u36 Z1819 36),(R u121 Z3039 121),(R u65 Z69 65)⟩,⟨(R u26 Z475 26),(R u121 Z2096 121),Z3546,(R u26 Z475 26)⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),Z2388,(R (R Z4063 u62 62) u126 126),(R (R (R u79 Z775 79) u80 80) u95 95)⟩,⟨Z1227,Z2674,Z1227,Z1227⟩⟩,⟨⟨Z141,(R u37 Z1913 37),Z3258,Z141⟩,⟨Z528,Z2168,Z3663,Z528⟩,⟨Z945,(R u79 Z2421 79),Z4140,Z945⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2812,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z181,(R u101 Z1985 101),Z3323,Z181⟩,⟨Z554,Z2253,Z3773,Z554⟩,⟨Z992,(R Z2485 u80 80),Z992,Z992⟩,⟨Z1566,(R (R (R Z2880 u52 52) u64 64) u184 184),Z1566,Z1566⟩⟩,⟨⟨(R Z377 u136 136),(R u36 Z2029 36),Z3475,(R Z377 u136 136)⟩,⟨(R Z616 u80 80),Z2340,Z3922,(R Z616 u80 80)⟩,⟨(R u21 Z1083 21),Z2592,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1758,(R u121 Z2933 121),Z1758,Z1758⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u36 Z1773 36),(R u121 Z2938 121),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R Z404 u80 80),Z2051,Z3498,(R Z404 u80 80)⟩,⟨(R u79 (R u78 Z645 78) 79),Z2356,Z3933,(R u79 (R u78 Z645 78) 79)⟩,⟨(R u87 (R u85 Z1171 85) 87),(R (R (R Z2615 u52 52) u59 59) u179 179),(R u87 (R u85 Z1171 85) 87),(R u87 (R u85 Z1171 85) 87)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u57 Z3124 57),(R u1 Z92 1)⟩,⟨(R u78 Z492 78),Z2122,Z3608,(R u78 Z492 78)⟩,⟨Z883,(R Z2408 u15 15),(R (R Z4122 u62 62) u126 126),Z883⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z2698 u100 100) u124 124),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨Z155,(R u101 Z1938 101),(R Z3263 u95 95),Z155⟩,⟨(R u79 Z539 79),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3697,(R u79 Z539 79)⟩,⟨(R (R Z962 u17 17) u23 23),(R u79 Z2428 79),(R (R Z4163 u62 62) u126 126),(R (R Z962 u17 17) u23 23)⟩,⟨Z1391,(R (R Z2832 u23 23) u53 53),Z1391,Z1391⟩⟩,⟨⟨(R u78 Z291 78),(R u101 Z1997 101),Z3385,(R u78 Z291 78)⟩,⟨Z565,(R (R Z2274 u100 100) u124 124),Z3821,Z565⟩,⟨Z1029,(R (R (R Z2511 u17 17) u33 33) u53 53),Z1029,Z1029⟩,⟨(R u96 (R (R Z1657 u80 80) u95 95) 96),Z2910,(R u96 (R (R Z1657 u80 80) u95 95) 96),(R u96 (R (R Z1657 u80 80) u95 95) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1785,(R u121 Z2942 121),(R u1 Z43 1)⟩,⟨(R Z429 u137 137),(R u57 Z2067 57),Z3506,(R Z429 u137 137)⟩,⟨(R u94 (R u78 Z714 78) 94),(R u78 Z2368 78),Z4018,(R u94 (R u78 Z714 78) 94)⟩,⟨(R (R Z1203 u23 23) u32 32),Z2639,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩⟩,⟨⟨(R u65 Z116 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3225,(R u65 Z116 65)⟩,⟨(R u78 Z503 78),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3635,(R u78 Z503 78)⟩,⟨(R u26 Z901 26),Z2413,Z4129,(R u26 Z901 26)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2766,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u36 Z161 36),(R u37 Z1961 37),(R u96 Z3310 96),(R u36 Z161 36)⟩,⟨(R u79 Z544 79),Z2217,Z3746,(R u79 Z544 79)⟩,⟨Z971,Z2450,Z971,Z971⟩,⟨(R u96 Z1426 96),Z2840,(R u96 Z1426 96),(R u96 Z1426 96)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R u36 Z2016 36),Z3427,(R u87 (R u79 Z334 79) 87)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u37 Z2284 37),Z3866,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z1040,(R (R (R Z2562 u52 52) u58 58) u178 178),Z1040,Z1040⟩,⟨(R u36 Z1726 36),(R u57 Z2926 57),(R u36 Z1726 36),(R u36 Z1726 36)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1811,(R u121 Z3036 121),(R u65 Z64 65)⟩,⟨(R u26 Z469 26),(R u57 Z2080 57),Z3524,(R u26 Z469 26)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2383,Z4056,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u96 (R u87 Z1217 87) 96),Z2644,(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩⟩,⟨⟨(R u65 Z129 65),(R u37 Z1907 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u65 Z129 65)⟩,⟨Z520,Z2165,Z3645,Z520⟩,⟨(R (R (R Z930 u81 81) u86 86) u90 90),(R u79 Z2417 79),Z4134,(R (R (R Z930 u81 81) u86 86) u90 90)⟩,⟨Z1358,(R (R (R Z2804 u86 86) u117 117) u126 126),Z1358,Z1358⟩⟩,⟨⟨Z175,(R u37 Z1972 37),Z3319,Z175⟩,⟨Z548,Z2221,Z3757,Z548⟩,⟨Z982,(R (R (R Z2461 u44 44) u64 64) u176 176),Z982,Z982⟩,⟨(R u21 Z1461 21),(R u87 Z2850 87),(R u21 Z1461 21),(R u21 Z1461 21)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R u36 Z2023 36),Z3470,(R u87 (R u79 Z346 79) 87)⟩,⟨(R Z612 u80 80),Z2325,Z3909,(R Z612 u80 80)⟩,⟨(R u21 Z1077 21),Z2589,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R Z1737 u33 33),(R u121 Z2930 121),(R Z1737 u33 33),(R Z1737 u33 33)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u36 Z1822 36),(R u121 Z3040 121),(R u65 Z71 65)⟩,⟨(R u26 Z479 26),(R u121 Z2100 121),Z3548,(R u26 Z479 26)⟩,⟨Z795,Z2390,Z4064,Z795⟩,⟨(R u96 Z1228 96),Z2677,(R u96 Z1228 96),(R u96 Z1228 96)⟩⟩,⟨⟨(R u36 Z148 36),(R u37 Z1914 37),(R Z3259 u95 95),(R u36 Z148 36)⟩,⟨Z532,Z2169,Z3665,Z532⟩,⟨Z946,(R u79 Z2424 79),Z4144,Z946⟩,⟨Z1381,Z2814,Z1381,Z1381⟩⟩,⟨⟨Z184,(R u101 Z1987 101),Z3325,Z184⟩,⟨(R u79 Z555 79),Z2256,Z3774,(R u79 Z555 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z2486 u80 80),(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1574 u15 15) u23 23) u32 32),(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R (R Z1574 u15 15) u23 23) u32 32),(R (R (R Z1574 u15 15) u23 23) u32 32)⟩⟩,⟨⟨(R Z379 u136 136),(R u36 Z2030 36),Z3488,(R Z379 u136 136)⟩,⟨(R Z617 u80 80),(R (R Z2352 u14 14) u62 62),Z3924,(R Z617 u80 80)⟩,⟨(R u87 (R u85 Z1156 85) 87),Z2593,(R u87 (R u85 Z1156 85) 87),(R u87 (R u85 Z1156 85) 87)⟩,⟨Z1765,(R u121 Z2934 121),Z1765,Z1765⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2504370 ok2504370)
