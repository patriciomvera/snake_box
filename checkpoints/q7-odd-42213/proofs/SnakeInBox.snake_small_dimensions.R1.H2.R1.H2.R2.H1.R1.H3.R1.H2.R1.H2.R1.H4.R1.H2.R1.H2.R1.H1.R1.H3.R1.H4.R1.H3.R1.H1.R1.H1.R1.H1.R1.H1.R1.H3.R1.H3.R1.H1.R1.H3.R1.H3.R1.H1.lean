import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2601304 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12819226767) (lf 53332555702301) (lf 3449251)) (node (lf 918828892453707908) (lf 8523341871) (lf 1062977070778040484) (lf 3473749)) (node (lf 1237141) (lf 876621) (lf 69826438291503) (lf 3473791)) (node (lf 1351717) (lf 6107603027) (lf 8523833403) (lf 16107618416))) (node (node (lf 2483200005) (lf 97318390276241) (lf 139103322218701) (lf 3326247)) (node (lf 7674638256168252850312) (lf 21475229728) (lf 9076870068535266164902) (lf 3490145)) (node (lf 14698111123) (lf 5167947789) (lf 62129856946225) (lf 116558702215196)) (node (lf 127004935774343) (lf 12544200348022960848916) (lf 139105067049149) (lf 126458065109076))) (node (node (lf 4764917767) (lf 1387137825643986964) (lf 69825364451415) (lf 3473717)) (node (lf 46732801122309) (lf 125908377247941) (lf 1958123) (lf 3178861)) (node (lf 8117414157133615939724) (lf 7449862223) (lf 811059) (lf 15033720928)) (node (lf 10994736881380318609442) (lf 1108004270018969750) (lf 141304358887615) (lf 138553498501216))) (node (node (lf 92918464454791) (lf 12685107355) (lf 1153045214430625952) (lf 3408201)) (node (lf 152833659912198) (lf 118211393151111) (lf 139104396091597) (lf 3391859)) (node (lf 1319069) (lf 62128917192781) (lf 17114783975) (lf 16644374568)) (node (lf 15906218125) (lf 16846135515) (lf 141303956250849) (lf 2031851)))) (node (node (node (lf 1597573) (lf 1450033) (lf 68725718556701) (lf 3293453)) (node (lf 11745239183) (lf 17114325179) (lf 1892455) (lf 3408215)) (node (lf 1319061) (lf 1695949) (lf 132507192058063) (lf 12214992912)) (node (lf 55528088969221) (lf 14430150867) (lf 17114816731) (lf 14227767363))) (node (node (lf 13221568645) (lf 1080961229026328744) (lf 121510330736797) (lf 3457321)) (node (lf 3422724115) (lf 811075) (lf 136905372803303) (lf 3309923)) (node (lf 10477894764999764770828) (lf 15906513101) (lf 1657386792527724592) (lf 126454307012636)) (node (lf 127005875298439) (lf 972894631594852500) (lf 1153060609606779068) (lf 16644735060))) (node (node (lf 13355786375) (lf 12282290327) (lf 53332690051105) (lf 3211583)) (node (lf 117108525670547) (lf 954875284410613892) (lf 62129722662989) (lf 3211631)) (node (lf 12819030159) (lf 16040730831) (lf 2023651) (lf 16107462768)) (node (lf 1925295) (lf 14564384981) (lf 1153061709118554302) (lf 15772450916))) (node (node (lf 11342585993) (lf 12550824091) (lf 6913040483) (lf 3539273)) (node (lf 1237127) (lf 1035941177349128326) (lf 139104127590573) (lf 3219847)) (node (lf 1843361) (lf 62128917192721) (lf 16577781943) (lf 123157382692916)) (node (lf 4228259887) (lf 1126020867820241050) (lf 1157564758855909600) (lf 16913465468)))) (node (node (node (lf 1335443) (lf 62125695672361) (lf 139103322218715) (lf 3227927)) (node (lf 13892968591) (lf 17114325167) (lf 1612349146650951718) (lf 3539287)) (node (lf 1777801) (lf 1794255) (lf 140203773452495) (lf 131951059927056)) (node (lf 6641602578041397330052) (lf 14430134419) (lf 2072701) (lf 15436636262))) (node (node (lf 13221666949) (lf 12550856883) (lf 8265136760400524181660) (lf 3195179)) (node (lf 12013756563) (lf 1859779) (lf 1117020816129425576) (lf 3457381)) (node (lf 103914386186381) (lf 15906611405) (lf 8892402629997261095088) (lf 138548935098396)) (node (lf 22542605918217) (lf 1540282755446358086) (lf 69827243532351) (lf 15772336214))) (node (node (lf 13355901063) (lf 2039991) (lf 1585320401457250336) (lf 3440961)) (node (lf 14295474325) (lf 6912860231) (lf 68726792429645) (lf 3375473)) (node (lf 104464343318670) (lf 16040714383) (lf 2056371) (lf 98967321215016)) (node (lf 11879686309) (lf 136904298930389) (lf 141304359002353) (lf 139653278580836))) (node (node (lf 95117487743109) (lf 139100905971869) (lf 1603340847750594628) (lf 3260747)) (node (lf 14429642887) (lf 5436399625) (lf 9298226494919463764140) (lf 3441021)) (node (lf 123705863938193) (lf 132505178595473) (lf 17249018089) (lf 1597622)) (node (lf 7449600047) (lf 53332555816989) (lf 3195139) (lf 7449600047)))) (node (node (node (lf 1409359877) (lf 62125695639569) (lf 139103053766813) (lf 3293473)) (node (lf 6493974569610265067656) (lf 21475344432) (lf 9076870068535266394310) (lf 3375457)) (node (lf 12550643867) (lf 6241787981) (lf 8855513644349823500462) (lf 10940022812)) (node (lf 56627600613383) (lf 51132995510293) (lf 208915598884956) (lf 16912449603))) (node (node (lf 1543577607) (lf 1482805) (lf 69825498701915) (lf 3359023)) (node (lf 29139004465171) (lf 6778691653) (lf 909419) (lf 3408231)) (node (lf 121508719730829) (lf 5436465223) (lf 1007715) (lf 1490979)) (node (lf 1333091880732491784) (lf 1108004270019068102) (lf 1720444884831944766) (lf 125359358771296))) (node (node (lf 2751537159) (lf 136351657132200) (lf 141302345441489) (lf 3547567)) (node (lf 117108525670533) (lf 56630687948871) (lf 110016824868412175078228012) (lf 3482023)) (node (lf 2214830097) (lf 7583965263) (lf 1126035161941164210) (lf 123156577386536)) (node (lf 11611185293) (lf 1117015867454570708) (lf 141304358904033) (lf 139653412798566))) (node (node (lf 112711552868493) (lf 1135011022429913244) (lf 128108474425541) (lf 3342673)) (node (lf 118209782145171) (lf 180324605132808) (lf 62129856897071) (lf 3359103)) (node (lf 1351843) (lf 132506252353681) (lf 8523849851) (lf 15302312036)) (node (lf 16040468655) (lf 53332555767885) (lf 3318163) (lf 16040468655))))) (node (node (node (node (lf 1106053) (lf 16040583343) (lf 68725987057693) (lf 3514795)) (node (lf 1171471) (lf 1432213954964701230) (lf 1044961022799544484) (lf 3490133)) (node (lf 1319063) (lf 745551) (lf 110620845065368920025317422) (lf 3506559)) (node (lf 29140078370853) (lf 5704933395) (lf 17114833147) (lf 2031798))) (node (node (lf 4630683653) (lf 132503030833297) (lf 123709890863261) (lf 3375401)) (node (lf 7674638256168252833928) (lf 565315) (lf 9076870067985174806694) (lf 3514795)) (node (lf 14698373275) (lf 7315628109) (lf 1657386792662171728) (lf 117658213859356)) (node (lf 100617059360903) (lf 1531274456545656852) (lf 141304224653501) (lf 14227955796))) (node (node (lf 4765048839) (lf 169328347742228) (lf 69825364418639) (lf 3506485)) (node (lf 10182981046450943836164) (lf 117111747289221) (lf 2056427) (lf 3244397)) (node (lf 8117414157133615890572) (lf 7449731087) (lf 679987) (lf 15302156388)) (node (lf 1433773) (lf 1108003719927611542) (lf 1153061709118619886) (lf 139653010145376))) (node (node (lf 11342520455) (lf 12819325107) (lf 1153045214162190496) (lf 3424585)) (node (lf 1237139) (lf 127007486173319) (lf 139104396091565) (lf 3252619)) (node (lf 10805813393) (lf 7584096337) (lf 17114783959) (lf 139649252048936)) (node (lf 8707709976289488437388) (lf 14832853147) (lf 1157564759124410608) (lf 16644964464)))) (node (node (node (lf 1204359) (lf 3288719401) (lf 68725718491165) (lf 3457297)) (node (lf 13892722831) (lf 12819292335) (lf 1612349146651181126) (lf 3424599)) (node (lf 1220745) (lf 1679555) (lf 132507192058031) (lf 117657408552976)) (node (lf 55528894341157) (lf 14698586323) (lf 17114816699) (lf 14228676692))) (node (node (lf 11074117765) (lf 1466419) (lf 139103053717661) (lf 3506473)) (node (lf 10134659219) (lf 1614019) (lf 136905372803301) (lf 3375461)) (node (lf 10478164982626875818004) (lf 14832738501) (lf 141303419363565) (lf 10469859356)) (node (lf 6715398561535624495238) (lf 990909030104334484) (lf 1139548160517701820) (lf 138552693194836))) (node (node (lf 11208351879) (lf 9076653868811560468630) (lf 53332689952801) (lf 3350935)) (node (lf 117110136283283) (lf 1026932878448541828) (lf 62129722662957) (lf 3244399)) (node (lf 855771900466610318) (lf 14027448463) (lf 2023635) (lf 2031651)) (node (lf 1053944579064430754) (lf 136904298930391) (lf 1153061708850118846) (lf 131956697071716))) (node (node (lf 756683911430455428) (lf 16845856923) (lf 106993846205060452603936802) (lf 3162443)) (node (lf 1499287) (lf 1035945575395639430) (lf 130307497500845) (lf 3375485)) (node (lf 15100813457) (lf 101553901350691461298487312) (lf 16577650871) (lf 16644472884)) (node (lf 7449485359) (lf 1810525) (lf 1157563659344281824) (lf 17047683198)))) (node (node (node (lf 1597587) (lf 7583703085) (lf 123709890977949) (lf 3293463)) (node (lf 927837190414786694) (lf 1144019321196298414) (lf 128108608413863) (lf 3277149)) (node (lf 972865490509791368) (lf 1925327) (lf 140203773452463) (lf 16644177936)) (node (lf 8412526037914533249156) (lf 14698569875) (lf 68727732019293) (lf 16107724912))) (node (node (lf 13221798021) (lf 12282388627) (lf 9298167940976811278492) (lf 3244331)) (node (lf 14161240211) (lf 1613893) (lf 1117024664621465768) (lf 3506533)) (node (lf 103914654638229) (lf 15906480269) (lf 9445818464107209818288) (lf 139648446742556)) (node (lf 1333091880732508196) (lf 1540282755446358038) (lf 69826438225983) (lf 131955757547606))) (node (node (lf 13356032135) (lf 1482921) (lf 1585320401323032608) (lf 3473729)) (node (lf 14295408773) (lf 6912925767) (lf 68726792429613) (lf 3408241)) (node (lf 104464343285902) (lf 1071971074416623758) (lf 1859795) (lf 12215189544)) (node (lf 12685025453) (lf 15101272277) (lf 141304359002337) (lf 15435915366))) (node (node (lf 112709673787525) (lf 139100905906333) (lf 1603340847750594596) (lf 3293515)) (node (lf 14429905047) (lf 5436383241) (lf 1957999) (lf 3473789)) (node (lf 15100813457) (lf 132506252353741) (lf 17249018073) (lf 14228570196)) (node (lf 91277957943850287122137102) (lf 68725718605909) (lf 3227907) (lf 91277957943850287122137102)))) (node (node (node (lf 4630585349) (lf 7583703057) (lf 123709890928845) (lf 3211559)) (node (lf 7674566190327676371080) (lf 21475344416) (lf 9076870068535266394278) (lf 3408225)) (node (lf 14698127515) (lf 7315529805) (lf 9372026984762365821102) (lf 92369446043676)) (node (lf 10847144907794593103878) (lf 1531274456545771588) (lf 208915598770268) (lf 16913031292))) (node (node (lf 2617319431) (lf 29140480991253) (lf 53332690001999) (lf 3375413)) (node (lf 46732801122323) (lf 5704818693) (lf 876643) (lf 3424615)) (node (lf 6936696433977169445004) (lf 7449747535) (lf 1007699) (lf 1491107)) (node (lf 11879653543) (lf 972895731106496662) (lf 1720444884026638398) (lf 15772418144))) (node (node (lf 2751537157) (lf 4228341787) (lf 1153045214430691536) (lf 3227973)) (node (lf 117110136348821) (lf 56630687883271) (lf 139104396091621) (lf 3506545)) (node (lf 6509830173) (lf 62128917192783) (lf 17114800375) (lf 125355600674856)) (node (lf 15906218149) (lf 1794139) (lf 141304224751857) (lf 16107044971))) (node (node (lf 95118293049477) (lf 1135011022027194524) (lf 130307766132933) (lf 3375445)) (node (lf 12282159239) (lf 180325276237832) (lf 69826572574799) (lf 3383707)) (node (lf 1368227) (lf 1080978823360118928) (lf 8389615707) (lf 15436529766)) (node (lf 12819226791) (lf 68725987057749) (lf 3326211) (lf 12819226791))))) (node (node (node (node (lf 1204357) (lf 16040452239) (lf 68725718556749) (lf 3547567)) (node (lf 9731956871) (lf 12819325111) (lf 1062975421309026468) (lf 3539285)) (node (lf 1237129) (lf 876635) (lf 110621361578709332567638062) (lf 3539327)) (node (lf 29139809902597) (lf 6107619411) (lf 16980599003) (lf 16912924796))) (node (node (lf 9463472261) (lf 132503030800529) (lf 139103322218653) (lf 3408169)) (node (lf 1204243) (lf 581699) (lf 132506789404901) (lf 3539297)) (node (lf 981886983818403986) (lf 14027432133) (lf 1657386792662171696) (lf 123155772080156)) (node (lf 127005875364007) (lf 990910679573217476) (lf 1153060609606910172) (lf 15772319828))) (node (node (lf 9597689991) (lf 846776247694688404) (lf 1843297) (lf 3522869)) (node (lf 10537312403) (lf 125907840311429) (lf 1941613) (lf 3309933)) (node (lf 10403111055) (lf 100949364644900102929432590) (lf 1666398938913718322) (lf 15436374118)) (node (lf 1532077) (lf 123709622509781) (lf 9445881521099734106302) (lf 126459138850916))) (node (node (lf 9731907717) (lf 12819325083) (lf 9445746396616225063072) (lf 3457353)) (node (lf 12282159251) (lf 127008023044231) (lf 132507057627309) (lf 3449251)) (node (lf 15100813469) (lf 6510223377) (lf 17114783927) (lf 12215287860)) (node (lf 1433647) (lf 14698569883) (lf 1157564759124410592) (lf 138554572243056)))) (node (node (node (lf 1335431) (lf 7583703087) (lf 105181121531399715726917660) (lf 3178773)) (node (lf 11745222791) (lf 140200551833775) (lf 1612349146651181094) (lf 3473751)) (node (lf 1777813) (lf 1794253) (lf 140203907735759) (lf 123154966773776)) (node (lf 125905692565637) (lf 14295916691) (lf 16846119099) (lf 15033983072))) (node (node (lf 13221601413) (lf 3959857203) (lf 139103053652125) (lf 3522857)) (node (lf 10403094675) (lf 1630403) (lf 136905372803241) (lf 3391845)) (node (lf 10478164982626875768844) (lf 15906480325) (lf 141303419363537) (lf 131951865233436)) (node (lf 8486285992611741450374) (lf 990910679573102740) (lf 1153060608667254972) (lf 139652204838996))) (node (node (lf 13355835527) (lf 1499317) (lf 1585320401457348688) (lf 3375425)) (node (lf 10537312389) (lf 1630279) (lf 68727060930637) (lf 3285391)) (node (lf 87971266216078) (lf 16040714439) (lf 2056419) (lf 2031779)) (node (lf 1417261) (lf 15101272279) (lf 1148555360443678910) (lf 16644866148))) (node (node (lf 9887797121270329483268) (lf 9224227824150620029082) (lf 15504023779) (lf 3195211)) (node (lf 1761431) (lf 5436399685) (lf 8855504637150434525356) (lf 3391869)) (node (lf 10805813393) (lf 132506252353743) (lf 17249018103) (lf 139650057355316)) (node (lf 4228243495) (lf 53332555817045) (lf 3162371) (lf 139654889193596)))) (node (node (node (lf 873787397950718084) (lf 3288670225) (lf 139103053766869) (lf 3391773)) (node (lf 82209907429036952849072136) (lf 4228259873) (lf 127008828350631) (lf 3342685)) (node (lf 1269787) (lf 1794243) (lf 131407143362735) (lf 138548129792016)) (node (lf 1368103) (lf 8043744303020015894674) (lf 1711436586065690716) (lf 2031683))) (node (node (lf 7231862348606289805445) (lf 12550824083) (lf 9298154428528259072156) (lf 3309867)) (node (lf 7748434236364146507923) (lf 5704884293) (lf 1117024664621449384) (lf 3539301)) (node (lf 121508719763613) (lf 8707854109071898083468) (lf 9445818464106941382832) (lf 11275624488)) (node (lf 1333088032240467976) (lf 1540278906820018198) (lf 1720444884832075870) (lf 16644751446))) (node (node (lf 7305658333200028598407) (lf 2039989) (lf 141302345474265) (lf 3506497)) (node (lf 14295670933) (lf 5839052807) (lf 110016382146554406048989228) (lf 3441009)) (node (lf 104463940632718) (lf 1712209) (lf 1859763) (lf 13087604776)) (node (lf 11879686285) (lf 16711885013) (lf 141304358969585) (lf 131956831289446))) (node (node (lf 95118293082253) (lf 851282596235411612) (lf 1603336999258325028) (lf 3342667)) (node (lf 12282159251) (lf 180325276237892) (lf 69826572574823) (lf 3506557)) (node (lf 319523) (lf 123709085556881) (lf 1153058410315186392) (lf 14362787926)) (node (lf 11879702695) (lf 51133398294557) (lf 3252619) (lf 11879702695)))) (node (node (node (lf 2483134469) (lf 97318524493969) (lf 139103322218709) (lf 3227943)) (node (lf 7674638247921714299016) (lf 175926021586976) (lf 8781695141208057757862) (lf 3440993)) (node (lf 120407060603027) (lf 6241755205) (lf 9372022478413690945710) (lf 12215091228)) (node (lf 96218610196615) (lf 1531274456545771540) (lf 141304224768237) (lf 17046683715))) (node (node (lf 4764803079) (lf 169328347856932) (lf 69825498701911) (lf 3391797)) (node (lf 29139004465157) (lf 6778560517) (lf 1007723) (lf 3457383)) (node (lf 8117288054694580748428) (lf 7449731143) (lf 1007667) (lf 1597603)) (node (lf 97318121824393) (lf 1108004270019068054) (lf 141304358985967) (lf 131956428636256))) (node (node (lf 2751602697) (lf 11585104751532957909018) (lf 1013430876934635680) (lf 3342663)) (node (lf 7822230220957683957892) (lf 98531217821735768159698950) (lf 132507057823949) (lf 3539313)) (node (lf 6509830161) (lf 6510223437) (lf 16712130791) (lf 126455112319016)) (node (lf 12684992653) (lf 6376104027) (lf 141304224751841) (lf 16108052592))) (node (node (lf 112710479093893) (lf 1564735) (lf 130307497435301) (lf 3391829)) (node (lf 14429642887) (lf 180325276221448) (lf 69826572574767) (lf 3408255)) (node (lf 1466531) (lf 1728595) (lf 8389615675) (lf 1491051)) (node (lf 11745419407) (lf 53332555767837) (lf 3350935) (lf 11745419407))))) (node (node (node (node (lf 1335429) (lf 8781505959783715618958) (lf 51132995575837) (lf 3383707)) (node (lf 96216999387271) (lf 140200551866551) (lf 1062977070777794724) (lf 3359063)) (node (lf 1777815) (lf 12175328519692063703106) (lf 140203907735783) (lf 85771570872336)) (node (lf 55528894308389) (lf 5839151123) (lf 16980598971) (lf 17047142526))) (node (node (lf 11074084997) (lf 797232803100295312) (lf 139103053717709) (lf 3424553)) (node (lf 1543675923) (lf 680003) (lf 136904835916005) (lf 3228003)) (node (lf 1286173) (lf 14832771277) (lf 1657386792661942320) (lf 125354795368476)) (node (lf 127005338427527) (lf 990910679573217428) (lf 1153060609606910140) (lf 131955623329876))) (node (node (lf 11208302727) (lf 12819292339) (lf 53332690051153) (lf 3522875)) (node (lf 14295408787) (lf 125908377182341) (lf 68727060930661) (lf 3342701)) (node (lf 12819062927) (lf 14027448519) (lf 2056439) (lf 1925283)) (node (lf 1532079) (lf 136903762043093) (lf 1153061709118619838) (lf 15301697636))) (node (node (lf 11342520453) (lf 16845889723) (lf 1859683) (lf 3490121)) (node (lf 14429642899) (lf 963883583311200390) (lf 139104127590605) (lf 3187075)) (node (lf 1319057) (lf 7583965201) (lf 16577781975) (lf 13087703092)) (node (lf 3288719399) (lf 16846119067) (lf 1157564759124345056) (lf 139654083887216)))) (node (node (node (lf 1597575) (lf 3288703017) (lf 123709890978005) (lf 3211543)) (node (lf 13892706439) (lf 17114325175) (lf 1612345298024710182) (lf 3490135)) (node (lf 1777825) (lf 1695939) (lf 140203907735727) (lf 125353990062096)) (node (lf 125906229436549) (lf 14698602707) (lf 9372081034554964132026) (lf 15302418532))) (node (node (lf 11074183301) (lf 3557187603) (lf 9298167940976811344076) (lf 3162411)) (node (lf 12013723795) (lf 1728707) (lf 1080992019110461608) (lf 3424613)) (node (lf 86322065875085) (lf 13758931085) (lf 141303419363505) (lf 16644276252)) (node (lf 1384489) (lf 1761367) (lf 2089087) (lf 125358687682646))) (node (node (lf 11208417415) (lf 1499305) (lf 1585320401457348640) (lf 3408193)) (node (lf 12147990677) (lf 5839118407) (lf 68727060930605) (lf 3342703)) (node (lf 104464343318678) (lf 13893165199) (lf 2056403) (lf 16912769148)) (node (lf 7315267629) (lf 16711885015) (lf 141304359002361) (lf 138553766936676))) (node (node (lf 86321394720901) (lf 139100906021021) (lf 1876069) (lf 3244363)) (node (lf 12282159239) (lf 4765294601) (lf 9298240007368015970476) (lf 3416479)) (node (lf 15100813469) (lf 123709085573265) (lf 16712130777) (lf 1491011)) (node (lf 7449468967) (lf 68725987057755) (lf 3187075) (lf 7449468967)))) (node (node (node (lf 1089541) (lf 7583703081) (lf 121510733455517) (lf 3490077)) (node (lf 114908697043081) (lf 175926021586976) (lf 131407143297191) (lf 3318163)) (node (lf 10537361555) (lf 1053962173398220994) (lf 140203773255855) (lf 139647641436176)) (node (lf 56628003282983) (lf 1744981) (lf 208915598884972) (lf 2031811))) (node (node (lf 1105927) (lf 6863008549520194945170) (lf 53332690034775) (lf 3326251)) (node (lf 1220629) (lf 6778626117) (lf 893035) (lf 3359079)) (node (lf 121506572181645) (lf 1695823) (lf 9445818463007429755056) (lf 12080930868)) (node (lf 1333091880732508168) (lf 1540282755446259734) (lf 1720444884832075838) (lf 139652339056726))) (node (node (lf 1122313) (lf 2039977) (lf 141302345474257) (lf 3522881)) (node (lf 99516339626117) (lf 6912794631) (lf 110016824881924623630434348) (lf 3457393)) (node (lf 1318945) (lf 6510223439) (lf 1728691) (lf 117659019165736)) (node (lf 12684992677) (lf 16711950553) (lf 141304358969569) (lf 16644882534))) (node (node (lf 112710479126669) (lf 1135011022429913260) (lf 1603340847750348836) (lf 3359055)) (node (lf 14429642899) (lf 1477224662940811272) (lf 62129856897103) (lf 3539325)) (node (lf 811043) (lf 132505178579089) (lf 2056315) (lf 15033876576)) (node (lf 12819243183) (lf 68725718605853) (lf 3293443) (lf 12819243183)))) (node (node (node (lf 4630618117) (lf 132503030849681) (lf 123709890928797) (lf 3309863)) (node (lf 7674638256168252850316) (lf 175926021586976) (lf 9076843046387410583718) (lf 3473761)) (node (lf 12550627475) (lf 7315497029) (lf 1974385) (lf 13087506460)) (node (lf 127005338443943) (lf 1531270608053633044) (lf 141304224768221) (lf 123159530176596))) (node (node (lf 2617434119) (lf 169328347856916) (lf 69825498701903) (lf 3424565)) (node (lf 46732801187861) (lf 97926681115943859833552900) (lf 1941739) (lf 3539303)) (node (lf 8117414157133615939732) (lf 5302181903) (lf 811091) (lf 14228414548)) (node (lf 483373) (lf 9076770979996205891734) (lf 141304358953199) (lf 16644833376))) (node (node (lf 9731907719) (lf 12819341499) (lf 1153045214430691488) (lf 3375433)) (node (lf 1237015) (lf 127008023109831) (lf 132507057823917) (lf 3359091)) (node (lf 1297089471455658000) (lf 7583965261) (lf 16712130775) (lf 131952670539816)) (node (lf 15906349229) (lf 6376087635) (lf 141304224686305) (lf 2031723))) (node (node (lf 112711552966797) (lf 8523341883) (lf 1062977070778040516) (lf 3424597)) (node (lf 14429905047) (lf 647245) (lf 69826438291535) (lf 3441023)) (node (lf 1859747) (lf 5839167571) (lf 8523833435) (lf 1925302)) (node (lf 16040452263) (lf 68725987057741) (lf 3416479) (lf 16040452263))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xec23f7c2d30761 0x1a723f8c2d90876 0x15e42dc47f38dca 0x1fde1bf83b28feb) (w 0x1fe60eb81d90275 0x1fee2ca853b0735 0x1ab23fec53b0b71 0x1ffe36986ad8dde)) (q (w 0x1a1a400c5630771 0x201632f88038df6 0x201e16982f9076e 0x1a6c404c6ef0dd9) (w 0x16da406c5951017 0x153c2e1480f89ea 0xc416548118a96 0x16941d283a709b6))) (q (q (w 0xeca409c38b0b0a 0x32400a48158a86 0x205e1d283a70062 0x169440cc54f074d) (w 0x20762c185a49037 0xef240fc37f0739 0x208e07688218ac6 0x52412c6fb0df1)) (q (w 0xf02413c0e301d2 0x1b4a1ddc3bb0a96 0x8c409243c19012 0x11a424548298466) (w 0x185637786149057 0x19ea416c0d5074d 0x193a417c6870df6 0x136c40e48318dde)))) (q (q (q (w 0x20d6374866c9067 0x1a6241bc5830b51 0x20ee37c88398df6 0x151241ec82f073d) (w 0x1d8236fc6070dbe 0x15d2129c25304aa 0x1b9431f483f8b9e 0x1af436c868c9083)) (q (w 0x211629f84749087 0x1a6c423c6ef0cf9 0x20e641c86869093 0x1a8c350484b8762) (w 0x1144427c655109b 0x214e418863c90a3 0x16d242ac6e50cfd 0x21661d888578a76))) (q (q (w 0x94c3a882570ed5 0x1d462c185a684a7 0x19320d0c1a100a9 0x174c41b485b8df6) (w 0x217e30780e090bb 0x532430c1610295 0x16d4141486382c2 0x1b42141c53d045a)) (q (w 0x219e35b88658df6 0x184a434c4db0b59 0x180c30b45f98bf2 0x18d434b86728c27) (w 0x216230bc1c1060e 0x18da19fc33f0686 0x11d21a1c1c10bfa 0x9c42d446378a82))))) (q (q (q (q (w 0x21ae0b0811290b3 0xe9a308c6e30c21 0x10a418b486d8856 0x1bbc31e486f882e) (w 0x1d343cb801490e3 0x93c12b87828f2f 0x21d627085ac90e7 0x1a8c3214877885a)) (q (w 0xe7c12088798d06 0x1ac436c868090f7 0x114a43ec475073e 0xa1c0e5487f9092) (w 0x216e42d86f89103 0x1a0a441c8530541 0x1bec35b48858d46 0xfa2444c6ab110f))) (q (q (w 0x108422d488b8b0a 0x223e2a1839e911b 0x118a31ac6350381 0x95c3df489182d2) (w 0x219437c48938eb2 0x16ec44ac52710cb 0xe4c08e83e8912f 0x22663fe83b2823b)) (q (w 0x3c607880e70029 0x205a44dc8410de1 0x1b94378481790de 0x226e44d859890df) (w 0x61c10b88830485 0x1ecc2ea87b6913b 0x16642cd8579098e 0xb0c1f084328f6f)))) (q (q (q (w 0x15641d483a7102e 0x40407380f1046e 0x205e1c483bc81e3 0x227e411854f0b99) (w 0x228612882550ec9 0x1562451c2510ee5 0x39c1d382370b3e 0x167e1c488170202)) (q (w 0x229606680c50029 0x1892418c8310dd9 0x6cc453c63d0dde 0x22a60c38217047a) (w 0x22ae2cc86050ded 0x100c456c89b0479 0x22c62a1823e915f 0x140c18388350d91))) (q (q (w 0x1b9434548358502 0x22ce1d886ff0d17 0x1a7445ac6e50cc5 0x22e622882fb116f) (w 0x17ca45dc5830b85 0x431988bd8dc6 0x120c0ed84ee917f 0x1b9431348c188fe)) (q (w 0x19ba462c6d51187 0x22f61838001117a 0x20361ff880d0899 0x231e2ff86ed0b31) (w 0x114c464c80b0b31 0x233629c84729197 0x1982467c43d0761 0xfa2468c67d0dde)))))) (q (q (q (q (q (w 0x1202469c11b0832 0x9cc0e548d589ce 0x61c23a426f84de 0x534132829291af) (w 0x17f42fd48d982a6 0x17f611885588bf7 0x236e1cd82b308fd 0x1a3a46ec8030dd5)) (q (w 0x61c0d9468f8d46 0x23861f2855891bf 0x1a1c30386eb0b31 0xfec2bc837f0762) (w 0xff405f839c8c0f 0x2396405845291c7 0x239e227884f0535 0x1e02425c84b089d))) (q (q (w 0xa6a474c779098e 0x23b611f88eb90a6 0x113a477c36308a5 0x20e422748f19192) (w 0x7d40dd81aa91e7 0x23de2c581ca91eb 0x23e615088310b2d 0x6da0ddc1bb0451)) (q (w 0x199c301862b042e 0x165a114c36305f6 0x1a8c33348fb899e 0xe6a315c62b0ccf) (w 0x215437848fd8572 0x166429d839c91ff 0x180430186f10d06 0x2301c63f0c86)))) (q (q (q (w 0xe722f9c5f50be6 0x1bc42a186010cfe 0x17d63018599047e 0xdfc1ce882f119d) (w 0x19fe08c814e8c7f 0x642303c43d0c0d 0xd0c36749018066 0x241615c87789207)) (q (w 0xbd2483c31f0b29 0x114c34e86010cc6 0x189e3f986268c03 0x6dc316c6050c59) (w 0x1fce1b182fa8d3b 0x702322c6050c89 0x180c11f48bf917e 0x702484c53d0c07))) (q (q (w 0x14e423846338c66 0x19be33783069217 0x1662486c8310b35 0x19f4376839b0a76) (w 0x1b6436b490f8bfe 0x1802488c69f0daf 0xbd2300c3630572 0x173c3e849138572)) (q (w 0x17543f247cf8f9e 0x176c3f349158b9e 0xfa23f6c9150fda 0x245e2c489158236) (w 0x237a48cc0330591 0x223c120491b842e 0x24762ff863d0cfa 0x195c29486050db9))))) (q (q (q (q (w 0x199636c86648c0b 0xe7a058c0b1046d 0x1bc0a1491f91a2 0x248e08c826c9243) (w 0xe6a492c53d0b71 0x17b4000492787f2 0x193c15045ed8bde 0x18a22f7c67d0bfe)) (q (w 0xff422749298db2 0x24b614785cc9257 0x173247bc4c311ed 0x14ec46d492f8b12) (w 0x166c2cc87af098a 0x1ede376867d0f6e 0x233a46dc11b062d 0x1712479c43d11e6))) (q (q (w 0x5ec47a49318b06 0x24ce1fe871c91eb 0x240a49ac2ad05cd 0x16e40f8850304fe) (w 0xb1c24149038b6a 0x22ae4558656926f 0x4fa49cc1870369 0x14c49a493b822e)) (q (w 0x24fe29e8598927b 0x18f43768941847e 0x88c04f45ff8bfe 0x1bb616383ac8c7b) (w 0x250e1c682330ab1 0x251606481170169 0x23dc0e582890b99 0x252629e823e928f)))) (q (q (q (w 0x252e37a86431281 0x2824a6c84f08a5 0x1acc23b494f82ce 0x19404d49518d46) (w 0x25561ca855892a7 0x1c2c4abc05d0451 0x246a3abc7570f66 0x25661b189130c56)) (q (w 0x139c46a890108fd 0x644164848291ab 0x16142ac8237000a 0xc5a4adc8d5062e) (w 0x235646a895b071e 0x6543bc89590f01 0x167c46a85db059a 0x70c0e381c90aea))) (q (q (w 0xf3c12b80530356 0x23560bd82ad0472 0x228a4acc6fb0c45 0x71c2ba859f11aa) (w 0xf3c12b80530356 0x95c3a9817b0472 0x1254249855d05be 0x1c222cfc2511142)) (q (w 0x8a402b805d129e 0xd3c1a382cd0f02 0x23542ed853491ab 0x95c0d5875303ea) (w 0x125c249817b032a 0x167c173834704a2 0x4fa2cfc053055a 0x167c3c248d58236))))))) (q (q (q (q (q (q (w 0x9443c2459f84a2 0xff443f88e2929f 0x2cc2ac487f86fe 0x7ec0a9495b824a) (w 0x180e05f860292bb 0x1652475c8eb0479 0x163c4ad495f898e 0x256c1f388e092b7)) (q (w 0x54c058816111c3 0x7240fe81fb02aa 0x5ec12b81ab038e 0x6aa0e4c23900a6) (w 0x9440e4495b84ae 0x167c2c884950aba 0xeb41f585948393 0x209c37d82c70dd6))) (q (q (w 0x5ec21e83b70d0e 0x37c2bc82ad059a 0x14c426284f10eea 0xab41738309068e) (w 0x40402988f50b22 0xb7c1c480f089e3 0x179c0e181c709e2 0xf5412882570356)) (q (w 0x14c156855d02f6 0x111424b84950926 0x72411c859f0b22 0x46c2c7895481e3) (w 0x38c0a8823711c2 0x71c0fe81fb01da 0x94412b81030356 0x13c611c859102f6)))) (q (q (q (w 0x9ae13582690ab1 0xab42ae80f109e1 0x7242cf849500a6 0xc4c07682e681e3) (w 0x14c15681c901e2 0xd94350845281e3 0x85415086550d46 0x13c612887868393)) (q (w 0x20e422640f181e2 0x1a0c351894a91c3 0x23ba4aac8e3017e 0x1bc4a9496187f6) (w 0x1ebc46082c912a7 0x244c1848347069e 0x1c8c385836305ce 0x25840ab815b02ba))) (q (q (w 0x1edc37786610d36 0xab416687b10f66 0xfec1cb859100a6 0x1c8e13082768e17) (w 0x27c0a1813d03a6 0x17540fa81ba8f5f 0x6ac14385cc8377 0xa1e0bd81c70b16)) (q (w 0x1a414382771275 0x1ebc03a81bb0142 0x5ec4528953002a 0x1c6a0ddc2390b22) (w 0xa1e02b80690452 0x26c0fa81d5128d 0x6ec143c2870142 0x56c0ab817b032a))))) (q (q (q (q (w 0x7ec147895a8377 0x1c223d7c17b00a6 0x6ec3d7815301d6 0xc441a3834f085e) (w 0xb3417383130612 0x16442228053055a 0x6ee0ae8157072e 0x532217c1fd0125)) (q (w 0x5441387af822e 0x1ec61a3834f12a6 0x157407884970375 0xab43d841bb8b3e) (w 0x1cb438882e70f63 0x55c0ad815d0376 0x175402982ad02f6 0xfec4aa41bb81e2))) (q (q (w 0x1ec439647b786fe 0x14c0bd87b0904f 0x59c3db8827050e 0xb9c1898347069e) (w 0xab4166817b032a 0x1754385849700a6 0x1574249849501e2 0x86c14e42878b3e)) (q (w 0x11fc13e870f053b 0x13142bb82b30b9a 0x19f42cd85990736 0x1a8c37786550dea) (w 0x180422986a10d36 0xa82189c3fb06c6 0x180635086a30caa 0x1574189465588a6)))) (q (q (q (w 0x125c24a8493059a 0x11fc3e543138b3e 0xe6c26282b30572 0x1bbc37a867d0b36) (w 0x114c350869b0d46 0x124c189871106ca 0xc4e2cf83fb092a 0xc4a33ec2150541)) (q (w 0x1c2c1bf81bb050e 0x12542cf80f10baa 0x10cc1d341bb8926 0x15c050816d0212) (w 0xd1c4ab82290e12 0x153c2c482e70612 0x1d4c0fe81fb0b9a 0x15cc45187810356))) (q (q (w 0x654128825711ea 0xab4166855d02f6 0x1644222849700a6 0x6ec07885d50b3e) (w 0x165c36c86f28377 0x22a448d853d0c52 0x7ec44f4287898e 0x5ec12882570356)) (q (w 0x3c40dd8053079e 0x205a078c4970aba 0x3c445041bb81da 0x9e40e2827a81e3) (w 0x14c0bd895a84f3 0xc4e1ea857484f7 0x1dca314c9190901 0xf3c2ba46a18626)))))) (q (q (q (q (q (w 0x28430387568d47 0x14d41e7810f0222 0xb341e782e7068e 0x7f40ca8575055a) (w 0x7d40cf80530d42 0x125c078825104f6 0x1e1c2cf855d0926 0x94413d81fb0b96)) (q (w 0x3c624b855d01e2 0x67e3e183d70ae9 0x172c0fd825112b5 0x67e029817b033e) (w 0x67a0fac55d0ae9 0x3c424b84930aba 0x53c1a788da833f 0x120213dc2ad02a6))) (q (q (w 0x14d627788c11202 0x11722cfc2b30759 0x13bc31446a1868e 0xf5417383091182) (w 0xb9a314c2ad079e 0x18a429a8309113e 0x6543b482870f72 0x1eec02982ad02f6)) (q (w 0x9543de81af0f82 0x9440d581c303f6 0x124c029855d02f6 0x6bc2e78497092a) (w 0x13c42eb80f10baa 0x10243014287833e 0x175c143889285cf 0x67e078819f09e2)))) (q (q (q (w 0x11ca143c6fb0d55 0x23fc2cc44938a82 0x2fc204881f092b 0xed429f848a8a6b) (w 0x18a6204881e8c07 0x16d2385c0890141 0x10241ce470f89ea 0x1be614386f88eaf)) (q (w 0x127a3d8c8950b69 0x1ede2ae84a708da 0x1f062cb886f0d5d 0xe72413c38f0771) (w 0x1212437c7f7105e 0x10d422d48938566 0x227e1a6851a912b 0x185a452c1d90285))) (q (q (w 0x123a454c4ff0a02 0x1b9436a48db8a7e 0x2406368852691eb 0xb4c40f882f0769) (w 0x1ffc292491386fe 0x24ee29c848a9233 0x118a357c6e50d5d 0x15e43d8494786aa)) (q (w 0x1af636c86bc8f63 0x11924aac36d08c5 0x256435b49578846 0x256616684a28d6f) (w 0x1a0a4adc19509e6 0x1b64358468392a2 0x254606983a68d63 0x81a331c8f50cc5))))) (q (q (q (q (w 0xb3424f48f58112 0x258e1e2881692c3 0x169a4b2c2b308e9 0x13d43d0496789b6) (w 0xb4c3d949698f4e 0x11d4143868692d7 0x11a416982b9076a 0x1a1e024849e850f)) (q (w 0x24b6c36705f9 0x17417e45fb8bf6 0x25c6044815292df 0xbea146c28d1101) (w 0xd9c27a85270cc6 0x2206234848c8cc7 0x149248fc91f05f1 0x196432b497389ea))) (q (q (w 0x25d61bc80a28caf 0x25de1698469091d 0x16624bcc2150e25 0x1b9435d497b8af2) (w 0x1b9620e83a68d77 0x12624bec0bf0ead 0xdfc437497f88da 0x260627984a290df)) (q (w 0xe6a4c1c0290751 0x15e42db46838d06 0x171c28788f6930b 0x153424249878b96) (w 0xa242e349898b4a 0x172a4c5c8f70396 0x10ba2e4c5c90a8e 0x5f411b442f8096)))) (q (q (q (w 0x130e261858e846f 0x146228ec4c10a39 0xab417445198982 0xe56157839485d3) (w 0xb2a164c2ab0591 0x5ec0d542cb8556 0x6b60bd81ac8357 0x146a175c2ad05d5)) (q (w 0x12fc276451b8982 0x12fe25f84ee89db 0x64a0c8c1790321 0x9a4058417982f2) (w 0x64e260889e8163 0x135a134c4b709b1 0x12dc26a44c1896e 0x5d60ba819a89ab))) (q (q (w 0xb720cdc2a3057d 0x12e428242bf854a 0x135e25c850285bb 0x254a235c4bb08d5) (w 0x59413d44d982da 0xc5618a881284f7 0x22a219fc443067d 0x17dc00044ef8972)) (q (w 0x62f880008a07 0x702282c62f0381 0x18e40f941c18c62 0x976323825c83e7) (w 0xc1a2c7c66b060d 0x19c418345cb8cda 0x17de33983068be3 0xd12183c675060d)))))))) (q (q (q (q (q (q (q (w 0x1a9c23543458cee 0x11ae354846a8c5f 0x7ca2a2c6e10a89 0x1bec1a241f38df6) (w 0x15163778544868b 0x972305c6d90c15 0x1b9c282425d8cb2 0x163e373858e8a0b)) (q (w 0x702000c6e90001 0x1ba42e541c18dd2 0x1876371861c8b97 0x18ba318c6e30cb5) (w 0x1b342f8462f8dc6 0x182634b86088be3 0x140a30cc6970c31 0x1a5c2fb45038d2e))) (q (q (w 0x188632586208bef 0x52187c30f0029 0xaac00a42af855e 0xab615680148557) (w 0x52158c2b10029 0x1d5400a430b8616 0x191e3c780148c73 0x52325c78b0029)) (q (w 0x1e4c00a46598f36 0x19ae3b880148cb7 0x52336c7910029 0x1d9c00a46718f1a) (w 0x5638f80148ce7 0xc5a009c013062d 0x2418b46758e7a 0x3e00783168013)))) (q (q (q (w 0x2c218bc7470ce9 0x5fc15840b182fa 0x11ae0bb846a8563 0x18e20bbc1770c5d) (w 0x1d0c323462f8e6a 0x191e39f864a8c73 0x196a325c74f0cb1 0x1cec33546598e92)) (q (w 0x19ae3a2866c8cb7 0x19ca336c7410ce1 0x1c6400a46718e6e 0xc561868314802b) (w 0x154c2cd84c50909 0x19ce1d683a907d6 0x8f233ac18708ed 0x22fa31bc1870c6e))) (q (q (w 0x61433bc22f045a 0x18da34bc243047e 0x1e5a31bc8710d5a 0x1f84004800f0026) (w 0xa842ff864e8d4f 0x1e5a2ffc0bf0812 0x8f2072c0ef01ca 0x191435784938926)) (q (w 0x131c2cb86f70de2 0x15a424f46a9830e 0x1b660ef85a88d9b 0xcb42a786e189da) (w 0x206c1d383ad0dc7 0xc7c30b46e7883a 0x11cc23a84b7039e 0xe1c16a85f2863f))))) (q (q (q (q (w 0x1692374c3b3076e 0xdb422d46e18dc2 0x20b41c682aa8ddf 0xcb437046fb875a) (w 0x107440e8583074a 0x190435884728e3f 0x61c354823d0a72 0x220c11e4737898e)) (q (w 0x1cfe15983aa8e7b 0x1aa6354853d0e6d 0x26239bc3550145 0x22f23a2c1f70402) (w 0xbf23a3c3830702 0x76c276474f86c6 0x211c447823e8eab 0x24242fa476790e2))) (q (q (w 0x65c0cc88be8beb 0x1e2e2c185c68ee3 0xd861ad8361060d 0x1e3629385b308a1) (w 0x14923c7c2170541 0x234a3c8c4b70972 0xc1a3c9c585071e 0x1b743c6479b87da)) (q (w 0x1b14134478d8d4a 0x10e422742698bee 0x220e2b1878a9027 0xaaa447c08502a5) (w 0xfc4409489f810a 0xcb401982ca9027 0x10ac06d83a69153 0x22fe19885a8917b)))) (q (q (q (w 0x234e23484f50915 0x262484c6570541 0x16624a9c08500ea 0x7ac2db498d8afa) (w 0x1b0426041e983d2 0x7ae0e784b70b1e 0x23d22c7c1cf0981 0xa3c3c548f58516)) (q (w 0x264625d8472931f 0x264e01f8041091d 0x160c14785630b8d 0x265e0118474932b) (w 0x19ba4ccc46908e1 0x15442d4499b86ae 0xd0c363499d848a 0x16d22c7c4b70b1e))) (q (q (w 0x16e2363c4bd0972 0x264a4cfc27f0b02 0x13142d249a188d2 0x114419d85b49347) (w 0x12dc4c849a5887e 0x242e48585969323 0x18e24d3c1a50495 0x26a60048013001e)) (q (w 0x171c2e685070bd5 0x26b607f824a9357 0x135a4d7c2cd0775 0x16042db46cb8d96) (w 0x26c627187508b03 0x26ce0458371013d 0x135241bc5d1106d 0x135a362c5f70d8a)))))) (q (q (q (q (q (w 0x83c31a46cf8d9e 0x69424d49b58416 0x22dc17e49b78a16 0x20942dc48b788a2) (w 0x267c30b49b98c9a 0x26ee1c0839a933f 0x1a9a4dec5870b55 0x9f43fe49bf8b0a)) (q (w 0xea419582ca9383 0x58c04d49c3874e 0xc4404583710866 0x10fc21c85f68867) (w 0x10fc21c866e938b 0xe241e383a6938f 0x272e427844e9393 0x17324e6c5cf0ea1))) (q (q (w 0xfec3c249cf869a 0x4c007865893a3 0x243415046598fba 0x7fc0d5490d899e) (w 0xea24e9c49f0932 0x21241ce40cb8196 0x275e101851893ab 0x2732441c8831176)) (q (w 0x213422748bf917e 0x276e1c882ae93b3 0x50a4eec5790b69 0x109c40e49df80ee) (w 0x22404f49e189c2 0xa442e249e3843e 0x21404c45c58a1e 0x156c2ea857493cb)))) (q (q (q (w 0x27a619682ca93cf 0x27ae35988850735 0xcee19d83390915 0x27a16ec6c905b9) (w 0x126a4f6c0a1004a 0x16bc24c819f833e 0xd3417449ef8ab6 0x27ce1b2845093e3)) (q (w 0x27c05080250101 0x24ae0ad892a8103 0x16924fac5651261 0x10741d649f78bbe) (w 0x27ee26d85a493f3 0x198a4fec6d70a4d 0x3b41de466385a6 0x1a1a500c3cd13ff))) (q (q (w 0xb4c45c4687808e 0x281607983bc9407 0x14c0ff84970359 0x157c1c883bc940f) (w 0x149c48884529413 0x2396472859a9417 0x1fba506c4e90b55 0xae434148db91b6)) (q (w 0x21fe0ad887e8d07 0x3c624c80f10935 0x11fa507c46d0901 0xeda508c4a708da) (w 0x11b40784a1385a6 0xd1250ac55d094e 0x200c27d82cf067e 0x210c245433f904a))))) (q (q (q (q (w 0x285e2ad878a868b 0x180e40188870c05 0x166a50cc46908e5 0xffc26688ef1016) (w 0xf741ef839c9017 0xf7e0b4845e87bb 0x24aa477c5dd07ae 0x21e411f492b887a)) (q (w 0x287628785c89437 0x117250fc20502a5 0x288e1e68a2182d6 0x28962ef837908c1) (w 0x170a513c09102a5 0x208a514c5610a0e 0x262411c3890792 0x14342e44a2b843e))) (q (q (w 0x28be2ec8890945b 0x118c518c34b02a5 0x28d605f823e9467 0x6421dfc567077d) (w 0x14442514a3783b6 0x11f623e83aa9473 0x16aa51dc2c70755 0x59422f4a3d8856)) (q (w 0x50c0128112947f 0x24243344025819a 0x290e2c185c49483 0x118a477c42511dd) (w 0x191435a4a4586de 0x157c1e383bc948f 0x292e0ab81429493 0x1b7e36f863b047d)))) (q (q (q (w 0x285a526c3770a6d 0xf443724a178b9e 0x19043588474949f 0x294e279848a94a3) (w 0x15d252ac3eb07bd 0x7d252bc55d0952 0x106c1d64a59894e 0x175c2ad857494b7)) (q (w 0xee402883bc94bb 0x3f417083ba94bf 0xe241e38a5e94c3 0x21dc1644a638abe) (w 0x11c43ff852294cb 0x299e27581908fff 0x15d2534c6450479 0x206c4fc854b08f6))) (q (q (w 0x170c4eb85c688f7 0x492535c55b13af 0x21b21f3c58707ce 0xe241e48a6d81a2) (w 0xf941f183a694df 0x151c2a78a5e87c7 0x29ce0b4846494e3 0x12fa53ac38d074d)) (q (w 0x15c0894a7783c2 0x286c1cf4a7981be 0x29ee1a485c89437 0xca41d2854f0b49) (w 0xd9c2934a7d864a 0xe3c52f4a7f8436 0x2a0610b852694bf 0x28a541c0d11391))))))) (q (q (q (q (q (q (w 0x290a542c37700ee 0x6042434a438ba2 0x2a260ad829a950f 0xee2545c0ed0225) (w 0xe3c1de4a8d85d2 0x120c51b847e951f 0x9443ca4a378aa6 0x2a4e10b89089523)) (q (w 0x118254ac28f0495 0x15ac1254a9786aa 0x136c2e885a49533 0x15944964a9b8b06) (w 0x2a762798583125b 0x2a7e23883eb1345 0x6e2550c23b0a89 0x10741d24aa3842a))) (q (q (w 0x205e2b58816954b 0x1dba553c1d90321 0x159454a4a919522 0x240098646952b) (w 0x276a323c7a5001e 0x159c1dd83bd05ca 0xb9404281a08f4b 0x276e2b084988343)) (q (w 0x25dc16981b105f1 0x17f62b485fc8363 0x642554c3d10ae9 0x11fc0eb8aab8066) (w 0x16942a68aad8902 0x2abe2ed84db10d2 0x26f60e5826f1379 0x2ac605d80c10bf5)))) (q (q (q (w 0x492487c3fb121d 0xa344fa426584ca 0x2ace12f81ca93eb 0x2ad62d485a503be) (w 0x19663ee80090cb1 0x209a33bc677047d 0x3a443547dd8ac6 0x996132814c90d7)) (q (w 0x2ade07983cd0775 0x2ae610283510a31 0x2aee0e181c704ed 0x217a55ec2b908e9) (w 0x27643214abf8b96 0xa1e1bf828693b3 0xeaa560c40311e1 0x215c1d9496592ca))) (q (q (w 0x141c2b0893090af 0x68603081a09587 0xb22562c3630a4d 0x153c1e14ac7865a) (w 0x10f42da4ac98b9a 0xd942294acb8af2 0x1d2e128874a959b 0x1ce2567c50713dd)) (q (w 0x78427647398e96 0x153c1d5474b8666 0x167e05b859e95a3 0x248a385c21d0e15) (w 0x21e41ce4ad38462 0x2b3e2548ace95ab 0x118a56bc0330591 0x1b9256cc17306f2))))) (q (q (q (q (w 0x15621e2c389078a 0x9ac058811b0986 0x11ae154846a8987 0x29da0bbc2a902ed) (w 0xe2452442a98666 0x29262e88ac28dcb 0x3c253bc5d90ddd 0xc9c53e40f18aba)) (q (w 0x68607e81a094fb 0x22fa18ac4150629 0x174c38f48bf8b06 0x1bee06a86fa8e3f) (w 0x220a134c4b704d1 0xc2421948838ac6 0x2436109890c8867 0x26aa19fc443067d))) (q (q (w 0x152425049ab8ac2 0x173c45f449d893a 0x22fe2558aae8943 0xe6a19fc359067d) (w 0x1643a38ab10f36 0xbd417c835d06ae 0xc1a3cdc7390182 0x235a557c3ed07f2)) (q (w 0x153c23e4ac388d2 0x10ac2d485ad133a 0xeaa23ec0db04e2 0x26742d6854f1152) (w 0x10ac06d827110b2 0x22a6550839e90b3 0xe6a3a5c74b0285 0x21e41214495892a)))) (q (q (q (w 0x26762d283eb073a 0x199435881b108e9 0x23f433d8681110e 0x16b256dc46906fe) (w 0xcac56b4add865a 0x2aba570c48115bf 0x1ce447e839f1562 0x2946528824095c7)) (q (w 0x263a572c28f0b8d 0x23fc3ab498f8aca 0x1d5e29e85430b32 0x2b9e1b184c711c9) (w 0x11a4574c2d30915 0x1f263e489a895d7 0x3724d4c4110842 0xed206ec00b0006))) (q (q (w 0xe3c1e14aed85a6 0x5840924aef8ac6 0xe6a0aac15302aa 0x20244238405120e) (w 0x16fc2de855895e3 0x2bce28985cc8b7f 0x16aa57ac5cf1175 0x108c2304af7884a)) (q (w 0x7bc2934af986e6 0x7745594afb83ce 0x218c09e813f0402 0x11042da4201829e) (w 0x5ac0a64ab38afe 0x1104221861695fb 0x195c14c4aff8e72 0xdd41b780089603)))))) (q (q (q (q (q (w 0x2c162e9898e9607 0x2c1e37084e90b49 0x2c262288319089d 0x2c2e2af85db0ae9) (w 0x13ba481c7391205 0x1ce434b44ef8e72 0x1dc639c87708d2f 0x17b218fc739063d)) (q (w 0x1ce400045ed8e72 0x1d1e39c87468003 0x17ca2fdc7390bf5 0x1ce428145f38e72) (w 0x18d639c86348a07 0x18ca1a1c7390685 0x1ce428246338e72 0x70639c81c08a0b))) (q (q (w 0x267a374c7390dd1 0x1ce430b499f8e72 0x26d639c89b48c2f 0x19da2c7c7390b1d) (w 0x1ce455846778e72 0xf541e487b48e73 0x31406687969563 0x2c3e16b848e961b)) (q (w 0x2bd2588c739060d 0x15743ec4b138ab6 0x3c33647d98ab6 0x1eee3dd80130012) (w 0xbd258ac5fb060d 0xef258bc357059e 0x2c661c8856b01f2 0x10c256ec32b15b9)))) (q (q (q (w 0x2c6e2d385ad0b0a 0x1692120c1870481 0x14f41734b1d8aa2 0x77c0a14b1f8a6a) (w 0xf940924b2183c2 0x3cc40b4b238166 0x217e000885e902f 0x2c960e181c704e9)) (q (w 0x2c9e21d84370cdd 0x21c420480bf1281 0xca422e49419012 0xad458a4b298662) (w 0x25660ca89589657 0x126a462c8c50371 0x61c0dc4b2d894a 0x2cc62bc880e965f))) (q (q (w 0x2b6a599c4cf0c2d 0xb4c17a4b358572 0x229e45381b8966f 0x2aae2408aab08fd) (w 0x236259cc3891401 0x2b1259dc051009a 0x1ff43f74b3d89ea 0x193459fc803104a)) (q (w 0x214e42982989683 0x2d0e116822f0ee1 0x28023bfc2510efd 0x2d1e1c48b458ad6) (w 0x2b0a098c1310295 0x1dfc3f04b498572 0x1f8616988da8eff 0x236e2bd83f30b29))))) (q (q (q (q (w 0xeea5a5c56515c9 0x200c5764b4d81da 0x2d4605d885e969f 0x11e02381bd0359) (w 0x6f640188870fc1 0x185a3f0c2c90909 0x1adc4404b5389f2 0x221c57446b791be)) (q (w 0x2d561f784ee9103 0x2ba25abc1810485 0x1a2c35d87ef0a7e 0x2d6621e8acb0dfe) (w 0x2d6e1b1843d0899 0xa82433c86715d1 0x132430b49cb9396 0x23fc47e44c98996))) (q (q (w 0x22cc38748ff8b2a 0x1aee35d8ae896bb 0x1c3c5ae86ff0a7e 0x8f25aec2d309ea) (w 0x216c14c4b5f830e 0x1341744b319662 0x2d8e15c839e96c3 0x8f25b2c1810909)) (q (w 0x13fc2da4b67845a 0xfcc4dd4b69887e 0xe1422083b09377 0x14143604b6b85a6) (w 0x1b063b8848e8a0b 0xa6a5b6c5031369 0x3d44a24b6f84fa 0x160207ac38d0466)))) (q (q (q (w 0x85c294458184fe 0x2dc610b8298928b 0xbd25b9c57d0b2d 0x70430d4b75856e) (w 0xa0413f863496ef 0x2dee217815296f3 0x2bc2407c93b101d 0x60c34b4af186fe)) (q (w 0x3643764b7d8486 0x2e0602f886a96ff 0x211647e82b91089 0x2e0e51a854311c5) (w 0x17ca5c2c645108e 0xcf44ee4b878182 0x10325c4c4430762 0x10322f8c5f10d26))) (q (q (w 0x17642e443038606 0x5d2349c507051e 0x79e0da81b903ce 0x16d25c5c0430369) (w 0x1f6a5c6c5ab0aee 0x7b414c4b8f8a46 0x12dc25e859683db 0xc16182840c897b)) (q (w 0x24c2206c18b0485 0x2e462b085130522 0x2c5615d82cf1629 0x2aba5c9c5770e1d) (w 0x6a424f4b958bf6 0x6401081b8972f 0x2e660c182428043 0x2d4654880c116a1))))))))) (q (q (q (q (q (q (q (q (w 0x217a5cdc1cf0371 0x13f42dd4b9d9522 0x2e7e04280548b77 0x1294283846d13b5) (w 0xc06180830493b7 0xc1620283f30cdd 0x2e72181c2ff0605 0x18840ba40a7814e)) (q (w 0x188616782d3060e 0x177c5abcb571311 0x136c5ab4ba189b6 0xad416a8b1496af) (w 0x54c1a885cc962b 0x2e2e01e8b8a9747 0xed401f80390369 0xac5534b8b9716))) (q (q (w 0x11b42838b2c974b 0x16417c4b2d8ac2 0x129423f4ba785aa 0x2eae27481909753) (w 0x72a5d4c46d1751 0x1dfc13741cb8efe 0x23063bf88c084df 0xa3213dc77f04f5)) (q (w 0x1dfc4c5428d8efe 0x263bf80089317 0x4a007c77f001d 0x1dfc55a40138efe) (w 0x27d63bf89f4956b 0x2c0a4dec77f1379 0x1dfc1004b038efe 0x19c600486708403)))) (q (q (q (w 0x1dfe00480130cb5 0x69410f850b11e9 0x4c007866a975b 0x20bc576466b8012) (w 0x4c0078670905f 0x2ebe36b85248ce3 0x18be00480130c5d 0x72a50ec2911439)) (q (w 0x9940a94bb18522 0xd25d9c0e9011e 0x14f411e4bb580de 0x11a423a4bb78b32) (w 0x2eee55c81529773 0x2ef62b0829115e5 0x2efe0b081690e49 0x1c1e0b081670e0d))) (q (q (w 0x9bc10ec21d0131 0x1bc09e8143028a 0x2f0608c81ca828b 0x9bc0a1813f00ea) (w 0xa2c14281ca9787 0x6740468054850b 0x2f1659085aa833b 0x24009800f0029)) (q (w 0x2f1e08b8200802b 0x29fa5e4c18b0479 0x3c3174bcb89e6 0x1dfe007877e8c5f) (w 0x2caa5e3c0e3178d 0x2f361518b2b8576 0x2f1a5e7c4fd0b6d 0x148414c4bc78022))))) (q (q (q (q (w 0x165c47d8b790b6e 0xdb423045218af2 0x19fc0e54bd18bbe 0x7a414c4bd3850a) (w 0xa141378bc483d3 0x15342aa824b0516 0x2f1606f8a948aab 0x2752488c9110a4d)) (q (w 0x24ae1bf892b07fa 0x275607180e90f2d 0x1a9a5eac4130d4d 0x2b325ebc36f06ea) (w 0x20bc47e4acd82ba 0x1844a9482f86fe 0x2f662ef89fa92a7 0x72a49dc4f51275))) (q (q (w 0x38c32d4bdb89d2 0x38e071863897bb 0x1b842d2832914e5 0x2f8632b86dc97bf) (w 0x13b625084ed1399 0x2d6a4f5c9eb08e9 0x2f8e47e88499092 0x20e65ad8839119d)) (q (w 0x2b1a421c84315d5 0xc624184810062 0x2cca4a9c22112a5 0x108c0094ac7899a) (w 0x2f8414f4b338826 0xcfc32f8b1697c3 0x2a7e54f839a97cb 0x1a9a129c1af04a5)))) (q (q (q (w 0xb244604be7922e 0x2fa62128a3e9183 0x2f525f5c88511f9 0x211c4544bd58846) (w 0xdfc57682870d12 0x11d2143c4690572 0x1ab42a2839f0476 0xa040f4423b908e)) (q (w 0x1276279849c83d3 0x17322a2c2d311a5 0x1e5a454c1531572 0x210436a48d3822e) (w 0x1aee35d86fe9083 0x1fda55cc0e917b9 0x237621e897b11ba 0x24aa421c8430fdd))) (q (q (w 0x21e451a492b817e 0x135628284d490f3 0x14161b188e10fdd 0xb4c3f785390689) (w 0x13d421e834596ba 0x21e643c897c91c3 0x1a9a33fc2890cfd 0x118408d897d86da)) (q (w 0x5bc57c874d0402 0x2fb6145824a97bb 0x4f25f7c37308c9 0xd245354bf18236) (w 0x1276166849c97e7 0xa6214ec15d0539 0xad42f846058c0a 0x2de25fac39f073a)))))) (q (q (q (q (q (w 0x10843534bf78a06 0x24d42514bf98822 0x2ff658287be97f7 0x26fa5ffc5610f15) (w 0x26fe5e88bd906e6 0x1cbc05f8ad51469 0x2f9a56ac3eb084a 0x171c2e4854b0a2e)) (q (w 0x16a4273826f0522 0x2f662c1874d0b4a 0x2f9e21e898f0fd5 0x1cec55c80cd0289) (w 0x9443bd414580d2 0x300e1eb84629803 0xd12331c21b0cc5 0x1ab454f434589ea))) (q (q (w 0xa1c3448577108e 0x11a415c837f15da 0x8ec2bb8a9e850f 0x16a211dc8470d5a) (w 0x2fc3994a9f84de 0x2bac2798af4980b 0x11a415c823b0d72 0x8ea603c55b06fe)) (q (w 0x21ea11dc4690572 0x6e2604c1870572 0x13449a46278c4e 0x14541a888d89817) (w 0x146c1018a1e981b 0x25b602e896c943f 0xe724b7c36512dd 0x1e02424c37f1092)))) (q (q (q (w 0x2f8a607c7790956 0x303450f4be386fe 0x30362a0887c943f 0x30260c382b91812) (w 0x120a608c08d0395 0x127a5d5c47f1756 0xc9c29b404f809e 0x2c6e26d88691636)) (q (w 0x72a609c4e30395 0x2b4c0e54c158512 0x9cc28789f495a7 0xb6c24749f584de) (w 0x305e42d892485b7 0x12ac2368ae11421 0x1524556896695c3 0x12ac2ed84db0a8e))) (q (q (w 0x1d442e2826e9833 0x12022e2c4db0b06 0x16aa0e8caab03a2 0x1c9a60dc5850832) (w 0x13ba393c729166a 0x13be2dc85b504fe 0x2ec2341c1870d05 0x1df45714bb18512)) (q (w 0x19844428b17174e 0xae423b86370d66 0x11de3b7837f030e 0x27ac60ec5410479) (w 0x17ec3428aaf0c8a 0x198458b8ba715c6 0xae423b8637096e 0x3043b7837f030e))))) (q (q (q (q (w 0x1de41bf8c090176 0xdaa23bc2510eca 0xbd4181805d0632 0x27ae1698adb05f2) (w 0x16a426283eb0d05 0x2fa256dc583139a 0x30863998c1f87ae 0x1c9e1f584250e4d)) (q (w 0x29e2611cbbf08c9 0x1c740dc828702de 0x8f411689b50ef6 0x19d418086b50c8a) (w 0x151c2d284c50d06 0xf5c0fa85750e4e 0x2fc05b81870b22 0x30405d85030c4a))) (q (q (w 0x19845d387390d2a 0x30243b782b90c6e 0x28fc394428786fe 0x12a439383d713d6) (w 0x19e434a8777050e 0x18dc3308ba70e72 0xdfc60482b9017e 0x1dbc2ed851f0b22)) (q (w 0x9443bc847704a2 0xc061288764850f 0x2b7456b4287850e 0x259c2a6847f0902) (w 0x11de25584db0bb6 0x217a341c0891455 0x8fc159822f174e 0x6143228665090e)))) (q (q (q (w 0x244c34286810302 0x1c9e1bf839d133a 0x1cec3c385c50e39 0x1c222e2c0bf0bb6) (w 0x57413781390d06 0x1714479873b0e3a 0x1dec1698727017e 0x9443b78111021e)) (q (w 0x15d41f584db06fe 0x11dc2d085db0956 0xf5c3bb4477872e 0x11dc341c2510b8b) (w 0x15d426d88bf15c2 0xe5c2ed8c190956 0x15d6142815288ef 0xa1e14384771141))) (q (q (w 0x1d8a23bc2510ea5 0x8ec6038689119e 0x11da11dc37f05a6 0x2e9c5714287850e) (w 0xdfc3338885162e 0x307446b47278572 0x190c15c86b310bf 0x1f7c3ca87278e4e)) (q (w 0x289438948bf830e 0x140c30f81e700ba 0x18dc3128661174e 0x30415c81870f2a) (w 0x1efc0b784250176 0x302405f872f117e 0xbd230fc48906fe 0x2d243598667152e))))))) (q (q (q (q (q (q (w 0x5bc30f87d705a6 0x22fc3df85df084a 0xae460480bf0e5e 0x299458d461f86fe) (w 0x12040e881d70066 0x12942368aab08fe 0x87c023466789b6 0x13cc13e85330496)) (q (w 0x16d42dc811306e2 0x1c0c07587130d4e 0x1a3c0ab815d10ee 0x2dc425872f0f06) (w 0x18fc21e892b119e 0x15dc2c283eb0fd6 0x21a43a885470aa2 0x1f3426d837f12ce))) (q (q (w 0xe5c1ec87bf0c3e 0x11e3eb82d3075e 0x5741aa89e30e25 0x4d409c884b089a) (w 0x3ac089413587d6 0x2d5c0c880b7004e 0x1ace26d876b1312 0x1a24423879b0ecd)) (q (w 0x1aca45fc68d0cca 0x4d445f82b302c2 0x238c397827304de 0x200c32288470d32) (w 0x2f9c3f786910d12 0x1d343ca87df06fe 0xb4c1d783d90f7e 0x1f3433380470fae)))) (q (q (q (w 0x1dac3b083970c3e 0x11e1438259050e 0x2ec16a82cf1729 0xe7c1cd88cf0182) (w 0x1bf437f88470d16 0x10b429884f3171a 0xacc01982c9064a 0x11fc24081d104e6)) (q (w 0xe5c252846d1556 0x4d621e84db06fe 0x4ec0a580750509 0x136402f830f022e) (w 0x1c4c075808b0226 0x2dc0ab815d06aa 0x18fc425844d0d4e 0x1d341bf83eb085a))) (q (q (w 0x52e495872f087a 0x2e641fc83ed133d 0x2a9a0e8c43d0c7e 0x12140b08143004a) (w 0x2dc3cd82b301d6 0x153427f850103a2 0x306c0a585ab171a 0xebc1cb83d909b6)) (q (w 0x1a44322878305a6 0x1a343328689108e 0x1a3c38188030d32 0x1cbc09a87d70fde) (w 0x1d8430f87cd1256 0x10f43ef87950ed6 0x1efc02385d10fd6 0x2da2012c37f050e))))) (q (q (q (q (w 0x52e0e8823f0a7a 0x1c4c044813113c5 0x3ac0b0815d06aa 0x52c1cc884b089a) (w 0x9bc45f81e5050a 0x1a64381802504e6 0x1a44401868f0c8a 0x1f5c16987ef0f06)) (q (w 0x10f4495872f026a 0x1efc02385d10fd6 0x1d343ca87df06fe 0x1dac3b0861f0f9a) (w 0x14045744025850e 0x12945d387d70d2e 0x60424284810566 0x221c3328b990486))) (q (q (w 0x1a1433d86810c8a 0x150439780bf073a 0xfac56a84250fd6 0x259c43487510a9a) (w 0x136c3ca87df06fe 0x11e2ef861f0f9a 0x207c1ee84430be1 0x190c40188850762)) (q (w 0xacc15a8ba10c76 0x4c6222859106fe 0x1a1402c864516f9 0xdfc098839f123e) (w 0x2f4419a86a68263 0x26240c8802b137e 0x10944fd858509b6 0x37c5ee41358bbe)))) (q (q (q (w 0xc0c1b541d195da 0x17418c86790d2a 0x2e9c17c82f50e72 0x1a3442386650736) (w 0x4d415981d10d12 0xb4c09880b702de 0x153455584a50fae 0x20cc4fd81e50fd6)) (q (w 0x49c212827304de 0x1f7c28f859106fe 0x1f3426d874d0f2a 0x11c2ef84450c3e) (w 0xa1c3b58761004a 0x4d62528a0e8263 0x4d43eb82d30d81 0x6040c18185110e))) (q (q (w 0x8bc116899d0cf6 0x2b542d0839d0a82 0x1e543ef837f07d6 0x177c30f87cd09b6) (w 0x16c3b841d1808e 0x8bc116848f123e 0x286c16986b90a82 0x4d415987d70ece)) (q (w 0x9d40e681d71312 0xdfc0e889fb0b0e 0x1f3426d87950fbe 0x2fc02385df0c3e) (w 0x94098876b0e5e 0x4ea012c2870ec2 0x2e44137404783c2 0x18b44018b8a8263)))))) (q (q (q (q (q (w 0x594232413b8e72 0x78648c8a1883a3 0xa1e36386f91321 0xecc27d89fd0d19) (w 0x1ce45a88aaf06c2 0xfb421e8a9106fe 0x18943448b8a8607 0xe641818637061f)) (q (w 0x61c143821706fe 0x193c14c4287887a 0xc6612887768607 0x2b4a1b5c58717b5) (w 0xf762d584e9050a 0x2eba26cc1c50525 0xa0434b45a189ea 0x187e50f8a148be3))) (q (q (w 0x2a04292831b04d1 0x13d450a877a8ccf 0x9443c0467989e6 0x1a563228b988d17) (w 0x1a5e3f3898f0f01 0x1b72359c4e91315 0x13cc13e8a811602 0x13c42ad8af5142e)) (q (w 0x1a5e34b8363042e 0x1d6c288823b0eb9 0x273420c84e90c5e 0x262c1378ab50942) (w 0x1c6c57a8a170406 0xd8c2c1855b10fe 0x1a5c39a875f0ec6 0x12861eb8a588477)))) (q (q (q (w 0x1f4234bc3290dc1 0x1b061bf8c090942 0x1f0c36080bf1841 0x4c456d46c18476) (w 0x4c61bf87b90e82 0x1b8419483d703a1 0x160c09884250b4a 0x1d0c4d48ab48263)) (q (w 0x108400a41d18f72 0x1c9438c8ab50822 0x74460480bf0262 0x2962098c58306fe) (w 0x144428981310d06 0x15743608af5142e 0xdac2d641318476 0x1dda0e8c26f0b52))) (q (q (w 0x9bc4e684e9051a 0x1d0457a8a170406 0xdfc604855b0f72 0x10c455a436b983e) (w 0x29ac10183090622 0xe5c3a08af5142e 0x1e02218c55b0b06 0x97c13a4683960a)) (q (w 0x160c42e8b070d83 0x300c0ab82968df3 0xfac40f86850cae 0x9f418483490df2) (w 0x85c57a8a1714d6 0x160c1b584310d06 0x1acc3dc42978ab6 0x145c1378adb139a))))) (q (q (q (q (w 0xdfc3a08af514d6 0xdae60f855b0b06 0xf5c4488bf315e9 0xa5c05f836b0e4a) (w 0x4c427885830ab6 0x1692098c4770476 0x9443bc423b8d2e 0xdae1bf8c09052f)) (q (w 0x944083810f0c3d 0xdac218c5af14b2 0x1f141a287ca8a2f 0x7440f2814a8c3f) (w 0x1a3c1f586450e06 0xb4c3f7863f0d22 0xdfc3a487db0faa 0x2e6430b414b887a))) (q (q (w 0x18fe322833f03cb 0x181436e86d104fe 0x85c2d284c5128a 0x52c4708c008d07) (w 0x302421e861f1522 0x2384394414b86fe 0x24ac28b814b0e5a 0x2e64333414b86fe)) (q (w 0x1a1434086450dae 0x52c18c4517842e 0x6945f6414b8262 0x12640d489348c3f) (w 0xa5a333c51b0936 0x52c1bf8c090942 0x195c2d982988943 0x16ce10b86850a2e)))) (q (q (q (w 0x12ec3c888670fa5 0x75c24246978972 0x13d455985168d67 0x19ec412833f1802) (w 0x2a441bf8c090b22 0x145c52a881e8a2f 0x12841eb82510f02 0x1c9a0a5c1310296)) (q (w 0x1ef421887cb030e 0x2f8a218ca910fb6 0x2d443fb4287850e 0x20e434c82d51006) (w 0x128621e837f16b6 0xb545d38805119d 0xfb45f283070e72 0x145e250839907f2))) (q (q (w 0x2a441bf82870f8e 0x2572218c4310632 0x14c49a81ab069e 0x43c50f849b0932) (w 0x129c2368251020e 0x15742d783af14b2 0x43e098814b0862 0x1a5c548837f0a2d)) (q (w 0x43c3458319042e 0x1c72087c14b0262 0x2fc1eb825117d2 0x43e23b810f0296) (w 0x2c42098c5cf09e1 0xfe41f68ba7162e 0x1643f9414b8732 0x10dc5958b150863)))))))) (q (q (q (q (q (q (q (w 0x52c1cd844d0876 0x1b6c42388b5109a 0xd8c1bf86d30daa 0x2d445a745178176) (w 0x9fc140863e8cf7 0x2b1444b86dd0da2 0x18fe1b1843d042e 0x1be61348b790c09)) (q (w 0x18fc36888250d8d 0x18fe21e8217158a 0x18fc2798a1506d5 0x2a4442483f907da) (w 0x18fe2fb86f886d7 0xdfc470836b1801 0xcfc5598bf486d7 0x1b4c3688847104a))) (q (q (w 0x2acc30b46f986fe 0x209419f8b99056a 0x9fc14086450ece 0x225c36e86d30da2) (w 0x1b7237fc2170a4e 0x85c293863f0d2a 0x17741b583188c7f 0x60c09d436b8262)) (q (w 0x9a418386690cbe 0xfe41f6814b09f6 0x145c2508a810a52 0x2a4410b859106fe) (w 0x1e4209dc28706c6 0x10f409d86c710ca 0x52e18c813b842e 0xd6419f84fb1201)))) (q (q (q (w 0x9a40e68aaa850f 0x2a04292835f098a 0x52c1b5433f842e 0x43c09885dd0d16) (w 0x18ac3a7410f88ee 0x8600c80210263 0xc020a5c42503a1 0x17ba087c025021e)) (q (w 0x24b21acc8e302b6 0x106421686a70a22 0x13dc5a9435f8b06 0x3ac5dd892c86d7) (w 0x214415044a1851e 0x1a560c1823c8bdf 0x15a414289a71379 0x1c6e06689208e33))) (q (q (w 0x23b2392c8530485 0x2ef41ee4727982e 0xd7e1af85830e9a 0x9cc137828d15e5) (w 0x15842c1874d06be 0xd643978c090f9a 0x1d8401287e3042e 0x964087837f0ed6)) (q (w 0x2f621afc10f0fd6 0x171a394c5d3084a 0x1d3442e8b25156a 0x204239ac5d30b06) (w 0x8ac35385590a22 0x1cd456a84110842 0xd7c3df85d30e52 0x30243e6856108da))))) (q (q (q (q (w 0x160c1bf876b0ec2 0x12821afc10f0fd6 0xd64397878302c2 0x160c3f1821706fe) (w 0x1efc582878286b3 0x943f5835f06b2 0xd66087876b0ec2 0x128c27986f90a49)) (q (w 0x139c14581a504f6 0x164457b83dd098a 0xd7e2b4846d084a 0x1f8230fc5690c3d) (w 0x1be603f81d900f6 0x2ce05983e50729 0x1a0c07585510c3d 0xfb43c181d109fa))) (q (q (w 0x1bfc39783eb07f2 0x24ac1b188490bd2 0x1e543ef8445087a 0xdfc60487cd0e9a) (w 0x2aca1cac7e30b5e 0xec45fa82cd1302 0x190c4018825110a 0x187c115823f0c76)) (q (w 0x3ac1af826f034a 0x11b4143859106fe 0x249411f435f8ad2 0x1934327882510e2) (w 0x2c340a143e58532 0x72c0d4859d0df2 0x187c125814b04de 0x3ac1af85510b0e)))) (q (q (q (w 0xe5c0b783e504fa 0x85c3a687950fbe 0x30243e6846d0fc6 0x1cbc212856906fe) (w 0x1d841ac83950f7e 0xd7e08780250ed6 0xd7c22085b317e9 0x30243ca87df0b22)) (q (w 0x1f8c10b828706fe 0x1dac3b08359072a 0x53a1afc025021e 0x8ac341c5590166) (w 0xdfc1d7839715aa 0x17f4059826c8dff 0xbb44a2426d8462 0x190440186d70762))) (q (q (w 0x8ac51a8a1b0c76 0x13a413681cb0c3e 0xebc1cb85ab098a 0x1a0a136c46d06fe) (w 0x3ac2b4846d072e 0x13a435945fd82d2 0x8c450d82750566 0x1bfc13685fd0456)) (q (w 0x1f34236874d075e 0x49c2b4837f1812 0xf940b480eb04fa 0x1efc3f1821706be) (w 0x1dac3b08359072a 0x6da118c10f004a 0x1a14070862d00b2 0x17da136c81f10de)))))) (q (q (q (q (q (w 0x8bc13683f5080e 0x18cc2fc81770dbe 0x72c0ca81cd16f2 0x15dc2c3861f0496) (w 0xa0407582310aa2 0x1f7c1f2827d04fe 0xdfc604874d0f2a 0xd7c2b48489050e)) (q (w 0x943f18359042e 0x5de087876b0ec2 0xa1439284e916c9 0x16c4181423184fa) (w 0x9b651a86df10e2 0x2bfc31184fd03e5 0x1640e681b716f2 0x92c59581cb032a))) (q (q (w 0x8ac117822d0c3e 0x20c059826d04d6 0x11ac1188153029e 0xe7c15982b50bee) (w 0x11042d980eb02d2 0xe5c2b4835f02ee 0x1e543ef8591075e 0x1f8c10b82870e9a)) (q (w 0x30243e6846d0912 0xd641ca87bf06fe 0x43c012876b0ec2 0x194c1348bae82ef) (w 0x85c39282990306 0x60c4538b9883e7 0x18fc17981f316f2 0x16cc1cf82b50bee)))) (q (q (q (w 0x1f5c27a83450882 0xd64143878302ee 0x1f7c2c8837f1812 0x1d8410b876b0f2a) (w 0x5de012810f0fc6 0x1e5c0d482e3093d 0x187c38c866700f6 0x1d3457b854d0aa2)) (q (w 0x3ac08b8569084a 0x1a9a0f9c4b50e96 0xf74273828b144e 0x8c6212874d0b56) (w 0x52c0e5859d0df1 0x52e23685510c3e 0x8c2135c05f0f2d 0x1d34075811b0296))) (q (q (w 0x10940b7813f0286 0x2b14279892c8297 0x2ff43ca87df0a2e 0x9642c187e3042e) (w 0x5dc3b080250fd6 0x7ca118c10f0ed6 0x109409f81430b5e 0x4640a541f382de)) (q (w 0x10941cb813f03e6 0x8145fd413f82de 0x54c046c091011a 0x9bc14281a50aaa) (w 0x15a4075813f04e6 0x109405b874d075e 0x1cbc09d87bf02de 0x9643b087e3017e))))) (q (q (q (q (w 0x1dac0bb8231004a 0xf2440b4091821e 0x52e0758ab8827f 0x1d1a0f9c569136d) (w 0x73c2c7426d854e 0xd662e889f484eb 0x2eca1afc4090ead 0x12dc56343958016)) (q (w 0x11ae25b84c8873f 0x2321b5c4b906d5 0x584100408d83fa 0x132616a86208403) (w 0x240a0a2c1630289 0x15242aa45178d8e 0x11f623e88588a93 0xe522aac16312a5))) (q (q (w 0x3145e343958622 0xa9615284c88b1f 0xf720a2c0eb0289 0x5fc2a443dd84de) (w 0x43e12a810e8993 0x304a2a4c2391141 0x9bc2d485ad0b0e 0x16a612b810e8b3b)) (q (w 0x15462a385510495 0x5da2d8ca1d0b39 0x16a43c1824d10e6 0xa144b88bd282ef) (w 0x16ce43987608b53 0x17be1b182170bdd 0xa6a2fec11b029d 0x18dc31246218e4e)))) (q (q (q (w 0x9409d87e28c47 0x4ee3b081770ed6 0x4ec31fc24d0f05 0x4ee08787bf0fd6) (w 0x143428783171315 0x199e2e7855b1176 0x4ec2d782550461 0x4c609881b88d07)) (q (w 0x5741b4894d0539 0xda60328112853b 0x16bc11886830c7d 0x14444f7413b8276) (w 0x1182341c46d094e 0x2fc38e46b386de 0x151237cc7650dbf 0x1f8c3eb86370d72))) (q (q (w 0x8c401280910572 0x1f34087876b0ec2 0x1bfe087863f021e 0x5a422f895517f1) (w 0x43c31f80248e33 0x124401f8b9c804b 0x1b44248c8870c06 0x109423083551502)) (q (w 0x1f5c39782d309ea 0x24405f80bb0182 0x5a40bb876b0462 0x4ec3b080250fc6) (w 0x96087863f021e 0x13240a981fd07b9 0xa6419f827d0a9a 0x3ac248864d0da2))))))) (q (q (q (q (q (q (w 0x1d343ca85910f06 0xb4c3b0821708de 0x12cc27a83450882 0xdfc04882870fae) (w 0x174c3f586ff016e 0x177c3f18761042e 0x109406080bb004a 0x4ec05f872f02de)) (q (w 0x9608781770ed6 0x96012810f0c7d 0x20fa048c5db14ad 0x21cc012410f8ab6) (w 0x16d44d28834804b 0x1c1458486c70ffa 0x4ee153853b0d4a 0x5de2158bad0b39))) (q (q (w 0x61c118c8710485 0x6e41188624867f 0xf762ee8aa88463 0x2dda01dc03b02e9) (w 0x246c4a2803b0996 0x9fc14089290dae 0x61c12187250c82 0x61c1188363042e)) (q (w 0x109c317403b842e 0x24442284231882a 0x12462c2894288df 0xeb2264c6090c69) (w 0x16161638937005e 0x180e2c186d91039 0x1212304c08b02a5 0x1a9a36cc4e70582)))) (q (q (q (w 0x72a37fc415084e 0xfac4ec472583ee 0x105421380148e4f 0xa841098b78802b) (w 0xc9416547298536 0x191e1b786468e6b 0xb2a3a0c42b153d 0xc941a3837b1606)) (q (w 0xeb4371881a8e8f 0x124a371c42b10da 0x4c1554493830e 0xb1c1608317001e) (w 0x5ec0d2859c8e93 0x1ba419e86ca82f7 0x1ff20d2c3b710ae 0x69442b83b303e2))) (q (q (w 0xf4452c86e6834b 0x25841da46cb8bba 0x200c41281a4876b 0xf4404886ca834b) (w 0x160c5c887408d97 0x1d061ac88768dd3 0x30a3a8c5111625 0x30e54885ed0c1a)) (q (w 0x266a2f6c1631785 0x183658484511026 0x8a23abc5430479 0xb5402c83b7007e) (w 0x29c1c383b28eb7 0x8c010475d8186 0x56c484878c8043 0x1d6c053875d1132))))) (q (q (q (q (w 0xd8c21e8803104a 0xf92010c2170042 0xb2a011cb990be2 0xe2c2ac8aa508da) (w 0xdd45eb83e7048e 0x15a422e8afd02a6 0x91e3cb8085083a 0x3440ab81590e26)) (q (w 0x34c06380e507a6 0x1174123837a87cb 0x10740688169072a 0x31c3cb80e507a6) (w 0x90c0c086d901a6 0x193c3e6887108da 0x85c1f282a1113a 0x1f8c05b824f0ec2))) (q (q (w 0x91e3df80d10e5e 0x15c17e835508b9 0xeb415980ef0226 0x9241da40ef87a6) (w 0xed62b4811301be 0x25b407781730e25 0x9f414c8651116a 0x3943cb81a90496)) (q (w 0xf4c1d682b30ad2 0x3be3f18761042e 0x18dc34481690769 0xb1c01484b50f9a) (w 0xacc127876101de 0x155c1be8553071a 0x10741e983a7075a 0x19b2077c2470f7e)))) (q (q (q (w 0x1daa123c0c701a6 0x21404d40ef81de 0x3be0778782876b 0x177c1e9841d08bd) (w 0x3bc1f3c16907cb 0x18dc05b873e81df 0x167c12145f1867e 0xd0c367459f8c6e)) (q (w 0x3be07787be8cdb 0x153c165c2cb1549 0x129c2328bdf14fa 0x10742ee80d30212) (w 0x2442ae86cb07ba 0x3bc18c86cb87aa 0x1b3e01287a901df 0x2d7a36cc4c51125))) (q (q (w 0x228c367473f90a6 0x2dd2367c02501de 0x14fc4b2475d86ba 0xe2c2ac475f86fa) (w 0x5f60be817f062e 0x5fe27181d30a65 0x199a271c6c109d9 0x285c55a817d0622)) (q (w 0x290c4f085830c06 0x220431d417d8ab6 0x13b6279846916be 0x13b43e484ab1755) (w 0xaac15885590456 0x3c335862f055e 0x24c418b80130012 0x156c2c18a49145a)))))) (q (q (q (q (q (w 0xaae0be841513c2 0x8da276c50d1625 0xc4a144c289051e 0x156414482ab095a) (w 0xac42ad8317055e 0x4c2c18009001e 0x27840be841509da 0x160c1488ab482fb)) (q (w 0x25444f483a48513 0x150c46742ab8b4a 0x1aac322880316be 0x15bc15542b18d6a) (w 0xeb2155c5470a96 0x160c40e86e1065a 0x14365238242895b 0x11d22b7c3d30e31))) (q (q (w 0x1eea0c4c189057a 0xb2a317c415084e 0x12b2165c41d12a2 0x199e20e83d301aa) (w 0x6e41da805d0e19 0x4240c3833f0c4a 0x1da405b82470216 0x1ee41ea8255095a)) (q (w 0x1ef410b85830476 0x42e40e83330eb2 0x95c1898751095d 0x153c16542478ab6) (w 0xb2e20e823b14fa 0xf4420e847b149d 0xc5e18b82ae88f7 0x180c09986c10f15)))) (q (q (q (w 0x3052099c41d10ba 0x114a335ca2d143a 0xa7a355c35d0802 0x17455146b58416) (w 0x169405b8ad08d83 0xa0435a433f867e 0x27c0ee80808d6b 0x27e10f81ca8103)) (q (w 0xd165ae853b0689 0x17c4249854f1345 0x8b45af44938d5a 0x16c15e874e8be3) (w 0x10ac3a58a3c857b 0x2bec2f8846a8e1b 0x1142235c9451236 0x83c15045f186ae))) (q (q (w 0x16d40f884d68e33 0x135e29d87fd03e3 0x62c2a08997014d 0x145c0208bc9081a) (w 0xe142bf83b30762 0x12e457587d28083 0x12dc25c8b8e881b 0x172c0f782dc8e97)) (q (w 0x7be2068aeb12ee 0xbec17a801b0335 0x6c3188b268037 0xb762e885b08337) (w 0x1036194832508fd 0x1dc22d8c3871739 0x34c51b474f84fe 0x1d6606883a68ea3))))) (q (q (q (q (w 0x8ec2a5813308c9 0x174c38f84ad0cce 0x245a099c41d0b06 0x3ec125423b8716) (w 0xe1c5e48bf68ccf 0x126a38fc3b3102a 0x9123b1c499127a 0x199a122c5ab0eaa)) (q (w 0x168c55646678352 0x1d561ea810e8b47 0x16c2158c2d30561 0x1ae43f783b71342) (w 0xcfe169833f0d12 0x272c13f828104e9 0x10ac397815b11ce 0xadc262833f07d6))) (q (q (w 0x11d40c48a190566 0x263c3f583450562 0x11a43c1859117ce 0x9d63b087d7030e) (w 0x21c446186d708d5 0x10dc32786510ca6 0xd8c2f782a10876 0x55c250446b842e)) (q (w 0x160c2e887e308d6 0x1dac3e687611522 0xe9408683aa8b63 0x13fc0f589088ed3) (w 0x233c42183f10d22 0x10f41a282d311e6 0x1c9c3b4478d82b6 0x1e342a1837d047a)))) (q (q (q (w 0x10f40c38a9102b6 0x8bc0cc80c28e4f 0x1af45af824312ee 0x233c348868d0c8a) (w 0x1cbc21580d10ebe 0x286415982b70e4e 0x1fac15884750312 0x61c16982750b62)) (q (w 0x1f5c3b5878308d2 0x16443df87cd0ec2 0xa0418f4275804a 0x18841c289cb04fe) (w 0x2dc3c6815b066e 0x109c1d4871d0efe 0xcfc2a583eb0856 0xacc15b84c50626))) (q (q (w 0x62450c85db062a 0xd14158878108ea 0x1e1c2348187087a 0x1dec3b287530ef2) (w 0xf5412887550eee 0x9d6548859104ea 0x7aa0bec5db02f9 0x1e3419b89cb070a)) (q (w 0x109c38e877f02b6 0x131419f83eb0856 0x28640c482b3056e 0x1e1c21e82b11586) (w 0x1d4c234818702fa 0x303c3bb877b0eca 0xc5428f8a910b22 0x12bc2ed83d504a2)))))))))) (q (q (q (q (w 0xd120bec2750962 0x42c3704189887a 0x10741658a728217 0xbcc54041eb87a6) (w 0x1ab436881b91586 0x1afc35c88870c5a 0x61c27a82170a8a 0x1f343b087eb0fc6)) (q (w 0xf4c09981eb0bba 0x12ba099c17d07ce 0x177415583dd07ce 0x107409987d704eb) (w 0x9d43b5413382fa 0x4ce0be841d0266 0x4ce09982550c7e 0x11420bec27f0c2d))) (q (q (w 0x28a213ac05d0c4e 0x191424942ab8b06 0xb2e352869b0563 0xb54176862303cd) (w 0xac434441e7830e 0x29a409d42b18d22 0xbc40f3413b8a86 0x1874158813b119e)) (q (w 0xb2c40984510c1a 0x267a0f3c43d030e 0x200c41282b70082 0x1a6432286ad0c6e) (w 0x82c10786a50d36 0x1bfc4e5844f066e 0x1f7c3ca81e707d6 0x87c47a4041887a)))) (q (w 0xb2c22883650e26 0x10ac0bd859d0a16 0x1d3424480410e5e 0x1dac3c1843d0a3e) (w 0x5dc38940418f9a 0x1040ad815d0e5e 0x1d3415587eb0f06 0x10631f87610266))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,9335047913926496059420),(13,99143871148965503710101574),(16,1022576860013897929199580422165),(17,51177853966210625389410910086868664326),(18,16979255381),(24,8560320698774942154901),(29,2576145826152938450279030229114900),(32,5192923331156999204637956425654359),(35,71635791567149200395419796),(39,74357498236005667501695111),(64,515044718533180521813973803150),(70,9076838540038198648975),(72,1139547611097522392),(79,8892168410377017901201),(83,12645793054724),(88,100067639189659),(89,117661972979867),(97,3099179116718851145732),(101,7969952822025031950483),(110,954862087519248519),(113,1026903737162039396),(114,136351724003460),(119,9335092949921024442455),(120,9187550532977523703905),(122,117110270566547),(133,2854842515468085705014865505207935309435961440),(135,1148557009912398040),(142,1126020867819806867),(152,34155733378734739530481672),(153,9335088454569949462615),(154,1085497268072390820),(157,21103766315530236403171905468151136288),(159,14430150839),(162,9335043386134324502673),(165,1237124),(170,8043636202331213807758),(186,1324114368627269638),(188,1026919682362613892),(190,2576128490155799620174094440710188),(191,77380587593335930254500013),(196,572019281996030039),(200,810742502202318980),(201,1144046262788087982),(205,446468079699696563647250194224706793029698),(206,7305698876042572267655),(207,616568497283720817802066059390),(208,1040449722765156487),(210,8376949636931804880066890956980228),(213,819750800968704134),(214,1035923583082487942),(216,886464203846024866999950450725),(221,135254427492565),(222,1860043277261791270),(224,1769972931565568044),(228,436899744141541393),(229,102266259734690),(232,77380587539282836839481501),(240,34156213174254881670037540),(242,419245490143150343068998153411226543398932),(244,1720550988039798831),(245,9445872508401713160405),(246,175925082054695),(247,487322567291523635773375323645597236953154),(248,7748786679091591283086777245089855),(249,8892375605650314944687),(250,1153058409375654104),(256,8117297061893835505812),(270,52896740328292604724740232),(276,4169401048307872350216),(280,9335047913926496157736),(283,837769598330101906),(285,1148538865957118109),(288,11363649242107862130708),(290,42041906563379013144375681031152746644),(291,633902378470289162919185391823),(297,1384500),(302,15975429841075831193626),(306,65893504545895159423975566),(308,307042076661112988414421516332),(309,1116972981668618372),(310,32039670540121858879045636),(311,1139514621251829917),(314,240188780329819964234082287633),(316,138551150149788),(317,8301953676907440742550),(321,945882303675396962261567692846),(322,105015642783906),(323,572019280922140720),(324,9445881522747256332450),(326,1148522920622260386),(331,16711975012),(334,508960090381336593),(338,32039855025575894637199399),(340,138554573168781),(342,896305396087570564),(343,950348591616016516),(344,849304247537269615167801827369),(350,12101573074643205824517),(351,12027736550504854511622),(356,116561924366468),(365,13208332681419566661639),(366,9408979020803512483997),(371,562996686222671901),(372,126457663250566),(373,126458200121478),(384,16711581748),(385,27917795376),(386,119688268305299409180672066),(387,15053020595190753755202),(389,923326993851793540),(391,15348082927576656674823),(393,1153058410315186389),(394,9445872508950864920789),(395,65894242622850078675615876),(396,16711942240),(413,1612345298024800335),(417,1842030525603495980),(418,572019281996005463),(428,77078356138405333248000157),(431,562996686088282132),(432,123314603042287727034376258),(436,7969714098256210960517),(437,279808000370424893023302664236),(458,113810192171143),(463,309519165997544756919495245870),(474,7674566190327542120583),(477,118761685827734),(479,8523368657784919343254),(480,3121521),(482,1139534415213011092),(495,140752589652184),(497,986407079945396372),(498,1139543211977121952),(518,1044961022799651021),(535,113260906021007),(536,12101573072442370629639),(537,623994625845600194305648066696),(565,279804977834501411268538474528),(567,34156213124710336557350944),(571,16711483432),(573,77380587629359780612186260),(574,1153060607123431581),(584,76473634906643487004221587),(586,4612235508165166907460),(590,1044962118283944007),(592,9408965509455545819296),(598,5192928284428276727193046584303764),(606,25502392427),(607,1135039063399170220),(608,13429788193594314162220),(609,5152356035464600899818151333830811),(612,1211526577771626540),(618,277331515939669825596911108140),(619,945896811412502722554310058062),(620,1144019320927797421),(625,5172640921855542095617425226956956),(630,1148557009912471759),(631,7748194942240954539450896461873196),(632,17047691390),(641,1823994134176776196),(642,34155954870293305429254226),(646,196266382622740),(651,945824577910313307724025806892),(652,1080995317645164718),(653,1144046262788145326),(654,1144045712428351662),(656,1000371018179327176932072497258),(666,4612235505416387600413),(676,2039989),(680,1130507972356915350),(682,779215654804922503),(695,9445872512800632086741),(698,6752283039184784113806),(704,210015244632123),(706,70126147164368727669645445),(711,120957017759891),(719,8458527442285836392602038306152484),(720,15680304481935450497072),(721,636377653311096785366848798888),(724,55314702657001751930126481),(729,2031656),(733,14093884491595489198127),(735,9482775003198496850098),(738,136903761772640),(740,140754603065534),(741,14499618272979467206722),(758,76472675441733133644497041),(759,508960090515382304),(760,1585320401457242144),(761,1787965337157812228),(762,563000536660877332),(763,14942340130748496445506),(764,3318039),(765,1842008532686258180),(766,986392782737481878),(767,4612068853535994019869),(768,23689822240),(769,1153061709319733421),(770,508966136889983024),(771,4686035998007800537158),(772,932349587208978577),(773,3481873),(774,8032705751221024315005588545470493),(776,3252503),(777,3514653),(778,3416349),(779,262470492037476332793191841836),(780,3318049),(783,1040432131183337622),(785,1337624619230076969),(788,12544348967910376710164),(789,2695465),(790,3547433),(791,9335061429123894853728),(792,3252549),(793,1783483730447679532),(794,1819512527466643500),(795,1878056574514536489),(796,1026900988382969956),(798,72845455256526777146785932),(799,2031797),(802,3547445),(803,68010121088617062100770900),(805,1134987379439861884),(810,436899746758918176),(811,3547457),(812,1080983771162443888),(813,100065357119620),(817,4685981958110806417416),(818,3481929),(819,9076838520244908998791),(821,9445881516149313994914),(822,277332120402588641210264829996),(823,14610298737421724516418),(824,981897982156111924),(825,940903648830014760769889140861),(826,13134568224770857803817),(827,6247244621162274576897000062631940),(828,75264081699521383854104673),(829,1022569605499695503645247447046),(830,175924612169745),(831,1148520720055378070),(833,1148554809681158351),(835,9076843046387410083975),(837,16712073328),(839,3514711),(841,1148550411634614455),(842,1387137825644060713),(843,1035890043883544624),(846,1950085029682266120),(848,8302025743848468701344),(849,1153058410315186391),(851,136354073264332),(852,563012082606710825),(853,1585320400316006429),(854,3416421),(855,3449189),(856,3481957),(857,9445746396615620690065),(858,1441221702901375008),(859,33249260523574189116170278),(861,1724939137335443543),(862,3481959),(864,162730472669201),(866,2271899778577775274351287710793772),(867,210015244607582),(869,1139547610426384597),(870,8560329705973257527462),(871,1139537711398125655),(875,3481969),(876,1031448570488528965),(879,819740899793084437),(881,633901773527669420900828291220),(882,136903627808918),(883,633901773527669425848832401556),(884,77380661434351572665778333),(886,8449599696438547349637),(887,9445818456959310561487),(892,819754098697609237),(893,66498890031610684440100996),(895,1139547059999383758),(899,10804756496),(901,7674633757517434462344),(902,5132068672287477158941551637012628),(903,14093884496544566927454),(908,175924880678944),(909,8117414157133615865989),(911,31243031985589680308104578367411008313887129911300),(913,1135011022027194523),(914,860289795288826018),(916,14906410433264648798240),(922,125358352932996),(923,6493974569610130817105),(924,15089819494550180372486),(926,238718271262851104),(927,3726521555206640369705),(928,633902378470253114877692625053),(930,7047444454062500708488),(931,72543961905605138991079621),(932,1031444175731146949),(933,202326246514768),(935,21103644623539124252712787714802597892),(936,574473397090852727759310225557),(939,169330361147428),(940,990910679573217437),(941,103367326978112299536293895),(942,1477236209624916038),(943,107602515472442520020607012),(945,74357719601440902302318798),(947,1878047778421514260),(952,2150190453584585897409895756611588),(959,119860593524918),(965,1153061709319946430),(967,175929444081696),(969,139102919516317),(971,136349240836228),(978,8523368657781697724548),(983,720662262109593742),(984,38388006967750141026107440),(987,1121523316177813670),(992,196271215165548),(996,1026940575633997924),(999,9482747975546707083364),(1004,136905774579814),(1006,1148538315999994054),(1014,1157562001888608368),(1015,1540287703718486098),(1016,12618036870511105556559),(1018,1720444885033271358),(1020,6383316631413488566420),(1021,114860497212369227316109380),(1023,34156213174253781957345348),(1024,1148536666665402566),(1025,3383639),(1027,3800452665382459850760),(1028,3416445),(1029,563012082338471968),(1030,37783433354953239219011661),(1031,945894393560868001294238400574),(1032,140754603065555),(1033,12987079838376621506589),(1036,1130524467246309524),(1040,1148536666665402518),(1041,17114521813),(1042,3383679),(1043,1108005919353659590),(1044,981885336094474395),(1045,1612349146651205702),(1046,990910679573217461),(1047,3800484193329906098198),(1048,3121473),(1051,1148557009375428796),(1053,3137889),(1054,1544781406935744532),(1056,3023157),(1058,13135613059886018633764),(1059,3416405),(1061,29319919527919614859722784),(1062,3514721),(1063,2892097),(1066,3449173),(1069,3137857),(1071,107605761594952350949515300),(1072,855770251199168654),(1073,86321998774414),(1077,972863841108033671),(1080,3416373),(1082,9445872508950931939516),(1084,4612068869479248314397),(1085,25692699239112873404039188),(1086,30528992889958886600376340),(1089,77380661434356521609388238),(1090,3514709),(1091,3383655),(1092,2941285),(1093,1139531666702352538),(1094,9445872500154570506445),(1095,855771900198133895),(1096,140752589619408),(1098,5192920848324748566822155634442396),(1099,38387564232372776082063408),(1101,169882936098908),(1102,4169419053360532946964),(1103,7268746828455278141572),(1104,2039860),(1105,16711843924),(1106,66497856833789775383339156),(1108,631424986976148929154229993622),(1109,176480005865564),(1110,4612235508163019161636),(1111,37783433305389451108974621),(1112,169330361147412),(1113,1724930340168548422),(1114,3449161),(1115,3579091732649654616072),(1116,3579091732649788833800),(1117,1153061709319946478),(1118,9335025395928627847325),(1120,623994323909329235074583462020),(1121,3449129),(1122,1661854653530537992),(1123,229256563998812),(1124,194072191909980),(1125,4612235510914415722528),(1126,1603349094557589540),(1127,12618144956902162448454),(1128,2793801),(1129,1116979029653635204),(1130,8117553784115428565140),(1131,13134536697924198768681),(1132,9371765740244883914894),(1133,1711436585126027349),(1134,38388006895682650913808406),(1135,10920927384338698674214),(1138,4612172460519632535584),(1140,1080989267109322861),(1141,279252317310844960),(1143,139104932864157),(1144,4612235510914550038560),(1147,1148555905367113890),(1148,563017030878756896),(1149,1711436586065731629),(1150,1531279404817883218),(1151,37783433354955438108090450),(1154,125356540076101),(1155,14020088513049064480837),(1156,29058531360),(1157,14021128846213328445508),(1158,563012082002665504),(1159,1878069770600489028),(1161,3800443658184345960468),(1162,1126020867820241053),(1166,15384967400829044949012),(1169,9224227824150620029085),(1171,12544222866021097775172),(1172,3481897),(1173,4685909891720541544477),(1174,140204511707319),(1175,1148553160883396798),(1177,819740900598718549),(1178,117661570228358),(1179,8560320698775009263749),(1180,10920927384338228887560),(1181,13208440781556264263750),(1183,208915598639155),(1184,1878069769794920477),(1186,1657386792527724585),(1187,1153045214161797201),(1188,169333045501972),(1189,1927609366165757972),(1190,1445708812874547232),(1191,16913473660),(1192,990910679573217413),(1194,9445818456959042052256),(1195,77379554463061318959366301),(1196,9076870067985173766183),(1197,9076838540031285583911),(1199,14020088513050473963612),(1201,1108009217821417622),(1204,8855473099851636269140),(1205,1080981565830127687),(1206,1477242804748230673),(1207,1477234008655208465),(1208,855780147206471825),(1209,13577375657532561612848),(1210,72846082459336082153635976),(1212,136349105922089),(1213,208915733127260),(1214,9150670551779823460556),(1215,9076870068535266418886),(1217,7969952822021810364549),(1218,1720444885033402430),(1219,77380661402831871288901794),(1222,208915598639163),(1224,195720251220004),(1225,1612345298024325127),(1226,1153061709319692471),(1228,1603340847884836932),(1231,63473212927221098099327446318045315116),(1237,77078319285482021289984190),(1238,9076766462650871070886),(1239,118761685434439),(1240,9445881522748665594029),(1241,8892262985418631422092),(1242,1819512527466668073),(1244,1445725307562344510),(1245,1531292598890307652),(1248,1720480069539577939),(1249,8412688192243149996164),(1250,122408425186410819356295234),(1251,119688342092277903713206338),(1252,1121517267924459668),(1255,9408965512752537329854),(1256,1135007168165814357),(1257,609136625549358428175966994566),(1258,16644235396),(1259,77380661420849021933371598),(1261,1148550411634647238),(1262,1720444885033402462),(1263,66498484090639526938181777),(1264,9445881522748665798861),(1265,8892267488468502978700),(1266,6493974569610130817159),(1267,1148554810352271576),(1270,7674638256168252850309),(1272,131407076188294),(1273,1585320401456857105),(1275,9335178533710866424028),(1276,9335065929974743072916),(1279,135254427492562),(1280,135255031472338),(1281,31133418946813199999303688),(1282,1108004270019068087),(1283,131404995559591),(1284,1121515068900688019),(1285,34156213124709237045723168),(1286,9335178527112722612397),(1288,1121526065091354820),(1289,1540287703718486038),(1291,140204713124030),(1294,140754603090095),(1296,1013430876934635665),(1297,1013430876867526801),(1299,932349588215693462),(1302,1153061708514320574),(1303,1148550411231887568),(1304,941366134325903510),(1305,77379554463060768196919446),(1306,1387155418031472669),(1308,77078097838972647616594086),(1309,8449599694789078581381),(1310,9335178530960543547549),(1311,1153045214430691485),(1312,22079209504),(1314,9445746394416597434513),(1317,8117414155483744403489),(1318,77380144848956864352092305),(1320,30528992813381748808515604),(1321,1612420065151172678),(1323,1153058409979633880),(1324,1153058409308528856),(1325,8302007727800557535380),(1326,1148554809748234456),(1327,1108005919353659527),(1328,118761685901447),(1329,136903627808903),(1331,71637304344289428509073540),(1333,77380661420850671200813262),(1334,1139529467276443805),(1335,139102651064477),(1336,138003206561927),(1338,990910679572709523),(1339,9408924968811891458255),(1341,1153061706366836926),(1343,202317723713553),(1344,1657386792661942313),(1345,1121517267924459677),(1346,72845344589573134576918664),(1347,1062977070777794597),(1348,175928370511901),(1349,972895727750643848),(1350,74357424381469331744735366),(1351,1108005919353659542),(1352,67),(1353,238051851051040),(1354,1148518522240155798),(1356,7932955736241568268438),(1357,1148557009375502556),(1358,140204712583279),(1360,126035018141776923609833493),(1365,71335183677961894102401192),(1367,123314344747336099095494722),(1368,14564368470),(1369,1720444884026613847),(1370,77380587633858430155210914),(1371,123709488152759),(1373,138551150149807),(1374,1603336999258464292),(1375,262470492037476332790842802182),(1376,4612235510914549547037),(1377,13134545706772720951337),(1378,1657386792662081584),(1380,77078097870491797090189462),(1381,14093884498193632993367),(1382,193520556802065),(1383,1148554810352263394),(1387,116561924366501),(1388,1153054010859258001),(1391,121510263562405),(1394,1153061709118619831),(1395,4612194980717128286240),(1396,1612349146651181143),(1398,1540287703248683030),(1399,1148538315932745878),(1400,15385147574503235821645),(1404,9445818456958303469725),(1407,2576128491667288936085707345477676),(1413,9335174030110970544343),(1414,136349979156614),(1415,1612345298024448007),(1417,140204713124078),(1420,118761685704851),(1422,1153060608667254963),(1423,562997787881807901),(1424,8744747577974843482260),(1425,116010960257179),(1426,103915929854108),(1427,119687567288493311217205314),(1428,1067476821242126496),(1430,1148550411634647206),(1431,10920927384338698674184),(1432,4686036006804967112752),(1433,1013431426018943123),(1434,3800484193329906098217),(1435,1477237308465479748),(1436,135255031472341),(1437,9371842305837535330439),(1438,13577375657532226019376),(1439,15237582618667923464254),(1440,11843381709105365966910),(1441,2150190453584401461496005454520324),(1442,123709488251063),(1443,123709488275639),(1444,13134545706773861802025),(1445,140754603163831),(1446,14497276102),(1448,382835106928304134),(1450,21104030009139818081447655068085469228),(1452,4686036005155699957847),(1455,1387164214124494889),(1456,126457663250575),(1457,1531279404348096532),(1458,1062975421309026341),(1459,169328750534692),(1460,14093884496543895789647),(1461,1540300898462031959),(1462,262463237744567271133242507268),(1463,21476401184),(1464,175929444253737),(1465,208915598770235),(1468,1819524075560099884),(1469,7600914334117495226512),(1470,762603103169222970812420751366),(1471,8449599696438547423365),(1472,972863841108107399),(1473,12545173132139743846429),(1474,15976758422209103831069),(1475,119989023840511190087385094),(1476,115465033918169381509677135),(1481,14094442945647139938398),(1483,74357498236005667501957255),(1484,1387137825308483604),(1485,10920963408737201324040),(1486,12645591728132),(1487,7305658333200229924999),(1489,77078245480468785201938582),(1490,98967322140813),(1492,1085497268072390852),(1494,1085494516071653521),(1496,140200551743650),(1498,59243416400319521383055493),(1499,14020912673430140526628),(1500,1603338098971279396),(1502,140204511649967),(1503,10805313564),(1504,783720904035377307),(1506,1148518522240155671),(1509,202326179454993),(1510,32039855016569794759639046),(1511,14093884496544566591535),(1513,55314776489015142755049622),(1514,1117016417478754461),(1515,1117016417277452433),(1520,202864056467488),(1524,1153060607929024669),(1525,1932099771653857362),(1527,77380144799410672119685280),(1528,8117553768722064375948),(1532,1139547060267884750),(1535,1153061709319823550),(1536,16711991398),(1537,1153058408905703584),(1538,9371648620261259255829),(1541,117661570228367),(1542,30528513261094473547677716),(1543,1121524412534620260),(1544,837764099563708551),(1553,77379554481080115716161564)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601304,get4 s2601304 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601304 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5de21e815b0bdd 0x1224010c0210075 0xaf4053871e8077 0x18ec32f82990046) (w 0xac43ad803b0c9a 0x1cbc215847d0ed6 0x1e54012843d02ee 0x1f8c10b87cd0fbe)) (q (w 0x56c374872e8047 0xfac4a6403b8e9a 0x2ffc13e8289053e 0x1faa01dc74d0076) (w 0xd8c10b803b0046 0x1efc09980410fc6 0x85c30040238ec2 0x1062d785e88077))) (q (q (w 0x1e540bdc15b08d5 0x1c345de826e83cf 0x1d34068858302c2 0x1043f581e70e5e) (w 0x4cc3f1863f0ed6 0x8c3b087cd0f7e 0x79e5d685ec8083 0x57410a836504e9)) (q (w 0x69405382428417 0x61c21e805b00b2 0x87e35286450d32 0xb3c152857f0a2d) (w 0x22dc45c8939056e 0x1ad4484820f043e 0x1a943168657087a 0x79a10fc699104a)))) (q (q (q (w 0x1cbc215827581a2 0x1142144c74d02b6 0x267a10fc43d043e 0x1ad410785170afe) (w 0x1a6432b8909104a 0x1d3413a429f8d4a 0xd7414f844f07d6 0x1f7c28f821f06ae)) (q (w 0x1c4c14484890f2a 0x1f3421e81870416 0x2de411688ea84eb 0x233a152c20f136a) (w 0x193c348863705da 0x17dc15282a11212 0x9d439788130276 0x87c1ab835d053e))) (q (q (w 0x1f7c3ca84890512 0x61c10587130a3e 0x8e412c87cd087a 0x1daa09dc7610266) (w 0x17443f5813b0c7e 0x8e3df80230082 0x15742ed84a90625 0x18ba020c1330046)) (q (w 0x8c020810b048e 0x138c3c5410b8b06 0x10430184ad01a2 0x8c2ae83d504aa) (w 0x5ec32c413b8266 0x1f241188671002a 0x10ac20a8427048e 0x42c09d8a9104aa))))) (q (q (q (q (w 0x1b8a00ac0230082 0x543c3410b81a2 0x42a00ac02304a2 0x5dc38e410b87aa) (w 0x42c12887530f02 0xc6400a80230082 0xc6401140158046 0x28f419682448217)) (q (w 0x22f41d6854f0aae 0x10ac06d82710ae6 0x22843be802081b7 0x3c42798a810da2) (w 0xd8c244857104a2 0x943458553052e 0x2b12010c3d514da 0x1b4c46f82f512b6))) (q (q (w 0x4ee1b186250cc2 0x1f3c3b682170c6e 0x154c15980210fda 0x34406d8a6d075a) (w 0x173c2ae85910856 0x11ac3b6402187aa 0x1fb43e7873302b6 0x5ee128871c81b7)) (q (w 0x8406d868b02ee 0x11dc54885cf0b22 0x10408582550266 0x4ca00ac023002a) (w 0x52010c0150d96 0x842b7402383d6 0x1bea011c023002a 0x154c2a580290d0e)))) (q (q (q (w 0x1d1c22e4029905a 0xa408980e913a6 0x152c2a9838b02d2 0x354416824d13f2) (w 0x12d43a6841d0266 0xf4c01080230bbe 0x5422280ef002a 0xd3428c40158266)) (q (w 0x15441e181ff092e 0x15942e385c90a9e 0x1f6c1b1874a8043 0xa625489e68047) (w 0xae4528854310f9 0x9443be4041830e 0x25fa06dc7df01ab 0x22c41ce40ef8a12))) (q (q (w 0x20ac44489908217 0x30a099c4b9030e 0x17cc337830507ee 0x3b437240c39522) (w 0xeb43a883a482ef 0x82e518845c83d7 0xe9c1bd80ad113d 0xe2c22e814f02a6)) (q (w 0xb1c160820b0e92 0x2aac0e184d8815b 0x20242368597098a 0xa64598864f0ef6) (w 0x85c3c3857904fa 0x87e3a986a90ef2 0x2b60b480ad03d5 0x1dec3ba8b4305b5)))))) (q (q (q (q (q (w 0x120c2a9846d1402 0x6040c283a10566 0x2df45cc85410a86 0x19141408a350486) (w 0x252c37b8299110a 0x1be44bd864f0d72 0x1df454884091282 0x1aa43bc82170e3a)) (q (w 0x2b4163814a8463 0xaa424340ad83d6 0x52c04d82c70056 0x1c24304808b020a) (w 0x1bdc32b82a102b2 0x106c22b897b0efe 0x1dcc05683eb081e 0x1c7439d81690462))) (q (q (w 0x1e043548779042e 0x1e0410f87530f0a 0x1ddc2eb85e10f0e 0x15cc12b856d0f0a) (w 0x228412a82510ae2 0x2b6404859a8137 0x6aa082c40315cd 0x52e24d849900a6)) (q (w 0xf7a0d5c5d31105 0x132403641eb8822 0x87e101829280db 0x2aaa118c2b91331) (w 0x15420ecc48103b2 0x3c1744245885e 0x105c11d4247868e 0x277424e83b08477)))) (q (q (q (w 0x16ac2c185e884eb 0x129c24c42898b5a 0x2cb2149c55d08da 0xee2029c9db00a6) (w 0x295a14fc2ad055e 0x94432d42a58bc2 0x1dd401287728557 0xade25384828563)) (q (w 0x90a15ec2171661 0x14fc5b142cb96ca 0x3415542cf8082 0x1e3a68011000e) (w 0xbd2006c4db0269 0x2b22008c33b05a2 0x54c2b1834f06a2 0xbb605d8b8685b7))) (q (q (w 0x2b12179c34705d1 0x13343fd431f97c2 0x107c1d6433b856a 0x126c52e8192867f) (w 0xe162ae84a70f6e 0x29aa1eec32708bd 0x103c22f43df8b12 0x105607f8a9487cf)) (q (w 0x2d32213c0ff0b51 0x187c1374451879a 0x166222bcb1d0b5a 0x101419d43f387e6) (w 0x12640ff851a8677 0xf1c1d441ff893e 0x11ae2eb8a3e8753 0x121423ac1d71149))))) (q (q (q (q (w 0xf4c19f447d9642 0xaae1558796867f 0x2cda1cac1690729 0x121e1bf839b11a2) (w 0x124e2cd88310f1d 0x2d7a24cc809176d 0x126e4388809127e 0x126224ec15d0cf9)) (q (w 0x11ec373449990e2 0xb7c077447b87a2 0x12b610b8ac4893f 0xd2e051834b0131) (w 0xc7a257c1610285 0xbc1d4431f842e 0x91a1d4c3890066 0x117c231840f0836))) (q (q (w 0x12d61a683ba8963 0xee2027c04f13a5 0x2fba264c56705be 0x11b436644d98836) (w 0x32e1c680ca89c7 0x50a285c1610b1d 0xa8228cc13d0e46 0x178422d454582b2)) (q (w 0x11b415b456d86da 0x15be20b83a6856f 0x1a6a19fc0d1067d 0xa4a2bfc6a5170a) (w 0x67e23687d9033e 0x1b4a149c2c114b5 0xf7a056c945015a 0x14fc47f43df8622)))) (q (q (q (w 0x257c37886af08e2 0x202448544718af2 0x3dc14f458f8d5a 0x113207bc7a501fa) (w 0x16761fd829f9192 0x130a108c2110a51 0x2ac1de44c38166 0x1e9405785588b5b)) (q (w 0xe242d683a707c2 0x127a057c46d0ace 0x13745d443e18ace 0x16b652f82e8893f) (w 0x15ac1e145b18fba 0x15ac502460181fe 0x276c02989348c3b 0x18860768a8e80a7))) (q (q (w 0x1daa313c8111001 0xd1c31343018602 0xf3c31046278692 0xe241dc46218abe) (w 0x6a317c55f078e 0x2094407401b8c62 0x122a318c4f5110e 0xdf429f83b9059a)) (q (w 0x1f603e83348c7f 0xf8232cc2b5124d 0x7c42dc43e1894a 0xed602f83b483e3) (w 0xbd417e803d057d 0x109e0b184268ce3 0x19f621f83570899 0x260a1dfc2e5077d))))))) (q (q (q (q (q (q (w 0x159c1de46af81a6 0x1b9405582ac8d7f 0x2452055c62f14c6 0x2f040a646cb882e) (w 0x3f40428555033a 0x105c5f840fd82c6 0x1b362c489d6833b 0x22ea370c5d113c1)) (q (w 0x160c2e38ab50406 0x254405589c88dc7 0x1b8a055c389078e 0x15e456046e58ba2) (w 0x148c2c786d28dcf 0xcbc1644523898e 0xc8c2fb458f805a 0x165c2cc844316f2))) (q (q (w 0x1bdc55989dd0b6e 0x15e431d8645104a 0x97c0e987248647 0x7be24481ee84bf) (w 0x24d2374c15b1581 0xb945cb46fb939e 0x15a4333471f8ad2 0xb9c05f835e8ccf)) (q (w 0xd7e3a4847e85cf 0x1ed2391c37f10f1 0x28e2392c7a9004a 0xb8e0d4856905c6) (w 0x1d241af8a67056d 0x2842393c4a708da 0x1512197c333065e 0x2b7c0064333842a)))) (q (q (q (w 0x67a2a2c4db1752 0x158c4b1419f894e 0x14e452985cc8e8f 0x106c353474b8aee) (w 0x12240cf440f881e 0x1c6e0b6871a833f 0x26c23a6c16b0c11 0x15ac4d647518ba2)) (q (w 0x3be25280ee8eab 0x1b2a23dc5dd08f5 0x159c07b46cb8716 0x19b625c866c81ef) (w 0xe122d4c1630b51 0x5740e4438588da 0x12642628a868393 0x202415983990b36))) (q (q (w 0x14640eb81428eb7 0x2c8428c41d7974a 0xa344c347658552 0x24155428d8aca) (w 0x1dae2098a3e8ed3 0x29d23b6c5d308bd 0xf74231478b8192 0xf2c2ee8be88f1b)) (q (w 0xc245388a8c8f23 0x17f23cdc54f0a8e 0x189c23147b782c2 0xdfc41e8aec8f73) (w 0x1a1e343886a8f77 0xfa23e1cc0d10f5 0x54a3e2c11b0826 0x234101893500a2))))) (q (q (q (q (w 0x2302028c193069a 0x7fc4e983090006 0x16242e341ff88da 0xd364a787e88407) (w 0x1ac409d84671579 0xae40c38681108e 0x19402f864a8277 0xe041c18bcc8b13)) (q (w 0x19621c0c3a3073a 0xdac57443838706 0x13e40cb848c873b 0xb0e16183ac8747) (w 0x255a04fc223013d 0x12ac4f3448d82ca 0x4160ad810489f3 0x195201dc03b08a5))) (q (q (w 0x231a325c15b0806 0x274a32ac69b0a76 0x2c42ac46fb8df6 0x1d431e40b18166) (w 0x156616f8ab68167 0xd7a31ec5510b99 0x160c2f547c789d6 0x1f3e2798ac48f97)) (q (w 0x27ca1b4c0cd06d1 0xfac4bd47d382ba 0x13cc0ca863c8fb3 0xa3c2b2848b091e) (w 0x113418d85948917 0x133c108431b87fe 0x123e1ff85ca8423 0x2d822cac3110d99)))) (q (q (q (w 0xc74483463d869e 0x1b361fe87aa863b 0x9623edc5df1119 0x38a3eec11300d2) (w 0x1f860a680e381d2 0x126024809706a5 0x248a04bc41711a9 0x163408e82350272)) (q (w 0x2143e481cb0c72 0x1d43a1808b0112 0x1de208ec06f00ee 0x54c08b863901f6) (w 0x1bc0b1811d02a2 0xd1c071805481f7 0x7ec0fb80490142 0x2ec414281cb043e))) (q (q (w 0x38c46c40498e86 0x2ec41428049038e 0x46c3f040498e86 0x1dc0b180490f92) (w 0x12603a80fb00de 0x12431c81170fc1 0xfa2024c06f02c6 0x99c13180b5026e)) (q (w 0x1f240e586390726 0x22c0448085028e 0x1bc07d80490292 0x1263a1807500ee) (w 0xd0430b8bcf0d89 0x1b1202ac7f50b6e 0x1c3a071c617041a 0x106c16140fb9276)))))) (q (q (q (q (q (w 0x36406482aa823b 0x366283819e8193 0x81a09bc4091135 0x1c82043c1a3010e) (w 0x2d5209cc3fb0806 0xf54158414987fe 0xbc08087a482a3 0x1cec253846d0062)) (q (w 0x120416084be8063 0x644253846d056e 0xcc40ab85188203 0x131415484bf0926) (w 0x77c02341a39556 0x68c0b087f90902 0xb9c2fa871d016e 0xc043b980b107f6))) (q (q (w 0x11e3a987810f0a 0x1bea058c7c70efd 0xe2c2df82370016 0x16f423681c50162) (w 0xcc42c2400b8b82 0x2c5558101097e 0x179c34185bd008e 0x3c412b8a590aba)) (q (w 0x2e3bb84a708da 0x1c74383819d06bd 0xfec201849d1146 0x90c24c8657016e) (w 0x60438286fd0646 0x2aac2408acb039a 0x14ac284878703b2 0x3c4279800b0baa)))) (q (q (q (w 0x1dbc253846d0eee 0x95c3a98a590efa 0x2e3c283010eea 0x3443b281d70901) (w 0x7fa058c16f083e 0x11b42ae814b0326 0x29642eb85e1094e 0xcc426181408203)) (q (w 0x2aec55582a9097e 0x5bc05881010386 0x11142f085d70136 0x129c236855d0016) (w 0x2e2a4825714b2 0x13e172804f077d 0x1dfc3a480cb0e4d 0x132439d865b015e))) (q (q (w 0x129c12b8389009e 0x24da027c55d08da 0x129c236804f0752 0x14ac0788776809f) (w 0x2be253846d0bc2 0x52c28d82370b7d 0x12fc2a481c3038a 0xcb43bf838f015e)) (q (w 0x1452c82b70902 0x129c00189d305be 0x2c12b855d08da 0x2b1424c86d28163) (w 0xe143bb821707f6 0x60402787730f0a 0x2aac05787810602 0x2964058818f031a))))) (q (q (q (q (w 0x281c279800b0ea6 0x11b4253800313a6 0x1492065c2570aba 0x1c2410c805d118a) (w 0x32c0fc8205013a 0xac013818109e6 0xca43a98781098a 0x2aac52c80af097e)) (q (w 0x11b42538257031a 0x26a013c0b1031e 0x2aec10b88f91496 0x3c40a5819f0af2) (w 0x1e0425f8331004e 0xac55584c5015e 0x2c40c7818d005e 0x2964253846d0aba))) (q (q (w 0x9e3c282570ea6 0x2c013873b01ed 0xcbc21684ae8017 0x168c25a877f0e3a) (w 0x3b43108b830062 0x228432288470472 0xac456286dd0da6 0x85c23680f1072e)) (q (w 0x1e0433c82570ea6 0x29642ee87770bb6 0x129c005810f0f0e 0x274c0688686804f) (w 0x55c0ad80510e3a 0x3c42ae836308de 0x95c3a9821708da 0x10f42ed87810cf2)))) (q (q (q (w 0x9c3b9804f0eea 0x1e1c52c85dd0eee 0x2e253800b021e 0xf3c158402787aa) (w 0x2a013c00b004e 0x231c369402f8b8a 0x11c56283fb0aee 0x157410b83130ee6)) (q (w 0x129c23680f109e6 0xbc3c082570ea6 0x2c2b980270f0a 0x15cc35185af01b2) (w 0xc600584a70aba 0x1dca023c5730015 0x11c189859907f6 0x157456586fd1012))) (q (q (w 0x129c23680f109e6 0xc43c38579005e 0x1dd2013c0270f0a 0x2c013802f879e) (w 0x7aa005c25104aa 0x22013c5dd0796 0x27143944031858a 0x1aa400a8784808f)) (q (w 0x1de412b87530f02 0x15744ff404f8016 0x13c3ba838907aa 0xdd4232404f9142) (w 0x5cc522877f0842 0x17431181b880a3 0xf3c01380510e12 0x29044b74051830e)))))))) (q (q (q (q (q (q (q (w 0x15c098409d82ba 0x274384816d0226 0x4ec16780b70df2 0x241407680510eee) (w 0x13c3b9855d0ae2 0x85c0c383cf04aa 0x1d4c3c086a90f0a 0x2c3bc88a104ae)) (q (w 0x4c402b8a8a80a3 0xb3c05b86f902da 0x61c3b989050276 0x15743a982170ef2) (w 0x7d42ee877704aa 0x1d4c3548785079e 0x15e00587791142 0x1c24482805d0261))) (q (q (w 0x7d42ee877700ae 0x1aa410b878500a2 0x1d4c1e788a1030e 0x2c3bc878104ae) (w 0x1463ba804f0ee6 0x941a686a91141 0x1de4027877300a2 0x95c3a987810016)) (q (w 0x61c438859e809f 0x1441f5849a80a3 0x2be5f5864280af 0x190435883fb1089) (w 0x1cfa058c643110a 0x1f0a065c22d04fe 0x13a020c0410a7e 0xf5c152404f84a2)))) (q (q (q (w 0x8f206cc319009e 0x95418081870162 0x15e424a87790a86 0x1dcc15c80d907f6) (w 0x235a078c00b0ef2 0xe6c34088a10d62 0x2b3c017846706fe 0xae407887870052)) (q (w 0x364027877307f6 0xa2078c00b0ef2 0x406027878707aa 0x145c0ca820f11bd) (w 0x1a2437e8b8904ea 0x10f41ea80570c4a 0x147c24481010af2 0x1de406c804f0952))) (q (q (w 0x6ea080c0f10016 0x15740808775078e 0x1d7a080c8a101e2 0x34435886f70fb2) (w 0x2d7c38e86410c8a 0xf540148787115e 0x150c29d88a1030e 0x36402780f10202)) (q (w 0x1d4a005c00b0ef2 0x542005c00b04ae 0x1e140278091075e 0x1e14048802f0016) (w 0x102005c04f0016 0x2a014c2b9030e 0x17c157400b84a2 0xe92017c11306d2))))) (q (q (q (q (w 0xa7a020c389078e 0x114a027c3ef0af6 0xf7460140918afe 0x14442e440d987ae) (w 0x4061c5856e81e3 0x28a087c1670769 0x23342cb41318a5e 0x3de00380f68277)) (q (w 0xc5a0a0c5cf0dc5 0x3c3b440098012 0x108c59984130297 0x4e009814a82a3) (w 0x2bfa0a5c4c708e1 0x144445d418f856a 0x52e15c814a8327 0xe7a004c00f0011))) (q (q (w 0x195c5b7400f89f6 0x68e2168012833f 0x1bdc09d41b98832 0x8f432086450d62) (w 0xc241a488948277 0x6ee2ca89d70b86 0x10d20e1c57911f1 0xc2422d846302de)) (q (w 0x107c3c541d78622 0x13d423487fe83b3 0x1e043bd877911d2 0x132c0c581e083bf) (w 0x18a41a641e18426 0x157c41341f5804a 0x2c258862e83ef 0x2c1ef41f98796)))) (q (q (q (w 0x8161b987da83ff 0xc02103c43b0be1 0xbc1de40cf819e 0x86618885b08427) (w 0x4761e980d30239 0x191a10fc28f0405 0x35c180423586ea 0x8de126830081af)) (q (w 0x642126c23904b1 0x8e40bc41918472 0x95611c827882f3 0xc0212cc23904ed) (w 0x8e406e426384e2 0x99e11c8b2481bb 0x1462138c2390d9d 0x8e43b242758472))) (q (q (w 0x8e611c87dc84ef 0x9e63d4800b0f41 0xbea10cc3cd0431 0x2ed214fc1b712b2) (w 0x195c02342a5819a 0x17343e585c8808f 0x34c37642a98ac2 0xb0e29d86e8856f)) (q (w 0xd32162c16515f1 0x211c08542cf804a 0x60c5cd410b90e2 0xc4421a845e8603) (w 0x3b41e143138612 0x334062830a862f 0xc2e1288774818b 0x19ca191c2171679)))))) (q (q (q (q (q (w 0x1d6c48743298302 0x1ed2196c3fb0bea 0x1c640be430b8616 0x5f60ad8a890d6a) (w 0x6142a083a30ced 0xcbe121823f0306 0x261c6838b0011 0x90a198c2690a51)) (q (w 0x18544388129003a 0x4a623b8760803b 0x28b21a3c7490e69 0x241d3434d8bb2) (w 0xf601e85fa8013 0x5021afc36d1121 0x158c37141418ab6 0xa042dd43858ba6))) (q (q (w 0x1bc06b81428717 0xa2413985a881af 0x7ec25142898016 0xf2c2d681f68727) (w 0xd7417a41f78abe 0x1e6c12343a3856a 0xe962a783b908b6 0x16021d4c1950ea9)) (q (w 0xd0636284d50682 0x7da1dacb1f059d 0x54a0fbc00b0622 0x3e41e143bf8c7a) (w 0xe0207cc56b0722 0x13d431f438185da 0x14ec09b8a34878f 0x252c44283a10a86)))) (q (q (q (w 0xe861ba8a22826f 0x1ed21eec42110e9 0xf9439243df9426 0xffe20e876c87d3) (w 0x15942c185d115c9 0x106603480148827 0xc36188830d06f5 0x97221ac34109dd)) (q (w 0x15ec1f9425d845a 0xcbc3b88b0e87e7 0x1504116822f030a 0xf2121c23f0486) (w 0x6617e82f50032 0x9e201ec9d10ee5 0x122400587e907f6 0x4e4366873084f3))) (q (q (w 0xcbe49987728273 0x2a0423780470db9 0x10c17c4047842e 0x876044821c88cb) (w 0x182209bc0bf026d 0x1d140e5446f82ce 0x11de0e4871288e3 0x124e3cb89d5111d)) (q (w 0x1a1224ac2510f51 0x7d60fa805d0d3a 0x1662031c0630251 0x39c50444998de6) (w 0x2dc12140e7879e 0x9fc10783428487 0x83e35a829b0542 0xf72253c08511a5))))) (q (q (q (q (w 0x4bc3a243dd8bbe 0xbc02f886302a6 0xda41568b3b009a 0x5042af83bb077a) (w 0x142c076816d079e 0x7ec1708b9e809b 0x1dc02f81550efe 0x50c32d81c70112)) (q (w 0x98c06780d70bda 0x1cec285804d049a 0x136076879302da 0x155408c812f08e1) (w 0xac4026886302a6 0x3a40b6873b01a2 0x91a067c08500be 0x3f410e870b00ee))) (q (q (w 0x5b43c9804d0342 0x1cec06785ed00be 0xac41ea878281af 0x17c067886b01ae) (w 0xb1c0a28014819f 0x1e2c1d6802f0cb6 0x3443c183d514da 0x5b439d87750562)) (q (w 0x8742f64015819e 0x196c03480cd00de 0x33c00a850b009a 0xc5a00ac16d0e76) (w 0x175c0ff404d8ac6 0x33e2b2821e819b 0x300206bc607059d 0x5b41b440e98016)))) (q (q (q (w 0x4be2b0819281fb 0x1aca0a2c0650549 0x14d4167416b82d6 0x6860058a6a8327) (w 0x8620fdcaf1059d 0x12dc26a41ff8ac6 0x87600589aa8433 0xaa210fc4b70d89)) (q (w 0x13f400742638016 0x7605e801c801f 0xba05ec57903d1 0x73c071402f82da) (w 0x73e2a383a481c7 0x4a204ec2150139 0x164c55041e984ae 0x94c234882f0462))) (q (q (w 0x1af433281b10252 0x1ab45dc87bb0d1a 0xb3c1bf8aed0d12 0x88409441b18572) (w 0x89611281288443 0x4a2034c0690251 0x184094406780ce 0x4a6127812880c3)) (q (w 0x6420d6c1af0359 0x6bc0bc4191835e 0x89e0d7822682f3 0x1aa118c1af0965) (w 0x6bc126406b835e 0x15625b8054835f 0x11fc24181db0321 0x93645081e903b7))))))) (q (q (q (q (q (q (w 0x2d42127c05916d9 0x6c431b87c3061e 0x6c60c382b906fe 0x2dea0b8c17112e9) (w 0x3fc54a828f05b6 0x173424b8ab684a7 0x98a10ec569043a 0x18da12bc2910a26)) (q (w 0x93c46f42638572 0x11940da424f9272 0xa96330862500b2 0x9b455780af0479) (w 0x26d41ae8339045a 0xae459782fd05f2 0x3042818739030e 0x1302057c0290176))) (q (q (w 0xafc17f833d095a 0x2c43588b490cea 0x6fc116823d0c82 0x5d2058c1870572) (w 0x186c32782d103da 0x93c28189b50002 0x1b0c39c865d0162 0xae40c382a505da)) (q (w 0x2ec06086250da6 0x654887df0052 0x1a04320875711f9 0x2abc3388ac30d62) (w 0x1ce432e82f10002 0x61c15280af0052 0x1f7c31286610572 0x1ac442f40019522)))) (q (q (q (w 0xe6c34286810c8a 0xe8c1ab826d155e 0xa9439c800105ea 0xae43ef8a910cc2) (w 0x98c01480c1030e 0x1efc55887a90003 0xc5a057c30b079a 0x22a40a9854f0c7a)) (q (w 0x2c60b080ed0ac6 0x2eda0bac3fb0b35 0x1a1444286450dea 0x8f62e8874083db) (w 0x6b2131c3cb0ad9 0x284c3bd426d810a 0x12d42e142a98eea 0xab62ad80ed0342))) (q (q (w 0xbdc36082b30651 0xafe02e88b51186 0x1ae357846f00d5 0x18c2170c3bf0775) (w 0x210454042f1935e 0x46460882aa85ef 0xbf60a78153022e 0x1662008c0110185)) (q (w 0xc643df40c38e96 0x18603089e485ff 0xc3e14085011309 0x1f04269818b08e5) (w 0x1044009418b89a6 0x89c29943298842 0x1b8a0bfc51d02fe 0x1c2b1812f0652))))) (q (q (q (q (w 0x75e1b681d6825f 0x89e1b984e50a65 0x9b2194c9550025 0x19c155426d8112) (w 0xa3c454406380c6 0x3fc01040678aca 0xe6400c4021851e 0x27c41dc43398176)) (q (w 0x171c2e4854f14e2 0x189c448433d8ac6 0x4a0d5c5d30356 0x7fc0eb816f0f1a) (w 0x4a0ebc5d9079a 0x7fe2ec834d0406 0x82101c08b0025 0x182400940218bd6))) (q (q (w 0x166a1a6c1670f6e 0xc141f9866f099a 0x202444380c2860b 0x4be2e9812e8187) (w 0x10c21b4c3730025 0x9b421743a385ae 0x19c16d81530aa2 0x594033c28f01fe)) (q (w 0xe960fe81ac85b7 0x3141d6c16d13bd 0xa3c10e87548773 0x236a10ec54f0aae) (w 0x202442389bb0db2 0x10460338784877f 0x15441d2c04b0749 0x108607581530942)))) (q (q (q (w 0x1054287804b0359 0x158c2a785570b9a 0x12c31e804c8097 0x1362e889948097) (w 0x1a540d9822b0751 0x101410c41b38306 0xaaa1d4c5990b2e 0x1645e6441580ca)) (q (w 0xc0e19683028863 0x3cc0b6804b02a5 0x45c20a80a28097 0x1fc1bb809f010a) (w 0x19fc0a985a9029e 0x10560b180eb069a 0x17221a6c0eb0699 0x87c5b944658f9e))) (q (q (w 0x34c15541bf837e 0x11ce0b68a8488e3 0x58c23982030141 0x2841b880128143) (w 0x1c22050c225150a 0x16d200ac785002a 0x89622482039292 0x11ce00384e9084d)) (q (w 0x11fe2a782730b4d 0x109a22bc00708ad 0x15d2139c00704e6 0x3fc1b8808b0166) (w 0x2aba07fc00702c6 0x10fc2248483841e 0x112c1078306892f 0xc5a1aec43906ba)))))) (q (q (q (q (q (w 0x7f431e8a990aae 0x3cc2b5828b02a6 0xbd421882fa83fb 0xeb408780c485eb) (w 0x50a18bc07706ee 0x1c7c2c7826f018a 0x11b42528ba903e6 0x2ea2062c00709c2)) (q (w 0x3426d80c515ae 0x6d40c08144818b 0xbbc01b8043055e 0xdf41cd82b3179a) (w 0xbd416683c301f2 0x3cc2b5843906ba 0x15140624043800e 0x43c21683b8818b))) (q (q (w 0x9cc3c980490026 0x12600380c501fe 0xb5c2fd822f047d 0x1744b782fb0576) (w 0x4a062c3650672 0x1e4c07f8273062e 0x1e4c07f81a3000e 0x1a545af821881f3)) (q (w 0x5060038140828b 0x1bc03a8bb105f9 0x7a43c141a3800e 0x58c05041b58252) (w 0x58e41187a88143 0xe241d78ab10eb1 0xacc29187cc84e7 0x1cbc13987a8855f)))) (q (q (q (w 0x61c2868ac284e7 0xbbe00380aa8577 0x9cc17784950079 0xfac2c883fb0806) (w 0x2a0427b826884e7 0x21c436b8b990a52 0xd8c3c7864f0ca6 0x1e0a134c15b042e)) (q (w 0x2ac4177c3890c3a 0x217dc3af0f52 0xa240d74001875e 0xc5e00380ed09ce) (w 0x55416f85150725 0x22418b86a70a16 0x1e4c07685ed038e 0x71e003846d0ace))) (q (q (w 0x27438980010f9a 0x11141f580b70732 0xff439782730fd2 0x1f8a18bc1b505f6) (w 0x2e6419843398bde 0x193c32988710dae 0x28340e54331842e 0x160c12b867f04de)) (q (w 0x10fc1984393800e 0xfac1c987eb092e 0x1fa43ca87df088a 0xff439783f907da) (w 0x17a21d6c7cd0fc6 0x2e7c0d381d10726 0x71c58682e500be 0xeb419c815d0e26))))) (q (q (q (q (w 0xa43e6816101da 0x11141f58363062e 0x1cbc13987e9036a 0x1c3f182fb07fa) (w 0x3e40d741a78fae 0x74604e8713038f 0x6d41cc82e58fd2 0xbec1fe872f04e6)) (q (w 0x5b40248782862f 0x103424b87d30e26 0x2474164864f0d36 0x6043f582b30066) (w 0x129454d84db1752 0xa43e6846d001a 0x1e543ef81b507d6 0x1cbc1cb82730fd2))) (q (q (w 0x69c18b82fb07fa 0xa44058400d8fae 0x11245c985a48067 0x1b440238473104a) (w 0x17a419184f50f06 0x1c4c2f680330fd6 0xe64000809d0f9a 0x1f7c22283eb016e)) (q (w 0xfe413987e90f2a 0x6d424483fd0e5e 0x1f8c1b182fb001a 0x9bc5064049800e) (w 0x160c05880331762 0x20941124033800e 0x1b7436880470c8a 0xcc3f5832309ea)))) (q (q (q (w 0xd8c02480290f9a 0x1fa43ca87df07d6 0xff439783f904e6 0x6d43f1848905f6) (w 0x13dc5404033801a 0x12632983310dae 0x9cc3f481d10369 0xe6401983fd0e5e)) (q (w 0x195c24141a785f6 0x1f4c45c86a505a2 0x3120e8c36500ba 0x19445578871116a) (w 0x74424b843f0c9e 0x1e543ef80f90e26 0x1fac00683fd0e5e 0xbec01487cd1536))) (q (q (w 0xfac01981b5034e 0x363c182730fd2 0x57438980f90f05 0x1cbc13987e9001a) (w 0x3601982fb07fa 0xce0b680ed0425 0x228a062c0e90019 0x341f580b71392)) (q (w 0x29bc54187aa81f3 0x9a20d3c8a307d6 0x10041f8815b113a 0x1e643f2873103a3) (w 0x7443f34213834e 0x2aa0e8c7330f3a 0x792112c00707d6 0xd6c223838b0b02))))))))) (q (q (q (q (q (q (q (q (w 0x193c024882510e2 0x56c150889d0c9a 0x1c8410b840107e2 0x1e8c3c487a712d2) (w 0x84c0a081d1044a 0x6d41f580f9034e 0x314006800b04e6 0x5b42c48a8a81f3)) (q (w 0x2dc073809d0e2a 0x1c5a0d3c399079e 0x157c073809d0066 0x50400383cf016e) (w 0xce0d3839907d6 0x3ec00c82d1155d 0x11244438825116a 0xc8c02386d10daa))) (q (q (w 0xe6405d83f906c6 0x36c00cc4f51522 0x3012019c68b0066 0x1cac39681410032) (w 0xe5c1f580330272 0x94401e401987fa 0x5043c34033872e 0xf61f5803304a2)) (q (w 0x191441282830481 0x225c54086dd0da2 0x11e10b89c506c2 0x11c15382a310f9) (w 0x18d41a181c10c92 0x32c0f086b7032e 0x85c27a818708d2 0x19144128202808f)))) (q (q (q (w 0x12436e86d1092e 0x11c27a83630646 0x6406d83ed07f2 0x3e43458a91007a) (w 0x3140068273036a 0xfac54188a28033 0x11e05587aa807b 0x147c5858251181d)) (q (w 0x11e0038047079e 0x272415980b70575 0xfac02388a30082 0x3140068273036a) (w 0x27400a40418032 0x2c2c12884ab120a 0xce01983cf07d6 0xe5c0198251065d))) (q (q (w 0x9cc00680190082 0xdcc246400d836a 0x98c2f081f70026 0x7dc1b440198796) (w 0x189c0e781a08067 0x1062eb80cd08b6 0x1b72023c00d0631 0x55c1aa8a811526)) (q (w 0x11a024c45f08b6 0xdd4009409d8f22 0x24140ef40c586de 0xc1928571049a) (w 0x1a84174824706aa 0x188422f845d0aa6 0x157c0058a0108a2 0x640b782510796))))) (q (q (q (q (w 0x15c412640cb87d6 0x1aa419280030fa2 0x154c35082e9048e 0x18843f3845f08ba) (w 0x2c2358a0108a2 0x640b783cb0abe 0x253c01e83eb0196 0x102001c047013a)) (q (w 0x7a200cc3cb0016 0x27c11340038006 0x5fc2c381cb0a3a 0xdcc1ee89f704ce) (w 0x2c131801309c2 0x1c01385dd0282 0x116c2b68032804f 0x661e585d70032))) (q (q (w 0xce00380ab0f3d 0x157c1288b390ee5 0x102461140338066 0x9c009894f06e6) (w 0xfac13185e103ee 0x122013c319079e 0x1774128878109ea 0x10240bd403d879e)) (q (w 0xc641f5803d129e 0x6427880e9004e 0xcc0f483eb0632 0xe00683eb0006) (w 0xe3c54785470f89 0x9bc30f81fc8033 0x155c12985e30b56 0x1c076861d0a9e)))) (q (q (q (w 0x4c1b98b290f06 0x1174350801917ae 0xf3422880ed08be 0x177c22f401982de) (w 0x1efc1f58018804f 0x4a019c00d0006 0x177c10281eb0dde 0x1060798782807b)) (q (w 0x1ea201ec3cd0079 0x11e05b80bf078a 0x29fa024c13f0f05 0x194c19886d709f6) (w 0x1c4c094878f113a 0x5a422e835517ae 0x2a3c3c183cd0f2a 0xf343f187830ad6))) (q (q (w 0x8e406e82f2813b 0xe3c5478b450ace 0x56422e871317ae 0x1041dd809d02ae) (w 0xbec1cb83f5080e 0xfac2c8803d008e 0x1efc1e680330e5e 0xbea020c00d0006)) (q (w 0x1cbc02087e90812 0xe12020c0030066 0x10240b14047800e 0x1043f580470fd2) (w 0xc3df80330e5e 0x1e9a001c3eb001a 0xa7a006c7e507f6 0x4a019c9290cca)))))) (q (q (q (q (q (w 0x1a9a020c429082e 0x195c1ae40479366 0x232c47886f706ae 0x2a6204ec57912f6) (w 0x18f43008557074a 0x32e00381ca8157 0x9ba06ec00711ed 0x1c3d240e7800e)) (q (w 0x4e60038ab481f3 0xa1209fc0070401 0x1c5e94163800e 0x69e00385a882ff) (w 0x17b20dac00706b1 0x1c0f341c1800e 0x73e00384268397 0x1b920e8c0071761))) (q (q (w 0x1c12f41df800e 0x796003828c83c3 0xba04fc007013d 0x1c144402f800e) (w 0x7ae00382dc83cf 0xbf20fec0070cd5 0x1c11e4201800e 0x1e00384148407)) (q (w 0x96c00f832100d9 0x184c14d812b025a 0x252c10d820d0c9e 0x24342ff81371282) (w 0x7e3f487df0fc6 0xebc55883890d7d 0x2ac0a9406d81da 0xc01d85b28157)))) (q (q (q (w 0x1f8c1b1872f02b6 0x6bc2d9403b8f7e 0x5a413280aa8257 0x2c642b580f3151e) (w 0x16cc55b863d079a 0xb2a096c12b0076 0x1f3443884e70062 0x564150889d0c9e)) (q (w 0x3dc1d085530e26 0x1f8c10b8bf9168a 0x3cc54785590026 0x1ea405f856b079a) (w 0x55c3c640f7968e 0x2fc07b85e3003e 0xc2d78b470f52 0x3cc54785590026))) (q (q (w 0x208200fc56b079a 0x7c3f5812f043a 0x16cc09580f3025a 0x7e01d83cd0e5e) (w 0x177c01e835f17f1 0xd7201dc3cd003e 0x244227867d0c9e 0x2fc0ad857f0216)) (q (w 0x1e543ef87eb0252 0x2bbc353403d8f52 0x264051863d064e 0x1e0c026803c81ef) (w 0x1243df8003003e 0xb9c3f4401f8e5e 0x1243d4801f007b 0xee01d801f8e5e))))) (q (q (q (q (w 0xf200fcb47003d 0x1e0c00f87a90076 0x18f4431401f8e5e 0x3b41c881170786) (w 0x19bc1c180428077 0x1ea41c084390e26 0x19f422683a3159a 0x1f7c3ca80030792)) (q (w 0x195c3c18363003e 0x1b4c42386dd0c5a 0x1b6c42686d5116a 0x9f4055403d8646) (w 0x1e0c368803d05e2 0x58407685b30646 0x1f8c3eb801f0fd6 0x51c09f403d8f7e))) (q (q (w 0x18407b8099161a 0x1c4c0d182210696 0x74401d8063053a 0x58405880ed04fa) (w 0x158c3f1801f0006 0x6ba01dc7bf007a 0xec00f80b1051e 0x20ec33e403b807a)) (q (w 0x1edc353403d96d2 0xef41c8802e8093 0x1c4c0e3801e805f 0xe02026c0030392) (w 0x1dc431981b700b2 0x9f413f82950366 0x22d418780430b72 0x18b4322882510aa)))) (q (q (q (w 0x1bdc37586f10cae 0xf43c180bb0182 0x15e42fa809d12f6 0x724389804d0fd2) (w 0xc1e487a90b66 0x1fac00f87df0f2a 0x15ac017403d8fae 0x3b42fa8783016e)) (q (w 0x72402687130fd2 0xf42d982ef0f52 0x12a01ec01f0006 0x72438981af051e) (w 0x16cc01e801f0006 0x2c3201dc7bf0076 0x3b45ea811314c2 0x7c0b783cd0032))) (q (q (w 0x18f43d78062807b 0x5bc0768451007a 0x9a01ec03b003e 0x178c2314027884a) (w 0x11442118425048e 0x2a3c00f816f0032 0xf343c180f30ad6 0xb6c0d7404b8076)) (q (w 0xf400f803b0096 0xa6407f89788097 0x3b4170827d035e 0x25ec37b865717aa) (w 0x107c0eb87eb0006 0x9c3f4803d0032 0xec1e6816f0096 0x11fc0d34027803e))))))) (q (q (q (q (q (q (w 0x115c0dc82df0786 0xca01dc56708e6 0x2b34505869f09e6 0x85c1b1805d02ba) (w 0x10b4147834c807b 0x11cc01d81e70bd2 0xf4389801f0f06 0xebc05787cd08da)) (q (w 0x9c2b387bf0fc6 0x10a01dc0ed0006 0x195c3168855116a 0x167437b86f1087e) (w 0x843f5857912f6 0x1fa42fa80bb0f06 0x7c3ef87950076 0x1c4c1e487a906c6))) (q (q (w 0x2bc3e6846d007a 0x159c3df87e3075e 0x3e2010c003004e 0x7c01380ed01fa) (w 0x843df800308ee 0x3b402440218b66 0x2ea415982e48077 0x16cc01387cd09b6)) (q (w 0x1efc00f85910042 0x1efc00085b2807b 0x29bc3d4803d0003 0xd5417a403d803e) (w 0x137c1e18537059a 0x1a9c0d383db071e 0x2932021c2090fbe 0x10e104804309ba)))) (q (q (q (w 0xddc29b8223039d 0xc0c13e803b09ba 0x16bc33e85e50086 0xf8405d80ed0ace) (w 0x1e0c196869b0cc2 0x1efc2fa81c90e26 0x7c03687a90006 0xee01384a50fd2)) (q (w 0x1fac003c28f000d 0x1f3438987830076 0x1b43d480010392 0x9c00f8003007a) (w 0x601085b30f7e 0x6422882df17a9 0x60008027003e 0x189417688090609))) (q (q (w 0x8a40db82d705a2 0x7a40004019842e 0x860ad8090803f 0x19f432c8381138d) (w 0x21341e383a3089a 0x1b6c4238887116a 0xc8c36986d10daa 0x228c07484f106c6)) (q (w 0xf3c2af817701b6 0x91a013c3191522 0x5a422884630f1a 0xf3c00585dd0077) (w 0x18645bc403d83ee 0x25cc53f84cf02be 0x1bcc32b86d70f1e 0x2cc4173897b0dee))))) (q (q (q (q (w 0x5dc451803d129e 0x36c10b844509ea 0x7c01380e909e2 0x434580030002) (w 0x160c2e782ac804f 0x2dc017403d879e 0x1044384871d0bea 0x84076870700ce)) (q (w 0x208c45183630392 0x2c2af83cf007a 0x40c0fc40218632 0x1ee201ec5d70e8e) (w 0x15dc0dd81a102de 0x2dc432788090b32 0x9f40d5894f007a 0x2c01085d7067a))) (q (q (w 0x9c34583cf0abe 0x7e00f80010006 0x2dc36f802f0e11 0x303c01480218392) (w 0x147c1e7855f0ee6 0x9e0bb80ed03d2 0x1e143b980210be9 0xf3c2af80271616)) (q (w 0x9440bb80ed03d2 0x2c2f0803a8043 0x8418c8621079e 0x9e27c82968043) (w 0xc0008021003d 0x92413681528003 0x7e08c80ca8007 0x121423e802b04e9)))) (q (q (q (w 0x3241558277058e 0xae1e982928043 0xbe03f84eb0669 0xac01082e30d4d) (w 0x7a010c41f08da 0x3943cb814f010e 0xdc404580b313da 0x6d441b401f8a12)) (q (w 0x16340ee82588077 0xf6365819d012e 0x7fa021c28b144d 0x17642b2828f058a) (w 0x12e07a82aa8093 0x302a026c42b03d5 0x232030c153069e 0x18e2b08bbd0a9a))) (q (q (w 0x19e47d83c10421 0x1b61fd88dd0fd5 0x1a642cb831b0289 0x121a03fc6eb0c76) (w 0x19542824087979a 0x16d2046c363089a 0x1c6c24940919166 0x3f425340978a16)) (q (w 0x4a204cc153029e 0x27621e815b0bde 0x2c840ae81a70e25 0x10f421584570672) (w 0x3ac0c487d70bd2 0x1ed43f187eb02c2 0x2dc2055c0d1088a 0x2032057c5791372)))))) (q (q (q (q (q (w 0x2bc13f8617001e 0x19c3d8804f09fa 0x3e10b83630af2 0x3c3f480ab0e49) (w 0x1cbc0948217050e 0x1f7c3ca87e3013a 0x1ed43c187eb087a 0x2d04544400f8002)) (q (w 0x31c238404f887a 0x1741b28a0280cf 0x34c4478796813b 0x1cf2055c167018e) (w 0x2e742fc8185136a 0x6642a1838701c2 0x6f41ef87ef015f 0x56c21e87df1006))) (q (q (w 0x1ed42d9804f04fe 0xc1a058c7eb0002 0x83c3558813040e 0x31e0ad864d0d32) (w 0x3263e9884f0939 0xb5411f80b901c1 0x21c446783b30a7a 0x1b2432784d703e2)) (q (w 0x81c2e5861102fa 0x10f4355860d1026 0x31c412880302b6 0x29e0538b7c8173) (w 0x24e41be8a3b0f99 0xb5402c803f0762 0x18b400b81a5014e 0x2ac40186b50c8a)))) (q (q (q (w 0x2a2413e86090dfe 0x1a9432b878301d6 0x147c06380b10172 0x59c3ca87df001e) (w 0x1ea42d980c90e26 0x56c37387e91256 0x43da87eb087a 0x29e0d48b9e802f)) (q (w 0x743a4824f0f99 0x92c08a8121032a 0xe3411980b50756 0x5c05382ab014a) (w 0x1ea405586090dfe 0x15a449586e70fd2 0x9fc316869b0fae 0x2a2413e806102b6))) (q (q (w 0x2c405c86a50cae 0x1f7c007851f018e 0x59c3c180eb0f2a 0x10f42d980c90e26) (w 0x5e00087eb0f6a 0x3bc3a484910555 0x17c26d8ba908da 0x18400b841900ca)) (q (w 0x1a9432b8a8904fa 0x32438981670172 0x31c05887d70ad2 0x1b9c3d487e901d6) (w 0x1f7c3ca815b1256 0x1ed43c187eb087a 0x16cc007851f0002 0x1844e083b0802f))))) (q (q (q (q (w 0x764128803059a 0x72a02fc06504d5 0x7c35340a58856 0x10cc020401f950a) (w 0x7c11182750157 0x2943f487f504fa 0x29c155806f033a 0x3c06880f500be)) (q (w 0x7441287130e5e 0x324383878301d6 0x1fac21e80170b66 0x7600087b5088a) (w 0x9e416a8b510be9 0x1c94167806d01ae 0x1fac00087b50f52 0x88c5428046803f))) (q (q (w 0x11e068819d04ea 0x1e5c0b18061014d 0xfac023806f00ea 0x17c37587e912f6) (w 0x34407a801d014a 0x1c4c397800f003e 0x10f42d980c90e0e 0x3ac00b80010f6a)) (q (w 0x25c200ec7830fd6 0x10ac0e0401f8516 0x1114055804680c3 0x21408c8860808f) (w 0x1d43cb81630196 0x7c030804700de 0x1ea406880f500be 0x743eb82d301ae)))) (q (q (q (w 0x324389870701d6 0x1ed43c187eb087a 0x1cbc2d9800f0002 0x57404e400f802e) (w 0x1a9c130888a802f 0x180c2a58a2d0196 0x160c41b81df0272 0x762e88a1d0dc2)) (q (w 0x2b34516819f0d49 0x174400e83eb0dfe 0x1860408750803f 0x1a9c04481230195) (w 0x59c2378153029e 0x22c111806080db 0x1bfc0b381fd06e2 0x1b8400f801d0e26))) (q (q (w 0x2b1200ec7a90ba2 0x192c36b87e9153a 0xd8c3c782170ca6 0x4c4496401f82b6) (w 0x1b406e807306ee 0x59c0a9808903ca 0x186032828f01d6 0x28c067852d125d)) (q (w 0x7141118071024a 0x1594002806500c2 0xa3c0758167029e 0x14c0bc81e2800b) (w 0x1a9c001807909ca 0x48454a80cb013e 0x141558233023e 0x54c0a78089010a)))))))) (q (q (q (q (q (q (w 0x72438981670c12 0x743f482550806 0x56c093801f0fc6 0x4a41da80eb051e) (w 0x43da800f0f06 0x100c161884a8007 0xb04157400582b6 0x34402086a70756)) (q (w 0x39c386401d8476 0x3ac25082570726 0x160c215844502c2 0x3c392812b01a2) (w 0x7e001872f0002 0x194c36b828f08c9 0xf62020c2170f1e 0x264279854f003a))) (q (q (w 0x3ac30485c90b8e 0x55c0ae8713051e 0x17ac09585650082 0xd8c2d9801f0fd2) (w 0x1114000800f0fc6 0x28200ec0030e5e 0x1bc023401f80d2 0x574389815700ca)) (q (w 0xc397801d009a 0x10ac01d4041801e 0x182c04180948077 0x85424e865302a6) (w 0x11a026c05d06ca 0x1c4c1a6805f00ee 0xa3c07580f5009a 0x743c1803b02c2)))) (q (q (q (w 0x16cc00780030e5e 0x72400387128077 0x1ea416783fb0b66 0x43da800f0076) (w 0x1e0c00e80030e5e 0x43c020804a800f 0xa3c1a6837700ee 0xc3978783001e)) (q (w 0x1c0ae8713003a 0x23f40c381ec8077 0x6b424f87cd0083 0x8cc09e8a950656) (w 0xfec089805f022e 0xec3d483d906fe 0x1fa408789e3161a 0x7c101807706ee))) (q (q (w 0xa3c07587b7069a 0x1c0ab815d0e26 0xc397801d0f06 0x43da800f088a) (w 0x1f401782008007 0x13641f3897c800f 0x5a41e985d9145e 0x6744be845c801f)) (q (w 0x5bc1e9811d005a 0x76068833f083e 0x1a9a00fc11b027d 0x53c1f18b2300d6) (w 0x18c049402d8226 0x5a43df403b808a 0x7c35340458006 0x119c15981da803f))))) (q (q (q (q (w 0x1f345748b37056e 0x1b540288887116a 0xd5454086d30da2 0x1f5c11884f508ba) (w 0xf4c2d987b504e2 0x402280030f7e 0x11e3f187a90fd6 0xf4c02385e308bd)) (q (w 0x1ea402280030f7e 0x9f432b8b70808f 0x178c4bd8a330dee 0xfac207841d0fd2) (w 0xc3df83d3008e 0x1ea43f580450b66 0x11e09580eb0fc6 0x214333830d1051))) (q (q (w 0x24c1f18bd68097 0x1174105804b00ce 0x5a40a7815307a6 0x162c016404b81d6) (w 0x106c1ca8ba300ce 0x54c031804b081e 0x5a4075828f0842 0x15941e985b30002)) (q (w 0x4ac00187bf008e 0x84250402d8f52 0x1aa43e681d90202 0x3441ff88190fd2) (w 0x11c016816f083e 0xc3df87a907a6 0x863f1812b0b66 0x148419d83f30bed)))) (q (q (q (w 0x194c37986810e02 0x11b45e58032805b 0xd9c33187d70ad2 0x11e36b821700ba) (w 0x43400f837508c1 0xb4023871302d6 0x85c35482870f9a 0x1f7c3ca80eb0bc6)) (q (w 0x1cbc0b780250256 0x1f8c16787eb076a 0x43da80210b66 0x1d32025c0030f7e) (w 0x195c3898b7104fa 0x25ec01686f7008e 0x5440a583370f9a 0x1f7c3ca804b07d6))) (q (q (w 0xb3c3f583b50e5e 0xc3df85b30fc6 0x8407580010f6a 0x2f5c231404b8256) (w 0xb402387130ed6 0x85c35482870f9a 0x1cbc0b7804b0bc6 0x1f7c3ca87eb076a)) (q (w 0x1f8c09580030f7e 0x8416780250b66 0x912012c0010f6a 0x11e1478b4b01e2) (w 0xacc0db862b12d9 0x1742a8847d032a 0xacc45a896c8097 0x1a9c540802f0daa)))))) (q (q (q (q (q (w 0x12c4968ba309e6 0x1c4c023836708b2 0x17f40a982170aca 0x28a017c46d051e) (w 0x17c0d1809703a6 0x45c2fe802f17ae 0x3ac147816f029e 0x1154078402f821a)) (q (w 0x10843f1802f02a2 0x8fa017c16f051e 0x2dc11584f305ee 0x10bc0898a950946) (w 0x54c2b2803b1816 0x126201dc0eb051e 0x14441f585770066 0xd9c01d820b1746))) (q (q (w 0xbc04c871300ba 0x54c236806302fe 0x1594075828f0842 0x1aa43e6821702de) (w 0x1efc01283b50e5e 0xb3c3f1812b0006 0x16cc00087b50042 0xf4c1da87a88043)) (q (w 0xc3df80010f6a 0xfdc2058434804b 0x230c187897b0602 0x1944412880900ae) (w 0xccc0e1864d0c9e 0x1fa42bc821502b2 0x1e541da87a907ca 0x147c00187bf0fbe)))) (q (q (q (w 0x9400087b50042 0x1cbc3f587d7008a 0xbe38985b300ba 0xce01083791441) (w 0xbc1bc80251441 0x1cbc00187bf0042 0xd4c27989848077 0x1bac175827d104a)) (q (w 0x25ec1ca874d0116 0x3ac01d83eb081e 0xed43d483e50fd2 0x1fac02280010f6a) (w 0x8401783790e5e 0xbe00187bf0256 0x73410c828100a9 0x4d40c0819116ce))) (q (q (w 0xfac1fb840b056e 0x202402b897b0f9a 0x13143d4882510e2 0x70c1da864d0c9e) (w 0x1c4c10a81590666 0x8428f85b30f2a 0x9c43f48579004a 0x1fac00087b50006)) (q (w 0xec01280328077 0xc3df872f005e 0x2f412e866c804b 0x20944c281cd022a) (w 0x9f40b1814d0cae 0x1d3404586f70dd6 0xfac207897b066e 0xed43d480eb004a))))) (q (q (q (w 0x1fa42bc803b02e6 0x1fac017848904e2 0xc3df80010f6a 0x1cbc010851f0256) (w 0x2dc0158008804b 0x6140cc81970cee 0x1f3436081b70306 0x21c402888c314ee)) (q (w 0x1ea4327865107a6 0x1f7c3ca83b50542 0xc3df80010f6a 0x16cc10a805d0042) (w 0x26397802502b2 0x244c11581951789 0x1892015c72303ea 0x92017cb2f00a2))) (q (q (w 0x8400187bf001e 0xce20e8724801f 0x3c3d480bf0055 0x241f580330fd2) (w 0x1efc00087b5042a 0x94397812b0006 0x2b62004c5b30fae 0x122a007c5d907a6)) (q (w 0x244c2a086b901be 0x2fc20487230216 0x24389800f0f52 0x1efc3da87d705a6) (w 0x104c3f4872f0006 0x40958021004a 0x1efc010812b0d26 0x4c0250006))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1761333),(1,16643792949),(2,4612122919274128392221),(3,39216871092210743475424554083738165398),(4,16644276277),(5,2040039),(6,9298239993615932465245),(8,32704756627650309637746895390978331651621307596804),(9,14631420108),(10,990891984116744208),(11,3800466180030907883537),(12,1393950400152372483056839005631707121795112968),(13,119997989111270446650196038),(14,9150670551779487490181),(15,74961518311353124996169876),(16,16644964405),(17,202326246514785),(19,1148554810352140388),(20,454910295165706260),(22,1049811541320970221055856197698),(23,544758907138594379033961897992),(24,1031444175261311109),(30,76170407268980614887538741),(32,37782658519637951504621609),(33,932345739924996246),(36,1148550411231617181),(39,4685936918815998197789),(43,126038486647600380874498089),(47,136349240926345),(63,560806112347872026632378566714546637357097),(67,17614360260147482707596728632954994694),(70,37783101291041914310328407),(72,38387896273766103323918406),(77,1157563659410702432),(79,132503634845841),(86,4612194984565083340841),(87,17614360247765965624503307376584294423),(89,72845455256526777952116878),(94,1720550988039823407),(97,8458787420273293945162601039888454),(98,123709689569425),(99,1020100979677072751616640491549),(102,1148554810285105371),(106,2039915),(107,572010484829167686),(108,1153058408905679008),(113,2211045120312826832450082897870897),(116,2039910),(119,9076883578784258318534),(125,115465624213973144219402310),(126,972863841242325125),(130,563012082607071261),(149,16644489269),(153,3948067158065498464297),(157,4612172462716038299684),(160,140204713124060),(164,2576175538225075449395465035399212),(168,123709890871453),(170,8043636202331213807758),(177,12819292332),(184,72846082459334432886194312),(186,1711436585126076501),(189,16711385116),(191,6752292051881597051030),(196,572019281996030039),(197,4612235513113841410093),(199,21103644603738431296469023098658996268),(200,774709854475821097),(201,549486988999696413),(205,446468079699696563647250194224706793029698),(209,9408560139853980901517),(211,824253300346110097),(216,3800484190580992548905),(222,1860043277261791270),(223,7707625168251068809559891589480507),(228,53332488298513),(240,12819341489),(244,2039848),(247,59485508672314747789346716269643661378),(249,8892375605650314944687),(253,1878068120661958733),(261,68010194893606654997430422),(264,13577366650331427348521),(268,33853944789819433645621292),(271,277331515718263861816842534956),(282,8302016734450324480084),(283,1499188),(289,59489200162473197799557027570550931497),(315,623994324093756107127457480757),(317,8301953676907440742550),(323,572019280922140720),(331,16711975012),(338,1873534831133229063),(340,12618608891991587274774),(341,9798992004),(344,139102583947446),(347,1031445275444158597),(350,4686036006804967112745),(351,573098648869866809690250274831898115383313),(359,8322211925),(371,68725181423645),(378,6652892820490043647825519931891730),(383,1835104),(384,10920963413135516311560),(389,1753174),(391,1720444885033345071),(393,633901470742758149637293736092),(394,9445872508950864920789),(397,114860939934234693262360653),(398,1711436586065436741),(399,4169459609947844452384),(404,77380144799409572608049312),(406,126039077015468333349904437),(409,175924612145169),(415,123709353918621),(416,4259615214973147842881896816383645245340237868),(418,572019281996005463),(419,8043739797770785562756),(437,279808000370424893023302664236),(462,59485244978705468047377955252112670764),(463,309519165997544756919495245870),(468,7707625171273826125494076911763500),(474,47834460495901),(479,126038966321514534566322261),(480,3121521),(499,9445746396066469290144),(500,9335169526510873395360),(528,77077876473520370654380073),(535,113260906021007),(565,9408960997608910422173),(570,8117346605888185802900),(573,9335174029560744943764),(579,3800443658184346435652),(583,973058653721318497156032217154),(589,15385147562958699012137),(590,175928370339857),(606,25502392427),(620,77380144799408472895103136),(625,8560329707622524969126),(630,1148557009912471759),(632,17047691390),(636,1148554810352247000),(642,34155954870293305429254226),(645,14765236371),(651,945824577910313307724025806892),(720,15680304481935450497072),(729,2031656),(761,1787965337157812228),(762,563000536660877332),(770,508966136889983024),(785,1337624619230076969),(790,3547433),(795,1878056574514536489),(802,3547445),(811,3547457),(823,14610298737421724516418),(829,1022569605499695503645247447046),(831,1148520720055378070),(837,16712073328),(839,3514711),(843,1035890043883544624),(851,136354073264332),(852,563012082606710825),(861,1724939137335443543),(862,3481959),(867,210015244607582),(875,3481969),(879,819740899793084437),(880,1148557009375371469),(899,10804756496),(923,6493974569610130817105),(935,21103644623539124252712787714802597892),(942,1477236209624916038),(945,74357719601440902302318798),(947,1878047778421514260),(965,990910679572783251),(967,175929444081696),(971,136349240836228),(987,120409275211926),(1015,1540287703718486098),(1016,12618036870511105556559),(1018,1720444885033271358),(1025,3383639),(1027,3800452665382459850760),(1028,3416445),(1029,563012082338471968),(1042,3383679),(1066,3449173),(1069,3137857),(1080,3416373),(1091,3383655),(1096,140752589619408),(1104,2039860),(1105,16711843924),(1109,176480005865564),(1110,4612235508163019161636),(1114,3449161),(1125,4612235510914415722528),(1127,12618144956902162448454),(1138,4612172460519632535584),(1143,139104932864157),(1148,563017030878756896),(1187,1153045214161797201),(1191,16913473660),(1205,1080981565830127687),(1213,208915733127260),(1218,1720444885033402430),(1222,208915598639163),(1225,1612345298024325127),(1231,63473212927221098099327446318045315116),(1249,8412688192243149996164),(1291,140204713124030),(1341,1153061706366836926),(1352,67),(1375,262470492037476332790842802182),(1398,1540287703248683030),(1407,2576128491667288936085707345477676),(1414,136349979156614),(1417,140204713124078),(1427,119687567288493311217205314),(1431,10920927384338698674184),(1434,3800484193329906098217),(1439,15237582618667923464254),(1452,4686036005155699957847),(1455,1387164214124494889),(1461,1540300898462031959),(1464,175929444253737),(1471,8449599696438547423365),(1472,972863841108107399),(1484,1387137825308483604),(1486,12645591728132),(1503,10805313564),(1514,1117016417478754461),(1536,16711991398),(1537,1153058408905703584),(1541,117661570228367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2601304 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xb0400f836d08b9 0x34401787cd01d6 0x5bc1e9841f067e 0x242d9821500ba) (w 0x4ac00187bf0042 0x6fc05e83a8801f 0x195c40481fb104a 0x19a4330865f077e)) (q (w 0xacc29882f908f2 0x4440a1803503a6 0x2c34155807b031a 0x147c0aa808f06a2) (w 0xc442bc805d05a6 0x714285836d066e 0x10c0bf84df039a 0x6c43e6816f01d6))) (q (q (w 0xc3df80210012 0x3c3d482cf0256 0x1ed43f585b30fae 0x165a00fc7950002) (w 0x20240fd8b6b043e 0xa64326864f1006 0x5fc0e6801f04fa 0x5bc28f83370086)) (q (w 0x15e43ca81b1042a 0x2400087b5059e 0x3ac00187bf0042 0x16cc3eb800f0f52) (w 0x1d9a00fc12b0fd6 0x198432f80370cf6 0xacc01882f90f2e 0x1a9c1b984dd000e)))) (q (q (q (w 0xdfc169816f0f6e 0x1efc01080010f6a 0x142c09580eb0006 0xd042cb40078012) (w 0x20240fd8b6b061e 0x193c4018825167e 0x58c14c81cd0c9a 0x96167857904fa)) (q (w 0x5bc003801f0415 0x9407587cd00ba 0x147c00482150362 0xc3df812b0042) (w 0x1e543ef80010f6a 0x1f5c2d9800f0f52 0x1d3c0db40078fd6 0x195c31681cd0532))) (q (q (w 0x1bdc05d80c102fe 0x2f544bd85f50086 0xb3c075800707d6 0x17410a800f0f52) (w 0x43da87df0f2a 0xc3df800902de 0x16cc3eb87eb0256 0x1d41118170800f)) (q (w 0x3ac28581a700be 0x1c4c007c12b0012 0x8400187bf000e 0x22c05981a6803f) (w 0x7c012cbd501d6 0x5bc003871306f2 0xc3df80210012 0xdb41a340078256))))) (q (q (q (q (w 0x34400e845d007a 0x5bc1f483d3067e 0xc3df80210012 0x7840a1401d8002) (w 0x434298827b03aa 0x5bc25280ef09be 0x4ac07585690012 0xc3df836d0612)) (q (w 0x7e00380210a12 0xae59782b90c45 0x5fc1b6801f08b9 0x84252846d03e6) (w 0x1efc004816f000e 0x7e09580eb0006 0xbe14c885b1309 0x54c605842f09c5))) (q (q (w 0x1d8c279802f04fa 0x1f34252846d003e 0x15a400e87a90056 0x3ac10a805d000e) (w 0x5bc1f487e90e26 0x16cc01080090002 0x4ac3f580030f7e 0xe6c13f818e803b)) (q (w 0x73405e82990a2e 0x5fc32b882510aa 0x1bdc37586f106fe 0x25ec3d483370086) (w 0x741f5841f17aa 0x1e54389821501d6 0x1ed428f85b30fbe 0x5bc1f487e90af2)))) (q (q (q (w 0x8400487eb0002 0x122409580030f7e 0x1efc0078007800e 0xde401280210006) (w 0x84004816f000e 0x12409580030f7e 0x1efc09580210012 0x100c46540038006)) (q (w 0x2c0c48c00800f 0x1a2c000830b0006 0xbfc00184f10006 0x13cc18f81e88013) (w 0x2450b8b1304fa 0x1c740ad87810006 0x2617f800304a2 0xa007c0010615))) (q (q (w 0xdac293401d83d2 0x133c26680e30dae 0x1c472869f0afa 0x10ec0ad810508a6) (w 0xd8c201808d086e 0x1df43c0877b0f0a 0xc005876f001e 0x5ec00182510012)) (q (w 0x117a003c2ff0006 0xf5c20e847b0212 0xc4a782b10bba 0x64c3b940098002) (w 0x8d41bd400f8af2 0x334448831301b2 0x1eb40b483d70bae 0x1dea007c00f076a)))))) (q (q (q (q (q (w 0x2bfc07d401f8016 0x133c2668887104a 0x85c3c788f90c9a 0xaf4140827f0af2) (w 0x960628c028043 0x26c0b483d107ce 0x111401081590e12 0x90a010c5911522)) (q (w 0x19441b382bf0422 0x2024438864d110e 0xae32986d70c9e 0x962eb81730049) (w 0x94384802b0665 0x843c38779019a 0x2a441e8801f05a6 0x2c10b86970d52))) (q (q (w 0x242c881e9001e 0x418580070006 0x1c1288002800f 0x94438e80030d16) (w 0x168401640078006 0x9fc1438441073e 0x85c1a282bd0502 0x3e07480028013)) (q (w 0x50400fc4f10005 0x1c215800f0312 0x417f80030616 0xb3c4518003129e) (w 0x1a2c00080030616 0x23bc4a740218006 0x8600380030042 0x8e25e83c10045)))) (q (q (q (w 0x6a012c3d50005 0x194400dcb27116a 0xae1b1878f1016 0xb633080c30cbd) (w 0xb40cd84cd0159 0xb4c1b1802b0892 0x133400d402b8d52 0x85c5b886050ca2)) (q (w 0xaa00dc3630d52 0xb4c00d827d0ab6 0x1c2200dc18909e2 0xadc12882ab1702) (w 0x5c04683eb0f16 0x1aa454882970036 0x9401180e901a2 0x7400180210616))) (q (q (w 0x1c1cb800105fe 0x64200dc0030d16 0x117c2b8848108ea 0x107c1d3855316fe) (w 0x5bc14b827707a2 0x74354841f01a2 0x6c00180210b22 0x1a2c001401b800e)) (q (w 0xa3c210401b8036 0x133c29c839c804b 0x1af40ba8599131a 0xad4344868d1012) (w 0x141421b8363090e 0x228a015c3fb06fe 0x62016c0030036 0x10dc0438039007e))))) (q (q (q (q (w 0x14143f88aed0176 0xdfc1fd802b0bea 0xc2c5488363005a 0x3c01080230002) (w 0x1e0200cc2ff003a 0x1f9c388816d004a 0x1c4b580d70392 0x34001800b0faa)) (q (w 0x1ef400087b30f4e 0x6400d80210b22 0x1a5c004400d803a 0x6c00788a3042e) (w 0xc005801d0042 0x26000830b1522 0x170c5b885771155 0x54453d834904fa))) (q (q (w 0xf5c235846307d6 0x13c42ad85d702ca 0x3400380030012 0xc3458021003a) (w 0x13641f38328800f 0x1aec363400987a2 0x862006c4b90976 0x2f43fa830104fe)) (q (w 0x20243818597063a 0x1a2434786570c5a 0xb4c40383b70d22 0xb6404840198af2) (w 0x267a00dc44309fe 0x134431d83ef104a 0x2a4409d8b5f115a 0x15e4000830b087a)))) (q (q (q (w 0x126c3444021830e 0x150c11688cf0292 0x2a44234818b0042 0x14042bc80010616) (w 0x2a45cc402189fe 0x6fc10f85f300fe 0x165c18d83ef0cde 0x191440486990b32)) (q (w 0x16c34886891006 0x147c00c83b700b2 0x15e421e8a91000e 0x2d6401084ff0a02) (w 0x66000830b05a6 0x614307848f1159 0x8e5488b9d01c2 0x1a6403f831b037d))) (q (q (w 0x8c0cc81bd0dd6 0x147c5b588cf070e 0x15e421e8a91000e 0x2d6401084ff0a02) (w 0x64000830b05a6 0x1c0c13f87f48043 0x84401868f00fe 0x15e421e80070a3e)) (q (w 0x41858b590a02 0x1e1421580148043 0xaa405788ce802b 0x31c13f8803037a) (w 0x5438e815b009e 0xb4c54880030016 0xc2c21e800d002e 0x2e00182510002))))))) (q (q (q (q (q (w 0xc6c4c983ef157d 0x202435e869912f6 0x233c344868d1006 0x15042a1822f09fe) (w 0x15e400c802116b2 0x3c169800d0016 0xc2c21e801d1522 0x13c400188a30002)) (q (w 0x13b4009400b8006 0x362ea86e1062a 0x2c00183d5004d 0x10ec0f74013800e) (w 0x3f44e14015886e 0x1c7406f837d01a2 0x5400283b70fde 0x1ae424e87090eba))) (q (q (w 0x15c32786610d12 0xb4c54880070a3e 0x4185800307aa 0x140068784800b) (w 0xf5412884f90026 0xc00580070b5e 0xc451800f003a 0x17840b48008800b)) (q (w 0x1417f8003000e 0x7a002c0031146 0x1400782d301ae 0x1cda004c0010616) (w 0x19fc0d182f5013e 0x1c243f887ef086e 0x444083877d0dbe 0x13e412886610d12)))) (q (q (q (w 0x1c00184ab065a 0x17d400487070176 0x7241bf800f05a6 0xb3c00e82e707f6) (w 0xa5c00280010616 0xc1fd801d0082 0xc2c002837f059e 0x2efc22f40098002)) (q (w 0xc2c00282cf0812 0xf5c00385e107d6 0x400482ff0006 0x2dac4a382f48017) (w 0x1bc405d8803116a 0xb9c2fa8bbf0dd6 0xdfc2bc801b12f6 0x1416780070bc2))) (q (q (w 0x2417f800307ae 0x3c000830b05a6 0x35400584f1003a 0xf5c00380270006) (w 0xe00482ff0006 0x101433086b90021 0x2ec0608637054a 0x61c2348b350266)) (q (w 0xb4c00180290572 0x14167801d001e 0x2284000c0010616 0x600082368007) (w 0x80030f05 0x0 0x0 0x0))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h27 h28 h30 h32 h36 h44 h52 h58 h59 h64 h76 h79 h92 h100 h111 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2601304 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1169 85),Z2344,Z3333⟩,⟨(R Z298 u69 69),(R u32 Z1562 32),(R Z2589 u122 122),Z3712⟩,⟨(R u92 (R u76 Z594 76) 92),(R u37 Z1876 37),Z2824,Z3884⟩,⟨Z883,(R u57 Z2070 57),(R u57 Z3118 57),(R Z4061 u27 27)⟩⟩,⟨⟨(R u1 Z43 1),Z1220,Z2369,Z3506⟩,⟨Z404,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2645,Z3762⟩,⟨(R u79 Z657 79),(R u37 Z1912 37),Z2863,Z3950⟩,⟨Z972,(R Z2142 u58 58),Z3194,Z4117⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1312 u28 28) u58 58),Z2394,Z3568⟩,⟨Z479,Z1755,(R u101 (R u85 Z2742 85) 101),Z3810⟩,⟨Z721,(R u37 Z1972 37),(R u57 Z2927 57),Z4000⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2221 u111 111),Z3246,Z4139⟩⟩,⟨⟨Z173,(R u85 Z1481 85),(R Z2485 u111 111),Z3653⟩,⟨(R (R (R Z533 u12 12) u15 15) u27 27),Z1809,Z2793,Z3835⟩,⟨(R u79 (R u76 Z804 76) 79),Z2025,(R u121 Z3036 121),(R Z4031 u60 60)⟩,⟨(R u85 Z1112 85),(R u101 Z2310 101),Z3307,(R Z4157 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1182,Z2348,Z3378⟩,⟨(R u79 Z334 79),(R u79 Z1595 79),Z2594,Z3718⟩,⟨(R u92 (R u76 Z603 76) 92),(R u101 Z1889 101),Z2838,(R Z3902 u27 27)⟩,⟨Z899,(R u121 Z2093 121),(R u121 Z3143 121),Z4081⟩⟩,⟨⟨(R u65 Z65 65),(R Z1230 u96 96),Z2373,Z3512⟩,⟨(R u1 Z414 1),(R u37 (R u1 Z1678 1) 37),Z2678,Z3773⟩,⟨(R Z692 u30 30),(R u101 Z1934 101),(R (R Z2885 u52 52) u64 64),Z3954⟩,⟨Z982,(R Z2167 u122 122),(R Z3207 u122 122),(R Z4121 u60 60)⟩⟩,⟨⟨(R u65 Z118 65),(R u92 Z1375 92),Z2439,Z3608⟩,⟨Z492,(R Z1760 u100 100),Z2765,Z3820⟩,⟨(R u79 Z767 79),(R u101 Z1987 101),(R u121 Z2936 121),Z4010⟩,⟨(R u85 Z1068 85),(R u76 Z2253 76),(R Z3261 u111 111),Z4143⟩⟩,⟨⟨(R u76 Z184 76),(R u85 Z1490 85),(R u57 Z2490 57),Z3660⟩,⟨(R u79 (R u76 Z543 76) 79),(R Z1814 u100 100),Z2797,Z3868⟩,⟨(R u79 (R u76 Z810 76) 79),Z2031,(R u121 Z3040 121),Z4041⟩,⟨(R u21 Z1131 21),(R Z2325 u111 111),(R Z3315 u96 96),(R Z4165 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1195,Z2358,Z3425⟩,⟨(R u79 Z346 79),(R u79 Z1599 79),(R (R Z2619 u52 52) u59 59),Z3724⟩,⟨(R u92 (R u76 Z611 76) 92),(R u101 Z1895 101),Z2849,Z3914⟩,⟨Z930,(R u121 Z2106 121),Z3158,Z4090⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1274 121),Z2377,Z3519⟩,⟨(R u65 Z449 65),(R u101 (R u65 Z1704 65) 101),(R Z2697 u100 100),Z3780⟩,⟨Z705,(R u101 Z1939 101),Z2908,Z3959⟩,⟨Z992,(R (R Z2191 u44 44) u59 59),Z3227,Z4128⟩⟩,⟨⟨(R u65 Z129 65),(R u92 (R u76 Z1430 76) 92),(R (R Z2460 u44 44) u64 64),Z3616⟩,⟨(R u76 Z498 76),(R u36 Z1771 36),Z2770,Z3826⟩,⟨(R (R u79 Z774 79) u111 111),(R u101 Z2000 101),(R u121 Z2941 121),Z4017⟩,⟨(R u85 Z1103 85),Z2261,Z3292,Z4147⟩⟩,⟨⟨Z285,Z1545,(R (R Z2562 u52 52) u58 58),Z3666⟩,⟨(R u76 Z547 76),(R u36 Z1825 36),Z2804,Z3876⟩,⟨Z818,Z2047,(R u92 Z3096 92),(R Z4052 u27 27)⟩,⟨(R u21 Z1144 21),Z2333,Z3319,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1201,Z2365,Z3473⟩,⟨Z400,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2641,Z3758⟩,⟨(R u79 Z647 79),(R u37 Z1907 37),Z2855,Z3942⟩,⟨Z946,Z2135,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4099⟩⟩,⟨⟨(R u1 Z90 1),Z1288,Z2385,Z3536⟩,⟨Z465,(R u36 Z1726 36),(R u37 (R u21 Z2716 21) 37),Z3786⟩,⟨Z717,(R u37 Z1959 37),(R u57 Z2923 57),(R Z3985 u27 27)⟩,⟨(R (R Z1015 u28 28) u52 52),(R Z2217 u111 111),(R (R Z3234 u59 59) u64 64),Z4133⟩⟩,⟨⟨(R u36 Z151 36),(R (R u92 Z1442 92) u96 96),Z2478,Z3620⟩,⟨Z503,Z1782,Z2778,Z3830⟩,⟨(R u32 Z791 32),(R u36 Z2017 36),(R (R u121 Z2945 121) u122 122),Z4025⟩,⟨(R u85 Z1108 85),(R Z2270 u100 100),Z3298,Z4153⟩⟩,⟨⟨Z289,(R Z1549 u96 96),Z2570,Z3696⟩,⟨Z554,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2813,Z3880⟩,⟨(R u85 (R u65 Z862 65) 85),Z2057,(R u57 Z3106 57),(R Z4057 u27 27)⟩,⟨(R u85 Z1159 85),Z2340,Z3326,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1170 85),Z2345,Z3337⟩,⟨Z300,(R (R Z1579 u15 15) u27 27),(R Z2591 u122 122),Z3713⟩,⟨(R u92 (R u76 Z597 76) 92),(R u37 Z1879 37),Z2829,Z3885⟩,⟨Z894,(R u57 Z2074 57),(R u121 Z3132 121),(R (R Z4062 u27 27) u60 60)⟩⟩,⟨⟨(R u1 Z44 1),Z1224,Z2370,Z3508⟩,⟨Z405,(R u37 (R u1 Z1666 1) 37),Z2646,Z3763⟩,⟨(R u79 Z660 79),(R u37 Z1913 37),(R (R Z2880 u52 52) u64 64),Z3951⟩,⟨Z979,(R (R Z2143 u44 44) u58 58),Z3199,Z4118⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2399,Z3569⟩,⟨(R Z481 u12 12),Z1756,(R u101 (R u85 Z2746 85) 101),Z3813⟩,⟨Z723,(R u37 Z1974 37),(R u57 Z2928 57),Z4002⟩,⟨(R u85 Z1060 85),(R Z2222 u111 111),(R Z3258 u111 111),Z4140⟩⟩,⟨⟨(R u76 Z175 76),(R u85 Z1484 85),(R Z2486 u111 111),Z3654⟩,⟨(R u79 (R u76 Z539 76) 79),Z1810,Z2794,Z3854⟩,⟨(R u79 Z805 79),(R u36 Z2028 36),(R u121 Z3037 121),Z4033⟩,⟨Z1128,(R u101 Z2311 101),(R Z3312 u96 96),(R Z4162 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1187 32),Z2349,Z3395⟩,⟨(R u79 Z335 79),(R u79 Z1596 79),(R (R Z2615 u52 52) u59 59),Z3719⟩,⟨(R u92 (R u76 Z605 76) 92),(R u101 Z1890 101),Z2839,Z3908⟩,⟨Z901,(R u121 Z2096 121),(R u121 Z3144 121),Z4082⟩⟩,⟨⟨(R u65 Z67 65),Z1235,Z2374,Z3514⟩,⟨(R u65 Z434 65),(R u101 (R u65 Z1692 65) 101),Z2684,Z3775⟩,⟨(R Z694 u30 30),(R u101 Z1936 101),Z2887,Z3955⟩,⟨Z983,(R Z2168 u122 122),(R Z3209 u122 122),Z4122⟩⟩,⟨⟨(R u65 Z126 65),Z1393,Z2444,Z3613⟩,⟨Z495,(R Z1761 u100 100),Z2766,Z3821⟩,⟨(R u79 Z771 79),(R u101 Z1988 101),(R u121 Z2937 121),(R Z4011 u60 60)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2255,(R Z3262 u111 111),Z4144⟩⟩,⟨⟨(R Z190 u100 100),(R u85 Z1493 85),Z2511,Z3661⟩,⟨(R u79 (R u76 Z544 76) 79),(R Z1815 u100 100),Z2798,Z3873⟩,⟨(R u79 Z812 79),Z2035,(R u121 Z3041 121),(R Z4047 u60 60)⟩,⟨(R u21 Z1133 21),Z2329,(R Z3316 u96 96),(R Z4166 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1197 32),Z2359,Z3428⟩,⟨(R Z349 u69 69),(R Z1601 u96 96),Z2630,Z3746⟩,⟨(R u76 Z613 76),(R u101 Z1896 101),Z2850,(R Z3915 u60 60)⟩,⟨Z933,(R u121 Z2109 121),Z3166,Z4096⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1277 121),Z2379,Z3521⟩,⟨(R u65 Z450 65),Z1712,(R Z2698 u100 100),Z3782⟩,⟨Z709,(R u101 Z1941 101),Z2909,Z3960⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R Z2193 u44 44) u59 59),Z3231,Z4129⟩⟩,⟨⟨(R u65 Z130 65),(R u92 (R u76 Z1434 76) 92),(R (R Z2461 u44 44) u64 64),Z3617⟩,⟨(R u76 Z500 76),(R u36 Z1773 36),Z2771,Z3827⟩,⟨(R (R u79 Z775 79) u111 111),(R Z2009 u111 111),(R u121 Z2942 121),(R Z4018 u27 27)⟩,⟨(R u85 Z1104 85),(R u76 Z2262 76),Z3293,Z4148⟩⟩,⟨⟨Z286,Z1546,(R (R Z2563 u52 52) u58 58),Z3668⟩,⟨(R u76 Z548 76),(R u36 Z1831 36),Z2806,Z3877⟩,⟨(R u76 Z821 76),Z2051,(R u92 Z3097 92),(R Z4054 u27 27)⟩,⟨Z1154,Z2335,Z3321,Z1154⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1202 32),Z2366,Z3500⟩,⟨Z401,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2642,Z3759⟩,⟨(R u79 Z648 79),(R u37 Z1908 37),Z2856,Z3943⟩,⟨(R Z962 u27 27),(R (R Z2138 u44 44) u58 58),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4100⟩⟩,⟨⟨(R u1 Z91 1),Z1296,Z2387,Z3563⟩,⟨Z469,(R u36 Z1727 36),(R u37 (R u21 Z2719 21) 37),Z3787⟩,⟨Z718,(R u37 Z1961 37),(R u57 Z2924 57),(R Z3986 u27 27)⟩,⟨(R u92 Z1020 92),(R Z2218 u111 111),(R (R Z3236 u59 59) u64 64),Z4136⟩⟩,⟨⟨(R u36 Z157 36),(R u21 Z1461 21),(R Z2482 u111 111),Z3635⟩,⟨Z504,Z1785,Z2790,Z3831⟩,⟨(R u32 Z793 32),Z2019,(R u121 Z3026 121),Z4026⟩,⟨(R u85 Z1109 85),Z2276,Z3301,Z4154⟩⟩,⟨⟨Z290,(R Z1552 u96 96),Z2579,Z3707⟩,⟨(R u79 Z555 79),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2814,Z3881⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2060 u100 100),(R u57 Z3111 57),(R Z4058 u27 27)⟩,⟨(R u85 Z1166 85),Z2341,Z3327,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1171 85),Z2346,Z3339⟩,⟨(R u79 Z331 79),(R u79 Z1591 79),(R Z2592 u122 122),Z3715⟩,⟨(R u92 (R u76 Z599 76) 92),(R u37 Z1885 37),Z2830,Z3886⟩,⟨Z897,(R u57 Z2076 57),(R u121 Z3137 121),(R Z4063 u27 27)⟩⟩,⟨⟨(R u65 Z62 65),Z1227,Z2371,Z3509⟩,⟨Z406,(R u37 (R u1 Z1672 1) 37),Z2674,Z3764⟩,⟨(R Z669 u69 69),(R u101 Z1932 101),(R (R Z2881 u52 52) u64 64),Z3952⟩,⟨Z980,(R Z2164 u122 122),(R Z3205 u122 122),Z4119⟩⟩,⟨⟨(R u65 Z115 65),(R Z1339 u122 122),Z2435,Z3570⟩,⟨(R u76 Z486 76),Z1757,Z2753,Z3816⟩,⟨(R u79 Z761 79),Z1983,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4004⟩,⟨(R u85 Z1062 85),Z2250,Z3259,Z4141⟩⟩,⟨⟨(R u76 Z178 76),(R u85 Z1487 85),Z2487,Z3656⟩,⟨(R u76 Z541 76),Z1811,Z2795,Z3861⟩,⟨(R u79 Z807 79),(R u36 Z2029 36),(R u121 Z3038 121),(R Z4034 u27 27)⟩,⟨Z1129,(R u101 Z2320 101),(R Z3313 u96 96),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1191 32),Z2353,Z3412⟩,⟨(R u79 Z343 79),Z1597,(R (R Z2616 u52 52) u59 59),Z3721⟩,⟨(R u92 (R u76 Z607 76) 92),(R u101 Z1891 101),Z2840,Z3909⟩,⟨Z928,(R u121 Z2100 121),(R u121 Z3150 121),Z4086⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1242 57),Z2375,Z3515⟩,⟨(R u65 Z437 65),(R u101 (R u65 Z1698 65) 101),Z2691,Z3776⟩,⟨(R Z697 u30 30),(R u101 Z1937 101),Z2893,Z3957⟩,⟨Z985,(R Z2169 u122 122),(R Z3210 u122 122),Z4123⟩⟩,⟨⟨(R u65 Z127 65),(R u92 (R u76 Z1423 76) 92),(R (R Z2456 u44 44) u64 64),Z3614⟩,⟨(R u76 Z496 76),Z1765,Z2767,Z3823⟩,⟨(R (R u79 Z772 79) u111 111),(R u101 Z1996 101),(R u121 Z2939 121),(R Z4012 u60 60)⟩,⟨Z1076,(R u76 Z2256 76),(R Z3263 u111 111),(R Z4145 u60 60)⟩⟩,⟨⟨(R Z270 u5 5),Z1496,(R u121 Z2516 121),Z3663⟩,⟨(R u79 (R u76 Z545 76) 79),(R u36 Z1819 36),Z2802,Z3874⟩,⟨(R u76 Z814 76),Z2045,(R u92 Z3085 92),Z4049⟩,⟨(R u21 Z1140 21),Z2330,Z3317,Z4167⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1199 32),Z2361,Z3452⟩,⟨Z378,(R u32 Z1614 32),Z2636,Z3749⟩,⟨Z618,(R u101 Z1898 101),Z2851,Z3916⟩,⟨Z936,Z2112,(R (R Z3179 u58 58) u64 64),(R Z4097 u60 60)⟩⟩,⟨⟨Z87,(R u121 Z1280 121),Z2380,Z3524⟩,⟨Z455,(R u36 Z1723 36),(R Z2699 u100 100),Z3783⟩,⟨Z713,Z1957,Z2910,Z3982⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R Z2194 u44 44) u59 59),(R (R Z3232 u59 59) u64 64),(R Z4130 u60 60)⟩⟩,⟨⟨Z139,(R u92 (R u76 Z1436 76) 92),Z2473,Z3618⟩,⟨(R u76 Z501 76),(R u36 Z1774 36),Z2776,Z3828⟩,⟨(R (R u79 Z776 79) u111 111),Z2011,(R u121 Z2943 121),Z4021⟩,⟨(R u85 Z1105 85),(R u76 Z2265 76),Z3295,Z4150⟩⟩,⟨⟨Z287,(R Z1547 u96 96),(R (R Z2565 u52 52) u58 58),Z3670⟩,⟨(R u79 Z550 79),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2811,Z3878⟩,⟨(R u21 (R u1 Z842 1) 21),Z2052,(R Z3099 u122 122),(R Z4055 u27 27)⟩,⟨(R u85 Z1156 85),Z2336,Z3322,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1214,Z2367,Z3501⟩,⟨Z402,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2643,Z3760⟩,⟨Z651,(R u37 Z1910 37),Z2858,(R Z3945 u27 27)⟩,⟨Z968,(R (R Z2140 u44 44) u58 58),Z3186,Z4101⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2388,Z3564⟩,⟨Z476,(R u36 Z1728 36),(R u37 (R u21 Z2720 21) 37),Z3789⟩,⟨Z719,(R u37 Z1970 37),(R u57 Z2925 57),Z3992⟩,⟨Z1021,(R Z2219 u111 111),Z3239,Z4137⟩⟩,⟨⟨(R u36 Z160 36),(R Z1470 u30 30),(R Z2483 u111 111),Z3651⟩,⟨Z510,Z1791,Z2791,Z3832⟩,⟨(R u32 Z797 32),(R u36 Z2022 36),(R u121 Z3027 121),Z4027⟩,⟨(R u85 Z1110 85),(R u37 Z2278 37),Z3302,Z4155⟩⟩,⟨⟨Z291,Z1553,Z2586,Z3708⟩,⟨(R u79 Z556 79),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2815,Z3882⟩,⟨(R u85 (R u65 Z873 65) 85),Z2064,(R u57 Z3112 57),(R Z4059 u27 27)⟩,⟨(R u85 Z1167 85),Z2342,Z3328,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1180,Z2347,Z3341⟩,⟨Z332,Z1592,(R Z2593 u122 122),Z3716⟩,⟨(R u92 (R u76 Z601 76) 92),(R u37 (R Z1888 u5 5) 37),Z2837,Z3896⟩,⟨Z898,(R u57 Z2080 57),(R u121 Z3138 121),(R Z4064 u27 27)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1229 u96 96),Z2372,Z3510⟩,⟨(R u1 Z408 1),(R u37 (R u1 Z1677 1) 37),Z2675,Z3769⟩,⟨Z671,(R u101 Z1933 101),(R (R Z2884 u52 52) u64 64),Z3953⟩,⟨Z981,(R Z2166 u122 122),(R Z3206 u122 122),Z4120⟩⟩,⟨⟨(R u65 Z117 65),(R u92 Z1368 92),Z2437,Z3596⟩,⟨(R u76 Z489 76),Z1758,Z2764,Z3817⟩,⟨(R u79 Z764 79),(R u101 Z1985 101),(R u121 Z2935 121),Z4008⟩,⟨(R u85 Z1066 85),Z2252,(R Z3260 u111 111),Z4142⟩⟩,⟨⟨(R u76 Z181 76),(R u85 Z1488 85),Z2488,Z3658⟩,⟨(R u76 Z542 76),(R Z1813 u100 100),Z2796,Z3866⟩,⟨(R u79 (R u76 Z808 76) 79),(R u36 Z2030 36),(R u121 Z3039 121),Z4037⟩,⟨(R u21 Z1130 21),(R u101 Z2322 101),(R Z3314 u96 96),Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1193 32),Z2356,Z3424⟩,⟨(R u79 Z344 79),(R u79 Z1598 79),(R (R Z2618 u52 52) u59 59),Z3722⟩,⟨(R u92 (R u76 Z610 76) 92),(R u101 Z1894 101),Z2841,Z3910⟩,⟨Z929,(R u121 Z2102 121),Z3155,Z4088⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1245 57),Z2376,Z3517⟩,⟨(R u65 Z446 65),(R u101 (R u65 Z1703 65) 101),(R Z2696 u100 100),Z3778⟩,⟨Z702,(R u101 Z1938 101),Z2894,(R Z3958 u60 60)⟩,⟨Z989,Z2170,Z3211,Z4125⟩⟩,⟨⟨(R u65 Z128 65),(R u92 (R u76 Z1428 76) 92),(R (R Z2458 u44 44) u64 64),Z3615⟩,⟨(R u76 Z497 76),(R u36 Z1770 36),Z2768,Z3825⟩,⟨(R (R u79 Z773 79) u111 111),(R u101 Z1997 101),(R u121 Z2940 121),Z4014⟩,⟨(R u21 Z1080 21),(R u76 Z2259 76),Z3291,Z4146⟩⟩,⟨⟨Z284,Z1536,Z2541,Z3665⟩,⟨(R u76 Z546 76),(R u36 Z1822 36),Z2803,Z3875⟩,⟨(R u76 Z816 76),Z2046,(R u92 Z3088 92),(R Z4051 u27 27)⟩,⟨(R u21 Z1142 21),Z2332,Z3318,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1200 32),Z2362,Z3456⟩,⟨Z392,(R u32 (R (R Z1627 u28 28) u30 30) 32),Z2639,Z3756⟩,⟨(R u79 Z645 79),(R u101 (R Z1904 u69 69) 101),Z2852,Z3917⟩,⟨Z943,Z2117,(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4098 u60 60)⟩⟩,⟨⟨Z88,Z1282,Z2383,Z3525⟩,⟨Z459,(R u36 Z1724 36),(R u37 (R u21 Z2710 21) 37),Z3784⟩,⟨Z715,Z1958,Z2911,Z3984⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R Z2195 u44 44) u59 59),(R (R Z3233 u59 59) u64 64),Z4132⟩⟩,⟨⟨Z141,(R u92 (R u76 Z1440 76) 92),Z2475,Z3619⟩,⟨Z502,(R u36 Z1775 36),Z2777,Z3829⟩,⟨Z777,(R u36 Z2016 36),(R u121 Z2944 121),Z4024⟩,⟨(R u85 Z1107 85),(R u76 Z2268 76),Z3296,(R Z4151 u60 60)⟩⟩,⟨⟨Z288,(R Z1548 u96 96),(R (R Z2567 u52 52) u58 58),Z3680⟩,⟨(R u79 Z551 79),(R (R u36 Z1841 36) u52 52),Z2812,Z3879⟩,⟨(R u21 (R u1 Z849 1) 21),Z2053,Z3105,(R Z4056 u27 27)⟩,⟨(R u85 Z1157 85),Z2339,Z3325,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1218,Z2368,Z3505⟩,⟨Z403,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2644,Z3761⟩,⟨(R u79 Z656 79),(R u37 Z1911 37),Z2859,Z3948⟩,⟨Z969,(R (R Z2141 u44 44) u58 58),Z3187,Z4115⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2390,Z3566⟩,⟨Z478,Z1737,(R u101 (R u85 Z2736 85) 101),Z3792⟩,⟨Z720,(R u37 Z1971 37),(R u57 Z2926 57),Z3996⟩,⟨(R u21 Z1046 21),Z2220,Z3242,(R Z4138 u60 60)⟩⟩,⟨⟨(R u76 Z172 76),(R u85 Z1475 85),(R Z2484 u111 111),Z3652⟩,⟨Z512,Z1808,Z2792,Z3833⟩,⟨(R (R Z799 u12 12) u15 15),(R u36 Z2023 36),(R u121 Z3028 121),Z4030⟩,⟨(R u85 Z1111 85),(R u37 Z2287 37),Z3304,(R Z4156 u60 60)⟩⟩,⟨⟨Z293,(R u32 Z1557 32),(R Z2588 u122 122),Z3710⟩,⟨(R u79 Z557 79),(R u37 Z1873 37),Z2823,Z3883⟩,⟨(R u85 (R u65 Z875 65) 85),(R u57 Z2067 57),(R u57 Z3117 57),(R Z4060 u27 27)⟩,⟨(R u85 Z1168 85),Z2343,Z3331,(R u85 Z1168 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
