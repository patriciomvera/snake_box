import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2543215 : Store4 := (node (node (node (node (node (lf 57349) (lf 101716168335497) (lf 1712209) (lf 8389615675)) (node (lf 84122371432581) (lf 11215841098488869093392) (lf 14967087323) (lf 3326229)) (node (lf 12147925125) (lf 8389107771) (lf 53332622835744) (lf 3285391)) (node (lf 1319065) (lf 4765294601) (lf 16980484301) (lf 126455112319016))) (node (node (lf 1597587) (lf 1925293) (lf 5839151123) (lf 141304224768189)) (node (lf 13758734477) (lf 1532083) (lf 16980353243) (lf 3227943)) (node (lf 17593863929864) (lf 8523341883) (lf 129757943185572) (lf 9664552976)) (node (lf 1368227) (lf 1794253) (lf 16040714415) (lf 14362001475))) (node (node (lf 13221666949) (lf 12685025453) (lf 120960776175764) (lf 1153061709118554334)) (node (lf 97316511015049) (lf 846777897163456660) (lf 53332690001999) (lf 3350935)) (node (lf 12550627475) (lf 34088887386144) (lf 1044962122311188646) (lf 136349643374616)) (node (lf 11611185285) (lf 3984911095072614285324) (lf 17248690353) (lf 123159664394326))) (node (node (lf 1122313) (lf 7449600047) (lf 16711885015) (lf 3187075)) (node (lf 29138736029715) (lf 136901614280857) (lf 17114603743) (lf 3277149)) (node (lf 990895282853150860) (lf 1613957) (lf 16712016041) (lf 15436374118)) (node (lf 127005338427527) (lf 7449731143) (lf 2056371) (lf 138553901154406)))) (node (node (node (lf 286727) (lf 128105521225897) (lf 6510223377) (lf 16980599003)) (node (lf 756688309476966532) (lf 97318390276241) (lf 16846119067) (lf 3277079)) (node (lf 47830433718291) (lf 8389107757) (lf 9445746397716005191888) (lf 3187075)) (node (lf 15100813465) (lf 43985163288584) (lf 16980484269) (lf 138549740404776))) (node (node (lf 2483101701) (lf 1925307) (lf 14698602707) (lf 1139548160517701820)) (node (lf 96216999387271) (lf 33538661720085) (lf 16980386013) (lf 3195179)) (node (lf 828750302635262088) (lf 17114325179) (lf 1892455) (lf 139647641436176)) (node (lf 29140078370853) (lf 1925327) (lf 9372022478413690945710) (lf 15435874371))) (node (node (lf 1543577607) (lf 15906218149) (lf 52232641372183) (lf 1148555359906676926)) (node (lf 7674638247921714299016) (lf 104465954128038) (lf 69825364418639) (lf 3342661)) (node (lf 14698373275) (lf 565315) (lf 8121032807) (lf 11275624488)) (node (lf 56628003282983) (lf 14027432077) (lf 1153052362329948336) (lf 136353804124246))) (node (node (lf 1677795335) (lf 11745419407) (lf 136903762043033) (lf 3252619)) (node (lf 10268876947) (lf 4228358203) (lf 140202699579599) (lf 3244383)) (node (lf 104464343318670) (lf 6912925767) (lf 909419) (lf 1925283)) (node (lf 22542605918217) (lf 4058707078566841466894) (lf 137454121795762) (lf 16912449643)))) (node (node (node (lf 9518817198302440767492) (lf 8560118005452542083208) (lf 14027448465) (lf 16846119099)) (node (lf 9731940485) (lf 797232803100295312) (lf 68725987057741) (lf 3244315)) (node (lf 1253401) (lf 139100906021045) (lf 9445746396616225063072) (lf 10939924496)) (node (lf 15100813457) (lf 647245) (lf 69826438291503) (lf 117659824472116))) (node (node (lf 4630814725) (lf 4094042157) (lf 14161584277) (lf 69826438225983)) (node (lf 13892706439) (lf 32988905898004) (lf 16980386013) (lf 3326251)) (node (lf 972878685320454280) (lf 2089151) (lf 468430992672604198) (lf 98966247473176)) (node (lf 99517413531813) (lf 1679437) (lf 17248936169) (lf 1597547))) (node (node (lf 4764917767) (lf 8707709976289488437388) (lf 51682885550102) (lf 141304358969569)) (node (lf 1204243) (lf 12752142502) (lf 123710025195735) (lf 3260747)) (node (lf 14832328845) (lf 1614019) (lf 1908967) (lf 1597475)) (node (lf 10847144907794593103878) (lf 15906611405) (lf 1007699) (lf 15033262176))) (node (node (lf 2751537157) (lf 16040452239) (lf 136904298930329) (lf 3326211)) (node (lf 1220755) (lf 12685107355) (lf 9371954918371161194702) (lf 3178861)) (node (lf 122058542678158) (lf 56630687883271) (lf 1958123) (lf 16912769148)) (node (lf 468396903785332744) (lf 14027448463) (lf 140754200363224) (lf 138555109113976)))) (node (node (node (lf 1597573) (lf 483373) (lf 15101206673) (lf 68727664902204)) (node (lf 13758505101) (lf 11289668610479358230546) (lf 1567320846489067596) (lf 3227941)) (node (lf 18143619751945) (lf 16980091061) (lf 15906709701) (lf 13087408144)) (node (lf 319523) (lf 745551) (lf 16040911055) (lf 15772057652))) (node (node (lf 13221568645) (lf 7315234853) (lf 120960776290500) (lf 69826371108926)) (node (lf 44533509398537) (lf 846777897163571364) (lf 16980353229) (lf 3277117)) (node (lf 155037179535378) (lf 4228259873) (lf 127008828350631) (lf 123155503644696)) (node (lf 12148088997) (lf 6241755205) (lf 17248919729) (lf 16912449603))) (node (node (lf 11208351879) (lf 7449485359) (lf 118761685926086) (lf 17249050849)) (node (lf 12013707411) (lf 12416524441) (lf 140202833862871) (lf 3211601)) (node (lf 990879889287708812) (lf 1613893) (lf 15638257833) (lf 14362632278)) (node (lf 15503532199) (lf 6376005711) (lf 679987) (lf 139653010145376))) (node (node (lf 79790579942186610048679940) (lf 3288719377) (lf 6241869907) (lf 3178773)) (node (lf 1253525) (lf 16845856923) (lf 53332689952801) (lf 3162479)) (node (lf 53328528744465) (lf 127008023044231) (lf 1639370194860736556) (lf 11274838056)) (node (lf 101716168335525) (lf 16040845519) (lf 1153058409375531192) (lf 101716168335525))))) (node (node (node (node (lf 155653) (lf 128104447402121) (lf 6510223439) (lf 8523833435)) (node (lf 92918464454789) (lf 97318524493969) (lf 16846135515) (lf 3162391)) (node (lf 1220741) (lf 68723570860085) (lf 53332488618016) (lf 3309935)) (node (lf 1319057) (lf 7047094343) (lf 16980484269) (lf 11275165736))) (node (node (lf 873787397950718084) (lf 1532079) (lf 1761491) (lf 1153060609606910172)) (node (lf 918828891648401540) (lf 1466515) (lf 1810651) (lf 3309863)) (node (lf 119309428007061) (lf 8523341871) (lf 127558517031076) (lf 15771762704)) (node (lf 1466531) (lf 1925325) (lf 140203773452463) (lf 14362894422))) (node (node (lf 13221798021) (lf 15906250925) (lf 1761367) (lf 1153061709118554302)) (node (lf 114908697043081) (lf 12416606375) (lf 69825498701911) (lf 3178821)) (node (lf 14698111123) (lf 4161142816) (lf 1071984270166769830) (lf 138548666662936)) (node (lf 12148056197) (lf 14027432133) (lf 1153052362330144976) (lf 126458199326806))) (node (node (lf 13745036271623) (lf 11879702695) (lf 14564384921) (lf 3195139)) (node (lf 29138736029701) (lf 136901614182553) (lf 140202699612375) (lf 3293533)) (node (lf 12819112091) (lf 1630279) (lf 16712016041) (lf 876579)) (node (lf 15503515783) (lf 5302181903) (lf 1859795) (lf 139653412798566)))) (node (node (node (lf 548871) (lf 6789194545579406164104) (lf 12396644407632502292496) (lf 16980598971)) (node (lf 756688309946753158) (lf 11879686313) (lf 9224371956933029675162) (lf 3293463)) (node (lf 47830433718279) (lf 68723570810925) (lf 8302034753247350751392) (lf 3219847)) (node (lf 15100813457) (lf 57179302821896) (lf 15906480301) (lf 139649252048936))) (node (node (lf 4630585349) (lf 1053944579064430754) (lf 14430134419) (lf 1153060608667254972)) (node (lf 11745239183) (lf 32988906012708) (lf 1843421) (lf 3244331)) (node (lf 972865490711117960) (lf 17114325179) (lf 61029808136231) (lf 10200834072)) (node (lf 29139809902597) (lf 1794243) (lf 16040960233) (lf 15436636262))) (node (node (lf 2617319431) (lf 12684992653) (lf 51682885648454) (lf 17249067261)) (node (lf 7674638256168252850316) (lf 12752191666) (lf 12913153249393756520526) (lf 3162443)) (node (lf 10805797013) (lf 581699) (lf 66527500754985) (lf 12080021539)) (node (lf 56627600613383) (lf 14832738501) (lf 1153052362061512880) (lf 138552827412566))) (node (node (lf 2751537159) (lf 16040452263) (lf 16711950553) (lf 3260675)) (node (lf 99516071190675) (lf 4228341811) (lf 14967038159) (lf 3293535)) (node (lf 122056529363086) (lf 5839052807) (lf 876643) (lf 16643981347)) (node (lf 26940786663433) (lf 14027448519) (lf 2039929) (lf 16913358972)))) (node (node (node (lf 1106053) (lf 8560118009301034123400) (lf 15101206733) (lf 9372081034554964132026)) (node (lf 95117487743109) (lf 1466419) (lf 1567305453124927564) (lf 3326241)) (node (lf 18143619768341) (lf 16980091067) (lf 1859683) (lf 92368640737296)) (node (lf 123705863905425) (lf 630851) (lf 13503516619794991923246) (lf 123157382692916))) (node (node (lf 9463472261) (lf 3288702989) (lf 14832836805) (lf 69827176546398)) (node (lf 13892968591) (lf 103915996995749) (lf 16980353229) (lf 3211569)) (node (lf 7969822190145161560200) (lf 17114325167) (lf 495453140528185382) (lf 10201096216)) (node (lf 95119098552453) (lf 5436448837) (lf 17248936145) (lf 1925315))) (node (node (lf 4765048839) (lf 1433647) (lf 122610110881991) (lf 17249067233)) (node (lf 1543675923) (lf 12416622761) (lf 140202833862875) (lf 3293515)) (node (lf 14832607387) (lf 1630403) (lf 16712016103) (lf 1335363)) (node (lf 11745435815) (lf 8707854109071898083468) (lf 1007667) (lf 15772418144))) (node (node (lf 1677860873) (lf 8781505959783715618958) (lf 1117015867454570648) (lf 3350935)) (node (lf 12147925139) (lf 16845873339) (lf 1843297) (lf 3244397)) (node (lf 122058542629006) (lf 127008023109831) (lf 1925347) (lf 17046683683)) (node (lf 468400752277372936) (lf 14966972615) (lf 140754200363192) (lf 139654620758136)))) (node (node (node (lf 1335431) (lf 483375) (lf 1008921229322190992) (lf 68727664771132)) (node (lf 112711552868493) (lf 1482931) (lf 15101305051) (lf 3309861)) (node (lf 17593863946260) (lf 16980091053) (lf 15637979301) (lf 117657408552976)) (node (lf 417827) (lf 12175328519692063703106) (lf 16040911023) (lf 136351522422836))) (node (node (lf 11074117765) (lf 7315365933) (lf 120960776290452) (lf 141304358985967)) (node (lf 1771031555610981269512) (lf 846777897163571348) (lf 1826911) (lf 3211583)) (node (lf 1269907) (lf 4094042145) (lf 131407143297191) (lf 126454038577176)) (node (lf 11342749829) (lf 7315497029) (lf 17248886993) (lf 16913031292))) (node (node (lf 13355835527) (lf 4228243495) (lf 122060287959238) (lf 17249018081)) (node (lf 14161191059) (lf 16711622825) (lf 15101321431) (lf 3293521)) (node (lf 990895282853200020) (lf 1459208065340948484) (lf 136904835915945) (lf 15033172003)) (node (lf 127004935774343) (lf 7449747535) (lf 67076786634802) (lf 15435915366))) (node (node (lf 84122371432583) (lf 3288703017) (lf 8255152219) (lf 3227925)) (node (lf 99516071190661) (lf 9224227824150620029082) (lf 53332555735073) (lf 3211631)) (node (lf 6509830169) (lf 1035945575865442498) (lf 2072813) (lf 13087604776)) (node (lf 128104447402149) (lf 14966972559) (lf 2056315) (lf 128104447402149))))) (node (node (node (node (lf 286725) (lf 101716705222821) (lf 6510223437) (lf 8523833403)) (node (lf 92919001325701) (lf 11879702697) (lf 16846151899) (lf 3211543)) (node (lf 1482901) (lf 4094074925) (lf 141302345490641) (lf 3342703)) (node (lf 1843361) (lf 5436399625) (lf 15906480301) (lf 15771959336))) (node (node (lf 1089541) (lf 1925295) (lf 1794259) (lf 1153060609606910140)) (node (lf 1216014783430647814) (lf 12550824083) (lf 16980353243) (lf 3326247)) (node (lf 119307817394313) (lf 1432213954964701230) (lf 129757540286628) (lf 136349106503696)) (node (lf 1859747) (lf 1695939) (lf 131407143362735) (lf 15033172035))) (node (node (lf 7231862348606289805445) (lf 12684992677) (lf 52232641470535) (lf 1153061709118423230)) (node (lf 6493974569610265067656) (lf 12819308711) (lf 69825498701903) (lf 3227973)) (node (lf 14698373275) (lf 4026925088) (lf 1071983720075411622) (lf 139648178307096)) (node (lf 6641602578041397330052) (lf 14832771277) (lf 1153052362330144944) (lf 14362173526))) (node (node (lf 22541129293831) (lf 12819243183) (lf 136904298930391) (lf 3219847)) (node (lf 1243006692703223812) (lf 1116994424494424216) (lf 14967070935) (lf 3342685)) (node (lf 12819062927) (lf 5839118407) (lf 1925227) (lf 1925155)) (node (lf 8486285992611741450374) (lf 7449862223) (lf 1859763) (lf 16643981419)))) (node (node (node (lf 286739) (lf 8560118009301034123428) (lf 15101206735) (lf 17114816731)) (node (lf 756688309946753156) (lf 11879686289) (lf 1810525) (lf 3326231)) (node (lf 1252013892092182534) (lf 11658900734477227950124) (lf 9445746397716005191840) (lf 83572547584016)) (node (lf 10805780625) (lf 57179973926920) (lf 1957999) (lf 12080144436))) (node (node (lf 2483200005) (lf 1417261) (lf 14698569875) (lf 2089087)) (node (lf 13892722831) (lf 32988906012692) (lf 139103322218701) (lf 3260715)) (node (lf 972878685320454292) (lf 1564847) (lf 495453140528414790) (lf 10939990040)) (node (lf 10773096719422698307588) (lf 1925339) (lf 17248936173) (lf 876611))) (node (node (lf 4764803079) (lf 15906349229) (lf 51682885648406) (lf 141304359002337)) (node (lf 7674638256168252850312) (lf 12349489318) (lf 12913288357932669026382) (lf 3195211)) (node (lf 14832378011) (lf 680003) (lf 7047274537) (lf 12080930868)) (node (lf 56628003266567) (lf 15906480325) (lf 1153051262549885104) (lf 139652339056726))) (node (node (lf 22541666164741) (lf 12819226767) (lf 15101272217) (lf 3293443)) (node (lf 10268876947) (lf 4501284810151336230938) (lf 17114587351) (lf 3318163)) (node (lf 122058542678170) (lf 6912794631) (lf 1007723) (lf 16644333688)) (node (lf 26940786647049) (lf 14966989007) (lf 141303956185305) (lf 17046683755)))) (node (node (node (lf 1204357) (lf 8560118009301034107016) (lf 123709085556881) (lf 2072701)) (node (lf 112709673787525) (lf 3959857203) (lf 1567320846489067610) (lf 3178789)) (node (lf 13745439023113) (lf 12685058221) (lf 1892579) (lf 98965710602256)) (node (lf 1335331) (lf 745549) (lf 13503584176538449985582) (lf 126455917625396))) (node (node (lf 10000343173) (lf 7315267629) (lf 14832836757) (lf 69827176546366)) (node (lf 927837190414786694) (lf 103916265447589) (lf 1810637) (lf 3326257)) (node (lf 1269787) (lf 4228358193) (lf 495452590436827174) (lf 13087473688)) (node (lf 11611218085) (lf 6241787981) (lf 17248936113) (lf 16643981379))) (node (node (lf 11208302727) (lf 3288719399) (lf 999917878962176198) (lf 17249050873)) (node (lf 3422724115) (lf 12416622745) (lf 15101321435) (lf 3342667)) (node (lf 12684894357) (lf 1728707) (lf 15638257833) (lf 1597603)) (node (lf 127005338443943) (lf 1695823) (lf 811091) (lf 136354475212896))) (node (node (lf 2751602697) (lf 1450033) (lf 1794139) (lf 3293449)) (node (lf 10268876933) (lf 16845889723) (lf 53332690051153) (lf 3309933)) (node (lf 1318945) (lf 118211393151111) (lf 2056427) (lf 17046986878)) (node (lf 468400752277356552) (lf 16040714439) (lf 140754200232120) (lf 139654889193596)))) (node (node (node (lf 1597575) (lf 10994736881380318609442) (lf 1728595) (lf 68726725247036)) (node (lf 11610988677) (lf 12550840499) (lf 139103322218715) (lf 3326245)) (node (lf 13745371906056) (lf 1135011022429913260) (lf 15906414757) (lf 123154966773776)) (node (lf 811043) (lf 1695949) (lf 17114718415) (lf 138550545711156))) (node (node (lf 13221601413) (lf 3984766962290204639244) (lf 118761350267028) (lf 141304358985919)) (node (lf 2951695242168969035784) (lf 828761849185206420) (lf 53332690034775) (lf 3277119)) (node (lf 1532059) (lf 4161241136) (lf 1071984270166999238) (lf 10201423896)) (node (lf 99517413499013) (lf 7315628109) (lf 17248886961) (lf 17046683715))) (node (node (lf 13356032135) (lf 7449468967) (lf 122060220809414) (lf 1157564759124410592)) (node (lf 945853788618653843) (lf 16711622809) (lf 140202833862863) (lf 3178845)) (node (lf 990895282853200012) (lf 1679557) (lf 2040041) (lf 15033720928)) (node (lf 11745419399) (lf 5436465167) (lf 2056419) (lf 15772467302))) (node (node (lf 92918464454791) (lf 3288702993) (lf 6376087579) (lf 3277077)) (node (lf 10268876933) (lf 1548349) (lf 53332622934096) (lf 3244399)) (node (lf 6509830161) (lf 963883583311200390) (lf 1941709) (lf 117659019165736)) (node (lf 101716705222823) (lf 16040714383) (lf 8523849851) (lf 101716705222823))))) (node (node (node (node (lf 548869) (lf 101716168319113) (lf 53331750395921) (lf 17114833147)) (node (lf 92919001391241) (lf 11879702673) (lf 14967070875) (lf 3227927)) (node (lf 12147925125) (lf 8389107765) (lf 141302345441489) (lf 3252619)) (node (lf 10805780625) (lf 57179973926980) (lf 16980484301) (lf 136350717116456))) (node (node (lf 1409359877) (lf 1532067) (lf 1728659) (lf 1153060609606779068)) (node (lf 9731956871) (lf 1482805) (lf 15101305037) (lf 3162411)) (node (lf 119309428007049) (lf 1564859) (lf 129757942939812) (lf 138548129792016)) (node (lf 1351717) (lf 1794255) (lf 140203773255855) (lf 15033983072))) (node (node (lf 1105927) (lf 11611185293) (lf 52232641470487) (lf 1153061708313116862)) (node (lf 7674566190327676371080) (lf 12819259559) (lf 69825364451415) (lf 3293509)) (node (lf 12550627475) (lf 1597507) (lf 1908841) (lf 11274616867)) (node (lf 1368103) (lf 15906513101) (lf 1071986469257216176) (lf 15772336214))) (node (node (lf 22541666164743) (lf 12819226791) (lf 123709622509721) (lf 3227907)) (node (lf 1243022085866012676) (lf 1531963) (lf 17114587355) (lf 3211615)) (node (lf 14966841487) (lf 6912860231) (lf 893035) (lf 1335403)) (node (lf 1384489) (lf 7449731087) (lf 1728691) (lf 16644923512)))) (node (node (node (lf 548883) (lf 8560081976655523119240) (lf 123709085573265) (lf 17114816699)) (node (lf 1155085) (lf 11879653521) (lf 68725987057755) (lf 3195163)) (node (lf 1252047976952643590) (lf 12685107381) (lf 9445746397716005126304) (lf 9663963152)) (node (lf 15100813465) (lf 57179973910536) (lf 69826438291535) (lf 13087703092))) (node (node (lf 4630683653) (lf 3288703013) (lf 14564352197) (lf 69827243663455)) (node (lf 11745222791) (lf 29140413874196) (lf 15101305037) (lf 3309867)) (node (lf 972878684850651272) (lf 17114325167) (lf 495453140528414758) (lf 92369177608216)) (node (lf 10773132750418740527108) (lf 1053962173398220994) (lf 16040960177) (lf 1925187))) (node (node (lf 2617434119) (lf 15906218125) (lf 47834259308566) (lf 17249067257)) (node (lf 7674638256168252833928) (lf 12752191654) (lf 12913288357382577635406) (lf 3244363)) (node (lf 12684845197) (lf 811075) (lf 8121032745) (lf 548899)) (node (lf 10846892702916925472774) (lf 13758931085) (lf 1007715) (lf 126458870415456))) (node (node (lf 1677795333) (lf 16040583343) (lf 16711884953) (lf 3318163)) (node (lf 12147925139) (lf 12819341499) (lf 17114587343) (lf 3342687)) (node (lf 999903581619568782) (lf 56630687948871) (lf 1941739) (lf 16912449571)) (node (lf 468400752277372964) (lf 16040730831) (lf 141303956054201) (lf 17047576702)))) (node (node (node (lf 1335429) (lf 385069) (lf 14027432081) (lf 68727664902236)) (node (lf 11611021453) (lf 3557187603) (lf 1567320846287716428) (lf 3195173)) (node (lf 18143619768329) (lf 139100905971885) (lf 15235326117) (lf 9664225296)) (node (lf 303139) (lf 647235) (lf 17114718439) (lf 12080472116))) (node (node (lf 11074084997) (lf 4094009381) (lf 14564237461) (lf 69827176415294)) (node (lf 1187857) (lf 101716973625493) (lf 2072797) (lf 3227955)) (node (lf 155035032051730) (lf 4228358177) (lf 128108608413863) (lf 117657945423896)) (node (lf 99517145063557) (lf 7315529805) (lf 17248919785) (lf 16644595832))) (node (node (lf 13355786375) (lf 4228259887) (lf 122060287959250) (lf 141304224751841)) (node (lf 3422740499) (lf 16711622837) (lf 123710025162959) (lf 3178833)) (node (lf 846764701211852940) (lf 1859779) (lf 16712016103) (lf 14362001443)) (node (lf 11342766215) (lf 5436465223) (lf 811059) (lf 138553498501216))) (node (node (lf 2751668233) (lf 3288719401) (lf 6376104027) (lf 3293455)) (node (lf 12147957909) (lf 12550824091) (lf 53332690051105) (lf 3342701)) (node (lf 2214797329) (lf 127007486173319) (lf 1941613) (lf 98967321215016)) (node (lf 97318121824421) (lf 13893165199) (lf 136904768684216) (lf 97318121824421)))) (node (node (node (lf 1335443) (lf 1433773) (lf 6107619411) (lf 141304224768221)) (node (lf 13758472325) (lf 12148170899) (lf 15101305051) (lf 3211559)) (node (lf 17593863946248) (lf 1564735) (lf 129757943185604) (lf 126453501706256)) (node (lf 1351843) (lf 1679555) (lf 17114718383) (lf 139650057355316))) (node (node (lf 11074183301) (lf 11879686309) (lf 120960373522580) (lf 141304358756543)) (node (lf 114908697059469) (lf 846776247694688404) (lf 69825498701915) (lf 3326271)) (node (lf 1794203) (lf 4161241120) (lf 1071984270166999206) (lf 15771828248)) (node (lf 12148121765) (lf 6241755149) (lf 15638077617) (lf 17047249022))) (node (node (lf 891803995215036551) (lf 4228243471) (lf 15101272279) (lf 3162371)) (node (lf 1220629) (lf 101716973658265) (lf 15101321423) (lf 3195229)) (node (lf 990895282450497676) (lf 13758931077) (lf 1908905) (lf 15435874339)) (node (lf 15503581351) (lf 6375989319) (lf 2056403) (lf 136354877866086))) (node (node (lf 92919001325703) (lf 3288670225) (lf 4501428942933745877018) (lf 3293461)) (node (lf 12147957909) (lf 4094124085) (lf 53332622934048) (lf 3260783)) (node (lf 1297089471455625232) (lf 1035941177349128326) (lf 1941677) (lf 123156577386536)) (node (lf 128104984289447) (lf 8781650092566125265038) (lf 8389615707) (lf 128104984289447))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x112a3fbc3690895 0x18a23fcc36f0982 0xa6c16547fb896e 0x1ffe2fe86368ffb) (w 0x2006122824702ad 0x28a401c5d10c6d 0xda42284805879e 0x20262f2853e900f)) (q (w 0x188a405c1b9057d 0x203e304880d8af6 0xeba408c073023d 0x1132409c4df09aa) (w 0x3c401148158bb2 0x205e21c843b0082 0x188c40cc5df0875 0x207630386229037))) (q (q (w 0x207240fc57b0f39 0x20863c587890af6 0x189a411c70b0d99 0xb843c348258c0e) (w 0x624095482785be 0x20ae199822a9053 0xb2a416c331059d 0x15ec28f482f8662)) (q (w 0x112c2e886329063 0x1ddc171879a9067 0x181c3124827904e 0x20de14d882e906b) (w 0x1a3a41cc64d1049 0x20ee373868f8e16 0x5a2342c6850219 0x6040b5483d8302)))) (q (q (q (w 0xa543198324907f 0x15ec31548418ba6 0x19be337868a9087 0xe6c35786ed0da5) (w 0x167c115468b843a 0x75c16648458ae2 0x212614f82ba908f 0x20ca425c0f30045)) (q (w 0xb2a1f1c3e307ce 0x19cc35843e7863e 0x108c21d46b1843a 0x21360eb82ce9067) (w 0x115a427c3190c4d 0x604095485189da 0x1a1e383868690a7 0xeba42ac4b70875))) (q (q (w 0xaea42bc4a3096a 0xb643bb48598536 0x19cc346485b85aa 0x8aa42ec10d0d1b) (w 0x1edc011485f847e 0x160431547b78eda 0xaea431c4b910c3 0x74c16748658632)) (q (w 0xca6194822a90cf 0x842434c5e7087d 0x116a435c19f0342 0x180c31b486d89b6) (w 0x21c62bd85c290df 0xb32439c5e70599 0x1abc10e48758526 0x20e625488388d5f))))) (q (q (q (q (w 0x122a43bc3f50b51 0x173243cc42d0286 0x113243dc5830516 0x68c166487d9006) (w 0xa6c432487f8342 0x215e42b881690cb 0x186a425c1071095 0x17f430d4881891a)) (q (w 0xb7416b87309107 0x221e1ae8438910b 0x13c2444c3071105 0x5a41f98487890e) (w 0x187c21d488b82e2 0x18442f4461f8bd2 0x223e2ec82ac911b 0x2246211848508ad))) (q (q (w 0x1d0c449c3070c35 0x17ec40b848d096e 0x1740d083530bbe 0x208c37d48178e62) (w 0x225e2c988958736 0x130c22548998646 0xfcc32487451137 0x1074211873706fa)) (q (w 0xd4c16282c30bd2 0x7ba44ec05d06c6 0x108c42b489f834e 0x1740d0835306fa) (w 0x22861ac838690af 0x2272451c41d1135 0x14dc2fb85390a76 0xa9c4424817902e)))) (q (q (q (w 0x205e29b85f7102e 0x90c148818302e1 0x77c16285cb0b86 0xb14323489d85b6) (w 0x229e3038640914b 0x1c32454c5ef1139 0x1c1c33348ab80ea 0xd6a456c0110d56)) (q (w 0xe6c36586610d86 0xc5c11548af891e 0x22ce246843e9163 0x5ba188c3111161) (w 0x11fc27f813502ea 0x1b341cd848f083e 0xc8c2c986fb0cca 0x1cf43ff8633063e))) (q (q (w 0x4d62fe84c30e66 0x15dc30c4665880a 0x4d424884fc9163 0xf5433287430986) (w 0xd4c1be83f307ee 0x4d63a1873700ba 0x4d2332c2f90c25 0x22a42f985290caa)) (q (w 0xdf41fb83eb07e6 0x14ec40b846106a6 0x192209ac53700ba 0xc1c30c48b58bc2) (w 0x22e614d82bc916f 0x17cc09a864f0e89 0xfdc1f583f31152 0xd4c40b846106fa)))))) (q (q (q (q (q (w 0x4d629d853700ba 0x122a40bc13f0915 0x8aa454c13f094a 0x148245dc3130636) (w 0x19cc33848bd8372 0x19ce14f80dc8ce3 0xaec19382450455 0xa6c45fc7fd057a)) (q (w 0x230e15085e89183 0x70429148c58c22 0x21260778848918f 0x185a464c2a10455) (w 0xd6429148cb8bfa 0x233e0d382ae919b 0x186a468c2750689 0x5ec27f48d38bf6))) (q (q (w 0x235e1a9837c91ab 0x17141f58585075d 0x170a46cc3530b96 0x17c2121c5cb0486) (w 0x17c246dc64708a6 0x5ec19f48dd88c2 0x236a470c30711bf 0xcfa46dc5f3058a)) (q (w 0xfcc45248e3860e 0xd4c46d85f306fa 0x229629b853b00ba 0xd1246dc60f0455) (w 0x19942f448e5860e 0x239e0c1816c8ccb 0x19a633486670021 0x482244c48901b9)))) (q (q (q (w 0x4f40b648e982f6 0x23b6214888c91d7 0x15e2477c6b10e09 0xe6c36586610de2) (w 0x77c46482ca91e3 0xa6c15c48f38342 0xa8417a85e891eb 0x77c0d0822b11e6)) (q (w 0x23e60ea822a91ef 0x87247dc31f0c69 0x1dc1c648ad915a 0x23fe0df88f491fb) (w 0x140a480c2d71171 0x69c46649038812 0x24162e982ac919b 0x241e30782a50bd1))) (q (q (w 0xe2a355c6ab0439 0x1b3c1cd490980ee 0xc54187822a9217 0x243e2e8861a921b) (w 0x244632786550fe9 0x213e42785e1057d 0x244e30684e7102d 0xaea48ac57b0a41)) (q (w 0x5ec2804917848a 0x246e04881609233 0x18a248ec2d711e9 0x1cc389491f8b12) (w 0xb5c3fe492180ee 0x24962c485209247 0x18da493c6550be5 0x197c00849298ba6))))) (q (q (q (q (w 0x12ec27f465f8cc2 0x236e2ba88da8cc3 0xeba495c4e70c91 0x181c321492d827e) (w 0x164c19088ee925f 0x23be319863704c2 0x21c2498c0e30241 0x11841a9837d07d6)) (q (w 0x14dc2f8853b00ba 0x123421d48718caa 0x115a49ac0df1267 0x118442b49378846) (w 0x24e6261850090af 0x17a421381c30045 0x24f626184509277 0x24ea49fc3610a45))) (q (q (w 0xdf41d4822b05e6 0x17dc15d824508c2 0x77c16b829b1202 0x1740d083531096) (w 0x1922425c5390a6e 0x24ee25d89018662 0x235a4a0c3071161 0x4ec0ad494380ba)) (q (w 0x251e18f833e928b 0x186a4a4c0970195 0x250a4a5c2ad0ba6 0x250e1b9885790ae) (w 0xb2a0fbc1f70a41 0xa34065494d8526 0x25462048500929f 0x5340a58361087d)))) (q (q (q (w 0x5cc2f382a30046 0x13cc1a982cb1116 0x10bc4638022829b 0x184c11585e9084e) (w 0x17dc0a682c7064e 0x1fac02e81a106a6 0xb1e1b08440829b 0x5cc33283631145)) (q (w 0x24440a682c50586 0xe9c1fb83f30c9e 0x1fac0ef85390a6e 0x1fac42b88710f96) (w 0x21c43f5894310e2 0x13fc2468886829b 0x12ec2ba8891075e 0x17dc16184570bd2))) (q (q (w 0xd4c1b984610846 0x4d40bd85390a6e 0x199618388808a73 0x9fc0b881830e51) (w 0x1e2c19f8345063e 0x10fa42bc17b060e 0x171a440c2ad01be 0xc1c1a282751162)) (q (w 0xfdc42b85fd02f6 0x14ec09a83f307d6 0x536327814d0a6e 0x215e3be84c30f15) (w 0x222e21382a30bd1 0x13fa448c41f1135 0x4ec06e48a38986 0x109c15180f11163))))))) (q (q (q (q (q (q (w 0x440128023118f 0xe6c36787070cce 0x42c44888a30922 0x193c3cf811f0212) (w 0x1e343cb877700ee 0x5343c8879d0e96 0xd4c1b181a102f6 0x212c438813500ba)) (q (w 0x192209ac37307aa 0x76409a414d8656 0x4d444e85f2826b 0x14dc1f983eb07ee) (w 0x14e41be41358a76 0x4d602e813506a6 0xdf623782dd0bed 0x17da29cc081018d))) (q (q (w 0x14dc1be466788de 0x21c0664135826a 0x212e09f815a8d9f 0x5c2438c1810259) (w 0xbdc2f4489d8302 0x208c37342f785f2 0x14e217cc4cf0736 0xbc418e45398122)) (q (w 0x250e0ac82411047 0x2d20a6c60f0299 0x9fc1a2460f84d2 0xcc445a882e92a7) (w 0x255e0e182bc92ab 0x1b3a4acc5770c39 0xb742f946cf851e 0x257616b85f292b7)))) (q (q (q (w 0x17c24afc1a70561 0x22943ec896188d6 0x24b229bc1350a6e 0x204c0b8816d07ee) (w 0x196c3ec48a586a6 0x7ca496c537026a 0x193c496496380ee 0x11842fb45378a6e)) (q (w 0x113c2ea852c925b 0x259e05580cc92cb 0x25a62a985150a81 0x14924b5c5530be5) (w 0x174166496d86b2 0x25c6123816092df 0x25ce2c785910d15 0x14fa4bac5d50a61))) (q (q (w 0x99c0f249778a2a 0x25e62f388730596 0x18ca4bdc58d0a65 0x1e64409497d8bfa) (w 0x146c21e48138f1e 0x260618f87fe92ff 0x260e09880350259 0x9ca4c2c5530bed)) (q (w 0x77c16449878156 0xbee09e82fa9313 0x56a4c5c45f126d 0x15dc292498d827a) (w 0x26462bd8624931f 0x217a4c9c6250fd5 0x15c2a0485f84ca 0x265e07f843c932b))))) (q (q (q (q (w 0xe3a4ccc5e50571 0x179415e499b86b2 0x267e2118996933b 0x116a338c6710021) (w 0x15442a049a189b2 0x1d41c749a38a2a 0x269e1b4844e934b 0x5c24d4c3690a65)) (q (w 0xcbc19449ab8156 0x1ff413382cc8653 0x245c15e49ad8536 0x26be26c8456922f) (w 0x5c24d8c31f059d 0x26ce19682cf04d2 0x33a4dac3290ff9 0xec0b049b78832))) (q (q (w 0x23064d688c09373 0x10ea4ddc55d0be5 0x145429e49bd8952 0x270601c843c937f) (w 0x236a4e1c5fd0c69 0x271632386450b3e 0x20ae2cb814d1056 0x188c4e3c5dd0a49)) (q (w 0x8ac19586449393 0xf440249cb91b6 0x183e02c860e900b 0x16a2309c5750c25) (w 0xd4c1bd45a98ae2 0xdfe1a9837e86f7 0x7120f2c1a103c9 0x15c443b41c5833e)))) (q (q (q (w 0x273616a883690ef 0x217a4cfc463133d 0x159c2bc485f833e 0x73e0cc81ce8af3) (w 0xa620e8c19903a1 0xd241ad42998336 0x16562b4859486b7 0x6b22c9c5690b25)) (q (w 0x65c0d741ad832e 0x14e60c68538835f 0x229246cc22111b1 0x13241f148a5830a) (w 0x25ce2b4897287c7 0x42336c66d0021 0x19ac00846638cc6 0x19ae353821c8023))) (q (q (w 0x872353c6a90439 0x1adc14c421d8d5a 0x1aa6365839a8533 0xe6a356c6cd0735) (w 0x1b4c1cd46b78da2 0xe6e36a839a8d97 0x1be2341c7090d05 0x1c2433546cd8e12)) (q (w 0x1aa638486a88cd7 0x1b7a34bc70b0d2d 0x1c2c33146d18e16 0x1a9e38586a68cc7) (w 0x19ea356c70b0d59 0x1c1c34c467b8e0e 0x1a8638386a08d33 0xa62362c7070d89)))))) (q (q (q (q (q (w 0x1c0437f42998e0e 0x4638080108da7 0x1ada10ec7010439 0x1bb433a46b78e02) (w 0x19de37686768ceb 0x1b1a33fc6ed0cfd 0x1bb436d46c78dda 0x1b6e37686e28dab)) (q (w 0x19b236fc6ed0dd5 0x1bb4365466d8dda 0x1afe36086be8d97 0x1a9234ec6c10d39) (w 0x1b0434046a58d82 0x1a4e36086928d03 0x8a35ac6c10d69 0xe9401146c18f66))) (q (q (w 0xd561aa8022874b 0x8a1a8c3510045 0x1ec401146e38ea2 0xd1e1a380228dd7) (w 0x8a1a9c3530045 0xe7c011435786ae 0xeae1d58022873f 0x8a376c77b0045)) (q (w 0x1efc01146f98f76 0x1c063d180228dff 0x8a383c7ab0045 0x1e9c01147098e6a) (w 0x1cd63c780228e17 0xeba011c7190045 0x1d541d740218042 0x6600c83ae8e33)))) (q (q (q (w 0x1c6200ec01d075d 0x1da436043af8ed2 0x1b8e0ca86e28d83 0xd1a375c7670dd5) (w 0x6941ab43478ea6 0x1bb63a486ec86af 0x1bfa37cc7710df1 0x1d6438046ff8eea)) (q (w 0x1c1e3b087068e03 0x1c2a384c72d0e11 0x1d3439a470b8eba 0x8e38880228e33) (w 0xaba388c8f3059d 0x263c30e47358bae 0x110421e848d0bc6 0xa5c14a88ac8ea3))) (q (q (w 0xac415681ab0eab 0x7401087b68ed3 0x15023bdc7e70032 0x104c2e1478f83b2) (w 0x93431347a38afa 0x6e414f82bc8f4f 0x1ec619482ca8f57 0x19a23d9c3690f29)) (q (w 0x1134228842106d6 0x1efe0db82bc8f77 0x23ce43981d706a9 0x165c4c7c1d90a7d) (w 0x27462af8515139f 0x10fa4e9c4b70c55 0x163431a49d586b2 0x276601f82b893af))))) (q (q (q (q (w 0x22b60e481cb1159 0x21ba4edc6070c89 0xa7417d486f897e 0x277e318850093bb) (w 0x182427284291151 0x278621580dc9153 0x278e077813b053e 0x279608780110d11)) (q (w 0x1ae24f3c4e30ef5 0x19f2186c30d043a 0x41421d40118022 0x1dea35cc4b70cfb) (w 0x1bfa4f4c4eb09ca 0x27ae3f78019003a 0x27b605380970189 0x22ca4f7c077023d))) (q (q (w 0x18643f448b381be 0x10ea4f8c5670ada 0x15b430b49f381be 0x27de300861a93eb) (w 0x18d24fcc4b50ef5 0xafa4fdc25704b2 0xd8c1c649fd8536 0x1b5e35486d693ff)) (q (w 0x229a4c3c32d130d 0x192c4ed4a018c96 0x27d62b389f49407 0x28160cc819703e1) (w 0x27da503c2310c39 0x440734a098602 0x282e02885308023 0x282a506c3e50a59)))) (q (q (q (w 0x1dc0f84a0b809e 0x15b42b48632941f 0xc8430286369423 0x2856211843e9427) (w 0x131428083db0c65 0x2866190833e942f 0xd4250dc0d30021 0x1dc0904a1d8086)) (q (w 0x2886204838e943f 0x281a511c02d03e1 0x41c37c4a07846a 0x289e0f182d0944b) (w 0x28a62118105087d 0x2872515c31f0c6d 0x12ec22d4a1d833e 0x181431a4a2d86c6))) (q (q (w 0xc5c2c18834945f 0x2b420880ca9463 0x23ee2c688fa9467 0xb4251ac64b1049) (w 0x1c142c94a37838e 0x28ee2cb853e9473 0x1aba50cc3011431 0x27f251ec27704f6)) (q (w 0xd0a51fc1050632 0x77c29f4a418646 0x743804a438b36 0x29163e380210032) (w 0x191235ec6bd0649 0x181c3258a310652 0x291e211845c9463 0x8aa524ca130d15)))))))) (q (q (q (q (q (q (q (w 0x182c3144a4b864e 0x293e1b1845a949b 0x31a528c0910195 0x294e05684110306) (w 0xe2a52ac60b0c49 0x296621e8a5786b2 0x14f252dc01d1439 0x271252ec6410bba)) (q (w 0x12fc36549c58666 0x12fc4854a5f898a 0x844f54a61898a 0x118421d49eb8fde) (w 0x123427f4a638846 0x299e1fa864894cb 0xae2203c4070a05 0x1172534c1a3033e))) (q (q (w 0xde422c4a6b86c6 0x29be14380ca94db 0xd12538c0f306a5 0x3cc21e4a738612) (w 0x27664ec82ba94eb 0xd52241c4830c25 0x2640b04a778856 0x1604259881c94f3)) (q (w 0xa1c05580ca94f7 0x167c199864294fb 0x2a06196898894ff 0x31245fc105117d) (w 0x193c2f84a83814e 0x2a1e0398a20950b 0x100c1c383df0a01 0x2a2e08282be9513)))) (q (q (q (w 0x1922506c3671419 0x1b1c37a4a8d89da 0x2a46030820e951f 0x2a4e1ed83d70a59) (w 0xe1a54ac6fb0b29 0xd1254bc34b0692 0x15644e74a9984fa 0x14f429b853e939f)) (q (w 0xbd430945378c5a 0x5e44a8463d8c7a 0x5ac13680b49537 0x196431140b582da) (w 0x2a7e25d844a953b 0xdfa550c4a90881 0x116426b8aa380ae 0x1544ca4aa588ae))) (q (q (w 0xb3402a812e932b 0x2aa60ee82ce954f 0x174135853b03c9 0x2ab603d86ec9557) (w 0x1162557c55d0bed 0xfcc1bf4ab190e6 0x4c2559c45908ae 0x256255ac07b030e)) (q (w 0x15243c0495985fa 0x2ae604b80ce956f 0x1fda55dc425087d 0xb3c0e38abd92ea) (w 0x15243ff8abf863e 0x6fc2904ac186d2 0x147421f4ac38afe 0x17842f38629158b))))) (q (q (q (q (w 0x4d429f4ac78576 0x145429041358a7a 0x2b2e32789ba9593 0x2b362a985150a3d) (w 0x1162567c10712ad 0x78c4b44ad18846 0x2b5632a89ba95a7 0x2b5e2a985150269)) (q (w 0x1eec084810b0ce1 0xfa256cc90b0736 0xd6421c43e387c6 0x2b6e22f883287d3) (w 0x23fa56ec4a90c55 0x90406248ff862a 0x2b8625e84fe95bf 0x281c1a24ae3891e))) (q (q (w 0x1cc38b4a078612 0xd2c20084190712 0x17f42ed4ae58692 0x2ba620c850e95cf) (w 0x2cc0b84aeb8cb2 0x2bbe2cb864095db 0x2bc61a6834b1135 0x2146211846310a1)) (q (w 0x2bce54b84010a15 0x2bd61a6834b089d 0x2bde2ce84dd0c8d 0x2be60108019068d) (w 0xe2a57dc0610715 0xd241a58afd8a9e 0x2c063bc806115ff 0x712581c54f0ef1)))) (q (q (q (w 0x1dc57f4b058492 0x2bb626f8aec960f 0x191a584cb070ef1 0x13bc3234b0b89c2) (w 0xcc0954b0d8b3a 0x1162019c0f502c2 0x115a587c45707e6 0x21c0944b1188c2)) (q (w 0xf2c21e4b13830e 0x166c2e34b158876 0x2c6632487bc962f 0x1e8258dc58d0a59) (w 0x155c2f84b1d8896 0x2c8626d87a0963f 0x2c42591c4a70881 0x196c2f84b118846))) (q (q (w 0x6142864b2588ca 0xd341a5844a964f 0x2cae15a85209653 0x206c55085190be1) (w 0x1c5c14785ca9037 0x14b420084090b1a 0xd3c1a4834b070e 0x2cb607c812a8b97)) (q (w 0x2152597c37508b9 0x108c2318b3181f2 0x2cd60c08b2c9667 0x115a59bc0b102e1) (w 0x2bfc3bc4b398bbe 0x15ec24686229677 0x2cfe213843a967b 0x295257cc01d15f1)))))) (q (q (q (q (q (w 0x1ebc57c4a558af6 0x2d0626f850a95f3 0xe2a5a1c4ab0875 0x1845a2c3490696) (w 0x12ec2258b20968f 0x2b9a590c34d0696 0x188a573c34f069a 0xf0c1e384390bbe)) (q (w 0x2d260c4850a878f 0x115a5a5c1850a15 0x3b41a34b4d8852 0x2d4657887a4969f) (w 0x2d3a5a9c3070555 0x2640674b4f81fa 0xc644214b55882e 0x2c262af8b0896af))) (q (q (w 0x2d662e683ef0b89 0x2d6e3fd82fd067d 0xd1a5aec5a10b89 0x20ca5afc07f010a) (w 0x115a419c0ff08c6 0xb425b0c42909ca 0x63438b4b63863e 0xb3c150885e96cb)) (q (w 0xb641088213059a 0x153c3d4877903b2 0x10f25b3c7af0a92 0x2dae2118b6981f2) (w 0x1542918037068d 0xb2c16785e50546 0x2cee16c8b3a96db 0x2d7c5b7c2a30599)))) (q (q (q (w 0x153c3d4877903b2 0x2c1428f4b5f8a92 0x2dc62f18b058a46 0xb743da82d91601) (w 0x2dc407e88529603 0xb5416c8b0116d2 0x148c06f88ce9603 0x2db414985e5025e)) (q (w 0x226c3de8331105e 0x1e84580834d0696 0x27343de4b6d96d6 0x2db43c6844b0986) (w 0x2dac3d0834d0696 0x3e40964b6b8f4a 0x2c045b5818916db 0x179c55389789603))) (q (q (w 0x1d45b2813096d7 0x157c3bc8b4500c2 0xb42580cb010a8e 0x2dce2f38b658662) (w 0x1d438b81871659 0xb643bc8aff00c2 0x2bfe58082dd0f6a 0x5342bf81df0455)) (q (w 0x1d4c2cb851f0a7e 0x12ec2a885150f5e 0x2cb62318afe9603 0x2cb43d08b010895) (w 0x1e82580c34d0696 0x1ef457f8af108c6 0x2d7c5b34b019602 0x2c0423687a4965b))))) (q (q (q (q (w 0x19644214b0195fe 0x1e433a86a296bf 0x1c0f580b9039e 0x192c31140078016) (w 0x165203cc6070af6 0x14c4296867584ba 0x113c08686890da6 0x2c1a683970696)) (q (w 0x1524088834f001e 0x118c3d287a11136 0x1a261a6834b08da 0x191432485ad0a3d) (w 0xcc441785e10bca 0x226c22587bd0976 0x2bfa369c34d0696 0x2c0658087a90d12))) (q (q (w 0x1e943d0855d0da5 0x1ed416e847108d2 0x2552234caff1602 0x12ec26187bd0b2e) (w 0x1b4e23785f488e3 0x20724aac4a90871 0xb3257fc4a90c9a 0x3fc15e4b0183b2)) (q (w 0x15402b8ab096cf 0x11bc0c08b6c9563 0x2d1e5a3813096db 0xc1c3c680f910b1) (w 0x964003485985fa 0xd14298852d152e 0x1a245a28b4702ea 0xd2c2a385510f52)))) (q (q (q (w 0x2db43da8111069e 0xa4c156400790b2 0xc7c3c68b758596 0x4bc19f80df01fe) (w 0x112a5bbcb4500c2 0x1e8434487a908e2 0xd2c23684630f4a 0x11c65b687b5069a)) (q (w 0x11c45a3817516ed 0x21645b687b5165a 0x151c5964007800e 0x1ea418f8a2688e3) (w 0x7b41498531067a 0x2d3c15882ad03d2 0xc1c1a7834b01be 0x153c59d82d50f1a))) (q (q (w 0xb743da82d90ef2 0x61c030812b000e 0x1de459d80750e2e 0x1c16e87b505b2) (w 0x282451e83448d13 0x43427a84f90cde 0x1e943d08af50896 0x2a5c344846d08c6)) (q (w 0x1ed43bc83070a9e 0xb5416e82d90f1a 0x1d3c1a6834b000e 0x444007800b0f5a) (w 0x3e1988a02800f 0x112c44d84bb0f7a 0x1e943d0834d0696 0x2bca344c46d08c6))))))) (q (q (q (q (q (q (w 0x2c8425486890312 0x2c723d6c0070f72 0xfe41e68af909c6 0x276c32186230976) (w 0x181c234834d0696 0xcc400387b90c96 0xf3600387b9096e 0x1394275835d15f1)) (q (w 0x226c3d0842308ae 0xd341a583cd0f7a 0x1a243d687a508d2 0x1ed2003c0070f72) (w 0x1c2a3866708e2 0xb6458187b4879b 0x1e00383cd05ba 0xf360dc80eb0579))) (q (q (w 0x712234c6a103a1 0x13cc2394471848e 0x15242984689800e 0xd2c0e381d90f52) (w 0x18bc58c47ad869e 0x14b2317c4bb0b1a 0xd3c1a588598a92 0x16c0c2817095e7)) (q (w 0x14fc2a083f511ae 0x18bc57987a90aaa 0xa4c2f085e50bb6 0x12ec1a7834d05a2) (w 0x1b54351462f8f5a 0x164403981cf0816 0x2bcc2988a970716 0x2c1cb834b0a92)))) (q (q (q (w 0x1ccc1c9834f0692 0x15fc2904393800e 0x1ea428a85550dab 0x1ef411581b50726) (w 0x18bc198832d064e 0x1a243d28b070ef2 0x112c2f587af0ea6 0x1c399834b069a)) (q (w 0x184444543938f42 0xd7450e822b15f2 0x1d4c290851f036a 0x231457c462f8f5e) (w 0x18bc2bf857d0456 0x14fc1b983790b36 0x1ebc3a985151346 0x1de40ec85590846))) (q (q (w 0x18be0038733160e 0x172c2e3857b0cb9 0x1c142ca862d1612 0x97420081cf0d4a) (w 0x14c454b828f0b1a 0x2d1403987170a5a 0x1de431787a90a92 0xd2c22f87a5160e)) (q (w 0x17ac1a7800b072e 0xe4e1c980070e66 0x172e16981b91171 0x18be0038b070e65) (w 0x71c2c688b516c9 0x14f2344c5310a5a 0xcac4ee47178aa2 0x8ac46d890d0f5b))))) (q (q (q (q (w 0x29da45ac28d050e 0x231622d845706f2 0x2776257809902b1 0x29de0dc829d0571) (w 0x22ec2cd82850b89 0x11dc1cd4a978c56 0x165c2a14af3877a 0x2c0e02181c495f3)) (q (w 0x1484583c51f048a 0x15ec42186230bba 0x9740e74b098caa 0x1e3a58cc52d0a62) (w 0x45c2804b1d8a2a 0x41415e4117871a 0x8ac45d8a4c9643 0x740108708949b))) (q (q (w 0x19ca596c73f0032 0x2cee213867381e6 0x8aa5a3c329125d 0x188c1268b4f85de) (w 0x1d541564b778c4e 0x6cc144820e8eab 0x119c22d4b798106 0x2c762aa8b1c96f7)) (q (w 0x2d4a5bec3690a61 0x1d2c5bfc1970336 0x2e0e16e88709703 0x292a5c2c6ad0d09) (w 0x1dc5024a4b837e 0x2e1e0bd89ee940b 0x24325c4c3590a4d 0xb5c4d68765032a)))) (q (q (q (w 0x1d940ca8a4a9717 0x26b414d8b8b0572 0x2df215cc92305ae 0x265a525c19d0332) (w 0x3dc460499788de 0x2df616a8765032a 0x1d1a5c5c48d1105 0x2e362a38a050abe)) (q (w 0x1efa5c7cb7d0e56 0x1b342ca47bf820e 0x2e46502872a8d9b 0xc9c115824113b1) (w 0x1b8c0db8035042a 0x26b43fe81d701de 0xa6c3b28195059a 0x27662e582d3171e))) (q (q (w 0x1d1a4bbc1df12ed 0xae43b589d90a9e 0x2e3e525875e8573 0x27643a38b7d1721) (w 0x8437142b98572 0x17ca4ecc019003a 0x6fc4924b7d8ac2 0x2e4e2cb892e9723)) (q (w 0xe1a5cac2fd0c51 0x193c2f94b978776 0x151c2a98b8e9733 0x17f42618632971f) (w 0x2e762bc86189737 0x2e7e29f83f511ad 0x292a5d0c07f0251 0x153c0f84a4b8a92)))))) (q (q (q (q (q (w 0x2e0615c8b809747 0x1d9425a84a313b1 0x2e9e5cf878e974b 0xb2229bc5970a6d) (w 0xb6c2fb4ba98542 0x2eb632c880c9757 0xaba5d7c64b1321 0xae43a581970336)) (q (w 0x2df616d8b7c9763 0xbf45d9c0df0561 0x2ede32b8960976b 0x2b325dcc2fd1321) (w 0x2c242bd8bbb8866 0xae4502854d0ebe 0x17c439582db0e8e 0x2e043b785f312b6))) (q (q (w 0x2ef62ef843e92b7 0x2e043b7865512b5 0x51c06e495b971e 0xa0c4b34b8f884e) (w 0x2efe25b88428507 0xaac5c0876f05fa 0xae43a581970336 0x2f0e1f685109783)) (q (w 0x2f045c086590edd 0x107c30185da978b 0x21f25e3c19d0336 0x14045e4c337021a) (w 0x2f2e261800d0012 0x13fa5e6c3b5092d 0x2f1c5e58bcd1792 0x1b9432587730986)))) (q (q (q (w 0x39433c86810d06 0x2f143ad8bb10556 0x24002819b1782 0x2e043b78197001a) (w 0x2352002c2b90e96 0x22944df40098986 0xf3c5258b8d0ebe 0x18cc21f831f0b1a)) (q (w 0x1d942e8841d1006 0x1dbc25b895b0ed6 0x19645dc400d9702 0x342ed86838bf6) (w 0x12dc0c28161033a 0xbf406f8b810ede 0x2ec40cd81970556 0x3600282b90e96))) (q (q (w 0xae43a586830555 0x2c72341c19b032e 0x743af874706ee 0xf3c3718a4b00ee) (w 0x111c21f811f007a 0x1d9434185db083a 0x4fc09d8161033a 0x1dbc25b818502b6)) (q (w 0xaac17e80df1702 0x1d2c5d8819b032e 0x144ad876b0572 0xcb40b84447801a) (w 0x25c371822b0152 0x111c0bb870f0122 0x4ec09e800d0976 0x1d6c0c2816102b6))))) (q (q (q (q (w 0x12dc15582fd0012 0x6540cd8bb101be 0x2e043b781970eca 0x65600282b90e96) (w 0x285c1eb85d11135 0xed436e86a90d07 0x2f1c0bd8501179a 0x2e043b1874f0986)) (q (w 0x1c3a371c195000a 0x12ec0ba817715d6 0x1b8c3ad800d088e 0x2e043b78195091a) (w 0xa8417d4005800a 0x6562008500801b 0xbf45d742fb8976 0x143b986070556))) (q (q (w 0x2e043b781970336 0x14da002c2b90e96 0x15742f844478aae 0x19545bf876e8a6f) (w 0x23722f8c2b90e96 0x1d5c2f886e38aba 0x1d944ec45f1800a 0x17341f785a88e9f)) (q (w 0x12e431147638b8a 0x1dce12082908ecb 0x256e211845f1379 0x1dba4dec54f1409) (w 0x2f043b7cb810c96 0x1d3c1b98b1c93b3 0x18a450a860906ba 0x143ab84b70af6)))) (q (q (q (w 0x4fc30985e8940b 0x2764502865c9497 0xaac17e85490ebe 0x143ab845f01be) (w 0x2f044de8747055e 0x65c0cd85f10ed6 0x19724ecc2b90e96 0x143ab8bc108be)) (q (w 0x10442e34b7f8be2 0x14bc304858d0e9e 0xd74147875f0ff6 0x1c3c2af8a050af6) (w 0x12dc50a8359150e 0xbf40ce819916fe 0x66c15780df0556 0x1d1c22f875b032e))) (q (q (w 0x1d2c2f8876b137a 0x276400287570572 0x4a20cbcbc10ede 0x118c395419985b2) (w 0x65e0028757032e 0x11641f98ba50875 0x1d5c211819708ae 0x165d880df000a)) (q (w 0x2e4a003c0070e65 0xf141e341978c96 0x6760c889dc8337 0xf3215cc56715e5) (w 0xb645d043c785be 0x17c6250880e879b 0x2a5a387cae5000d 0x4c046472b8ab2))))))))) (q (q (q (q (q (q (q (q (w 0xa7c1e3408b8116 0xf1e2ae8b08811b 0x2b12399c4b116ad 0x189c315884f0bbe) (w 0x1d1e0828319096e 0x2ada3a5c02114b5 0x1dc455474f8a9e 0x72c03381f08eaf)) (q (w 0x1d7e32688a68eb7 0x17ca3b5c65315d1 0x3cc3d5476f85b6 0x1084084844e8f57) (w 0x832453c369109f 0xda429648ab8ac2 0x275620e89d4937b 0x73a4ecc44b070e))) (q (q (w 0x42422649dd8096 0x1ab437384cc940b 0x2a5e3de87ed14b7 0x6ba538c10714e1) (w 0xdec02f41af845e 0x17a2138c2710b42 0x168c324463b8c76 0x640108022956f)) (q (w 0x1432562c723003a 0x12c43144ae59786 0x2bce26c845c95d3 0x2c2620984af0a1d) (w 0x202a5bfc45f12a9 0xc2430d480b8536 0x2e360bb8a989703 0x56c136824b169d)))) (q (q (q (w 0x9b60b6883f02b2 0x2d3e30184c70c65 0x1a2a5c9c18b02d5 0x2e8600284c70992) (w 0x13fa5d2c5e3087d 0x23ba5d8c501076a 0x144b948ef800a 0x1da6002876892e7)) (q (w 0x197a456c0051159 0x14331465f800a 0x19c600286708cc7 0x19b2334c0050cd1) (w 0x14357466d800a 0x1ac600286b08d5f 0x19aa355c0050d55 0x14353466b800a))) (q (q (w 0x876002821c8d4f 0x27923ddc0050f75 0x1452449e5800a 0x1a2e002868a9493) (w 0xc3251ec0051479 0x14008430d800a 0x286e0028a1a8023 0x1d5256cc00515b1)) (q (w 0x10042e64005800a 0x100c345475584ea 0x2f0607886ec9773 0x1f225d5c5611755) (w 0x1cda5e1c74108c6 0x2f0c5e2c46108de 0x1fc0eb82129787 0x1ade35b86e0978f))))) (q (q (q (q (w 0x19b435746e1979a 0x2f2e1b685309793 0xdac2c986690df9 0x2f3e3fb889b07c2) (w 0x14fa5e8c8090599 0x2f4e28a81d90aaa 0x171a5eac4090e4d 0x1a6a5ebc249047e)) (q (w 0x73a5ecc1ad0cda 0x1c2a5edc6ab0d42 0x1f4c0108019003a 0x2f7e338839a97bb) (w 0x2f8625c84a51659 0x2f8e2018365070d 0x115a5f2c55f0b89 0x17843114be78856))) (q (q (w 0x93c12681608c47 0x23e60d088f8849f 0x1b742494be98a86 0xb45ec4beb8d52) (w 0x112a5ecc2ab055a 0x1a125f6c4c906ca 0x87435e46858cc6 0x1af616988f4843b)) (q (w 0x76e0ed83790a81 0x2fbe26084bd1215 0x23225f8c2590b25 0xb6c16782cb03a6) (w 0x2fce19486489193 0x10fa3dfc2d30f7d 0x7642a24107820e 0x15bc2ba862497eb)))) (q (q (q (w 0x2fe626187fe97ef 0x14fa5fdc05711ad 0x17429e4bfd8aa2 0x15cc2b88bff8a7e) (w 0x78c4b785449803 0x1b024b7c5730ae2 0x3dc39f40db81b6 0xe3c0d3896c9807)) (q (w 0x25b62b9856f03ea 0x30162b885751519 0x15d4603c4230bd1 0x302e14d8c098ae6) (w 0x7d41c581a71711 0x1f72607c077181b 0x1fec3f54c118aa2 0x1484581851e9827))) (q (q (w 0x15cc2b782211607 0x3ac07d86c0982b 0x306607b8128982f 0x1f4c32d84190b85) (w 0x15bc2b881351837 0x10742f44c1d8ae6 0x14f260fc5730aea 0x2e22610c5710ae6)) (q (w 0x118c39f4b898ade 0x153c611c1f300ee 0x30941d488d6984b 0x30743f3878504ea) (w 0x30040e382210522 0x15c42b9853f044a 0x15c42ba893a984b 0x4c416a8c149277)))))) (q (q (q (q (q (w 0x18403b873f030e 0x1e1413a854f03e6 0x8841488c1d0fce 0x71c6108c25044a) (w 0x30762b885730a7e 0x3072610c4ab0a1d 0x15bc45e4c1d8aa2 0x15c44c748bd8ae6)) (q (w 0x2ba43f5498f8ae6 0x2dfa574c799060e 0x21cc22b4b7f8846 0x309e2b88bd2984b) (w 0x15c45fa4c1d983a 0xa3c3914bf58ae6 0x26f2614c7d302fa 0xb641674c2b8b9e))) (q (q (w 0xbf41838c12985b 0xb22609c56f0aea 0x69c10282ab0526 0x15bc19e831f0a42) (w 0x81660982750ae6 0x112a617c29b0591 0x22f43cc4c31883e 0x30b2102c2051867)) (q (w 0xa6c1664c358662 0xbfc18286b0986f 0x30ee40187f69873 0x17dc61ec2d71829) (w 0x19a45304c3f840a 0x310e0bd83429883 0x24e4622c92d0f8d 0x24e6237873f02f6)))) (q (q (q (w 0x31142618981059d 0x10042e186550fd6 0x30f42b785711272 0x15c460d8205187e) (w 0x88410282910ade 0x15bc6074939844a 0x30743ee836904ea 0x2604236873e9303)) (q (w 0x30743ee854b0fa6 0x303c22f87c6981f 0x2e241c54c0f8fa6 0x1dc0fa81a7149e) (w 0x1f742a5827509b6 0x15bc6064b89983a 0x306e18382b0981b 0x148261fc2d50f32))) (q (q (w 0x4ac06f8c3f034e 0x15bc60680610262 0x1f742a582750ae6 0xd8c4364c0d983a) (w 0x2e2439f8193181a 0x6ac15541938fce 0x1e645c4c30710db 0xb3c16a8a0b0d0a)) (q (w 0xc7c2ec85d50842 0x1ebc3ff84510896 0x1cfc60e87dd0a96 0x3dc16a812c981b) (w 0x123444183070f32 0x106460684bb0a16 0xa4439f8785030e 0xda44c082250442))))) (q (q (q (q (w 0x1f742a581930f8e 0x19643f58c0f183a 0x15c42b784190b86 0xa4449c87e70fa6) (w 0x8143c282250442 0x2606184868a8327 0xb44606c29b1829 0x34c01689e4981f)) (q (w 0x7d408f81210396 0x152c0bd807703e6 0x311618f8c0e987f 0xb3416a8c130f31) (w 0x1cfc622833d181a 0x1ebc13a8443187e 0x1f9c10287850326 0x303660e87dd1272))) (q (q (w 0x1e64622c1ab03e9 0x1cfc34282d500e2 0xb456c4c478f5e 0x1dc5d8812103ea) (w 0x163c1678c4702f6 0x200c5058633063e 0x17442ea841f0842 0x130c1b487f708a2)) (q (w 0x152c0c98c0d0f8e 0x1ebc2b289390fce 0x1e1460e87dd04ea 0xcc46074193840a) (w 0x64e0c987ef040a 0x190a102c3691579 0x24e619885710aea 0x24e255ec0e91625)))) (q (q (q (w 0x1aaa606c1930b7a 0x13843244c0f8d32 0x15c418f8b0a988f 0x31262ae81929617) (w 0x1e12625c87308b9 0x1dc0fa4c4d8abe 0x1e6414d8c06989f 0x15d44c887eb060e)) (q (w 0xbf40c985bd0ae6 0x264a603c275067a 0x15bc2ba82fd060e 0x1164551812a9327) (w 0x37c628c4631547 0x1e641728993055a 0xb4414985e70536 0x301c18f89b10306))) (q (q (w 0x89411082910b7a 0x312460e81930752 0xa6c5748c28980f 0xb3417e856f0aea) (w 0x8244d88343067a 0x8260c98275180e 0x1fac3ff84bb1841 0x5ec17e87d317ee)) (q (w 0xc7c1a1833d02ea 0x16fc2de827505a2 0x64c16682d50e7e 0xcf22dfcc0d0fde) (w 0x1e6413a831f1326 0xb440c985bd0b7e 0x18c406988068b7f 0x7a403585330cd2))))))) (q (q (q (q (q (q (w 0x14941ac83690716 0x6a419083230d56 0xab419e81a70356 0xa6c3cc89930556) (w 0x15bc2b287850b7a 0x151c13a87af0ae6 0x1fbc60e87dd0326 0xa4c10487c7181a)) (q (w 0x64e0c9855f0b7e 0x8260f2805d15a1 0x26ba2dfc05d08b1 0x11724c9c42308be) (w 0xea42df837f09da 0x16fe2118c1d0326 0x304c3cc829b0bd1 0x118c39f817b068a))) (q (q (w 0x108c4c987d30b7e 0x16fe13a85730aea 0x8120fbc1ff03ed 0x15240c981c71276) (w 0x7da0ffcc1d0fba 0x7de0c985730ade 0x7fe2df81ff0f8d 0x69c16288f50f31)) (q (w 0x1640b882fd1826 0x7940c5833d03de 0x18c43e987850522 0x112c44d81f70976) (w 0xda429885330baa 0x71c13a82250442 0x15240ff87ef0326 0x8220ffcc1d0fba)))) (q (q (q (w 0x1f1c0fb87851846 0x9d4112854903fe 0x64c0e38c1d0fba 0xa4602e837e83ff) (w 0x300a162c5490fb9 0x15344b145bf82f6 0x1cfc3ee81c704ea 0x30740c985bd06fa)) (q (w 0x7dc3c281ff0fce 0x7dc61e85f28327 0x64e0c981ff0fce 0x64a0fbc4610411) (w 0x64e0ff87e70aba 0x25740ffc2db1829 0x23d62fe86188413 0x3052104c2090be5))) (q (q (w 0xb8633382e305c2 0x8220ffc2d703fd 0x19b435142098c9e 0x130c0ca46679632) (w 0x1f4c3e3817b0b8e 0x15bc2b8846b125a 0x1fbc170873f0326 0x6560ff85f70412)) (q (w 0x26f20ffc48f12e5 0x652104c7f70baa 0xbf41a041958aba 0xd060bd834485c3) (w 0x1f1a351c05b06fd 0xfc0e24ae988b6 0x301e03b89fe9807 0x22b2560c4c31581))))) (q (q (q (q (w 0x9407083030616 0x7140f882af0556 0x1ebc2b28221034e 0x2f7a606c7990f0a) (w 0xa541554c1d81c2 0x13142c786329847 0xcfc18f86489853 0x30f62b88575060e)) (q (w 0x197428084bb1866 0x6540bd84f30c2a 0xbc50d4c338e7e 0x4841c7836d1893) (w 0x1e1403b88fd023e 0x140425d8c3d1866 0x15bc2b885c70802 0x19740bd81930f5e))) (q (q (w 0x1cfc2a4861509e6 0x30f2619c1950fce 0x1cfc0bd85010976 0x314e18f8c04987b) (w 0x315633886c906b5 0x1f1c1b4810b0716 0x34c61e840518a6 0x1dc498811f0242)) (q (w 0xc1c19f855f0f0a 0x1cfc2a4817b0f5e 0x1e6261ec1950fce 0x307c3fb4c0b9816) (w 0x302c3e3829b1276 0x19746198c3d0f32 0x307e0ca861509e6 0x171c29e8401180d)))) (q (q (q (w 0x64c2b9856f0ae2 0x15440ca87e70a9e 0x307c3ee8c270f0a 0xda45744c078e7e) (w 0x1f9c2a4838d06c6 0x263c3ee4ae9832a 0x1c8c0398ae9183f 0x100428285070832)) (q (w 0x64c2b785710b8e 0x136c22f850a8a0b 0x157c28245078956 0x34c5e445058fa6) (w 0xc240298323005a 0x7d450c811f0242 0x5dc1a289630686 0x106447e872304fe))) (q (q (w 0x153c3d785650802 0x2ba603b81950fce 0x27ec5e4c66b0de1 0xd141de82350af2) (w 0x17f42b288830c32 0x14ac1c54c279432 0x22b419a802f1386 0x27f40d381f103ea)) (q (w 0xbf418383090f32 0x48406980df184e 0x1ebc2b28a19023e 0x1dc0ca87e70a9e) (w 0x2792619c73f0f0a 0x9ec4564c3d852e 0x7c40fa8025052a 0x14940d381c5181a)))))) (q (q (q (q (q (w 0xda4453838b06b2 0x88415385070f8e 0x1ebc2b9856f0aca 0x1dc0ca87e70a9e) (w 0x14ac0f84c0d8f0a 0xce429289c3034e 0x23f41c7896d06b2 0x1f9c2a785730ade)) (q (w 0x220a629c077032a 0xcec2638c5797d6 0x10740fa8bed0896 0xecc292843f034e) (w 0x1f1c1b4838b06b2 0x314c08284ab0a0e 0x30cc0ba8c0d0f32 0x153c3d785730aca))) (q (q (w 0x2ba403b81950fce 0x1cfc3e987ef0f0a 0x1b5c2054c0d8ade 0x171c6068c108daf) (w 0x1fbc282878515d2 0x15c460387d30ca6 0x141639f81930ade 0x5dc3e984190e45)) (q (w 0x2c2c1a14c0782f6 0x2ba439187ef04fe 0x15c42e48c070832 0x242a574c1930ade) (w 0x1404247849107be 0x19a457487d30a06 0x48402880d3005e 0x23f403b838f023e)))) (q (q (q (w 0x17142a387af0aca 0x15c42e48c070802 0x171462681930ade 0x64c2b785710a0a) (w 0x12344ea45058e7e 0xda400487f70716 0xc845ad49d58986 0x140a574c56f0aea)) (q (w 0x2d6e202838f0772 0x159452f8a3d187d 0x30360ca87e70f5e 0x28f41b6866f021d) (w 0xbf41ac83450716 0x13fc2468629087e 0x1f1c2118ae9181a 0x15bc2b2857513aa))) (q (q (w 0x34c06f864b0fde 0x153c5ad811f0242 0x6543f3878500ee 0x19643e9873f02f6) (w 0x275660885050fd6 0x1404028802f1881 0x171c20088fd071e 0x4840698b5b13aa)) (q (w 0x5ec03b854f023e 0x192c32c87ef0fa6 0x1ebc2b785650ae2 0x6543f3873f0326) (w 0x27563c285050fd6 0x8dc19182a90619 0xd0c09081f505d2 0x2ba613f8565068a))))) (q (q (q (q (w 0x1fbc58582e117ed 0x1c8c3ab827f15d2 0x1e1428287eb0832 0x172460385c50a8e) (w 0x64c2b7857113aa 0x2cf428142e18e7e 0x100460382e10fa6 0x15c42ba89d50b92)) (q (w 0x1fac39f81930ade 0x30243e342e18a0a 0x176c3fb89d58526 0x11e627f847b08f2) (w 0x304c26189d50555 0x10043cc81a70a02 0x157c2e388bd0a42 0x64c2b9856f0ae2))) (q (q (w 0x1a433186b2917b 0x22f24eac28100de 0x19643f787d302f6 0xb845f287eb0c96) (w 0x64c2b785710a0a 0xc8451742e18e7e 0x35606a811a8a0b 0xe3a39fc4ab087d)) (q (w 0xcc462348bd80ee 0x28be3f785710aea 0x2ba62ff84770c2d 0x2c2e084810b0ce1) (w 0x18625f2c4730875 0x2fd2603c6010606 0x1ff25fac7dd06c6 0x7641674c0985a6)))) (q (q (q (w 0x24e649c87ee981b 0x30460858069023d 0x24ee261893b0fdd 0x30ce2b9856f0a49) (w 0xe1a61fc47310a9 0xd64620c3d907be 0xc8c19086ae988f 0xb8416a87fc98a7)) (q (w 0x305c236812c98b3 0xa6c17082d512de 0x79402a8c1892df 0x25bc16682e1044a) (w 0xb840c4829b05aa 0x75c60b85ca844b 0xb5411282cd05c2 0xb82112c2e10536))) (q (q (w 0xda43ee496f81d2 0x1c8c03a8551071a 0x17142e484010832 0x64c2b785710cb2) (w 0x316e4b786c0982f 0x196460b8c4d0b89 0x1fac0c9856f0ae2 0x1d44b64c178fa6)) (q (w 0x2a924b6c78504fe 0x260c0968ab101b6 0x63c17084670262 0x1c8c4b682d90ab2) (w 0x17142e484010832 0x64c2b785710cb2 0x1fac60b87c705c2 0x28c0b040db8fa6)))))))) (q (q (q (q (q (q (q (w 0x119e23682e08147 0xcf418f8a3703e5 0x1ffc19c8c2692db 0x1c8c20c850b0976) (w 0x4ac030896d04fe 0x123436082a312de 0x1e640c483071106 0x25b63c282e1044a)) (q (w 0x159415881a90ed1 0x1ec051496f8f5e 0xc8c4b780df0256 0xb841d18221067a) (w 0x4aa051c047091a 0x1da439180df00f6 0x28c13d89fb04fe 0x1ebc2b2896d008e))) (q (q (w 0x62418388830bfa 0x1e1423382250f32 0x1102552c2e105b2 0xcc5524ab18072) (w 0xc1c441848d08ce 0xb8411287990312 0x119e23387d28067 0x11c05189fb12dd)) (q (w 0x260c096896d01be 0x220c2fe878508ce 0xc1c17080330312 0x8a430a831d0f32) (w 0x1f4c06d82250442 0x4b403f8c5a8147 0x28c23381311306 0xc7417081890066)))) (q (q (q (w 0x88411480db0c2a 0xb1a019c7d3044a 0x1ec42940a38206 0x8960e3853281b7) (w 0xce3e98033145d 0xcc0ca854f0fcd 0x6542a487e6858f 0x8bc15544678066)) (q (w 0x1e142338c1e8fa7 0xce0198547058e 0x1fdc1b187170fb9 0xc7c163c8031136) (w 0x130c2b9857118b2 0x1c8a233c0330fde 0x5d40c385010812 0x33c2dd8c148e2f))) (q (q (w 0x29c36080810122 0x64c0be87230276 0x23ba429c03305c2 0x1a2c301841f0fee) (w 0x100c609834504f6 0x5b442985011762 0x159418f832302e2 0xea427984f10f5e)) (q (w 0x130c5098443075a 0x119c3cc87850066 0x15c416348538fde 0xb1e01984c30ae6) (w 0x17242008b3d09f9 0x15c42ba82c710a6 0x1fbc26181930ade 0x2fc0b042c78066))))) (q (q (q (q (w 0x123420d817101f2 0x1ffc44185c9063e 0x1fac18e865d060e 0x8a42b88221058e) (w 0xb840c9856f0746 0xeb41d484f309e2 0xcc3f784c30886 0x2fe0ca84670f32)) (q (w 0x2fc110c18105c1 0x8a62e7852e817f 0x30340e382050fb9 0xb1e17082d9185a) (w 0x200c44d87f717e9 0xcc26182c7063e 0x39205fc7ef017e 0x1a12163c6ab0cf6))) (q (q (w 0x72c2ec842110da 0x1ebc3fb8807040a 0xcc49d82e10222 0x14f460088d68747) (w 0xc1c1d187dd0aa2 0x15cc3c2864b0fd6 0x27343cc862d1272 0xb8422183a90ae2)) (q (w 0x71c61a43a3817e 0xe8c4e787dd040a 0x2fc49d82e10ae6 0x124420340bf8066) (w 0x2044f186c08747 0x16fc094872300aa 0xcc170817502fa 0x1ff4166831f067e)))) (q (q (q (w 0x1f1c170829b05aa 0xa4c51b43ad817e 0x3142203c2ab03de 0xea40e382d10bce) (w 0x4aa1d4c0df05c2 0x37c170806108c6 0x108c231885488cf 0x7cc19c8c270fd6)) (q (w 0xb8406f83a908ce 0x88418f80bf0f8e 0x175c0e58bca8443 0x1f7411082ad0ed2) (w 0x15940d48c150aa2 0x1e141d687990f5e 0xe6a110c7ef0646 0x2ec435888ef08f2))) (q (q (w 0x175c19c827b142e 0x88415584070ba6 0x15943f78a130646 0x1e64019831f0f5e) (w 0x15d45468785075a 0xc7c05f87c70ae2 0x2142af82148443 0x75c15586c1034e)) (q (w 0xb2c16782930546 0xb840c9822105b2 0x88618f83ad0f32 0x266a1d4c5511829) (w 0x163c5248c33080a 0x1ebc2b2863910de 0x7b41d487dd0066 0x1fbc49482ab034e)))))) (q (q (q (q (q (w 0x2fc3e38c050753 0x88419e827704f6 0x101e3c283ad0f32 0x9dc20383310751) (w 0xeb43cc833d04f6 0x211a1d4c7850442 0x3d415686c10526 0x1c8c5898abd01be)) (q (w 0xb64019833f02fa 0x1e6411083a905c2 0x302c3e34221875a 0x21bc4b943a9817e) (w 0x15443f787dd0c72 0x13f419b84050c96 0x2fdc314848d09fe 0x1ebc2b78575182a))) (q (q (w 0xc14153803305fa 0x88418387eb05fe 0xa4c46742218752 0xb640eb88470416) (w 0x1b04170807f0326 0xb8406f80f501d2 0xeb615188b08417 0x2f1a203c6c10856)) (q (w 0xb640c984070abe 0x1c5c170419385c2 0x21409440338066 0xcc17082d90326) (w 0xea405f87c70416 0x15c22e40338442 0x118c25d89368327 0xb8405f87c70417)))) (q (q (q (w 0x123428140338066 0x118c49b40bf8812 0xcc2a787848443 0xb12170c1950fce) (w 0x1f9c0198547131e 0x472019c2e1032a 0x7d20cac0670216 0xdc422742c58062)) (q (w 0x792170cb0b0ce2 0xea60b8805904d2 0x13840c28b650662 0x10ae1f0897c880f) (w 0x1daa233c4c90896 0x194c323447989c2 0x15962cb84e10662 0x7422b7c331032d))) (q (q (w 0x15c60f881f504aa 0x18ca029c05303e1 0x1cca2b9c6290bf6 0x18045ce45758cb2) (w 0x180430c45bf8de2 0x1c5e11b81f48d83 0x22da391c82f0f3d 0x140a399c5670ada)) (q (w 0xb54432476b82f6 0xc04360478581ee 0x11a623486aa8f33 0xb123d7c5e505a1) (w 0x78c2a042c58056 0x17ec51582ca8f8f 0x1f9e0138a228fbb 0x1fae013802d03e9))))) (q (q (q (q (w 0x11e23f7c2d50e85 0x232c3f444798322 0xc1415848478ace 0x180c1cd48538352) (w 0x219631c863707c2 0x1a12436c23503e9 0x29c02f48cf800e 0x18141748636926f)) (q (w 0x15442cb89be9273 0x1c0d586849277 0x25b62bd85248d0b 0x25be4f883070fd1) (w 0x233a4c1c3031845 0x1a940e8498f81a6 0x266e1b283690736 0x1e2511c3bb0c39))) (q (q (w 0x1640f24a2f891a 0xbf44af89c8951b 0x3a4afc57b1086 0xff432449c98976) (w 0x13402943fd82e2 0x13c02481f080a7 0x11c2029c053089e 0x68416444718076)) (q (w 0x2e541564aa58346 0x2e561dd8578957b 0x2e7628a859717f9 0x2f1e1b5806b0715) (w 0x2f2e32586590fb1 0x147a5fac6590f25 0x3c3cf4bf78bba 0x30062a8851e97fb)))) (q (q (q (w 0x1e52602c5150af6 0x30363cf8c0b973a 0x2e72609c5890389 0x14546004c15838e) (w 0x207e3ca881f1803 0x1c42115c0330455 0xcc47b47118066 0x230601988c091ef)) (q (w 0x243245dc0331175 0xcc452490d8066 0x20ae019882a914b 0xca242fc03310bd) (w 0xcc18843298066 0x272e01989ca8623 0x1ec24dac0331369 0xcc00c47b18066))) (q (q (w 0x76019801c8033 0x28c2010c0330041 0xcc45f4a318066 0x2dde0198b76917f) (w 0x1caa5a3c033168d 0xcc45a472b8066 0x29360198a4c916b 0x1d2a136c03304d9)) (q (w 0xcc464474b8066 0x2fce0198bf29193 0x23e25f4c03317d1 0x27d43f440338066) (w 0x1dd45ce876091f3 0x9d40f74c178342 0x308e00c8718983f 0x309e12e825b1385))))))) (q (q (q (q (q (q (w 0xa1c616c59b130d 0x8437c4c3383be 0x8400e8706986b 0x746114c4d8032) (w 0x1b52628c0211847 0x316e2af8c59836a 0x157c0da857f0a4d 0xe441ca84cc98bb)) (q (w 0x6401086ec899b 0x31865058b1898bf 0x1872631c0910089 0x174c1554c65860e) (w 0x6400e8c3498cf 0xbfc18286ae986b 0x31ae37b857898d3 0xaf2636cc670c35))) (q (q (w 0x2ada15ec1a3033e 0x22ec4124ab78666 0x18ac2528bdc904b 0x167445d858310c6) (w 0xcbc325875d0652 0x31be182868a90c7 0x26d2638c1b90d79 0x193441248ff91fe)) (q (w 0x26d623b8a5a904b 0x2092031c063023d 0x19343038645065e 0x19141978b76904b) (w 0x3a407a870a98e7 0xa14145822a98eb 0x31e609e822a98ef 0x22ec0b0815b012e)))) (q (q (q (w 0xcb4193822a98f7 0x31fe3c2877698fb 0x9b2640c24f0c51 0x4043844c838276) (w 0x13bc5ee4c8581de 0x139c5ee4c8789ce 0x165c14585c49913 0x7462f4c8b8ab2)) (q (w 0x323614d8b0098bf 0x263645d898d0455 0x1e3a647c57b0e55 0x320a648cb010bca) (w 0xcb44334c83803e 0x1af40d88c7c9927 0x8e415546bd8622 0x18d45f8833c992b))) (q (q (w 0x1964206850e97e3 0x31f4475822a992f 0x326e4fd833c9933 0xcb463e88bb1901) (w 0x32062ee85e505a2 0x324264ec6590a1d 0x15ec5fb4c918ab2 0x242a5fbc80d0abe)) (q (w 0x8dc0d64c9f8d42 0xe1a11bc2af055a 0x14bc3ed43b5876a 0x15ac2b481c703b2) (w 0x2e7e5cf85409943 0x6041e64ca38ab6 0x32965fd8212879b 0x9bc1fa822b0516))))) (q (q (q (q (w 0xb3c2ad88090f1e 0x329e16682a10bca 0x14fa654c1b51249 0x127c3bd4cab8b36) (w 0x8ac46d87ac995b 0x240e0be89028f5b 0x325a657c4df0ef5 0x139c3bd4cb189be)) (q (w 0x27b603e89ec9967 0x32d62bd855f0a41 0x8aa65bc5890455 0xc4453b8999124a) (w 0x846108821504c6 0x2fba492c07f0dfd 0x21ac10849998cd2 0x19542fc42118372))) (q (q (w 0x6c411545638ac6 0x6c615d82c1053a 0x822fcc28913d9 0x1c52435c49f095e) (w 0x5dc08f49ed82fa 0x169c3244a7780e6 0x27164e289ca8b4f 0x32d4042807f06ad)) (q (w 0x6e4046855f0422 0x8462578cac811b 0x32ca257c5151969 0xb7c0464cad89de) (w 0x127c4358c22811b 0x12742568c5085bf 0xfd463b8ca490d7 0x2c0464882a11012)))) (q (q (q (w 0xc8c64d4c2383b2 0xc1c48288b69923 0x32960ec8ca69937 0x1ba2653c13b0f6d) (w 0x76465146e98cd2 0x31f44644ca38a2a 0x32ce48187249193 0x26f25e4cbc90af1)) (q (w 0xcac4754cb98b1a 0x23ae1fa8bfa8657 0x14425fdc32d05a1 0x13845934cbb8826) (w 0x32f609f8158964f 0x32fe0cf81a10419 0x32d2660c17d12a1 0x582661cbad0bba))) (q (q (w 0x31dc5ae4cc585fa 0x2d62189c3131176 0x15ec1898a5518ee 0x32ac11543138abe) (w 0x31f416885e50542 0x2d66204838c94ab 0x8da5aec2db1949 0x13bc4e54ca58bae)) (q (w 0x189c3128be10b06 0x1cb43038a7f1176 0x29fe0cf8cb49397 0x331e1f983eb0a1d) (w 0xb3a4d2c4091349 0x12046284cc984d6 0x65c2c183289997 0x333e12281c4999b)))))) (q (q (q (q (q (w 0x148a668c0af0455 0x2452609c51f1826 0x334e2a3819f034a 0x12ba66ac5a30a7d) (w 0x160c64544af8372 0x8ac0198cd49917 0x307e0e38c1e99ab 0x335e2cb859913d5)) (q (w 0x182c5218cb70c55 0x259a66cc6270bba 0x77c52a4967850e 0x5142454cdb9176) (w 0x3376006822a828b 0x22ec18d859f168d 0x148411f85cc968f 0x8fc2904cdf9606))) (q (q (w 0x12943144ce19606 0xc844b944a58c12 0x8aa671c6370c66 0x33962ee860b1486) (w 0x5c266dc31b19b5 0x16342b94ce798fa 0x12c442145738b8e 0x15445644ce98cb2)) (q (w 0x17d616e85f49593 0x4b2675cc7d0e21 0x182c65b4ced85ba 0x162463e8cdc996f) (w 0x161c3b24cdd8c52 0x33be2738c5e8ecb 0x287a033c067023d 0xa543454cf182f6)))) (q (q (q (w 0x189c65b862a99e7 0x77c5fd4cb79176 0x33de122852499eb 0xf4a2d1c5a312ed) (w 0x6a41554cf98132 0x246e07a891a99f7 0x33d23eec5e10fb9 0x1ac0f94cfd8bc2)) (q (w 0x340603d87b699ff 0x21323dfc29b0f7d 0xb4c6464d0385b2 0x141e0c28506991b) (w 0x207a53fc1a514fd 0x24343d6481f8c2a 0x6c653481b08f5b 0x2302534c64b168d))) (q (q (w 0x60413642bd857a 0x9c62cd827084db 0x272a2cdc5591845 0xdac4cd49cb8c96) (w 0x21961a5886486d7 0x2b1a477ca1111dd 0xc6408282c1096e 0x17e60c185f89337)) (q (w 0x9c2074c0e91905 0xd2c1b5427184d6 0x2196508886486d7 0x3202563c8bb19b9) (w 0x6fc63e4b47834a 0x32060e382049847 0x8aa641c3eb0a79 0x2b1c2ee860b1952))))) (q (q (q (q (w 0x3416039812099bb 0x87c66e4d0782ee 0x328c00d8b5c9a13 0x328e2f082d096bb) (w 0x1d02657c4d5195d 0x3262685c7d519e2 0x5b24d5cc7d1356 0x6ac1574d0d827e)) (q (w 0x9ec49c830c9a1f 0x5ec621833f04ee 0x13bc19985a6861b 0x3446040812a8b4f) (w 0x143a689c1850a1d 0x32bc287440f881e 0x13c4674d15830a 0x2c7a68bc9650a66))) (q (q (w 0xc440d84d198caa 0x1dfc2a587ce8363 0x241619b89049a37 0x2b2268ec5e50595) (w 0x1c42583c515160e 0xca268fc97704de 0x322e32581971916 0x273e64581a5139d)) (q (w 0x1634168831f0c71 0xd8c2a085430bca 0x166a645c4c31136 0x12c43954d2185b2) (w 0x1cae32c8a7f0af6 0x1f3a691c2d91a39 0x15243ca4d258a92 0x69451d87749a4f)))) (q (q (q (w 0x641ab4d298342 0x189a695c01d0042 0x168c66e4d2d8bba 0xfd43968be10e8a) (w 0x2f625f0cb1d17a6 0x2262697c21905fe 0x22664018633142e 0x32da66dccdb19b1)) (q (w 0x34c638e84b71866 0x22c2699c297055d 0x42c22648b1884e 0x34de629833e9a6b) (w 0x34642bd8bbb078d 0x15ec5838b5e9777 0x34ee2548d398aa2 0x34f65dd8cf10faa))) (q (q (w 0x34fe25084b318bd 0x34f669e8bbb0f0d 0x34f669e8bbb0e81 0x3506078842710a9) (w 0xac26a1c03f0881 0x1f720f6c34503da 0x1e9c40e4d458986 0x224456c47a78c0e)) (q (w 0x20760378403070a 0x87c448c5e1158d 0x2a9438882cb1a8f 0x28f2552c5eb05ca) (w 0xcfc621866d05fe 0x351439187ed0f7a 0x3526198831f0bc2 0x247e67588bb123d)))))))))) (q (q (q (q (q (w 0x162431482451591 0x353616585e11a97 0x33ac6a68d491a95 0x4840368195096e) (w 0xb9408d887f0212 0x33aa6a4cd3d0bd6 0x247a6a3c7491a8e 0x351c417878b1a8a)) (q (w 0x12dc3a48ceb043e 0x34f42f582e51a92 0x1a0e34185009a8f 0x29226a3c17b1a8d) (w 0x21bc31c827707b6 0x352c388831f0686 0x13fc2808bb1091a 0x1c3a284c31a8a))) (q (q (w 0x1e9a388c8530e7a 0x2bbc19484bb14ca 0x192c3968607032e 0xb32388c72f0e22) (w 0x40c38481e31122 0x12dc18d88c702c2 0x33ac386821f012e 0x1cb4388817502fa)) (q (w 0x351c2f5873105ca 0x9dc52047119a7a 0xb342c488f68f4f 0x189c31585df0bc2) (w 0x12dc0f682fd1a5a 0x7b62f5812105ca 0xf9a315c58915b9 0xbf4126833f0c46)))) (q (q (q (w 0x1dfc67584a90c56 0x17ac172887f03da 0x287c32c877e83db 0x7b669e871103da) (w 0x7b60f68a1f0eed 0x21fc56e858919d5 0x22460ef8cb68c57 0x33ac25b821f196d)) (q (w 0x17ac172887f14cb 0x17742dd89949a8b 0xa3438580c50196 0x5740818165123e) (w 0x25c18d821f02c2 0x33ac25b8aa5118e 0x17ac172887f0e3a 0x247e0ba81770cb2))) (q (q (w 0x35122b8c1ab0ae1 0x34f40f68711123e 0x247e43f8cea83db 0x2a96048810302c1) (w 0x137c675c0ad02e1 0x5c41f680cc9a8b 0xb943154d47815a 0x2244166462b8bd6)) (q (w 0x18ac17e82ad0526 0x1ce425487310e5a 0x17ac17281ed0e22 0x1c4439c86591a7a) (w 0x156c3b741ed83da 0x18ae2218b5c8ab7 0x8aa388c94705a1 0x12dc647426584ca))))) (q (q (w 0x251e0ec8ba68edf 0xab450b832318dd 0x17642e8841f1006 0x130c6458a131762) (w 0x34b400d8946974f 0x110c25b8c6f99b2 0x48413a8a90991f 0x1d746984a91868a)) (q (w 0x69c548817b02ee 0x2032696c1d90562 0x1234200887b19ca 0x5ec26180090a02) (w 0x34b43a687930f3e 0x21ee64782fd139e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(3,548888),(4,572010485164728345),(6,137451705696443),(7,17114833118),(8,2435204416456364179460),(12,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(25,1040433780048076967),(41,3837314625581896466439),(49,144128933447737351),(51,184665178586136583),(60,17114833116),(69,92369178460297),(70,139100369002649),(81,14765719685),(90,8191282198221545406598),(95,121502544691217),(106,229701174859841555),(109,972861642084851847),(116,999920074293977235),(131,990907379897245829),(139,31435650401713008331137047),(154,9187550532977523703905),(162,9224371956933029675195),(166,140203706269883),(201,999917328870219911),(202,391835709247488007),(203,140204712976574),(204,761196308224704648),(205,1153060607324987597),(206,1013422626436186257),(214,1315075283132653572),(215,1315079681783144452),(216,76471347307691621823561876),(226,810742502202318980),(231,1324083581899038726),(232,1324114368627269638),(237,8560329705974398263431),(242,1035923583082487942),(246,76473081297127651217694740),(251,9187514494830830223527),(255,21104030009139818081447655068085469228),(258,468430992404308006),(260,495453140528382039),(261,14429659231),(264,1117016417478754424),(270,4649056922773817245740),(272,14899929241),(274,752161617890566214),(276,554003234286264358),(277,102266259734690),(283,10773137257317103992836),(289,1153052362061512877),(295,1067474069577007252),(306,860289795288826018),(310,8191345249715840295060),(312,1076477970430886023),(321,7674633757517434462344),(328,126457663250599),(332,1787960941393371154),(348,15053034108739421585474),(350,12349513876),(354,468412297619251205),(355,262460819450183656762079592452),(367,8302030241950336450612),(368,1012666085185398941849200246788),(379,124258908332187),(380,311992929939422362203222278210),(381,122609573044256),(390,2576173060833618229659902002143257),(392,1139514621721690274),(393,1153060606720680098),(404,140200551743650),(405,140202632241312),(416,53330340872217),(419,80273342496835),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(429,178125984538628),(437,32039855025575894637199399),(445,126458200178887),(446,16712007833),(447,126457663250566),(457,14563614787),(461,15053020595190753755202),(463,923326993851793540),(465,563003284902903825),(466,932334193106534532),(468,8486502177488550289568),(469,986377388634980484),(470,14094074003),(471,119860593524899),(474,468425493705179204),(483,1139547609687818408),(486,92919001415815),(497,38387453479846891496267846),(499,12349489215),(500,120960776290373),(510,9408965499558397722784),(515,1148544363917623464),(519,77379554490089513927573649),(533,572025878461669447),(547,140204444541154),(563,572025877991931983),(564,32040297616812779986280454),(568,98967322140813),(572,140202833838225),(577,1144052860663341242),(579,9371954918370892693659),(580,9261251928781256556691),(594,139104060399804),(599,139103724544169),(614,1576329145255452749),(642,8523726907),(643,15101255888),(667,17181909208),(668,936832844864536709),(685,140754200354985),(689,1139547609419415721),(690,17114652897),(695,17114833127),(696,727940178934488086356751859717),(697,5132034007548230358641419695939678),(698,16980385973),(700,200118431744044),(713,1648378493358686254),(714,1648386740299874350),(717,1040449174016172194),(721,140203303690415),(723,140204511453359),(724,1144045712428351662),(735,14315236392937502236716),(741,12148088980),(760,17181941979),(762,140754200232089),(764,95119098388615),(775,113260906021007),(777,1144052860663316666),(783,77682818980673498643841172),(785,1153060608667254963),(789,136904701190231),(791,8120721449),(797,9482775003198496850098),(798,1157563659545428159),(815,1751936540138848260),(816,122602056810528),(817,1769950938648330244),(818,121504424476725),(819,2109625644049131934415444317880324),(820,1787965337157812228),(821,1751958533056086060),(822,1823994134176776196),(823,3318039),(824,1842008532686258180),(825,115460868882579),(826,1648386740299874343),(827,3318031),(829,3252501),(830,120960776290485),(831,3318037),(832,3350805),(833,4685909895568966672416),(834,16019779909554262643982342),(835,3252503),(836,77077212210542447646490694),(837,262470492037476332793191841836),(838,3350807),(839,3219739),(841,3350817),(843,3219749),(844,3252517),(846,3350821),(848,3252519),(849,126457663250575),(850,3350823),(851,1769972931565568044),(852,14352044320389790793794),(853,1783483730447679532),(854,14499618272979467206722),(855,1819512527466643500),(856,1842030525603495980),(858,3350833),(859,12876304794493026664514),(860,139102718148789),(862,9334912788343341523106),(863,3350847),(864,68726724984891),(866,3252549),(867,3318085),(869,14942340130748496445506),(870,1751969531729395758),(871,7674606730971398152334),(872,3219805),(873,140754199969945),(874,127558516842660),(875,262472305868950137102397882384),(877,3318109),(879,3318111),(880,307041169708493862060008505410),(881,17181909207),(884,1580799754298769412),(885,80273342496875),(886,756685010740740136),(892,1134987379439861884),(895,1143994578694602878),(896,963850593599782998),(899,1035908187637710950),(900,684627416702812184),(901,1008886589873487968),(903,15101206595),(904,97867675435040),(907,3837197513300155637768),(908,810728206269186100),(913,828761299429081140),(917,139103724904617),(921,8389484597),(922,54429382639636),(927,123709152592020),(931,17181941941),(933,981897982156251301),(935,126455112474729),(936,7969876235539377528892),(938,1153051262548844593),(939,83572547723273),(941,3837386660635610390535),(943,1148557009174143198),(945,77380624464302782478155950),(946,140754468946125),(948,2150098844208105591415721020260358),(949,53332488618009),(951,1153060608331292834),(953,851277648030400656),(957,1117012568181407864),(962,16980025497),(967,1044962122311188649),(972,8389492795),(977,1153052362061652173),(979,69822142816288),(981,101167217844371),(982,1148517422460141730),(983,15235268774),(984,1148519071996018850),(985,1035926876180766772),(987,1116972980930379896),(989,14647138180723541983236),(991,12148088965),(995,1044962122311188615),(1001,270245118056210477),(1006,138001058357342),(1011,468396903785209861),(1013,468400752277233669),(1015,1135008823070654488),(1019,56631157776466),(1020,463924093772251215),(1021,139105000063164),(1022,12752191669),(1023,69827377741886),(1024,779213455983067284),(1025,69825297276990),(1026,108313439240333),(1027,56631157776406),(1028,1071984270166614182),(1029,103366241099924),(1030,140754468946140),(1031,140754468700379),(1032,17593863946257),(1033,1013432525396541492),(1034,51682885394454),(1035,1126021967399051474),(1036,138003475005588),(1037,77380587629357581253410964),(1038,21103644608692307147635894787772719113),(1039,1139518469944688692),(1040,9445723850024745402408),(1041,1135011022027194523),(1042,9408979012007554154658),(1043,833250051756556328),(1044,1013428673683030152),(1045,9445881510652762488994),(1046,17114267814),(1047,17114267826),(1048,139103792021700),(1049,120960708944025),(1050,1153061709319864508),(1051,17114267829),(1052,140204712927420),(1053,2875675),(1054,104463940657294),(1055,122056126701710),(1056,96113661366432238636785710),(1057,140754468700348),(1058,1148549309102653602),(1059,138546988802140),(1060,103366442524819),(1061,990912327162527892),(1062,104465954054279),(1063,47833453633555),(1064,17114521753),(1065,29140078370836),(1066,139102718148756),(1067,9371909852130196578344),(1068,544996034964373574),(1069,101715093651496),(1070,1841985443277717510),(1071,105015844151461),(1072,1153060607593390268),(1073,9408979019704269529184),(1074,15053115172981817532478),(1075,104465954103465),(1076,120959433859220),(1077,9335065932723052249140),(1078,4021858607171692167176),(1079,69825498669118),(1080,118759605084308),(1081,14161477798),(1082,12349390899),(1083,1144045712428294318),(1084,1126021967399051411),(1085,42540427889221033764990362840956346388),(1086,572008835561537558),(1087,1507491),(1088,8117513256110117003314),(1089,69827377725500),(1090,136901613223960),(1091,120960776290509),(1092,69827377725493),(1093,16779067539),(1094,1017933926403367090),(1095,45633759518740),(1096,9445872503453373489314),(1097,68727664771125),(1098,13540387581146570522690),(1099,274854729019115366590001463342),(1100,172883715272960446481466885057711763374112),(1101,572010484829143110),(1102,122058542620814),(1103,743151116342337574),(1104,108308875313222),(1105,572010485164728352),(1106,123708749963454),(1107,56630687506451),(1108,16980336855),(1109,9187307307807158878372),(1110,2150190453584585897409895756611588),(1111,2535563673064669874986709496119300),(1112,11946590355),(1113,115461875015701),(1114,1148517422661386385),(1115,68727664902197),(1116,101167217803412),(1117,139100905914530),(1118,468418346275381273),(1119,828761849185288354),(1120,101167217787028),(1121,137454121795771),(1122,8523395679932774629508),(1123,147),(1124,136900741767330),(1125,69827377856604),(1126,127558515990565),(1127,108099036648620036),(1128,11878760480),(1129,137997098647612),(1130,53332622934041),(1131,117661570228358),(1132,77380034150470326601253037),(1133,1148555905367113890),(1134,140754200363223),(1135,53330475188249),(1136,563003283896442905),(1137,68723637919776),(1138,68723033899040),(1139,122058542629009),(1140,53327991832584),(1141,131406002446473),(1142,1017933926738911410),(1143,4686022489958167199788),(1144,32947139699609123953328172),(1145,7785354754356472332420),(1146,69827377856572),(1147,8523413691030668935335),(1148,16912310364),(1149,131404458352762),(1150,468418346409599001),(1151,140200082055330),(1152,140204511707358),(1153,6510313489),(1154,553977392339886100),(1155,1148542163887808659),(1156,468412848717242393),(1157,14610298737421724516418),(1158,103915996954786),(1159,68725651431484),(1160,141303955308668),(1161,140202498285778),(1162,139103792021668),(1163,828761849185280148),(1164,53332622835737),(1165,8117414157133347430533),(1166,136901815607460),(1167,15503655084),(1168,92368640614409),(1169,16711663797),(1170,76773025234156882953797758),(1171,139104932921528),(1172,69825297104947),(1173,1148555359906652350),(1174,136904768676024),(1175,1153061709319880894),(1176,238708374114467845),(1177,118761349873757),(1178,118761349423125),(1179,891803995416363143),(1180,69825297096763),(1181,17114652870),(1182,572010484829044758),(1183,127558516768901),(1184,130300517498933),(1185,623988277693590468266422337676),(1186,990895282853150867),(1187,8560329705974331154566),(1188,7674638263316085088398),(1189,563000534983155732),(1190,12752191539),(1191,7674624745369370738828),(1192,53332622442513),(1193,32988100558865),(1194,1139534415280095428),(1195,828761849185075333),(1196,130304812490844),(1197,139103322169492),(1198,140754200363189),(1199,9445872497404447989780),(1200,140754200363233),(1201,468400752277372953),(1202,4058752127208035762198),(1203,936844940499099784),(1204,136904701427878),(1205,140754200355000),(1206,139103389122724),(1207,16912310325),(1208,8117414164280978440340),(1209,314470321470415540720478142508),(1210,468430991665971238),(1211,130857454854319),(1212,8486452634594114289798),(1213,1076417492458979366),(1214,69827377872990),(1215,1049457474527338644),(1216,2535563670948496279326199804018734),(1217,68723436593188),(1218,136904701575352),(1219,1071953480082833553),(1220,1040435979876712623),(1221,15101313239),(1222,76472675441738631538278548),(1223,108099036849946628),(1224,140754468946108),(1225,17114603735),(1226,1044962122310688903),(1227,1121511769090990233),(1228,2150175607069896720337864199553028),(1229,16980050101),(1230,1022418282630906004),(1231,118210654806169),(1232,1148541614534877382),(1233,15503769766),(1234,468427692124217361),(1235,56630687973398),(1236,495453140528324646),(1237,999893686149185681),(1238,12349513903),(1239,1148541614534877394),(1240,12349390911),(1241,122058140147872),(1242,311992929976338372197068931138),(1243,8301827554674377588872),(1244,8117414159882596286597),(1245,17181909176),(1246,495453140528414807),(1247,130857454854342),(1248,972892978166177925),(1249,69827377872958),(1250,1153061707238965410),(1251,138004548583588),(1252,17114832991),(1253,140204712329240),(1254,17114243225),(1256,17114652841),(1257,140754468831420),(1258,1338760365869130634451910846971913),(1259,131400163344446),(1260,66496380783476466768281670),(1261,1153061709319749822),(1262,1324083581899038729),(1263,4685972947612547407904),(1264,968371786755506323),(1265,14429888659),(1266,3173137230899041058820),(1267,77078171589914098054824056),(1268,1117015317564457080),(1269,1144034165945630846),(1270,810727104273874977),(1271,22542136057878),(1272,16912310332),(1273,120960776290325),(1274,8389484636),(1275,68725651243067),(1276,1117014218254172280),(1277,69827176046639),(1278,103366241058964),(1279,109408386940936),(1280,140204713033950),(1281,140204712902846),(1282,423386199231766547),(1283,68725651120160),(1284,8389361723),(1285,468430992672219143),(1286,468430992672809039),(1287,468396903785332761),(1288,8523702366),(1289,8523595835),(1290,120960709066900),(1291,572024229395554336),(1292,69827377455136),(1293,2435204417556077133828),(1294,108312969494662),(1295,22542136057876),(1296,468427692124020744),(1297,563000536124137532),(1298,9297974246605583335548),(1299,127006345150599),(1300,120960709066933),(1301,105011884277854),(1302,118761684983879),(1303,17114832989),(1304,1148557008100040866),(1305,932341890627543180),(1306,140204712886460),(1307,12752142375),(1308,1837529677708247086),(1309,1148545463832297638),(1310,1819512527466668073),(1311,16980025508),(1312,69822209974304),(1313,127558852821167),(1314,981902380337037398),(1315,14899929286),(1316,2576128491365168170659189658861612),(1317,76776087722471079198212251),(1318,9335115471767049961634),(1319,122060287959111),(1320,7674638256168252850309),(1321,113809185407112),(1322,1044962118687047842),(1323,108308875231240),(1324,7969939277135114453000),(1325,311992929976338370547801489474),(1326,77380661366798129219485894),(1327,122408425186410819356295234),(1328,119688342092277903713206338),(1329,136903963369620),(1330,1153060608331415714),(1331,9408965499558397796542),(1332,140204712632482),(1333,122060220809287),(1334,1040450275608510599),(1335,7674633752568625479820),(1336,896315842521899142),(1337,68722698330144),(1338,972892981387763859),(1339,1677901841),(1340,8117490733720645304465),(1341,140754603188429),(1342,936844940499099788),(1343,16979927203),(1344,127005942497455),(1345,6493974569610130817159),(1346,140204444549336),(1347,468427692124086289),(1348,468427692862636064),(1349,103366241173668),(1350,1035923583082487951),(1351,2990405),(1352,574455261469352821433781395476),(1353,468430992672694351),(1354,1765480330611507246),(1355,76771438557433324471173196),(1356,32988368994321),(1357,53332622385169),(1358,1139548160517742812),(1359,122601385640006),(1360,1139534415279980692),(1361,569517707998579937306322608276),(1362,990895282853126277),(1363,7969822200040766210183),(1364,104465954103431),(1365,131404995559591),(1366,50780529785106249844555816),(1367,16711876792),(1368,990910675210543237),(1369,1035946675981140102),(1370,972878684850626695),(1371,1148555359436914863),(1372,7674638263316085088392),(1373,120960977502356),(1374,76473782525632611971645460),(1375,55614425088962718127931455),(1376,55615273738284145050394711),(1377,127558516908205),(1378,981897982155816976),(1379,1139548159443583138),(1380,15839584420),(1381,17114800312),(1382,136905037242564),(1383,101167217918085),(1384,14497276102),(1385,136904701427847),(1386,16980582584),(1387,136905171460193),(1388,2150168177918503742550628370685956),(1389,123709823836308),(1390,1153060608667295932),(1391,57128128270896396512624776),(1392,436899747497435168),(1393,563003285842878496),(1394,9445746396616225054880),(1395,69827377520690),(1396,68726725271643),(1397,9335065933273747423377),(1398,1013423728363954336),(1399,1153061709118496990),(1400,69825498636355),(1401,1148541614467727558),(1402,5839020054),(1403,1153061707440578750),(1404,1148545463832068262),(1405,75323526398020),(1406,544974042382540808),(1407,140204713017569),(1408,127005942497449),(1409,8707908162161353261224),(1410,8560307171481238175876),(1411,8707908164910736375976),(1412,1153045214564819104),(1413,15089828501747556081668),(1414,140754602811582),(1415,118761685926095),(1416,16711925975),(1417,828755250437587089),(1418,118761350340756),(1419,8707908164912011411631),(1420,88859885128367218314510342),(1421,1076417492459208774),(1422,15503769769),(1423,140754200355032),(1424,101167217918116),(1425,1013428677173084308),(1426,136904768757975),(1427,1153061707440685272),(1428,6308945987),(1429,8707908162161957347509),(1430,981897982155882520),(1431,999917328870793351),(1432,139102718148761),(1433,16980304025),(1434,14496768136),(1435,999912929481719943),(1436,138003609223383),(1437,12147966099),(1438,140754468946013),(1439,120960775782547),(1440,8302025743848535875744),(1441,123709555359892),(1442,6979870728),(1443,9335074939369866657940),(1444,8302034753247350751385),(1445,1013431976714764496),(1446,122060489294039),(1447,69826371084375),(1448,123153825849411),(1449,68723033915428),(1450,923334691372802184),(1451,140754468700341),(1452,468427692258238472),(1453,468427692728123400),(1454,136904701558953),(1455,139103322210492),(1456,14698610903),(1457,11946737727),(1458,17114218662),(1459,828761849185206425),(1460,118761350267033),(1461,569517707850888870235747852436),(1462,16711614617),(1463,12349390995),(1464,8560239617486827618436),(1465,17114488998),(1466,855785088297115668),(1467,77380587633858430155210914),(1468,8560068465856640852101),(1469,1013431976379072665),(1470,17181909161),(1471,139103322169540),(1472,68727664771117),(1473,136903694426260),(1474,2150158270771006118223134326931462),(1475,53329065615382),(1476,562979093835227141),(1477,121504558719036),(1478,32988368936977),(1479,102816283787411),(1480,1139538264241643693),(1481,1013431972284997774),(1482,200118431686700),(1483,490949539357368390),(1484,140204444549304),(1485,572025879535558743),(1486,17114652838),(1487,8560329705974331129990),(1488,2576128491667288936085707345477676),(1489,544958097450631176),(1490,124809335308436),(1491,315820421328203646556110790078042390921236),(1492,104466155503782),(1493,16711876777),(1494,139104999973084),(1495,140204713132220),(1496,53332622811168),(1497,81917643235364),(1498,103913848479780),(1499,139104932921569),(1500,2150175605558518084890695901233196),(1501,1139547610426015912),(1502,138003474841748),(1503,17181941948),(1504,756686660008181800),(1505,119305065381912),(1506,136903760986136),(1507,468422194566078471),(1508,4021867631414518071340),(1509,141304223744096),(1510,1567320846287716433),(1511,21103746020740325405992512624756146180),(1512,1071984270166655142),(1513,15973802153),(1514,1134986279256858705),(1515,1071984268623061157),(1516,163426221028544491710826299398),(1517,32038674249289998237229062),(1518,1008926177124515936),(1519,262470492037476332790507159556),(1520,76473118420299929388826648),(1521,468427693399597124),(1522,74961665948361610570694804),(1523,122060287959187),(1524,71939646596761015184359593),(1525,32040076413534073967444034),(1526,69824827506767),(1527,119687567288493311217205314),(1528,110621398517228526578942012),(1529,9408965508355497230498),(1530,1157564204535513140),(1531,1153060607593316521),(1532,572025878663061566),(1533,11946811558),(1534,1139532763596046388),(1535,1071984270166999175),(1536,15839584452),(1537,810742502202318997),(1538,16980435140),(1539,68726724976693),(1540,12752167081),(1541,1148516872166883380),(1542,810739200848347188),(1543,1319612968828518444),(1544,47830903496711),(1545,76473118397796776538341508),(1546,17114652711),(1547,10939777126),(1548,828761847977156744),(1549,68723033800724),(1550,17614096554156082120614521895129235460),(1551,797228950245154852),(1552,1153045214564843680),(1553,105015508508834),(1554,999917878961963174),(1555,69827377356839),(1556,572024229798355023),(1557,554003234286264407),(1558,1040428282691240081),(1559,104465954152614),(1560,51683154124870),(1561,15503581329),(1562,1135026966690889852),(1563,12349513894),(1564,1842030525804879918),(1565,572013783833829438),(1566,25994340330651076257693700),(1567,76473708684609833607037076),(1568,57180980633668),(1569,53330475089945),(1570,3837161484502867968005),(1571,108308875436111),(1572,2545947948336170573830),(1573,999917328065298598),(1574,1035947774888738918),(1575,468400752277356569),(1576,981897982156111924),(1577,1819524075560099884),(1578,2804215883863232135172),(1579,2576175536713659888926703575646268),(1580,127558516842665),(1581,15168020649),(1582,13154754729),(1583,981897982156013608),(1584,88859885128367218314510359),(1585,7231862348606625349765),(1586,68726725247029),(1587,67623992074276),(1588,1819512527668027438),(1589,224307687555116),(1590,563000534983155748),(1591,633901773232535028719448195241),(1592,12617949353),(1593,77380661434362018630697122),(1594,1008890439170834528),(1595,102266461036706),(1596,95669055668379),(1597,76472675441733133845823633),(1598,12819202210),(1599,1139503074969550888),(1600,752158319288500311),(1601,8781695141208057848015),(1602,815235105438089240),(1603,1148541065248735328),(1604,9408848406517774909536),(1605,70126220681077909587943506),(1606,15503630505),(1608,69827176136751),(1609,12349464745),(1610,490925348289396781),(1611,9335065933273747808416),(1612,999894786331918496),(1613,68726724927508),(1614,9335065933273747816608),(1615,10884056434532395089986),(1616,92919940604008),(1617,16845881510),(1618,10773344424549230477316),(1619,1116977928732704888),(1620,1139538264241578153),(1621,1044962122311000230),(1622,1148554259388268664),(1623,1117016417612955768),(1624,1139534415548506272),(1625,1116971880478941276),(1626,139103388901540),(1627,1153060607593136290),(1628,1076417492459208791),(1629,9445746396616225038496),(1630,990912325283381388),(1631,1044936280432255139),(1632,6510329873),(1633,1139534415548194980),(1634,990879888884990013),(1635,9445746396615621009568),(1636,131404391710895),(1637,8228243265655498244148),(1638,1148557009107083426),(1639,851279296895164548),(1640,837764099563708551),(1641,16979877993),(1642,631419546256495266526410383522),(1643,1076487319165960318),(1644,77380587552799686122766498),(1645,9445872504003867934882),(1646,9335097457368540455074),(1647,77379960363498430413570216),(1648,8707908162161353302184),(1649,314473646016437503046470615084),(1650,9335183032362355490978),(1651,999893686149185678),(1652,16980385980),(1653,999912929481719953),(1654,1121515065209725076),(1655,9408843893572164190248),(1656,53329065615380),(1657,2150158270771006118239079124811820),(1658,15503605935),(1659,1062973770028261549),(1660,8707854109071898083473),(1661,270245118056177705),(1662,16846217391),(1663,468400752277372935),(1664,74959046177398833338679416),(1665,104464947290247),(1666,17593863929873),(1667,1677885457),(1668,9335097457368473346210),(1669,9150593950447405703188),(1670,122060489080992),(1671,238718270792957957),(1672,7969714099905478402181),(1673,1153045214564942032),(1674,77380403053827703516528760),(1675,272378244514514771672616288260),(1676,139104932913368),(1677,8486511172590022500448),(1678,15235268792),(1679,1044962119492427948),(1680,1040449173009481881),(1681,124807321821337),(1682,1035951067718557792),(1683,1035926878462746676),(1684,127558852305022),(1685,124809201172684),(1687,19949452978160349835575302),(1689,29139474219027),(1690,423386199231766535),(1691,14905541226988136923168),(1692,9335092956520779251880),(1693,1139537714418712744),(1695,1139532215585407016),(1696,16980312211),(1697,990910678431998085),(1698,1013423728363831441),(1699,7637807827212716613768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2543215,get4 s2543215 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2543215 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7643ba8d0914a9 0x322c1a68ba6939f 0x273a5d3c4c31422 0x7640bd8ba7096e) (w 0x328c47d853e939f 0x160c31485dd0bf6 0x12dc5d3ca5511f7 0x2f2c4e7875d03b2)) (q (w 0x30b24e7c64b139e 0x1d7438e88bb051e 0x69c548817b02ee 0x7644e782fd0562) (w 0x174420f8898939f 0x5ec2618bb11916 0x1e5c3c687930f3e 0x764294864b139e))) (q (q (w 0x14540dd893e9133 0x7b444c887a939f 0x226640482d090f7 0x200c319831f0b1a) (w 0x2a462618c8b0ba2 0x30b622184a918dd 0x31be2ee81a516ed 0x31bc29f88eb0f1d)) (q (w 0xc7c19e8275041e 0x69c0ec82d119ea 0xbf415682b10526 0x19642588443185a) (w 0x1d3432c8cda8f1f 0x21ec0f6878f0952 0x330a3c7c1ed0aaa 0xbf425482b1034e)))) (q (q (q (w 0x1cb432c855919b2 0x7b43c787310952 0x7642aa8a9090f7 0x30b614a82ac91d7) (w 0x1ce4475855517c1 0x7b63c781ed10f6 0x25123c7c0f10e31 0x8bc1a2487b81e2)) (q (w 0x19a24a2c3050562 0xc6c52a4be180e2 0x1cac3ae876e98df 0x17ec5158ca28e57) (w 0x2bae0c58aea9457 0x247a645c27f03e9 0xd42647c6270636 0xd741d7801d0042))) (q (q (w 0x87c48f4cc386c2 0x34ec3ae8a6499b3 0x323a395c72b05ca 0x6844484a2b9456) (w 0x23ac17284c31456 0x130c0bd84ff091a 0x45457a472b8e56 0x32ac45d8ba69123)) (q (w 0x12dc23988550bc6 0x2e9a515c1d90ab2 0x29960ec855918de 0x28ae3ae84431455) (w 0x177c2f38a81158d 0x110c540c47310aa 0x28ac17284b70eba 0x1cac0f680df0cb2))))) (q (q (q (q (w 0x22ec2d686289457 0x177c2f18cab0a7e 0xc8c5e74c3f987e 0x2b6420f8b4f10de) (w 0xc7c4324bcf8806 0x44c58582cb1762 0x179c20e889b089a 0x110c2398b2910aa)) (q (w 0x130c27980e301be 0x2f3e2618bce90cb 0x28ac47582e510c9 0xecc1c5486583da) (w 0x31be2f38cf49457 0x32dc3b782e519b1 0x19e0858066991f 0x1f9c08f8109179d))) (q (q (w 0x71c0bd854f00ee 0x14045d8831f059e 0x23ac1728777061a 0x1cac5fa84c302f6) (w 0x1e343cb81ed0c2a 0x205a186c8650f36 0x1cae25b8609084a 0xc32315c62b0619)) (q (w 0x1402186c62b1776 0x130c5088b5b179e 0xcfc1908a3c8c57 0x12dc6474865868a) (w 0xc345e5877517eb 0xb22647c4b700f2 0x30fc3b74cd9838e 0x15bc3ba855903b2)))) (q (q (q (w 0x12dc540476f896e 0x13cc3b7877505ca 0x110c0f680df191e 0x2eea186c30d0ade) (w 0xc342b7c44316ba 0x131c20f844c861b 0xc343968bf48edf 0x19e40724a818cb2)) (q (w 0x1ce233cc0070cbe 0x31ea540c30d1502 0x1c3467a8b5d8306 0x11042f38359134a) (w 0x37c39684b710aa 0x13cc22184730a9e 0x17641554bbb8e82 0x23ac5dd872e97eb))) (q (q (w 0x1d14540830d03da 0x108422641ed861a 0x7b2475c679131e 0xc344e541ed8ade) (w 0xe4095430d83da 0x2a0605380c68adf 0x18dc49485fb1579 0xd541a889549253)) (q (w 0x640108abd875e 0x2b942f88413003a 0x196423684a90a22 0x32da2f8c30d0312) (w 0x8aa5ddc62719fa 0xf404e843f18de 0x2f741e7843e813b 0x15143fd83770bbe)))))) (q (q (q (q (q (w 0x2e9c5a385b70b62 0x2eec04e870b03c6 0x5840ad813d027e 0x1d7417e80f9118e) (w 0xab40f18874813b 0x48e06f8c750246 0x2c0c1238b0702c1 0x14542bd8ac90aa2)) (q (w 0x1d74690809d0246 0x3012091c443061a 0x27ca091c1230866 0x69c31482b10bbe) (w 0x15ec2a88ac9160e 0x320c2e3409d813a 0x14542bd855119c2 0x12842598bdd0b32))) (q (q (w 0x110c6908123013a 0x28e204ec30d0eba 0x60404e41238d62 0x2762f887d9061a) (w 0x27604e85f10f25 0x2a121e7c7eb0cf1 0xd8c49d45b18aba 0x21d62a88b068be3)) (q (w 0x175422549f38af6 0x2c1e204871e9473 0x351c0b4848702e1 0x12dc03c44878156) (w 0x2e9e0398724968f 0x6941d784250bd1 0x17643fb4bbb8346 0x1b4e17186d2980b)))) (q (q (q (w 0x158a61fc4330a3d 0x330a2b1c46f05c6 0x2fde4068bf70c12 0x203c66143138626) (w 0x2b5c56685990866 0x257a637cd190af6 0x10fa4afc43f01be 0x2bba601c5251806)) (q (w 0x29fc1894aef89a6 0x2cc2647c4a90627 0x2b9266dc46d084a 0x151267ec46d031e) (w 0x7862d281e106ee 0x2caa2a2c46f0be9 0x2b5442183c70bba 0x16962ae857b101a))) (q (q (w 0x7d22fac5df12a9 0x12a440d49558eae 0x14642fa481b88d6 0x14662548add0c4e) (w 0x2eda2fac3af06a9 0x1fda28cc46b0a32 0x1ec38c4add883e 0x2ede03a8c8a9657)) (q (w 0x328a645c7eb11d5 0x81418f8d09838e 0x208442b87810c6e 0x20863a785fb0886) (w 0x8143fb81e917e9 0x2b413a80cc83d3 0x7a427c8345030e 0x100403080770e8a))))) (q (q (q (q (w 0x26941c3838b0e52 0x17225fac7e306d2 0x14041a2840104ea 0xfc41f681709a5b) (w 0x34c613182d087e3 0x34c465b81a105a1 0x34b40ba83f10b92 0x18dc319831f0b1a)) (q (w 0x1d3c4108bf50986 0x27cc4af83591986 0x188c03c8615054e 0x18242fd85df0af6) (w 0x208642182fd101a 0x2d5e03c8b570f3d 0x2fd641087470eed 0x32dc1438c81130d))) (q (q (w 0x1634696817d0e2a 0x27cc3ca854b0c66 0x20342fd857b0e9a 0x2d5c261884305fa) (w 0x12dc3a38bf51042 0x210e143822a9043 0x2b40c380cd0482 0x1dc03a87390e3a)) (q (w 0xe1c1c5840100c2 0x257c1ac8cc306d2 0xa9c4f987cf1a36 0x177c410877f0eba) (w 0x257e40686090c16 0x20844af87470f25 0x10fa410cbbf096e 0xb54460495f81fe)))) (q (q (q (w 0x20455648c181fe 0xcf418f88c7090e 0x7420880cc955b 0x4fc376809900f6) (w 0x56c48d816110f6 0x1adc24b491b81f2 0x2d5e0368b0a8d6f 0x2caa036c06d1261)) (q (w 0x29f446384870122 0x12dc63d832d050e 0x1fb2595c7150e9a 0xa1c58b4bbf9422) (w 0x1a0e2618682962f 0x1fdc3f5827b11dd 0x14043418a1f179e 0x130c226810902f6))) (q (q (w 0x27cc6708572979f 0x15ce2bd85510a2a 0x1b0a5facb710871 0xfa41c54c7b8cbe) (w 0x32063fb8369083a 0xda42ea8c6108a1 0x192c4104cb78fee 0xa9c63f4d2d89e6)) (q (w 0x15ce3c587810ae6 0x3e45ae8551162d 0x15ec3ba87290fc6 0x9ec38b8344962f) (w 0xe142b98b1711de 0x107c23d844b0fee 0x185420484030dc2 0x2efc5d88111000e))))))) (q (q (q (q (q (q (w 0x140420084ff091a 0x1ec37f45739a5a 0xa1c0558a51019a 0x1004204872916ba) (w 0x2c5a38bc1810eea 0xe1c39483690822 0x2d6c1dc89eb00ea 0x1c5c28186b70762)) (q (w 0x1cac25b80f901d2 0x12f442b87ed0302 0x15cc25d84c30982 0x1c22186151a5a) (w 0x78c2a145738222 0x1bb43c087178aa2 0x110c23980a30fee 0x16341b188c709e6))) (q (q (w 0x1b8420f8b4f0896 0x1e0c325878b0d06 0x13cc41085eb0c2a 0x1ada63fc48d1652) (w 0x2ec428086150806 0x1c22696cbbf1652 0x28c39d858d0e2e 0x1d143fb8b4f1a82)) (q (w 0x7841a84717883e 0x14546a080a31986 0x1f8c60b844116ba 0x1fdc5e780df0e52) (w 0x2ec42808a1f0812 0x2efc27f848d1652 0x1ae42ef87fa979f 0x2f3c38b46b98632)))) (q (q (q (w 0x13cc2f5844308e6 0xd8c23d8475091a 0x13fc696841f0896 0x13cc4108c7f0c96) (w 0x140427f8bb10ae6 0x110c32588568e2f 0x2f3e38b84f31042 0x37c2248a570881)) (q (w 0x11cc03b8a1f023e 0x1d1427985eb0886 0x2f3c32584b70986 0x13cc41085730e2e) (w 0xce461d87808ae7 0xbf418c8aad13e6 0x192c143878b1236 0x5d427988210886))) (q (q (w 0x12dc07c8b5d0156 0x15cc0be87130e92 0x1084035865e8e2f 0x1b74225838d0056) (w 0x1adc24b836517c6 0x121c1338542892f 0x17042d985bb16ba 0x2c5c3ba87290fc6)) (q (w 0x121a133c0f90c96 0x2b1c63e8487850e 0xc644f987610e3e 0x17062bd87fb0636) (w 0x214c0d382bf1655 0xcdc475823d07e2 0x23bc661831f0672 0x1824310843f0c6e))))) (q (q (q (q (w 0x17042ef85e10bf6 0x18403880f904ce 0xe1c1c7836306d2 0xef41df83b9178e) (w 0x185427e84970722 0x1c0be81750886 0x2efc38b857302f6 0x8f627988210c96)) (q (w 0x2c1c5ae825306d5 0x7d40d38ac90ec2 0x2c5c5098a3d03e6 0x2efc2bd8369070a) (w 0x99e07c84050802 0xd645e38be10715 0x112c20e8421087e 0x1b2c48580f904ce))) (q (q (w 0x5f411e8403080a 0x1c5c2b9817b000e 0x13cc410864b177e 0x105c20889ea847b) (w 0x1eca133cb170e52 0x7bc0d38ac90f0a 0x214c38286a503a2 0xc8c19c8c8b0b26)) (q (w 0x5ec31b863311de 0x1443fb83990af6 0x180c20f844b089a 0x11d420f87f704ce) (w 0x1c5c2b9817d047a 0x12dc27988210c96 0x1fdc0f0873a83a3 0x10742f18425165a)))) (q (q (q (w 0x2d74220843b06ba 0x12dc05187090e5a 0xcdc0f441e19a82 0x1cc439d8c811252) (w 0x78406f810503da 0x13cc2f5844308e6 0x1d1425b817d0e1a 0x1cbc325857b02f6)) (q (w 0x5ec279882103a2 0x16ec28f41d18ae6 0x1841ac80cd174a 0x2ac143838d070e) (w 0x3e41338b5d06d2 0x1dd4394872b096e 0x130c25d864b0af6 0x5d40be81d109f2))) (q (q (w 0x78627988210ae6 0x130c0f0864b0e89 0x20842b9817b03a2 0xb5415e41d189e6) (w 0x1b841c18c3083c3 0x1a0c27f85011762 0x444003861503d3 0x246a0f6c78b0f06)) (q (w 0x2ac1438b030632 0x5f43898b5d043e 0x192c669818103da 0x1d3c28a84f31042) (w 0x151c2bd84b701f2 0x7b60e8854f03a2 0x1d3c23986b90619 0x13cc2bd85eb0886)))))) (q (q (q (q (q (w 0x215a0f6c1ed03a2 0x7440f6864b0a9e 0x74627988210886 0x107c34f86d11799) (w 0x242a0f6c7f7196e 0x174420f86a11852 0x8f650887f7196e 0x65e3f681970fb5)) (q (w 0x99e07c818d0251 0x1b3c14180ad0b51 0xe0e2e38187010e 0xda42d98be90fc5) (w 0x10444ec8bf706c6 0x87c11182830802 0x1ca407c808716ba 0x12dc53f855f00f2))) (q (q (w 0x216c2cd87948507 0x21043e9439983ce 0x34843f143bf8502 0xc1446885c687e3) (w 0xfc45a788ef0b1a 0x1e45df86b708f6 0x100c0f6848d0732 0x140427f8bb10802)) (q (w 0x1c0f384430c2a 0x2342bd855f0222 0x10144ec408d94fe 0x1c7a1ccc369047a) (w 0xe6416c859b1626 0x79c22184b701f2 0xa0c53f8111000e 0x744046817502fa)))) (q (q (q (w 0x99e0438266811b 0xe0a141cc9319b9 0x97454a4383851e 0x1d541a243998d5a) (w 0x264424682fd0a06 0x15ec30380790c96 0xe1c015835a88f7 0x1b145f74497871a)) (q (w 0xe1c1dc8573892e 0x16ce4e4808c8b27 0x1ca22c9c5930a05 0x164c20084090706) (w 0x15ec2cd83f106d2 0x1fb408880070abe 0x110c26182d90eea 0xe0e04681d10b66))) (q (q (w 0xb640be82670e51 0x23426181d10b66 0xb40d6408d8706 0x38c070867084cf) (w 0x1cb45348a348707 0x13fc246808d07e3 0x166c11e87448b37 0xa9c186873b1762)) (q (w 0x23400381d103ce 0x166e169899a847b 0x23411e873103a2 0x164e1b48592847b) (w 0x16ce2ea84450a59 0x8f426189c90e89 0xb4475423d811a 0x272a2e0c2ad0556))))) (q (q (q (q (w 0xcdc2e046b9811a 0x114443e83710b83 0x10dc5ae46cf902a 0x200c50585c08da3) (w 0x1fdc36785d90baa 0x1cc439d86b90e8a 0x8f6046823d061a 0x8f426183f10e89)) (q (w 0x2340e884b70b36 0x79c30a81ec847b 0x7b627f850103a2 0x18aa1f8ca2f09fd) (w 0x2074090893101c2 0x1f8c5d885011652 0x7b43ed879507e2 0x7b6046830d047a))) (q (q (w 0x2c2c014873518c1 0xa608d81210892 0xfc625e84c10d6d 0xb82014c6a50051) (w 0xa601480e301c2 0x11142d986750a61 0xe6c37d80290baa 0x27240f640298d5a)) (q (w 0x1ef43f6859285c3 0xa420281ed0986 0x79c17087ed0f7a 0x12f426084c303a2) (w 0x12ec5fe823d03da 0x1f8a014c1ed0986 0x12ec2618029001e 0x166c046830d03da)))) (q (q (q (w 0xa611e817b03a2 0x2632046c30d0e75 0x7b607c8181096e 0xc3211ecbb10d6d) (w 0xb862578a7f1a42 0x7a2222c5490fc5 0x12dc14141e98986 0x74416c8a7f0a8e)) (q (w 0x2bc40f442838052 0x1cea0f4c4c31422 0x7a40bd85938a92 0x18541418b47088a) (w 0x7e416840298052 0x18a20f4c5e51a3a 0xa0e2ee8ba5176a 0x74422182e10051))) (q (q (w 0x149c0d382828053 0xda448441d18a3e 0x201c21088ce8507 0x34438542e18fee) (w 0x18c40b88d17014e 0x171a2cdc4bb063e 0xcf413a81eb12f6 0x1d438e82e10b36)) (q (w 0xe1c1c5840100e2 0xda41ac8361178e 0x746014857b03a2 0x31f411582f102d9) (w 0x33c066824b0156 0xb8438e84bb0b37 0xe2c030807100ea 0x16ce1b4875d178e)))))))) (q (q (q (q (q (q (q (w 0x108450586850555 0x1fdc40385d90baa 0xd6c13f8c448b83 0x242c36c86c50816) (w 0x102e1c683b30d5a 0x18403a859b0e39 0x16f42dd85b30816 0x1d743e887a503a2)) (q (w 0x131c26484bb06d2 0x2f2c08882fd0b82 0x9fc38e41d18052 0x7440ba8187068a) (w 0x2f720e8c02905fa 0x2ac056822b0136 0x1d438e80cf019a 0xe2a04dc75d00c2))) (q (q (w 0x16f4670440b8816 0xe1c1c584010136 0x60407c843f06b2 0x17742ef860b0c12) (w 0x1dfc2bd81d10c52 0xa4410879306d2 0x131c205409b896e 0x12dc64041d18992)) (q (w 0x1ce4239807703a2 0x17ac22183690136 0x2f2c3c987d10f4a 0x26e014877f1042) (w 0x746014875d1181 0xd6408284b70881 0x1ce423980770716 0x17ac221836903a2)))) (q (q (q (w 0x346c04d80290efe 0x300a04dc0290f9e 0x614658440b99ee 0x177c304840b1986) (w 0x15ec5af8bad0bba 0x19643a3809b0952 0x3f45b8409b8136 0x166e07c843a8817)) (q (w 0x32222d9c4251225 0x181c3ae8ac70b4e 0x18ae07689248b83 0x1c2c43380f30361) (w 0x1d7416987bf109a 0x6c419686bc8363 0xbc1c541b18eba 0x42c1b884508ceb))) (q (q (w 0x1a162108a0486e3 0x199e1b488a70ccd 0x33f466d8cc31541 0x1ae6254864d08da) (w 0x3b407e801d1579 0x11b435c8cfd19b6 0x2bfc2c384a90c9a 0x28741508b8e8b0f)) (q (w 0x32d4654851f0456 0x340c691886718ea 0xb642bd855f0eba 0xd6457d82148d73) (w 0x31f463b8c5d036a 0x157c16c86b9064e 0x1ce401483690eba 0x323a35cc09b0052))))) (q (q (q (q (w 0x26c35c86bd8cb2 0x144c65a46b98a92 0x163413889bd040e 0xcb4057886704e6) (w 0x110c2af8cdd050a 0x3504051870b03ae 0x1d742f5844308e6 0x15240888029096e)) (q (w 0x1b6614a8d2e8d9f 0x26c35c86bd0d9d 0x1f3c35e809a8d73 0x30ba04dc6b90052) (w 0x10fa35cc1d905a6 0x17042f386bd86ba 0x1d745638ab719ea 0x26c014809d0c0e))) (q (q (w 0x26c18684b701f2 0x11020e8c1d10b83 0xc6451f87fb0a3a 0xa6c30f85df096e) (w 0x17ac22181d108e6 0x1704410809b0a2a 0x7b20e8c5c1020a 0x335411180290eba)) (q (w 0xa43ae830d013a 0x26c28a85551952 0x6c601481d10362 0xa418685870139) (w 0x21a44ab40298136 0xa6c67a409d86c2 0x6c418c802883a3 0x222c513835483db)))) (q (q (q (w 0x8ac30583271186 0x26c28a81d10536 0x7b44fe81bf0386 0xa408281b10052) (w 0x67c51f409b8362 0xa60d880290136 0x7c204dcc3316b9 0x1cf40d38077182a)) (q (w 0x20cc082878313fa 0xbf424687970d72 0x1fa44f888f9116e 0x1f142b68567032e) (w 0x1fb419887db0fda 0x27442a78782832f 0x746169820c8363 0x7b63f68515088d))) (q (q (w 0x7b43f281b1032d 0x14d20cbc7ed0fb6 0x6c61b18c25038e 0x14bc1b181c71895) (w 0x15242b585690a5a 0x1d9c47f41ed89b2 0x11ee2a3847a841b 0x18fc2c488bb0c49)) (q (w 0xb3c22e8329065e 0x14bc1b181c710e6 0x181c0bd847b0a5a 0x1d9c106879712de) (w 0x1f443f6856b0ad2 0x1f143f6819703da 0x1f9456587ec83db 0x193c37141ed83da)))))) (q (q (q (q (q (w 0x6fc19482d0841b 0x1e5c14d8105057e 0x152429781c712de 0x159c3f4861905fa) (w 0x15ac2b4856d0ece 0x1f143f6820d0fca 0x181c5d7420d832e 0x1fb410682fd08f7)) (q (w 0x12ec59e84fe8a6b 0xcfc18f864b1406 0x1fb410686070a6a 0x1baa106c73d02f6) (w 0x2ddc256801d0032 0x181c3b38be7169a 0x2bca29ac4d913b6 0x14bc1b181c716e6))) (q (q (w 0x11943f285490a5a 0x11963e8856b0ad2 0x276c1fa832f0a69 0x268426c875f0c9a) (w 0x161e2a5852c8a6b 0xb5c16987e50f06 0x1e5a2e0c56b0ad2 0x14d43f485c1116e)) (q (w 0x159c23289a106c6 0x1152232c7d10ada 0x119222ac42308be 0x1f1439e81ed041a) (w 0x3a0f6c1970fda 0x1e5c45b87e909da 0x3e2b6856705aa 0x15ac2b481b108b5)))) (q (q (q (w 0x7b4007846309da 0x3e3e287ed032e 0x28420cbc17d12a5 0x37c4ad41b18416) (w 0x82e2cc89be83db 0x1dc2a7833503e5 0x30241688783038e 0x1f12106c31f0536)) (q (w 0x15243ed44659316 0x10e229ac1d91942 0x136c23245c19986 0xf9c31a44658f8a) (w 0x1f6a1f3c5690ada 0x153c2a48783095e 0x2e4467285e8895f 0x14b43ed85150aa2))) (q (q (w 0x15ac2b48767095e 0x15840fb44af8536 0x24b44d682cd130a 0x7de14d82d708c2) (w 0xd8c22e84bb177d 0x108c0fb87e5095e 0xf9a0fbc7c50c5a 0x27c21f3c29b05ae)) (q (w 0xf9c3f289c3041a 0x1cf42b481f70fd2 0x15ac2b4885883ef 0x83453287da841b) (w 0x22dc1b187e9096e 0x14d416885e708ba 0x18d418f87670ace 0x2efc25d85690ada))))) (q (q (q (q (w 0x12dc50a43e78c5a 0xd6450f884701be 0x23f41c584f909ea 0x1dc2a7862d177e) (w 0x14d61b18a46895f 0x12ec1f38783095e 0x1f4439e862d177e 0x6c423281f70f2e)) (q (w 0x2c420d8c00f0f8a 0x195463741f78976 0x1f940fb8a1087cf 0x3e3e2800f0362) (w 0x142a0d8c65b0fad 0x10e2232c4d50936 0x28e2205c4410816 0x8aa257ca9307b2))) (q (q (w 0x13ac1bf456b851a 0x29ac1c6456d88b2 0x1240378c3c8c3f 0x189608d8121055a) (w 0x17a231fc49d101d 0xb42326c1a3034a 0xa43ac46b980ba 0x14841238b028d9f)) (q (w 0x16ce25185b28dbb 0x1c5e08f80270235 0x5ec39ac27b14e5 0xc241808ba08eab) (w 0x281c50486aa8ebf 0x24ec02e8b9c8f7f 0x330c25384388fa7 0x203e1858cfa9007)))) (q (q (q (w 0xb04292848d12b1 0x70c1b0809d133a 0xb06247839a813b 0x285c26180091762) (w 0x1a9c35d83250bfa 0x2b6a192c17b0d62 0x123451446bb820a 0x208632e85cc903b)) (q (w 0x347a420c5530a45 0x16345cd4847843e 0x12ec102484d826a 0x219e0bb895290b3) (w 0x21a620f84c70fed 0x21ce0d081a50a81 0x21f627484e318a1 0x2c7a460c0290f21))) (q (q (w 0x157458248d18cb6 0x1db416e887e91d7 0x163442c864691f3 0x1cb242cc3690a66) (w 0x15ec56448f991f2 0x1936211864c91ff 0x1dc4484c19f11fd 0x6840d18b629227)) (q (w 0x16344e18d289237 0x246c0d081a50a7e 0x2e7a48dc7611226 0x24960d281a10036) (w 0xc1c3a680f9057d 0x24a60cf81a305fa 0x112a4a9c5fb1201 0xed24abc41f08ee))))))) (q (q (q (q (q (q (w 0xef45f543b58772 0x1936303864c92b3 0x1d8648d85510ec1 0x2eea48dc4db16f5) (w 0x67c290495b8c1a 0x18642bb898d834a 0x1dc4494899b8bfa 0xe64298499d8052)) (q (w 0x17fc1da8a93137a 0x186430e83870b9e 0x2634291857706b2 0x1d4c0d2819f133a) (w 0x152449483690ece 0x16521ccc0290ee2 0x9741f286cb0e06 0xed44de85310896))) (q (q (w 0x173c2e885fd0bfe 0x1d9c3a986190c3a 0xa43b8854906d2 0x18c45b286fe8e07) (w 0x7ac038833d05c2 0x6840d1855f0dda 0xd641c5804b0732 0x24a438185770a4a)) (q (w 0x15241b481a5033e 0x23e401487710ec2 0x7c00d80170e5a 0x1d742368b488097) (w 0x112c24684f50976 0x14b42e785d50c36 0x14941ac83870802 0x67c49487030aee)))) (q (q (q (w 0xa43b88549034a 0x13d436b407186d2 0x186c225807512ae 0x157c2e785d50dda) (w 0x12bc038804b0a62 0xd641c3838b076e 0x67c38185770a4a 0xda43b38753034a)) (q (w 0xa43b885491252 0x7c47c87610732 0x12e396801b002e 0x118c211856d0441) (w 0x2a4c1b3838680e3 0x14a400d807083d7 0x5c00f87010ec2 0x13ac1d742e18036))) (q (q (w 0x6940cf896c8733 0x1cb402582e0834b 0xb8627283988097 0x2c821ccc3eb06fd) (w 0x1d322b6c19f0346 0xe844ad47039516 0x12ac2204761874e 0x15b62b6874c91f3)) (q (w 0x68c17e83070e05 0x341c0114703833e 0x1aee25586ba9253 0x19b420f84c71a69) (w 0x1b6c07180e10926 0x25b666388d692b7 0x10f24cec48d0871 0x9144b849a188c2))))) (q (q (q (q (w 0x2da24b8c24f0a4a 0x2ba422549ad88de 0x11b447c49bf883e 0x47c624812091f3) (w 0x272e07f82ba9393 0x2746040807b0e01 0x2c9a4f9c0e10cc5 0x1a433346518ca2)) (q (w 0x1dd4464466780de 0x1dd461189229407 0x101424885029247 0x28be1b9820a940b) (w 0x87c11f82490ec5 0x1fcc491879e847f 0x248e2ae89608ec7 0xc1c6364a398cb6))) (q (q (w 0x123425b87f5147f 0x23a2532c1a714af 0x10c6a14a7381be 0x60c433872894ff) (w 0x1e2c218830702c2 0x29cc21d44318e8a 0x15743fa8bf50862 0x9141238077078e)) (q (w 0xa9c5328a7f038a 0x28e43ec87450f16 0x29cc3ec44318fe6 0x1e2c3a280771472) (w 0x8fe2ae823e94cb 0x17b428f8a571749 0x9240d38acd047e 0xa0e2a68282847f)))) (q (q (q (w 0x4fc66b45ed8e8a 0x1f642f687e3026a 0x146c28b835d02be 0x91c11f83590866) (w 0x28e415381c5048a 0x1e2c53284610f9a 0x17b65298728847f 0x147c2be801910ce)) (q (w 0x1d1421f8ba5084a 0xc1c52b855d06c2 0x1fd425b83c694af 0x8fc01b803b14ae) (w 0x1e2c0d38a65054e 0x295e2be851e847f 0x8fc2184a658aba 0x2dac4bf423f8fe6))) (q (q (w 0x11bc4c2877506fa 0x26160c387288863 0x8fc16e80f90861 0x18ac096423f8fe6) (w 0xdc09941318262 0x4c60c4813101fa 0x1142099c4a313d5 0x108c4d044318982)) (q (w 0x26862758cc28c57 0x8fc3f981b51405 0x6ec37f423f8ec6 0x31b449a82b08ec7) (w 0x76c3c54935860e 0x151c222854f0a2a 0x280c3b1878a9407 0x6e43c547638a9e)))))) (q (q (q (q (q (w 0xdd45684a038f3e 0x12d425186ff13d6 0x27aa21ac43501e2 0xd741ba85e9090a) (w 0x10e422b8ad10a2e 0xc1c3cf4a738846 0x94c2bd8a4c94ff 0x1bc0da86690d56)) (q (w 0x251450f81210f16 0x29cc22f87d902f6 0x1fb43ba86ff008e 0x1fd414a82970f7a) (w 0xa4c01f843514fe 0x37c3cf82b1055e 0x4140788745034e 0x118c5a1443581f2))) (q (q (w 0x2612539c423086a 0x4ac0ba85030812 0x108c231843b091a 0x261653987d9086a) (w 0x116c1fc84810e95 0x9d420083630b8e 0x1e2c0fa838f0716 0x25fc58a843b034e)) (q (w 0x118c21e851d06b2 0x261403084350846 0x21c5108728871f 0x118c21e8359071e) (w 0x29cc3ec84350846 0x330a1c7c98500c2 0x231422c848107e6 0x10c1c78445118b)))) (q (q (q (w 0x1dd4231843d0876 0xe3e21a8423047e 0x1114462c4231189 0x170a4c2c0430eea) (w 0xfe422d4a218cba 0x10445104a7387ea 0x28b427e4a7f8e52 0x128c3a54a2d870e)) (q (w 0x28b42008a2114e6 0x2c542f584f3096e 0x2614246851d06b2 0x10f421d823f12fe) (w 0x1f624c2c4350846 0x108c21d89850956 0x3445ef4985886a 0x1bc201840508ea))) (q (q (w 0xe1c3a586ff00d2 0xd8c1b983790716 0xd643de87ed08ba 0x29ac1c54a218086) (w 0x29ae2118359145b 0x94c0e78475193d 0xfd443b85330e96 0x101414785c70b1a)) (q (w 0xd8c1c384010806 0xd643de87ed08ba 0x1dc034878b0fc6 0x2a1c394851d14d6) (w 0x1f641ae8a2106b2 0xe3c3a2898508be 0xaac3cf43f58846 0x18842f482930566))))) (q (q (q (q (w 0x140413a84010b9a 0x69c17e817b068a 0x18a430489a08567 0xe3c3a284230566) (w 0x147428b845f0fb2 0xace4c284bb0866 0x1d2a310c3f914fd 0x14742f5862109ca)) (q (w 0xacc3ec8359150e 0x8fc1c7874507ea 0xace4c2835d08be 0xcc66b82a511d9) (w 0x372019c9a30a7a 0x50e43c81430bc2 0xcc22983730e96 0x1d8c2a7878b036a))) (q (q (w 0xd7421982b3088a 0x8fc21a84230a2e 0xdcc09942b3930a 0x1e2c124857d0066) (w 0x1d8c2a785151802 0x133c27e4033888a 0x1ac434586ef080a 0x7c462782550462)) (q (w 0x31943cf413380ee 0xf54099878b0372 0x17fc30084a313d6 0x15ec3fa86170c3a) (w 0x69c3de87ed0aee 0x2854019848d0886 0x117c3ec82b3086a 0x8fc1c78745130a)))) (q (q (q (w 0x1a4027811e8267 0x1c143528b1907eb 0x14c4296825d0b2a 0x12ec506845d06c6) (w 0x108c0f3817b09fe 0x6fc1724445891a 0x71c16882cd18fa 0x11143c5807703e2)) (q (w 0x30042f285130fc6 0x69c3ba81330a3e 0x10d450a80330bd6 0x261422f87d90566) (w 0x12d411f838f0e8a 0xce1598435142a 0x1f641c7817b0e89 0x3152099c98508be))) (q (q (w 0xe2c08f802f01a6 0xd8c03b8a1f0eb6 0x12ec2af845d0f16 0x1ef428184ff080a) (w 0xe3c3a28423034e 0x151c4c2845f0fb2 0xcc28d8a15091a 0x187a099c133086a)) (q (w 0x4cc3f142b380ee 0x62019c0330aa2 0x32ea099c4b50946 0x8d41a2438f894e) (w 0x18c140423b8476 0x1a9c33686b30216 0xd1419f82570d5e 0xf7c23b8a9680c7))))))))) (q (q (q (q (q (q (q (q (w 0x5ec0898815089e 0x11160d38c4e886b 0x29f46a2809913d5 0x124c20c832d08ea) (w 0x6fc0ba87d90456 0xbac3cf833f11be 0xb9c14a8a090602 0x1bc437a866b0db6)) (q (w 0x1fd43f687750af2 0x8fc01987cd0052 0xeec1db88bc85d7 0x9fc13b872905d6) (w 0xbae11f854f088a 0xbac227c27b189d 0xbae11f81a70a9e 0x87221ac5d90869))) (q (q (w 0x8ec1a2833f04ae 0xac463683bd086a 0x6e43cf8307052a 0x69c3f682eb0f16) (w 0xcc3e680290fea 0x42406a42eb847e 0x9dc19d86ab0532 0x3542a7844481ab)) (q (w 0x1e7c082880b0f16 0x22dc17e83090602 0x1fb42e982eb0c32 0xcc3e680290fea) (w 0x153c62740d5847e 0x3545a98a028533 0x1f3401487f5034e 0x7c2175c23f0066)))) (q (q (q (w 0xbac2a78077146e 0x3545a9879f0536 0x1f3401487f5034e 0x6fc63e823f0066) (w 0x3545a9879f0eea 0x1f3401487f5034e 0x4c206ac23f0066 0x28cc4f5413188da)) (q (w 0x562175c4b50946 0x63407c82eb0276 0x9d401b807b0dfe 0x1840d3854f03ea) (w 0x372175c0870f16 0xa7c0938849029e 0x197406185cc824f 0x29d44bf84ab0a3a))) (q (q (w 0xbac23881270876 0x153c21381f504ea 0x21c03d878b0dfe 0x1f3401485eb034e) (w 0x30e01b806101f2 0x1e2c13f854f03e9 0x24d43cf412780c2 0x3a2175c4270f56)) (q (w 0x140c280848d0976 0x11b409287d90812 0x81c03f86ff05d6 0xdc0618729024e) (w 0x1f3401487f5034e 0x3a60c080e88187 0x140c280848d0976 0x11b441441258812))))) (q (q (q (q (w 0x30c07c81250fb2 0x4941e686fe824b 0xb1c158412581f2 0xa5414b827d04f2) (w 0x1e7c1838b53068a 0x1fb40928025036e 0x3543a287f5034e 0x8fc01987cd0052)) (q (w 0x1ca40c68198824b 0x1d1406180f9024a 0x49611f803301aa 0x6de07c846d0255) (w 0x3e409482d508e1 0x91415a831c858f 0xb1c0ac816105e2 0x20fa163c0f90252))) (q (q (w 0x1ca40568a5302a2 0x140c4f584bb0812 0x123425a84a309fe 0x6040db87d9058e) (w 0x3543a280c3024a 0x8fc01987cd0052 0xc7415a809c8187 0x5640b082f1048a)) (q (w 0xec07c81750fea 0x27ac0be85ec813b 0x12ac25a84a30fb2 0xa401b803b013a) (w 0x17c60f80cc813b 0x20fc37f83f307da 0x294c23881511676 0x1ca44f580ad0a9e)))) (q (q (q (w 0xb1c0be84b50946 0x5d40d381b70fb2 0x1f3404e80290f16 0x200459d81c4824b) (w 0x1ca403d86ff0276 0x3e404e8125024e 0x1f3406a8745034e 0x30c0ba823f0066)) (q (w 0x56441181608067 0x3e40ba8198813b 0x5f409887d8824b 0x49410380870e52) (w 0x3543a280c30066 0x30e1d9835a8067 0x142206ac4d11699 0x2102092c40d0cb6))) (q (q (w 0x139466141278a2a 0x546251843a8263 0x23e20ccc36118c5 0x11bc09641b781f2) (w 0x8c411782b0847f 0xb1e1ae8b22856b 0xb7e209840d05bd 0x1692175cad50f39)) (q (w 0xf3632a82f1896e 0xbae17582db0f3a 0x314221ac4610f21 0xb42222c40d0826) (w 0xfdc35142918522 0x133e1bc8ad08927 0x3142098c4eb0261 0x16344be4517827e)))))) (q (q (q (q (q (w 0x188617b8a4a8bdb 0x115c587857d1995 0x102c07e81c50a4e 0x102e2118463087a) (w 0x17a2351c80318a1 0x36606c8457090a 0x36421d88c50879 0x300206cc5150846)) (q (w 0x3144242ccc30afa 0x273c38c80d9145e 0x153c28a877703b6 0x1b6e2a3874d1a4e) (w 0x10cc66184e50285 0x10fa0a1c423086e 0x17f430b848d01e2 0x207c28f879d0aee))) (q (q (w 0x108c3d5c1430ec7 0x273c38c8a2f0a92 0x153c3bb854703b6 0x1b6e36d8d270a2a) (w 0x1e7a401c90719a9 0x1c6462c88030db6 0x14543bb81db139e 0x108c3a68d270a9e)) (q (w 0x5406c46db8a8e 0x28bc29487aa9047 0x1c6421188030f3e 0x154462c81db139e) (w 0x1d8a3d5c74d0a2a 0x14a43d580d91986 0x108c401879f145e 0x31640ed89cf0e32)))) (q (q (q (w 0x76e3a685150aa2 0x3643b1ccc30879 0x366211846301da 0x31440a1c1431045) (w 0x2c0c0e2857d0a46 0x154451785150e9a 0x330a3d5c01503b6 0x1eac2bf851f0286)) (q (w 0x154451785150e9a 0x7c4466838a8287 0x24ec0e3836300ee 0x1454294879f181a) (w 0xfc21f47ab8aa2 0x15fc46581c5091a 0x3004291879d0aee 0x154428a8529103e))) (q (q (w 0xde40f189a2807f 0x108c01f83610e32 0x76c3bb87ab0286 0x29b41d541438db6) (w 0x1d341b08cc301b2 0x15fc20540d98846 0x362205c5511802 0x50c398840b08c6)) (q (w 0x3662a88a2f03b6 0xd6436d8a4f0715 0x1a4334414380ee 0x10444f641db80de) (w 0x24ec3e988d68817 0x128c2058c508f57 0xf1424684010a06 0x5aa16fc2df0f26))))) (q (q (q (q (w 0x1b1424b43c5814e 0x200e17e8aa48817 0x189e31485ad0c4d 0x207e27284eb18a1) (w 0xf4a330c48d0cc1 0x13a45004823813e 0x154451748418b3a 0x18cc1f083869093)) (q (w 0x14221f0c4c50806 0x60c4d54879888a 0x131420184fc918b 0x23b607e89c0919b) (w 0x115a47cc0fd1561 0x12d42318423103e 0x11641b1838a920f 0x3e4211844106b2))) (q (q (w 0x18423186db120e 0x18ac2408cc2920f 0x15c38c80ed14c6 0x2c444768459161e) (w 0x118c21189070f36 0x20a607c88288c57 0x18ae231862b1669 0x23523c7c1030f1d)) (q (w 0x1e4c315873103ee 0x7de24686e30cb6 0x10e4371c1311621 0x1e6a0fbc42303ee) (w 0x12d440f40d981b2 0x51e0a389e091db 0x23b621188ed0875 0x2082483c4b70f39)))) (q (q (q (w 0x1854316828f0abe 0x1c5448388cb0aee 0x1b6c0a18a870eee 0x7dc3cd862b0e62) (w 0x1e4c16f848d06b2 0x10f4211843b11da 0x108c21d84ab0846 0x98449c89808287)) (q (w 0x7de2fe863712fa 0xb7e25a8423110d 0x314440bc4a3102d 0x207c22d8b3906ea) (w 0xb7c0a184230f1e 0x1b6c29a83868287 0xb7e0a184610f36 0x1e3c38c81b30089))) (q (q (w 0x231446385f9012e 0x128c65e45f98e9a 0x31c1f58a469043 0x1844108c51015a) (w 0x1cc403987150306 0xdd452348878c56 0x2b40b5813b0e32 0x1cc38a80910306)) (q (w 0x2852476c62b0e62 0x221c4768c510946 0x5aa16fc2df06b2 0x291c05383750a2e) (w 0x1c540c182df0f1e 0x23a4315873100e6 0x117c3c9862b0e62 0x29f42b542df8286))))))) (q (q (q (q (q (q (w 0x1c642b5c09114a2 0x117409d813d06ea 0x108c3a680ad02d6 0x60c0b548878306) (w 0x8ac04b882091db 0x23b405380ab0f1e 0x314409f88170c22 0x108c3a68183110e)) (q (w 0xb7c20487150802 0xb7e0a1845f0f26 0x7642ac8b7914a9 0x29c056871906fe) (w 0x8c41a148878e9a 0x20460bc88108463 0x5c40b680ad0a2d 0x25c66288de8a2f))) (q (q (w 0xc7c2fc88c50866 0x27bc3bb874d0a2e 0x1c540bd811f00c2 0x117c3c980df1022) (w 0xb7c31587310286 0x1e4c40887150306 0x18ac398814308be 0xe34061838a8bf3)) (q (w 0xe3402889c891db 0x242a483c409150e 0x145c201831f10de 0x39c1c6867b0306) (w 0x1e5c3c6800100a2 0x28b249ac0d3022a 0x241c38a89351392 0x17e408a811316b6)))) (q (q (q (w 0x1cc4211878d05be 0x117c3c986db0c56 0xb7e0a184610f36 0x3622fcc35d1429) (w 0x2a0206cc14308c2 0xdfc02b8183082e 0xb7c04c839d01b2 0x102430f40d9948e)) (q (w 0x108c06c871500e6 0x1e4c36d862b0e62 0x50c230879b08be 0x21bc3ff86e081b3) (w 0xdfe05380ca85bf 0x147a370c3090dc1 0x157c661852703d2 0x1ddc47a879d0b02))) (q (q (w 0x1b841a28235147a 0x13ac27286cb1492 0xc8c18f8a1309f6 0x207c1d8840305be) (w 0x117c3c980d90976 0x7a63c687970286 0x160453e86d107a5 0x123c3ce81830132)) (q (w 0x1c540f4848d0e9a 0x18ac25d87311536 0x1e4c20080d9103e 0x1cc446a814308be) (w 0x50c22f87930c56 0x12ec48c80d90976 0x50c22f879301b2 0x285206cc62b0e62))))) (q (q (q (q (w 0x76c08f414386c2 0x330c2be83d283d3 0x100438a82df8132 0x13a425d85011536) (w 0x13643c9817b09c6 0x123406c879f10fa 0x29ea26cc62b0e62 0x181c63946d18c96)) (q (w 0x207e0c180c48dc3 0x1e7c22f865310f1 0x21be26c848d01b2 0x105c04c805b0191) (w 0x18438a828f08ba 0x287c0908d070eee 0x1e4c0bd80df0f1e 0x1cc421183a110de))) (q (q (w 0x28b2064c4d90c56 0x3242fc486f83b6 0x192c37040c9891a 0x2a24437890a8bf3) (w 0x285438c835901a2 0x1e5c3c6878f0286 0x18ac398817b0846 0x1364588879b0db6)) (q (w 0x21145f946db891a 0xdd42d98c508dc3 0x124424786db08ba 0x1e7406484230f26) (w 0x1e7c24684d90bf2 0x115a064c74d01b2 0x136421180c908be 0xdd6588879a8193)))) (q (q (q (w 0x1d0a229c4530c91 0x27ca26cc78905c6 0xf5c25746db81c6 0xbbc120826487af) (w 0x2e5454780c284cb 0x3182061c0310472 0xbbe228844b0baa 0x12be46b83f314cd)) (q (w 0x2561af809507a5 0xd7e24c83950929 0x22321cac0290f71 0x9bc168442d885a) (w 0x19ca137c1df12ee 0x125628a842705ee 0x148412680ef057d 0x14540ef822b037e))) (q (q (w 0x126624a801f0536 0xb3411582b70da9 0x125400f829b04de 0xafa24cc5150932) (w 0x19ce0df8521049a 0x1264339826f0455 0xa6c28a801f092a 0x330c52b801c84df)) (q (w 0xb4417a85e9084a 0x8ac14d853b11ae 0x249428a8a431586 0x283c38442f58b32) (w 0x1edc2a788f705aa 0x69c0e186ed06aa 0x12560f181c70a2a 0x1266291893f06a1)))))) (q (q (q (q (q (w 0x2c742d6895d0929 0xbd42a081e30932 0x249428a8ac304de 0x78c24c8a1d0a3e) (w 0x9bc28a82f50a82 0x70c24c42f5924a 0x14fc29e81e306a6 0xbd4492826f0a2a)) (q (w 0x25745d187b685eb 0x1c242d681c700ee 0x267c28f89a30a7a 0x70c50e86ed06a6) (w 0x9bc24c81a70372 0x2bf224ac51505ea 0x744376449980ee 0x2574396876d0932))) (q (q (w 0x16bc1b183591066 0x14fc5ce84830b5a 0x263443989090a46 0x5c0cf81a1044e) (w 0x108c2f4826f092a 0x74628a829b05ea 0xbd40e883790f8d 0x40402241d18a2a)) (q (w 0x4fc26a8b92808b 0x7462a881d0844f 0x9be0df8317057d 0x147a17ac6f71729) (w 0x2ba434543179986 0xb3c14d82e48907 0x11dc44b449585a2 0x18dc31a825907ca)))) (q (q (q (w 0xef430a89f1067a 0xc1c44185fd116e 0x126c2538c5e8a7b 0x19ce150885e8a83) (w 0x187412b83b70d15 0x281c5048345067e 0x2fc41de88948dab 0x11dc2fe88830c32)) (q (w 0x1ffc1f285fd0c36 0x1c0c46f478f9386 0xa432687008f8f 0x193600d8017003e) (w 0x138401184191841 0x1d740ba81770ca6 0x1dc438187c7067e 0x5c00d804b0c9a))) (q (q (w 0x2ee2326c31f003e 0x2ec427f8501091e 0x173c58d86489067 0xdcc48d48458bf6) (w 0xcf411a861890bf 0xedc5cb486f8612 0x25f2439c3b51196 0x5ba43cc7ff04c2)) (q (w 0x1384643488d827a 0x23de26d898a912b 0x32120a3c2a5028d 0x62c6a240ff81fe) (w 0x241e2588aea854b 0x146240dc6571035 0x154410545198cae 0x20a623688288417))))) (q (q (q (q (w 0x66240bc425102d 0x15a409141998206 0x10c61b284308247 0x34ca3ddcb290f75) (w 0x2c3c551490981c2 0x106020856e9233 0x1efa2b7c0770ccd 0x28440fb466793ea)) (q (w 0x1b564fa86d483ef 0x5823dfc5490fc1 0x916238809d048a 0x344a238c8050139) (w 0x2bba24fc49f09aa 0x16fa402c6530c1a 0x15a435489730ebe 0xca45d445bf8b22))) (q (q (w 0x246e1848b8c8d53 0x116249ac64d0651 0x186a22cc35306aa 0x19422ffc5ff08ee) (w 0x142a328c4ab08d6 0x3c459f4939881a 0x25fe2ae8b2492ef 0x241a4c0c41914dd)) (q (w 0x1354626490789b6 0x11ac2588ae50a1a 0x1f0c01487df0cae 0x5560aa8518930b) (w 0x195c0cd89851036 0x1f0c01487df08d6 0x66c0aa85108337 0x1f7c23584b10cae)))) (q (q (q (w 0x1f7c40d87c30052 0x31320aac7c30052 0x22a42588413192e 0x1964258850f02aa) (w 0x5560aa818509b6 0x25f20cdc3df0855 0x8aa1efc3db07b2 0x10ae2f282a118b6)) (q (w 0x14ca28cc0290f11 0x240232bc25b04c2 0x206e2c685311a12 0x269c4b284bb0baa) (w 0x26161b48331100e 0x262e27381811a19 0x268624d84a71869 0xaf24d5c8f70f95))) (q (q (w 0x6c429b49c185ae 0x1be20d8c4f308d6 0x1912075c0fb01d6 0x17da07dc60d09ce) (w 0x2d6c1f8453785ae 0x1be21f8c5010a06 0x11722fbc08100f6 0x1fba322c42909ca)) (q (w 0x2afc61d49c98222 0x30da4e7c3690986 0x27264e48c1900aa 0x272407587ef0579) (w 0x28a2075c1810222 0x2aac22947ef896e 0x1874180848288a7 0x9dc50080c30f3a)))))))) (q (q (q (q (q (q (w 0x258c5ad81f104f6 0xd8c555849900ee 0x13fc25d83d908ba 0x364064879f0ed6) (w 0x1e343cb81c70846 0x1e6c0bd81e70a9e 0x444172882d0907 0x1dae06c879f03ce)) (q (w 0x21f458a80df143d 0x1e7c3b58b1108c2 0x1dae0bd842301b2 0x21f608d8b570241) (w 0x27624e4c4c310f1 0x10145c249e181f2 0x108450589e107ae 0x1fdc22885d5083e))) (q (q (w 0xda4088878d0f2e 0xeec4a9861693c3 0x1ab42488405070e 0x12ec3c687970df6) (w 0x130c3cf84bd0982 0x227462d8a8c8777 0xcc448088db1946 0x130c3cf84bb0e9a)) (q (w 0x9742988513113b 0x16341dd859504a6 0x1e5426084c306d2 0x94c294889c92a7) (w 0x209c565489d8a26 0x14a4693854d0f36 0x1ddc0e4853093d7 0xda43cd864f0da6)))) (q (q (q (w 0x2274261879f13d6 0x1e744a989bc8da7 0x110c44e86d31182 0x130c3cf89eb0a52) (w 0x20bc62d82e48da7 0x17742f088db0c9e 0x1b4c19889010c8e 0x130c3cf84bb0e9a)) (q (w 0x10ac3bb46d384a6 0x14cc0e381c905a2 0x1d3412986d30b1a 0xb92369c54906d2) (w 0x71c168882d0856 0x1d342c6859f0a66 0xda419885490bd6 0x328a2cfc4c30f3e))) (q (q (w 0xeec4808595044a 0x152419886d30b3e 0xda422188c10f3a 0x130c3cf84c10976) (w 0x287c27d88d4844b 0xe2c350802f05de 0x10142b7890b15b2 0x175420f811707ae)) (q (w 0x1e5c11287f708a2 0xda439885490f1a 0x163c0fb8c56822f 0x1e743c6879710e6) (w 0x14b420f84431182 0x8962a485d506d2 0x1ab40ed8a2b0719 0xeee2ca86fb0dfa))))) (q (q (q (q (w 0x1a4331869f13b9 0x7ac1c688fd0056 0x1e5c11283bb07b6 0x974210841f0f1a) (w 0x17541b485310a5a 0x163c5c2402b8a92 0x107c1b4854910e6 0x26bc3cf41eb8842)) (q (w 0x89606c842308be 0x25821edc28d1085 0x3643cf459f8cb6 0xdd62f5837509da) (w 0x1a2a331c4910d95 0x5ec28084050eaa 0x1bee44d841f0986 0x5ec3d3878d0f2e))) (q (q (w 0x1e5461487ff0642 0x130c4be858d15ae 0x2a143cf85fd0f22 0xdd45d587770aba) (w 0x1ecc51c879305d6 0x130c4be858d15ae 0xbac2ae8a850f3e 0xdd43c88a390f26)) (q (w 0x23ba37ecaaf110a 0x1bf23aac91f045a 0x155c426484388de 0xbac3c884470f3e) (w 0xdd61ba8a390f26 0xdd22abc4030a01 0x304433843758a2a 0xbbe34f82ee909b)))) (q (q (q (w 0x17742898cb90c85 0x1ddc532854d110b 0x3ec5be8cc318a2 0x22763278331161a) (w 0x100c61d83210df5 0x1e5c3bb87a70a02 0x1cc40bd82eb0f1a 0xbae51c87930986)) (q (w 0xd840eb88c70e31 0x23242158c5d059a 0xbac16d874d1926 0x210c3d9889d0f3e) (w 0x1bf421a83750f2a 0xdd611d88f485d7 0x2ec4192848f03ee 0x272450b87ff09fe))) (q (q (w 0x130c2fe817b1432 0x1e743c68797064b 0x10d63cf8111061a 0x1ddc37dc54f11f9) (w 0x226237ec2eb0f36 0x163437e855903b2 0x25f40cd83df063e 0x444186879d0ffe)) (q (w 0x32ac21546fd8992 0x7642ac874d0bca 0xc7c51389469087 0x110c29f858d0c6a) (w 0x17f428a81d90ab2 0x210c088830d0f3a 0x10941ac803e9087 0x1e4c2008445117a)))))) (q (q (q (q (w 0x1ddc175879b0a9e 0x11162948754807f 0x112450d802f0931 0x1e3450f8067023e) (w 0x1d5603b82eb0f36 0x247c44cc097129d 0x256447a489d814e 0x1c6440188c99106)) (q (w 0x1d540bb8715113a 0x11142638185118e 0x17f43c68797007e 0xb94186879d0eee) (w 0x1e4c37e88430222 0x10d43c984ab05d6 0x3643c8403f8f3e 0x34e201fc79f007e))) (q (q (w 0x1e6c460885f10d6 0x79c01f873105d6 0x28c4ca8718886b 0x145459a84ab01d2) (w 0xfc398855108da 0x179c5138718888b 0x1a8c18f80fd01da 0x137c26a87ff058e)) (q (w 0x1e7c22284bb1026 0x1cc423684350f3a 0x15e221ac793007e 0xcdc44188f50922) (w 0x272435888330dee 0x11162618a130ffe 0x12342bb82451591 0x11141848b8111ea)))) (q (q (w 0x1e742fe80f90302 0x10d431587911182 0x1e6c3c6879703ce 0xfc398879f05d6) (w 0x1564423842a886b 0x1cc442d8b010e9a 0xfe21a8777007e 0x10d629481d91816)) (q (w 0x177c20e8a9f0c91 0x15fc5eb85208ab3 0x77c25783eb11b6 0x1f4c2a8893b0f56) (w 0xfc3a68515173a 0x351c03f0b2e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(3,548888),(4,572010485164728345),(6,137451705696443),(7,876630),(8,2435204416456364179460),(12,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(20,16979533911),(21,3651133341280189791662083601235993),(25,17047003262),(31,139653480349748),(32,972885832146034821),(34,7231938918596048126085),(37,1335320),(41,3837314625581896466439),(49,144294180267719673645361034118545182703620),(51,391835709717291015),(54,238713322386694149),(56,126458266853510),(60,17114833116),(69,92369178460297),(70,9334863232799689334808),(74,8707854109071897665669),(77,9335092953768107606161),(78,76170444013856571874508940),(81,14765719685),(90,8191282198221545406598),(95,121502544691217),(97,59928820097061),(100,118209580343348),(106,123709756735703),(108,118209580621876),(109,972861642084851847),(116,122060555886739),(117,138550613057660),(125,140754602909886),(127,99515802632216),(131,990907379897245829),(139,54407270237848906836402228),(145,4095636594410358423596),(146,9187491980684071469263),(147,136904701411492),(152,14967038149),(153,14832746629),(154,9187550532977523703905),(161,120960708673669),(162,9224371956933029675195),(163,118210050556051),(166,140203706269883),(168,120411020476564),(170,139103657795686),(201,999917328870219911),(202,391835709247488007),(203,53330340814865),(204,90169685377157),(205,69827377619015),(206,1013422626436186257),(210,16980148387),(214,1315075283132653572),(215,1315079681783144452),(216,138555177050236),(219,15101100185),(226,810742502202318980),(231,1324083581899038726),(232,1892533),(237,1787965337627672585),(240,12147957908),(242,1035923583082487942),(244,14647012049694654382098),(245,1416267481396980084906529089167025631259713542),(246,139103322169365),(251,314474552378742799696000467005),(255,21104030009139818081447655068085469228),(258,468430992404308006),(260,495453140528382039),(261,15503843526),(262,66527634972742),(264,1117016417478754424),(270,4649056922773817245740),(272,14899929241),(274,123709488005172),(275,123709756153998),(276,554003234286264358),(277,102266259734690),(280,34088954470432),(283,10773137257317103992836),(285,7315234848),(286,2515281263461055165612601259868192),(287,1121497473023680660),(289,1153052362061512877),(290,76170444013854373186896020),(295,1067474069577007252),(306,105016045478050),(307,1315075283132653589),(310,8191345249715840295060),(311,1139510223473844372),(312,1076477970430886023),(321,463918594938707993),(328,1035941177349095602),(332,544961945942655001),(338,123708951216273),(345,67103316034376716024881177),(346,29140346839060),(348,15053034108739421585474),(350,12349513876),(352,1010196854899879905402200621122),(354,468412297619251205),(355,123709555318932),(367,8117549291514004873361),(368,122609976574115),(373,16711581748),(375,118478567708923435212652584),(376,140754468937896),(378,224307687497772),(379,124258908332187),(380,311992929939422362203222278210),(381,122609573044256),(390,1139537711398584407),(392,1139514621721690274),(393,140754468700329),(395,1062977070576648398),(402,38388006936217796339056665),(404,140200551743650),(405,140202632241312),(416,53330340872217),(419,80273342496835),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(429,178125984538628),(431,191323345518685),(437,32039855025575894637199399),(440,463922444504342535),(442,572025876179689504),(445,126458200178887),(446,16712007833),(447,7674638256168252833927),(449,15089733919008555704326),(455,1153045214162165920),(457,14563614787),(458,68177841807427),(460,126457864577158),(461,15053020595190753755202),(463,923326993851793540),(465,563003284902903825),(466,932334193106534532),(468,8486502177488550289568),(469,986377388634980484),(470,14094074003),(471,119860593524899),(474,57180846399558),(477,171520758116787438012234715197076230316050),(479,432889683618571360500447750384354515550224),(482,999887088542425223),(483,1139547609687818408),(486,16980582568),(487,31433842382072214930472966),(491,468430991934496847),(493,102266460979345),(495,69827377635407),(496,4686022491057880162372),(497,38387453479846891496267846),(499,139104932913249),(500,120960776290373),(504,2515281265576786003375548444966920),(506,21442624430087),(510,9408965499558397722784),(515,1148544363917623464),(517,1787986232040063046),(519,77379554490089513927573649),(533,98417969012898),(534,1017933924859789459),(536,53332153065494),(538,127005673988148),(546,38388006936217796339056684),(547,140204444541154),(551,468399103009914905),(553,631424985906125165845961572519),(554,123709958054086),(556,7969961802832651796612),(562,1013430327178821792),(563,572025877991931983),(564,32040297616812779986280454),(568,623988277988738370696996094096),(572,140202833838225),(573,17114833084),(577,614083245889932923671119470617),(578,127008224428237),(579,628941247698933842577433174152),(580,9261251928781256556691),(585,15436669071),(586,1116997172468170904),(587,1459223459242016838),(588,544974042382540825),(591,140752589643984),(594,139104060399804),(599,9408965495159814340742),(614,1576329145255452749),(615,127008090284167),(620,9298280511169976664088),(642,8523726907),(643,15101255888),(651,67102910115976888678752308),(652,756672915240050728),(666,14899929159),(667,136904768684213),(668,936832844864536709),(670,4686036000755170132021),(672,1013431426019033128),(674,17181909145),(683,53332622827552),(684,9408911450314413629510),(685,140754200354985),(689,139104932405401),(690,17114652897),(693,62871005538427247334113413),(694,12349366324),(695,31435871780660139377500169),(696,727940178934488086356751859717),(697,2150192938835204822921503102779458),(698,16980385973),(700,200118431744044),(707,4464607518428148318249),(713,1035911485299957784),(714,1648386740299874350),(717,120960776290457),(719,16712007905),(721,140203303690415),(722,1153060609539670184),(723,140204511453359),(724,1144045712428351662),(728,17114800344),(729,2089179),(735,172884213834873389118645649592193498234924),(736,990911779286171854),(741,12148088980),(758,131400163369054),(760,17114652743),(762,65894242622850078675615876),(763,9297848144166682435708),(764,1148557008100360354),(767,68725852823612),(775,113260906021007),(777,1144052860663316666),(783,8191322758102626467848),(784,9372081020809457844379),(785,1153060608667254963),(786,25994340362177373765050388),(787,1139548160719028412),(789,118209580834868),(791,8120721449),(797,9482775003198496850098),(798,1157563659545428159),(799,140754468741339),(802,14698602694),(806,140200551669881),(808,17114800353),(811,468430990793498671),(815,1751936540138848260),(816,122610378350624),(817,1002769214664167623753611198530),(818,121504424476725),(819,1783494178089844768),(820,1787965337157812228),(821,1751958533056086060),(822,1823994134176776196),(823,3318039),(824,1842008532686258180),(825,105015374389413),(826,468412845562855429),(827,3318031),(828,108097937136992260),(829,3252501),(830,120960776290485),(831,3318037),(832,3350805),(833,572010484829118496),(834,51682885181459),(835,3252503),(836,77077212210542447646490694),(837,262470492037476332793191841836),(838,3350807),(839,3219739),(841,3350817),(843,3219749),(844,3252517),(846,3350821),(848,3252519),(849,1040449174418915380),(850,3350823),(851,1769972931565568044),(852,9408681751888803446946),(853,1783483730447679532),(854,14499618272979467206722),(855,1819512527466643500),(856,1842030525603495980),(858,3350833),(859,37480611536681379444654146),(860,109414159106183),(861,15101255861),(862,120960373596308),(863,3350847),(864,68726724984891),(866,3252549),(867,3318085),(869,14942340130748496445506),(870,1751969531729395758),(871,139102583545977),(872,17114833101),(873,3854103519681766626972054627713071),(874,309512818435974972918718758944),(875,262472305868950137102397882384),(876,2435235959247418310662),(877,14499438108649850052614),(878,8707908162161353228429),(879,3318111),(880,9408965499556988289186),(881,16711868613),(884,1580799754298769412),(885,80273342496875),(886,756685010740740136),(892,1134987379439861884),(893,544979540074897433),(895,1143994578694602878),(896,963850593599782998),(897,10939768893),(899,1035908187637710950),(900,684627416702812184),(901,1008886589873487968),(903,15101206595),(904,97867675435040),(907,17593863946245),(908,810728206269186100),(913,828761299429081140),(917,16980361435),(921,8389484597),(922,68722496970784),(927,123709152592020),(931,17181941941),(933,981897982156251301),(935,126455112474729),(936,7969876235539377528892),(939,83572547723273),(941,3837386660635610390535),(943,2576175536713622981926657091674158),(944,17114554531),(945,981903480117117076),(946,140754468946125),(948,2150098844208105591415721020260358),(949,7932910652957837828121),(951,69825095983126),(953,851277648030400656),(957,1117012568181407864),(962,16980025497),(967,38388006936220543708807228),(972,8389492795),(977,1153052362061652173),(979,69822142816288),(981,140203236442318),(982,1148517422460141730),(983,15235268774),(984,1148519071996018850),(985,1035926876180766772),(987,1116972980930379896),(989,1787980734951243780),(991,1135033558257049705),(995,734155465248194585),(1001,17114652807),(1006,138001058357342),(1011,468396903785209861),(1013,468400752277233669),(1015,139102650925237),(1019,56631157776466),(1020,463924093772251215),(1021,139105000063164),(1022,12752191669),(1023,69827377741886),(1024,779213455983067284),(1026,140203236532443),(1027,56631157776406),(1028,1071984270166614182),(1029,103366241099924),(1030,140754468946140),(1031,562979093835259945),(1032,53327991848977),(1034,51682885394454),(1035,16779034843),(1036,138003475005588),(1037,631416522428795256867534946374),(1038,118210654806109),(1039,792713258540826760),(1040,120407261872268),(1041,8707854109071898083461),(1042,9408979012007554154658),(1043,833250051756556328),(1044,15100747912),(1045,9445881510652762488994),(1046,17114267814),(1047,17114267826),(1048,139103792021700),(1049,2535563673064706714421764238442528),(1050,1153061709319864508),(1051,17114267829),(1052,140204712927420),(1053,2875675),(1054,104463940657294),(1055,122056126701710),(1056,140204712845519),(1058,77077212210552893074104390),(1060,15503909071),(1061,990912327162527892),(1062,123615875086319827846053892),(1063,47833453633555),(1064,17114521753),(1065,29140078370836),(1066,139102718148756),(1067,9371909852130196578344),(1068,77380661150554969770483750),(1069,101715093651496),(1070,1841985443277717510),(1072,1153060607593390268),(1073,9408979019704269529184),(1074,14905541226988136898592),(1075,32988100501521),(1076,69825901322327),(1078,4021858607171692167176),(1079,68727664525357),(1080,118759605084308),(1081,572025879132741702),(1082,1062976518337495208),(1083,1144045712428294318),(1084,69827377741871),(1085,120958896832659),(1086,123615875086324776118198292),(1087,1507491),(1088,8117513256110117003314),(1089,69827377725500),(1090,77380661317235435050426455),(1091,60150701114882947986612276),(1092,69827377725493),(1093,16779067539),(1094,999903583431557262),(1095,45633759518740),(1096,391850002898657289),(1097,68727664771125),(1098,140202699489376),(1099,274854729019115366590001463342),(1100,936843840987472014),(1101,572010484829143110),(1103,743151116342337574),(1104,108308875313222),(1105,572010485164728352),(1106,123708749963454),(1107,56630687506451),(1108,16980336855),(1109,9187307307807158878372),(1110,2150190453584585897409895756611588),(1111,2535563673064669874986709496119300),(1112,11946590355),(1113,115461875015701),(1114,1148517422661386385),(1115,68727664902197),(1116,101167217803412),(1117,139100905914530),(1118,468418346275381273),(1119,828761849185288354),(1120,1139528365549494324),(1121,137454121795771),(1122,122057334734993),(1123,147),(1124,314474552821491685659997913148),(1125,69827377856604),(1126,69825498677327),(1127,108099036648620036),(1128,136904701649112),(1129,137997098647612),(1131,117661570228358),(1132,77380034150470326601253037),(1133,1148555905367113890),(1134,140754200363223),(1135,53330475188249),(1136,563003283896442905),(1137,68723637919776),(1138,68723033899040),(1139,122058542629009),(1140,53327991832584),(1141,9187496469987362930820),(1142,1459223458570371076),(1144,32947139699609123953328172),(1145,7785354754356472332420),(1146,69827377856572),(1147,1843415),(1148,990910675546087557),(1149,626467786099326724928628375679),(1150,468418346409599001),(1151,16980435108),(1152,140204511707358),(1153,6510313489),(1154,553977392339886100),(1155,139103322169489),(1156,29139474259987),(1157,14610298737421724516418),(1158,103915996954786),(1159,68725651431484),(1160,141303955308668),(1161,15503483004),(1162,139103792021668),(1163,828761849185280148),(1164,69521204589670399416148116),(1165,68722496839697),(1166,136901815607460),(1167,15503655084),(1168,92368640614409),(1169,17181909217),(1170,127558852722851),(1171,139104932921528),(1172,5387097861545668059156),(1173,1148555359906652350),(1174,136904768676024),(1175,1153061709319880894),(1176,238708374114467845),(1177,118761349873757),(1178,140200551743609),(1179,891803995416363143),(1180,8302034753247350743200),(1181,17114652870),(1182,572010484829044758),(1183,127558516768901),(1184,130300517498933),(1185,623988277693590468266422337676),(1186,29140078297108),(1188,7674638263316085088398),(1189,563000534983155732),(1190,12752191539),(1192,53332622442513),(1194,5608458773931871248420),(1195,51133398310982),(1196,32947139726638968994381890),(1197,67294743390343628106073905321132367893),(1198,140754200363189),(1199,990907379897245849),(1201,468400752277372953),(1202,4058752127208035762198),(1203,936844940499099784),(1204,136904701427878),(1205,140754200355000),(1206,77379554481079015601078406),(1207,16912310325),(1208,8338919220998489505940),(1209,314470321470415540720478142508),(1210,468430991665971238),(1211,14765719699),(1212,8486452634594114289798),(1213,1076417492458979366),(1214,69827377872990),(1215,16711950551),(1216,8301823051074750234764),(1217,68723436593188),(1218,1148475086497046550),(1219,1071953480082833553),(1220,1040435979876712623),(1221,140202430939289),(1222,15839592611),(1223,108099036849946628),(1224,140754468946108),(1225,17114603735),(1226,1044962122310688903),(1227,1121511769090990233),(1228,2150175607069896720337864199553028),(1229,1044924732271468604),(1230,118761350266973),(1231,118210654806169),(1232,1135030815988236412),(1233,15503769766),(1234,468427692124217361),(1235,56630687973398),(1236,495453140528324646),(1237,138553565610070),(1238,136903292125337),(1240,12349390911),(1241,122058140147872),(1242,311992929976338372197068931138),(1243,8301827554674377588872),(1244,8117414159882596286597),(1245,17181909176),(1246,495453140528414807),(1247,563009333156831302),(1248,16711590036),(1249,69827377872958),(1250,1153061707238965410),(1251,138004548583588),(1252,572025878663061551),(1253,846777897163571353),(1254,17114243225),(1255,6788973833459308699735),(1256,7895895594564756512854),(1257,140754468831420),(1258,1338760365869130634451910846971913),(1259,131400163344446),(1260,66496380783476466768281670),(1261,1153061709319749822),(1262,1324083581899038729),(1263,4685972947612547407904),(1264,4462575817462760217118350728945716),(1265,14429888659),(1266,3173137230899041058820),(1267,77078171589914098054824056),(1268,1117015317564457080),(1271,22542136057878),(1275,68725651243067),(1276,1117014218254172280),(1277,69827176046639),(1278,103366241058964),(1279,109408386940936),(1282,68725986926624),(1283,68725651120160),(1284,8389361723),(1285,468430992672219143),(1286,468430992672809039),(1288,8523702366),(1289,8523595835),(1290,120960709066900),(1291,572024229395554336),(1292,69827377455136),(1293,2435204417556077133828),(1294,108312969494662),(1295,22542136057876),(1297,563000536124137532),(1298,9297974246605583335548),(1299,127006345150599),(1300,120960709066933),(1304,1148557008100040866),(1305,932341890627543180),(1306,140204712886460),(1308,2040033),(1309,1148545463832297638),(1310,1819512527466668073),(1311,68725651185700),(1312,69822209974304),(1313,127558852821167),(1314,981902380337037398),(1315,14899929286),(1316,2576128491365168170659189658861612),(1318,9335115471767049961634),(1320,7674638256168252850309),(1321,113809185407112),(1322,1044962118687047842),(1324,7969939277135114453000),(1325,311992929976338370547801489474),(1326,77380661366798129219485894),(1327,122408425186410819356295234),(1328,119688342092277903713206338),(1330,136904365940932),(1332,140204712632482),(1336,896315842521899142),(1339,1677901841),(1340,8117490733720645304465),(1342,936844940499099788),(1344,7674566190327542120583),(1345,6493974569610130817159),(1347,468427692124086289),(1348,468427692862636064),(1352,8560329672983143260247),(1353,468430992672694351),(1354,1765480330611507246),(1356,32988368994321),(1357,53332622385169),(1358,1139548160517742812),(1362,990895282853126277),(1363,7969822200040766210183),(1364,104465954103431),(1369,1035946675981140102),(1370,972878684850626695),(1372,7674638263316085088392),(1373,120960977502356),(1376,55615273738284145050394711),(1378,981897982155816976),(1379,1139548159443583138),(1380,15839584420),(1382,136905037242564),(1383,101167217918085),(1384,14497276102),(1385,136904701427847),(1388,2150168177918503742550628370685956),(1389,123709823836308),(1390,56631157809239),(1391,57128128270896396512624776),(1392,436899747497435168),(1393,563003285842878496),(1395,69827377520690),(1396,68726725271643),(1398,1013423728363954336),(1400,69825498636355),(1402,5839020054),(1403,1153061707440578750),(1404,1148545463832068262),(1408,127005942497449),(1409,8707908162161353261224),(1411,1035907085978312785),(1412,1153045214564819104),(1413,15089828501747556081668),(1414,140754602811582),(1415,118761685926095),(1416,16711925975),(1418,118761350340756),(1420,88859885128367218314510342),(1421,1076417492459208774),(1423,140754200355032),(1428,6308945987),(1430,981897982155882520),(1431,999917328870793351),(1432,139102718148761),(1433,16980304025),(1434,14496768136),(1435,999912929481719943),(1440,8302025743848535875744),(1442,6979870728),(1443,2089213),(1445,1013431976714764496),(1447,69826371084375),(1448,123153825849411),(1449,68723033915428),(1450,923334691372802184),(1452,468427692258238472),(1453,468427692728123400),(1454,9335043388883439091857),(1456,14698610903),(1457,11946737727),(1458,17114218662),(1459,828761849185206425),(1462,16711614617),(1463,12349390995),(1466,855785088297115668),(1470,17181909161),(1471,139103322169540),(1472,68727664771117),(1473,136903694426260),(1475,53329065615382),(1476,562979093835227141),(1477,121504558719036),(1478,32988368936977),(1484,140204444549304),(1485,572025879535558743),(1486,17114652838),(1488,2576128491667288936085707345477676),(1490,124809335308436),(1491,1116971880478351369),(1494,139104999973084),(1496,53332622811168),(1497,81917643235364),(1499,57177356402705),(1502,138003474841748),(1504,756686660008181800),(1505,119305065381912),(1506,136903760986136),(1508,4021867631414518071340),(1512,1071984270166655142),(1513,15973802153),(1514,1134986279256858705),(1516,163426221028544491710826299398),(1517,32038674249289998237229062),(1518,1008926177124515936),(1522,74961665948361610570694804),(1525,32040076413534073967444034),(1526,69824827506767),(1527,119687567288493311217205314),(1529,9408965508355497230498),(1532,572025878663061566),(1533,11946811558),(1535,1071984270166999175),(1536,15839584452),(1538,56631157776435),(1539,68726724976693),(1540,12752167081),(1543,1319612968828518444),(1544,47830903496711),(1545,76473118397796776538341508),(1549,68723033800724),(1550,17614096554156082120614521895129235460),(1552,1153045214564843680),(1555,69827377356839),(1556,572024229798355023),(1557,554003234286264407),(1558,32989308690452),(1562,1135026966690889852),(1563,12349513894),(1564,1842030525804879918),(1565,572013783833829438),(1567,1062977070576672985),(1568,57180980633668),(1569,53330475089945),(1571,108308875436111),(1572,2545947948336170573830),(1574,1035947774888738918),(1575,468400752277356569),(1577,1819524075560099884),(1579,2576175536713659888926703575646268),(1583,981897982156013608),(1584,88859885128367218314510359),(1587,67623992074276),(1588,1819512527668027438),(1589,224307687555116),(1590,563000534983155748),(1592,12617949353),(1594,1008890439170834528),(1596,95669055668379),(1597,1463706163987136516),(1598,12819202210),(1601,8781695141208057848015),(1602,815235105438089240),(1606,15503630505),(1608,69827176136751),(1610,490925348289396781),(1612,999894786331918496),(1613,68726724927508),(1614,9335065933273747816608),(1617,16845881510),(1618,10773344424549230477316),(1619,1116977928732704888),(1621,1044962122311000230),(1622,1148554259388268664),(1623,1117016417612955768),(1624,1139534415548506272),(1625,1116971880478941276),(1626,139103388901540),(1627,10847153946333620658216),(1631,1044936280432255139),(1632,6510329873),(1633,14631420101),(1636,131404391710895),(1638,1148557009107083426),(1639,851279296895164548),(1640,837764099563708551),(1644,104465954127911),(1647,77379960363498430413570216),(1648,8707908162161353302184),(1649,314473646016437503046470615084),(1650,9335183032362355490978),(1651,999893686149185678),(1652,16980385980),(1653,999912929481719953),(1654,1121515065209725076),(1655,9408843893572164190248),(1656,53329065615380),(1657,2150158270771006118239079124811820),(1660,8707854109071898083473),(1663,468400752277372935),(1664,74959046177398833338679416),(1666,17593863929873),(1667,1677885457),(1669,9150593950447405703188),(1670,122060489080992),(1671,238718270792957957),(1672,7969714099905478402181),(1674,77380403053827703516528760),(1676,139104932913368),(1677,8486511172590022500448),(1678,15235268792),(1682,1035951067718557792),(1683,1035926878462746676),(1685,124809201172684),(1688,104465551466671),(1691,14905541226988136923168),(1695,1139532215585407016),(1696,16980312211)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2543215 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc4112876b0f25 0x14ec32442258c56 0x120c24a453b88ba 0x18ac4c987310f26) (w 0x1ddc01f82eb0d46 0xfe01f8331086a 0x2e0207ac0f51a21 0x1ecc4398ba117d6)) (q (w 0x18d426483231a4e 0x1e5c282897d169e 0x1e742fe87910f1a 0xbac3cd80d91182) (w 0x16fa21ac03f09e6 0x17f43ff886f098e 0x282c0f544838b1e 0x201c3fb85d50056))) (q (q (w 0xbac3cd878d0f2e 0x131c3af8c568057 0x349c3d988730056 0x1e74279878d0f2e) (w 0x1e44175879b1182 0x1e542c7859101b2 0x10d621a802b807e 0x81444d804f03d5)) (q (w 0x1e5469387b3100e 0x1e5c3c68325007e 0x23043ce87910986 0x25f4175879b01b2) (w 0x23043ce87910986 0x366175879b01b2 0x7ae06c84350f25 0xbac3cd8d271309)))) (q (q (q (w 0x7ac3cf803f0f2a 0x1a2a192c62b0f22 0x13fc50384050da6 0x1e343cb850315c2) (w 0x1e6c504803f0f2a 0x1084086443585d6 0x8143fb868d009e 0x43620284f90736)) (q (w 0xd6428b84b5087d 0x145e27e83870976 0x10d427c8add0219 0xfc3ca878d0f2e) (w 0x18ac460879d0f22 0x100c39882eb0f36 0x6041988516821b 0x1c543c887b31a4e))) (q (q (w 0x3e4175879b1206 0xfc31581eb0f3e 0x349c1988325021a 0x7ac3cf82eb0f36) (w 0xe1a086c03f0e62 0x27841ac832589ea 0x1ecc086848d087e 0xfc3ca80f91a4e)) (q (w 0xbac3cd862b0f22 0xf5c1cd410d8e62 0x145e36a8502886b 0x13fc06481170f21) (w 0x5c22dfc2eb0f36 0x1ddc4638183110e 0x1e7c198845d044a 0x4442df84bb03d6))))) (q (q (q (q (w 0x1e4406489030e2a 0x4340bd803f0f2a 0x43408881170f26 0x1e54175879b0f26) (w 0x31ec24b410d807e 0x1e341c6806f00d2 0xf5c175879b0a92 0x1e343cb88a7136a)) (q (w 0xed408684f303d6 0x1524064879106d2 0xfc3ca82eb0f36 0x896236899c822f) (w 0x8941ac8c4117d5 0x1e343cb81170e62 0xed423b810d09e6 0x1524064879106d2))) (q (q (w 0xfc3ca82eb0f36 0x45e1f483868193 0x1e6c2a4850b0802 0x11e438a422585d6) (w 0x4340f5879f02ee 0x1e441b4822487d3 0xfa4398862b08da 0xfc3ca84bb021a)) (q (w 0x89608684ab02ea 0x1e421f4c4a91049 0x142e1b187b308aa 0x16fe12a82590a65) (w 0x125c57483d914b5 0x281c35886f70af2 0x152433386c51412 0x1e5c35886ef099a)))) (q (q (q (w 0x281c50484f30f1a 0xd0a266c2eb0f36 0x13342dfc6570b7e 0x894175879b0a92) (w 0x1e543a683e90f3a 0x43425d850b0192 0x32601f81eb0f3e 0x26f2112c8f70219)) (q (w 0x1fdc2ea83311036 0xfc3ca854906d2 0x7ac3cf82eb0f36 0x138411287910192) (w 0x32608681eb0f3e 0x23cc07e8085025d 0x109c3a6877710b6 0xfc3d9410d8192))) (q (q (w 0x4be06484230f22 0x1841c58359036d 0x1e54086854b1052 0x11b4175879b007e) (w 0xb944bc410d825e 0x1cc0cc8714825f 0x1ecc69388ed0376 0x1e34012865f0d86)) (q (w 0x10744d3810b114e 0xbac3cd803f0f2a 0x1cc406484230f22 0x1d34009812f021a) (w 0x434064803f05d6 0xc7c24189c28027 0xa0c16587230766 0x1e343bb82e511fa)))))) (q (q (q (q (q (w 0x1cc43d98d270bce 0x1e7401f87950f22 0x43406484231182 0x270a086c2eb0f36) (w 0x2d9418f879f0056 0x23043ce85e705a2 0x32421182eb0f36 0xd8410185228057)) (q (w 0x75c38c80130376 0x109c2f1810d0056 0x71c4bd40138192 0x1e7c25d8b651202) (w 0x15241b480d90fee 0x179c2ef803f0f2a 0x3242118791083a 0xbac3cd80130f26))) (q (q (w 0x13f41db86168027 0x1784229402b8922 0x32627a8572807f 0x172206ccab90455) (w 0x1674206864704ca 0x12742568a4509ba 0x1d645d6857b1322 0x3cc512410d8c0e)) (q (w 0x4be3f3801081e7 0x60c0b7814f14f9 0x128c425416f8156 0x105c2c083d28333) (w 0x7ae1c987b48377 0x4a101c4e913cd 0xb545b3422583a2 0x16bc67042eb8536)))) (q (q (q (w 0xfa618189f68727 0xfee0b683fb02d1 0x9ca229c055059d 0xac2054c1dd0152) (w 0xc2c47a84838472 0x13360758742893b 0x1f0226ec0290f85 0x12440ff44e98052)) (q (w 0x13f62fe88b683ff 0x142e2128bb30875 0x9122b9c0e31839 0x31a443245af8306) (w 0x18ae33685e38f4e 0x33c4351c0e301c2 0x1ee423087cb1822 0x1d0c362c17b0fd2))) (q (q (w 0x25ac58f878905ba 0x1fd40e880130ab6 0x33c22adc515088e 0x128c21d86d381be) (w 0x16643628317084a 0x156c2d684470fea 0x4c2a98515026a 0x2c022adc78903a2)) (q (w 0x156c16d842b8856 0x290c489837d0e86 0x10aa2adc5150aa6 0xb6c5be85b5197e) (w 0x10ae28a85531486 0x2d4a2dac1e3059d 0x69c0e880130526 0x1b5618f88e08d8b))))) (q (q (q (q (w 0x17bc29086c50596 0x154c28a81350b5a 0x222a362c1d10026 0x1d2c21b842f0912) (w 0x14842e68a1d0786 0x74421583930b32 0x12262a98515026a 0xd42216c42d0041)) (q (w 0x15f4115842d06c2 0x166452184890afe 0x10b62a98515026a 0xc1c21681e30e21) (w 0x1b140e8801302f6 0x15dc27e8032885b 0x111c2168acd024e 0x49e0e880130a2a))) (q (q (w 0x106c4ca805b103d 0x173436e8a1d0786 0x25a42bf851f0a42 0xa8c15082c30456) (w 0x13cc362896b024e 0x10ac1c985991486 0x7442a98515026a 0x16c230892480b7)) (q (w 0x2e6c3a2405b8aa6 0x163402d8bc508de 0x14542238553026a 0x142c18b405b8ab6) (w 0x4c1838a3f091a 0x145429081a703a2 0x156c02d8b1f0b5a 0x154c28a81350b32)))) (q (q (q (w 0xab40708bd880b7 0x16e1f3805a824f 0x1f5a09ac4e71a19 0x30fc2d241b18362) (w 0x145432a857b1a32 0x16bc20d42c38aa6 0x17142908cdf0b32 0xd421c9c51519c2)) (q (w 0xa8417b81e301ba 0xbde521822b14aa 0x57c38581630b69 0xe4c2f788c7048a) (w 0x15fc29088750dba 0x10cc217836105ee 0x14543ae835d086e 0x11ac0e885530586))) (q (q (w 0x57c4a08acc82bf 0x4c23587d90bfa 0x6c428a844703a2 0x2504581415f8586) (w 0x58e0e880130a2a 0x2b4c1bb850b0039 0x10c1ae89770e16 0x15fc28f8521034e)) (q (w 0x111c3ec85fd02c6 0xb0c0d883070a2a 0x23440e880130aa6 0x1f641838b8b02be) (w 0xb0c0d8815f11a2 0x7440098515088e 0x10ac5e9405b80b6 0x384426405b80b6))))))) (q (q (q (q (q (q (w 0xc24358415f81c6 0x57e0af887c82c7 0x2ec424784030736 0x242a0e8c4ff0a02) (w 0x38408a81db0862 0xbde48681608587 0xdde2cc83730a85 0xd521c9c1050579)) (q (w 0x3d609580f500f6 0x4ae04e80ad15bd 0xf0e21184610871 0x17d20a8c42502a1) (w 0x4fc5ee43e78032 0xf9e00e83e68837 0x1862215c1db1261 0x25da216c30b192a))) (q (q (w 0x24845ac442f8956 0x13940a244318e26 0x2c4442b41458852 0x184a219c4ff0976) (w 0x15042e042f385e6 0x111e25a83c2886f 0x1cba244c1030285 0x13bc67744e781f2)) (q (w 0xff627783fc89fb 0x10f2285c4ef19d5 0x38c08e45438bbe 0x40c410455380de) (w 0x105c0538c5f0dda 0xa3451980cf018a 0x3440c188c5012e 0x48403081db1242)))) (q (q (q (w 0x1de453084bb0e92 0x21243a740d18f06 0x33452880888ab7 0x31402b83988b5f) (w 0xe6624980971292 0x17be552887b0dd9 0x225c35f86b5077d 0x1e24009848f0736)) (q (w 0x16bc05588bb121a 0x1de428084010806 0x60c05b87490f06 0xefe12b827505fa) (w 0x1b2c1bac37518a5 0x17d623b82f90d6e 0x1e2c2d98b5518bd 0xe3403085f5098a))) (q (q (w 0x237c13a83bf09ea 0x60c2f782fd068a 0x5ec08887830ef2 0xed424684310a52) (w 0xde41b9844306c6 0x33417d8170877f 0x16ba17dc0a700ae 0xbec46b83eb07ee)) (q (w 0x2384472831f04ea 0x112a17dc17b0222 0x110420e8359064a 0xbec00981050cfa) (w 0x1df423985190306 0x444279848d077e 0xd8c02d87870862 0x48401780e6864b))))) (q (q (q (q (w 0x2fbc33d81db0716 0x4cc0a143bf909e 0xde44f186ed0267 0x4141df877d06e6) (w 0x101427f87830ef2 0xd8c0bd83250a06 0xf6c06c43bf8026 0x1bb4044814712ce)) (q (w 0xde409981830e92 0x146206cc40106e6 0x2f020a3c77d05f6 0x51c1bc80d90206) (w 0x10c40888183077e 0x5ec192850306c6 0x231206cc05b0f0e 0x12dc0828b5d043e))) (q (q (w 0x60c4d98b5c828f 0x1d240a382e5096e 0x8da17dc1110bd6 0x19ac336869501ae) (w 0x1bc03482ff18d2 0x46c4a286250b7e 0xbec00980df0242 0x1d243c18779028e)) (q (w 0x10c406c878102f6 0x12ec28c878906c6 0xc7c1f9888c81af 0xf6c04c8c4318be) (w 0x22a406680c704ea 0x124c3a480610306 0x1e241b1843101b2 0x140420085190efa)))) (q (q (q (w 0x28520a3c17b01ae 0xe2c090835901be 0x35c27f848d028e 0x5ec1b185190efa) (w 0x51e45784fe81af 0x1a2c35882f515d1 0x51c27a8a09140e 0x4845ad8403005e)) (q (w 0x5ec2df838b071a 0x1ac46358ae8828f 0x281c20184050d16 0x5ec17ac5031412) (w 0xc7c470801285f7 0x60c23981711452 0x13d41c383590882 0x13cc06f82fb091a))) (q (q (w 0x10c42f584930222 0x1e0406b817b0b7e 0x1de43c1836301b2 0x9d41cc42fb8976) (w 0x1e2c18f83290686 0xed40c180d102e2 0x10c406c84930e92 0x5ec17d84bb06c6)) (q (w 0x35c0bd85bf05ea 0x1e0c1b180d90f02 0x7dc10e40d18ef2 0xd1462182e70612) (w 0x60c066827507b6 0x2ec424784010806 0x18406884ff0a02 0x10c406b85bf028e)))))) (q (q (q (q (q (w 0xd8c3a487830ef2 0x364249878102f6 0xc1c63388b681a3 0x225c34f8cb681af) (w 0x1aec00940d98d5a 0x7de0828012828f 0x330c60042e7860e 0xa4c14842f58af6)) (q (w 0x2b4419f831f055a 0x1e24183839d00b6 0x11842118b1501be 0xa440bd84e68523) (w 0xa462308423162a 0x1184009855d0a6d 0x4a148c29105f7 0xdce0fb83259382))) (q (q (w 0x269c1bcc41d0d79 0x242c2158b0a877f 0xec43c187790736 0xfac1bc87f887d7) (w 0x229c25a817b077e 0x155a1bcc05b0f02 0x2b8c1bc43bf8982 0x1de40ed437982f6)) (q (w 0x2640c18a8087d7 0x140420080b90e26 0x1e0c3bc83eb17de 0xd1403081090762) (w 0x46c090830702f6 0x37c08180f10dda 0x110205cc17b06f2 0x3e41bcc4b506ba)))) (q (q (q (w 0x1df405c872f08de 0x2e6148878906e6 0x252a07bc0f70025 0x139462f4291860e) (w 0x2e42118b11161e 0x5cc0a5817087d7 0x1bb405883310297 0x317c277810301e2)) (q (w 0x7fc5cd41738b66 0x228c190894507e7 0x5cc3c581f711c2 0x16c3c087790efa) (w 0xfaa0b9c17b01be 0x1cbc0b983eb88c2 0x5ce3c480b901f2 0x10ae58680fb18bd))) (q (q (w 0x4a218c4eb18bd 0x220c3c5429f853e 0x8fa273c30709de 0x5d40bd872f104e) (w 0x317c27384ff047f 0x17ac3c4848d0902 0x120625d81730172 0x47a11fc5eb047d)) (q (w 0xe6a161c11b0586 0x23a40718671077e 0x124416181091822 0x139e0bd8ae309fe) (w 0x139c0ed83bf1215 0x13fc24882c30212 0x11bc397817b15c6 0x14de25d87830ef2))))) (q (q (q (q (w 0xe6c58580e31289 0xc8c24784910d16 0x1e2c21988e10642 0xf543c1877909de) (w 0x1244161443382f6 0x5ec2198ae309fe 0x10ce25d87830ef2 0xab22d7c2dd154d)) (q (w 0xd1412b894519e6 0x1e0c3bc85f5867e 0x19f624784fe8cd7 0x2ec425d83070cd6) (w 0x124427f466b8976 0x942d786ec8d5b 0x1ab41cd868101ca 0x113433e866b01a6))) (q (q (w 0x179c25d87830ef2 0x109c219872f07aa 0x3963be843b083a 0x5d40be80f50e25) (w 0x317c219872f01ca 0x14dc21d8425084e 0x1e243a48481064a 0xfac3be81730172)) (q (w 0x191c18f88e281cb 0x16cc62f864f0b3a 0x11362ec842c8867 0x9f4240c8c50e25) (w 0x1b2c629822d068a 0x1d243c1877907aa 0x1e0461d8491091e 0x239c490427d80b6)))) (q (q (q (w 0x4fc237872f09ce 0xc7c13e8c5f02a2 0x10cc3c588571876 0x16c3c087830ef2) (w 0x39405c83250efa 0x9f63c4817307d6 0xc92219c7990d15 0x1e240b9827d060e)) (q (w 0x3164a180c484fb 0x317c47c803d0255 0x11040a886ed0bde 0xa9c23780e901b6) (w 0x5ec11f87130e5e 0x123413e817502fa 0x4ae0b980e50172 0x1bb447c803d0189))) (q (q (w 0x3a422085ef054e 0x11bc06d8175047e 0x1c4c0bd872f01ca 0x20fa062c17302fa) (w 0x20452940e982a6 0x3a40ab813b0dda 0x2b406280db012e 0x1cbc0b9846f01ca)) (q (w 0x5f4389817502f6 0x8ac46985a6818b 0x1e2c0628329111a 0x4ac3a483071106) (w 0x5d43c480e5015a 0x4b2062c17d0e26 0x17ac23780c5104e 0x5ec397817502e6)))))))) (q (q (q (q (q (q (q (w 0x317c2378150818b 0x2e40bd872f018a 0x215c27f40c582e6 0x2c3206dcc5f0b66) (w 0x1e2c19880e58c9e 0x31405c80db1146 0x2e61f5877d0256 0x1bb2062c10505ed)) (q (w 0x9344a48095014e 0x4ec09e831d0482 0x1d240ac816116ba 0x9940b440db8132) (w 0x32c1ed813d02ba 0x40c07886ed014e 0x2643a48a7d01b6 0x3a619880fa81b7))) (q (q (w 0x319a082c0290fd1 0x8ec1a288b7045e 0xc54009412b860a 0x55e0de8012825b) (w 0x4a0b9c7fd0025 0xb5c00941bd8576 0x90615f8012847f 0x4a080c1010025)) (q (w 0xadc00940ef81de 0x9f61698012849b 0x4a15bc2d50025 0xa74009429b8536) (w 0xaee1878012853b 0x4a0dcc1b90025 0x70c00941bf837e 0xafe15382e48387)))) (q (q (q (w 0xc720e2c2a70389 0xc6400942d3854e 0xb5e48e801285ab 0x4a15ec2bd0025) (w 0x257400942e5921a 0xc3e4e6801285ef 0x4a18ac99f0025 0xc440094319922e)) (q (w 0xc764f180128623 0x4a192ca310025 0x27f400944e79452 0x16be45f80128a6f) (w 0xf1a2f7c8370025 0x172c00943c7854e 0x191e45c80128b97 0x4a335c8b50025))) (q (q (w 0x15d400946ad9016 0x1ad63a380128aeb 0x4a35dca710025 0x30240094107820e) (w 0x1afe3c280128d7b 0x4a362cc850025 0x1eb400946dd991a 0x1c4663880128dfb)) (q (w 0x304a38ac2a719c1 0xa9c0464719854e 0x1c8e40e8012811b 0xc32398c2a711d5) (w 0x272c009430d854e 0x276153809c8e8f 0x4a3a5c95f0025 0xa9c667474d932e))))) (q (q (q (q (w 0x91615382448eab 0x11c2022c0450025 0x9bc0094471854e 0x3fe07f801284df) (w 0x4a3b5cacf0025 0x3ac0094777986e 0x1e163f7801281d7 0x4a175c2eb0025)) (q (w 0xe4c00944cd899a 0x7860f080128727 0x4a079c0f30025 0xa9c06d4013818a) (w 0x36e0d482b0818b 0x902153c0e31a1d 0x58a14ec29d0576 0x17fc4ac41638602))) (q (q (w 0x2c2215dc88311ea 0x21bc5d0478d830a 0x19023c8c5fd0ffe 0x23d2320c60d09c6) (w 0x6a418581ef046a 0x19a45d8890a8f27 0x1f5a3cac0e30226 0x35466147979356)) (q (w 0x108c22f8b7f161e 0x1e6e0d4886c81ab 0x1e7618384b70f95 0x178c2a6875b0cd9) (w 0x1dc09080e301c2 0x1eb61de85788f3f 0x1ece183861b116e 0x1eca3f3ca5f1065)))) (q (q (q (w 0x1e9c50c86b10dee 0x17f40bd879f0352 0x1fbe50b868a8f3f 0x99649782650b89) (w 0x4445e280f919d9 0x41a2e2c7c90302 0xa7c458410786c2 0x1fe607b81e0853f)) (q (w 0x1eb610c87ad180d 0xf9a3fec4a909d1 0x24aa1f3c427084a 0x1be2212c0fb0b5a) (w 0xca43214803918e 0x194c584842a9017 0x10ae198818509c2 0xc1c095894d024d))) (q (q (w 0x49e3978779057e 0x1b04409c3bf11e1 0x95c3bc8783043a 0x8b448d84809037) (w 0xfcc45144818e92 0x123c40d43f39432 0xfcc10e8a090922 0x5ec1a0833f04ae)) (q (w 0x1e0428c87790f06 0x17fc5f543f3844a 0x1de43c184c30992 0x17f430d88f5077a) (w 0x8d41a08bea9037 0xef43bc878319c6 0x163c2fe861b11ea 0x1a9c177481d92fa)))))) (q (q (q (q (q (w 0x4f411582530ebe 0x1dfc255818502b6 0xda42a48873088a 0xc043bc87490f06) (w 0xb9c29b81bf0612 0xaec28c830705fa 0x25f426487790f06 0x14c2173c5191736)) (q (w 0x20741848bdb0e9e 0xdc422585d5083e 0xc84173863106d2 0x146429487830646) (w 0xaec439875e85cf 0x130c26485910e9e 0xb9c3ff89c306d2 0x14643bc87830a52))) (q (q (w 0x1464183822485cf 0x206c177c2e70f02 0xdd419f44458a32 0x156c2428c5e86eb) (w 0x194c57b444b8e9e 0x137c0c289388ab7 0x3e4163475f8956 0xb9c24287809037)) (q (w 0x1d7c62f881b0e5e 0x1cba40dc8f70efa 0x1c4c06f80f91a0e 0x206c232841902a2) (w 0xda408b4465830a 0xf9c40287810e9e 0x1504200841318be 0x1df4232878b0ebe)))) (q (q (q (w 0x1384284411791ee 0x194c3af8541022e 0x2f2208bc4650f16 0x23d419083bd0476) (w 0x95c215878b1106 0x1df428c87830672 0x1c542e3446591ee 0x16342a882250a2a)) (q (w 0x11143c0857712fa 0x10643c582e711ea 0xd140bb871308f2 0x45c236872f08ca) (w 0x12ac47b877d0a32 0x1e2c22287fe88cb 0xcfc0bb871308f2 0x45c236872f08ca))) (q (q (w 0x12ac47b877d0a32 0x10ac177878a888b 0x45c236872f088a 0x225a08bc8f70efa) (w 0x66c00482e7091e 0x27245cd87790f06 0x45c3bf84c30056 0x225a0cdc5190bfa)) (q (w 0x1e0c0bd82e70d06 0xac4e48b9b0ef2 0x107c28c85fd0986 0x45c3bf819b1136) (w 0x1dfc0bd83be8337 0x6fc37e42e7822e 0x7dc17282ef8482 0x125409381dd0536))))) (q (q (q (q (w 0x9419888c70dda 0x1de43a4810b1616 0x13433841278222 0x49c2288717023e) (w 0x13fc5d8848f0736 0x17ac3bc87830d0a 0x66c0bd878b0a32 0x13617381170efe)) (q (w 0x17ec30d848d17c9 0x90417e86e10bbe 0x1d2437e82230386 0x110c08885190bd6) (w 0x1e2c08b804d0976 0x902215c29b0336 0x10ac096844582ae 0x6fc120442b8536))) (q (q (w 0x77417e82ee88a3 0x1bb4240849507e6 0x17ac3a4829b0856 0x37c25d81110a32) (w 0x1e2c198817b0236 0x1dfc0cd804d118e 0xae436042ef822e 0x19a4338821d0cce)) (q (w 0x4ac47280e104ae 0x1e0c17788e1060e 0x13417385190ef2 0x47c03487170236) (w 0x45c3bf819b02f6 0x49c502839a8573 0xb9c02684bd0572 0x1e0c0cd878b02f6)))) (q (q (q (w 0x1dfc28c85eb0ef2 0x2b043c5404d822e 0x16bc4c487810f62 0x1dfc07b831918fa) (w 0xa6c3a48519022e 0x49e026872f10b6 0x28ca0cdc09914f9 0x204a15cc66b0122)) (q (w 0x87450486c1091e 0x4ac472833f04ae 0x1de43c1817d0746 0x18b418381170efe) (w 0x312173c519024e 0x2522062c4b5082e 0x142c195832907b6 0x317c27e80ad0822))) (q (q (w 0x1d241738713018a 0x1343978181024e 0x152406c40c58b66 0x123c0158783112e) (w 0x49c2fe83071106 0x45c3bf8b9b1392 0x1e0206cc7790a32 0x91406c8c291592)) (q (w 0x220c45b848d0aee 0x1e2c42b85fd060e 0xa42218181018a 0x49c08b877f0a32) (w 0x136026872f01f2 0x31602688510ef9 0x117422b803f0929 0x238418f84ed105e))))))) (q (q (q (q (q (q (w 0x1e2c062872f057e 0x108c08b877f0bd6 0x1fba01fc04d0efa 0x124424782351432) (w 0x22dc0bd8c91068a 0x3162fe83071106 0x10c206cc4bf0cf9 0x1e0c062412789ca)) (q (w 0xfc08b877f0ef2 0x3e42118932848b 0x1df4122872f08c6 0xfc2fe8893009a) (w 0x29e2122c7f9007f 0x94c0b142e7896a 0x4f412383750456 0x56c0b0839b0d96))) (q (q (w 0xbbe06c848d0922 0x1a2c19189fb1885 0x232c2818b81076e 0x17f450c80d905de) (w 0x5ec3bc87490f06 0xffc056871285df 0x34428184010812 0x1dfc0bd844b0b3a)) (q (w 0x1343be8127022e 0xca459b431998be 0x5842738247143a 0xbbc3c58319091a) (w 0x45c3bf87490a6e 0xc740fb82450e5e 0x1343be8127007e 0x5c2177cc5f07aa)))) (q (q (q (w 0x1df409387490652 0xc6662f80b3009a 0xdd4248848f0d95 0xb9418c878b1106) (w 0xf5417782fd025a 0x1de43a4878318be 0x914397817b007e 0x139a177c1170efe)) (q (w 0xfc17784b506ba 0x2a1a177c04d0efa 0x1dfc27383590896 0x2fc026877d022e) (w 0xfc17781830e26 0x1dfc122872f02f6 0xd8c32240bf822e 0x1c4c49084090712))) (q (q (w 0x45c3bf804d0efa 0x4cc1e286ec85df 0x2aec1ac82ef0306 0xe9c25184e5027e) (w 0x1343be831d017e 0xfc0fb82450e5e 0x134225877c807f 0x1e2425b8488817f)) (q (w 0x916026877d007e 0x29f42c0828d1499 0x140404c84010196 0x34422e84bb024e) (w 0x60c37680bf014e 0x108c3a488c71152 0x1cbc0bd8245096e 0x1df401f87891666))))) (q (q (q (q (w 0x34608b877f009a 0x22a425d80bf0c3d 0x1cbc49084231536 0x1df401f87891666) (w 0x3443898409009a 0x170201fc1170efe 0x108c27284eb1a7e 0x2c4401f878708c2)) (q (w 0x1e1a026c03f0f0e 0x10da05fc03f1622 0x108c05f84d709a2 0x1341f5877f08c2) (w 0xe22026c03f0f0e 0xda421c80bf86b2 0x104c397892107ce 0x14240c4818b0802))) (q (q (w 0x16c3c081250a1a 0x196c235804d0efa 0x136255803f0f0e 0x1343bf82f10171) (w 0x2e432a803f0f0e 0xfc3c3804d0efe 0xfb41fc85c2809b 0x15742bd85a51a7e)) (q (w 0xfc3c38655009a 0x2e4491877e809b 0x196c01f8787009a 0x1e1c02680b90efe) (w 0xbfc616403f807e 0x2440808160809b 0x346118833e8173 0x23c45e483e50a09)))) (q (q (q (w 0x27ec12a8228822f 0x49e2c889c2824b 0x33fa0c4cc530d5e 0x12b443042318a9e) (w 0xbbe26f840e848b 0xbc63bd805b1899 0x10fa18cc3ef1905 0x1b4315438987ce)) (q (w 0x20c03e87b6874f 0x40c09943b7807e 0x9dc19a87908207 0x30c1c541338602) (w 0x9fc3ab81f5071a 0xda447a85cb007e 0x1c34112873b0a92 0xfc0998954866b))) (q (q (w 0xbf412086ad034e 0xa6c39e8007066a 0x1cec2a4836910e6 0x2f244df4335844a) (w 0xf540f786cb0392 0x69c01f8b2d0266 0x1ab40cc82e70312 0xbf418083090482)) (q (w 0x21cc14d873d000e 0x15240c181f706d2 0x10441ed80cc8267 0x56c596813d015a) (w 0x60c396819905ce 0x16345cd87388313 0x259c14389870832 0x1840e3818905ca)))))) (q (q (q (q (q (w 0x2f2411c81f503de 0x1cf4396833d0642 0x17f4648818303ee 0x9ec08b8ce28313) (w 0x255c2e5803f0312 0x220c47a8c91091a 0x1c0fb83350266 0xda443985fd0e7a)) (q (w 0x45e112873b0a92 0x4ce48586d70815 0xf7c2c784c907c5 0x1d1408b87428313) (w 0x8942c941178052 0x70c4638708866b 0xb5407f829b0482 0xf160ee8bfa8387))) (q (q (w 0x12cc2e3851b1429 0x16a459684170b02 0x13ac27282750eae 0x71c22e81ef03e2) (w 0xfc21182d10d72 0x31f20f7c3c5034e 0xb5412081ef04de 0x89419a829b0e5a)) (q (w 0x1cdc0e182bd04fa 0x297a0e1c1f7022e 0x117439c836310e6 0x1ffc21181470976) (w 0xc1c08b85930e6e 0x1c504861b0d5e 0x17f4316831f0e7a 0x1cdc0a3873883df)))) (q (q (q (w 0xc1c180811703fe 0x23c20ffc62d000e 0x11dc0ff88f5077a 0x1644437858f03de) (w 0x1c29487ff1386 0x7be2fe831f0e7a 0x1b7429b889f007d 0x48c0fb89fb04ba)) (q (w 0x14f417e83010612 0x1ffc4e1878f07ca 0x1cec2fe873d000e 0x7fe5e9803e8247) (w 0x7bc091853d0669 0xfa091c31f000e 0xcc43a241ef8e22 0x1444f241238246))) (q (q (w 0xc263ad83a68603 0xcd60f384b7078d 0xfa1e3c1e70799 0x195418941b98372) (w 0xc4e25b83c7007e 0x24ac32484ef1489 0xf6c6988772878f 0x104c3d185c90abe)) (q (w 0xc7c2c68cb1148a 0x182430586370c66 0x1d6440686230bf6 0x196408687cd0af6) (w 0x29142098c9d0976 0x12c440686091962 0x43667481850cb2 0x29021e6c9d70b91))))) (q (q (q (q (w 0xe6c1ba816313f6 0x5f41d180d90d96 0x85401f40d98bfa 0x19ac55c86fc82c7) (w 0xf7c4ec421592ce 0x1fc01f43758992 0xf7e2b0803e80ff 0xf8e27584e517b9)) (q (w 0xd14190827b0d61 0xfae3d38c39067e 0x5c40b680a7194d 0xfbe016898e87db) (w 0x2ac13184170195 0x98e04c84b50026 0xb4409a850b165a 0x1c34198804b0536))) (q (q (w 0xfce0ba817d061e 0xcc435e83a905a1 0x1ce40ba829b09c2 0x101a187c30f07e6) (w 0x9f441743a98536 0x2f721d4c29b0752 0x2d9409a850b04c6 0xea43ae871d0662)) (q (w 0x5ec0bb81750536 0x1cda09ac225061e 0x1545404117822e 0x1c340bd871c84c7) (w 0x5dc0be8738861f 0x2ac04889808753 0x32bc04c8a8087e7 0x226463e88c508a6)))) (q (q (q (w 0xfe620c876d014e 0x1c2417284451931 0x5c402c82690d8a 0xa6c168831d09b6) (w 0x9440608044880f 0x5840ab83d10796 0x25c3628709165a 0x164056813f025a)) (q (w 0xc740b8816d118a 0x1ffa022c29b05a2 0x17f4246861b066e 0x40c1e287088183) (w 0x2cb404c80c10026 0x11425d84e509d6 0x48c20383a9061e 0x1d1402581750536))) (q (q (w 0x8fc3a08117063a 0x11609a87f90726 0x4d402281c30999 0xe4c11f87f90e82) (w 0xb9463e8aec808b 0x2bb464c40c1825a 0x4b405c411798fa 0x1eda0abc3ed118a)) (q (w 0x29f417280b904c6 0x8440ab8caf0132 0x106414d82d1054a 0x594108815c82af) (w 0x25c14688991466 0x10641968c7d05ca 0x32ba0abc1570387 0x5bc05589810132))))))))) (q (q (q (q (q (q (q (q (w 0x842131c41905ca 0x3bc0ad43c5854a 0xf140ab83cb8276 0x55e39281c304c6) (w 0x56a0e1c0a702d1 0xa9400e426383ee 0xd441aa843e854b 0x58404c82a5078b)) (q (w 0x2e4131813f03ee 0x7dc0b042638796 0x98e1318c7d012e 0xbcc01083550bd1) (w 0x135404c801d1a56 0x2ac4c083f309be 0x4b41728c7d02de 0x98a0b7c4190536))) (q (q (w 0x5d42ba816f0956 0x304228416f826a 0x137c0fb829b022e 0x56c05782e48183) (w 0x59416840b5816a 0x12ac14d80b5022f 0xb4205ac60f03ee 0xa6c30780b502ce)) (q (w 0x5a419682e4816b 0x284009416782b6 0x2f22009c32d18fa 0xce447a82990472) (w 0x18dc43c8a13066e 0xec400981710976 0x5d40b3813f158a 0x12ac390827d007e)))) (q (q (q (w 0x1c9c1c985fd03ee 0x4d402281770e52 0x5bc06080b50aea 0xe4c11f817502ae) (w 0x31a009c04502ee 0x89c1d780990112 0x28600d801704fa 0x2d60d0811702b1)) (q (w 0x2fac060c36506e9 0x2d404c83af08ea 0x1d9c3a9803f0a9e 0x12ac14d80a10eda) (w 0x28613e823f03ee 0x5ac044814f018d 0xef405084df015a 0x1c0c29b861b11ea))) (q (q (w 0x8c2fe841903ee 0x67c3ba87710eb2 0x4c00f80170036 0x1fe409a8175028e) (w 0x5ec0bb839304fa 0x1f3a009c575008a 0x17b43eb40a1844a 0xb9416a83db130e)) (q (w 0x69c0e38241053a 0xa6c0fb829912c6 0x1f543ae827d007e 0x1fe40bb830f047e) (w 0xe4c00981350fb2 0x14da05ac04502f6 0x7dc3c287fb0a3a 0xb5427486370bf6))))) (q (q (q (q (w 0x2d419c87ff0fae 0x4c3ea81350fb2 0x1140bd8393047e 0x2f7425c8b5c816b) (w 0xa341288a33049a 0x231410f8583012e 0x1f5416a84e91152 0x106a063c75d047e)) (q (w 0xf341268801082e 0x232c19b857704a2 0x28cc09685fd1106 0x45e0ba828d012e) (w 0x29c00e84171131 0x2e40ae870b027e 0xa345198117091a 0xc74462812d012e))) (q (q (w 0x31c3eb865d0eba 0x5dc18780b50976 0x4d43ec81750ff2 0x5ec1c9823f0026) (w 0x259c63c40b9808a 0x2b4030889902d6 0x69c5ee81f50822 0xcec29b82e70332)) (q (w 0x132415d81f705fa 0x31c3eb80b90f82 0xfc0ba80b50976 0x1fe40bb830f04fa) (w 0x1f643e8875d0f4a 0x5ec1c98013026a 0x89468d40b5808a 0x5ec00987d5016a)))) (q (q (q (w 0xe4c11f827d008a 0x11632c82448027 0x20c205ac9c70c51 0x135c1d740b98abe) (w 0x1c0c47a40c789a2 0xd444c681178aee 0x19342ad41358dfe 0x1edc1a887611986)) (q (w 0x4d437c414f92fe 0x53c50e8357122a 0x12641b18454826b 0xfc1ac835d018e) (w 0xd4409a804b0abe 0x1262063c97f0f6e 0xfc025870706d2 0x15742af85510f6e))) (q (q (w 0x1be209ac35106b2 0x157448a898d022e 0x45e1a88a1d06ae 0x1be438181351335) (w 0x1db209ac3510052 0x31c3808135022e 0x1d841d740c786a2 0x19443db864d0ab6)) (q (w 0xd441ae80c70eea 0xb6c2dc88aa818f 0x14841a881a116fa 0x45e50e83570aba) (w 0x193c46e82830e01 0xd1c375879f0eea 0x12c063870b06b2 0x245437c805b0e0e)))))) (q (q (q (q (q (w 0xd4450e83570aba 0x15b208bc117007e 0x45e1a88117047e 0x1f1a09ac55d05ed) (w 0x1c2c0d081a316c6 0xd440258351018e 0xd8c170845c818f 0x12c01f84230932)) (q (w 0x31c3b88cb50d9e 0xd7450e835906ae 0x31e08b87b706a2 0x116208bc6f9034a) (w 0x1cc20a7c11708c6 0x1c04014877b0ac6 0xe940638357029e 0x1be408b839f0756))) (q (q (w 0x1c0401487b6829f 0x31c0a783150e9a 0x53e08b83550df2 0xa43bd86550d69) (w 0x45c1cf83a50756 0x2e439841578df2 0xd5c014877b02ae 0xe7c1d583a5018e)) (q (w 0x1c0208bc6f9022e 0x31c37c81170f0a 0x38418486fe82af 0x151c50f870708f6) (w 0xfc60081a70eaa 0x2e42bd85250e32 0x31c1a383570dd6 0x1c045bf870b02f6)))) (q (q (q (w 0x53c3848157022e 0x51205cc0c70df2 0x136c1f141178c22 0x53e1d4830e828b) (w 0xbba0abc39d0909 0x5c2b5415d8316 0x5ae2b38bc882cf 0x1c8a0b7c60d0849)) (q (w 0x15a444b41a3818e 0x7d62b388f0834b 0x3242092c2590249 0x63407a42278bfa) (w 0x91600b82b881eb 0x622126c64b04c9 0x21fc3d8418986de 0x966171803e84a3))) (q (q (w 0xfa131c289007d 0x6cc01f42658516 0xa262af803e8367 0xfa145c555007d) (w 0xa3c01f429d85b6 0xa16142803e851f 0xfa0fec1fd007d 0x21401f4087810e)) (q (w 0x20e041803e810b 0xfa03ec07d007d 0x9f401f42a585b2 0x74e0e9803e84fb) (w 0xfa0eac1d5007d 0x6d401f41d983b2 0x806100803e836b 0xfa0fcc1f9007d))))) (q (q (q (q (w 0x7ec01f4207840e 0x75e0eb803e83f7 0xfa109c213007d 0x79c0f2403f841e) (w 0x7160f381c483cb 0x222045c1e70115 0x79c15f408983ce 0x83e2b483ba83cf)) (q (w 0x117450a86610289 0xd4c0638a1f01be 0x1c2a15cc39f06aa 0xae615c817b11ee) (w 0xaee185879b11e9 0xa2403882b90e11 0x71439140718aa2 0x148c2bb82490c2e))) (q (q (w 0x13b437f83170bfa 0xd4c063835708ba 0x1c41d283ab06aa 0x6e429142b98172) (w 0x15dc0d380d6857f 0xe941d583170a46 0x31c03882bf0172 0x712038c2b906ae)) (q (w 0x92628f85230492 0x35a15cc2890a45 0x2e418b82bf0aee 0xe941d581a706ae) (w 0x7ee063819f03f6 0x1edc1ef81f90be5 0x37c0ed88e885b3 0x12442c7843f1216)))) (q (q (q (w 0x24244518b9b091a 0xb6e0bd8ae30372 0x196c327870b0dfe 0x7e4496870105b2) (w 0x31c05c86eb068e 0xeac1788355034e 0xf7c0cf839f074a 0xb6c38042d98f6e)) (q (w 0x24b43838b2d0dfe 0x16c1ef89ad0c9e 0x2e406386eb068e 0xeac1cf8355034e) (w 0xb6e385819f074a 0x11cc21c848d18d9 0xd540d380c700e2 0x1c60cf80b9060e))) (q (q (w 0xb3a0cfc3070171 0xa940fd81b5126a 0x7ee1ab80c70572 0xb8663688b30561) (w 0x15fc30c85fb1015 0x14942bb85b70b56 0x7ec12482e1034e 0x2e41ab80c7033e)) (q (w 0x67e088804b06aa 0x3e4088804b0789 0x67c37f85fd0cca 0x174c440419f8172) (w 0x15dc30e8619091a 0x7ee17081a70a4a 0xb8614d82b70e8d 0xccc0b442e3833e))))))) (q (q (q (q (q (q (w 0x54c44180ab0dfe 0x60417182fd05ca 0x12341d28903158a 0xeac1cf874b0e16) (w 0xd5421e846d0172 0x67c07b81110096 0xa2415f4153818e 0xd5406389ac82d3)) (q (w 0x4440a987b70096 0x54e2ae82488097 0x67e0ec828b1475 0x108c1ab80c703f5) (w 0x24a215fc0b9060e 0x12c38485110832 0xb8e063844101be 0xbbe37f822702d5))) (q (q (w 0xa540c282e30ca6 0xab41588239077a 0x110406f82911936 0x2e406383070956) (w 0xa5423c82ee85c7 0xac411c83bd0046 0xa4464d8d07055a 0x12c38480b9060e)) (q (w 0x6844d187068047 0x7ec20e83550fee 0x2e41838357018e 0x143c25d82bf0e02) (w 0x7ea0d0c2bf12da 0x31c206841307ce 0xbbe05c830706ae 0xbc60bb891b1a6d)))) (q (q (q (w 0xbde37a85fd0f65 0x8d414c82890a3d 0xef44ad82f70472 0x1bfc44188f50aee) (w 0x61417781a10ca6 0x31c1a38023060e 0x1c2427980b906ae 0xb8c23587b70096)) (q (w 0x8e25582bf0e02 0x6861ab80c702a5 0xf7c2f982db0571 0x8c1ab80c70342) (w 0xd5c0638153053a 0x28f43d6866682a7 0x1da4070866d0cd2 0x57c033806d0dee))) (q (q (w 0x4ac12b82b9060e 0x54c472807111c2 0x2e4375834702f6 0x8c3858357018e) (w 0xafc380804b0e12 0x1c614e89ba8047 0xb6209ac0230269 0xb2411182d703ca)) (q (w 0x17a431e861305e6 0x193c2b683550756 0xd5c14d823f026a 0x12c38480b90c2a) (w 0x4d601187b700b6 0x140c1ec85ff0a2d 0x12ec22e83530e06 0x2e401181a3068e))))) (q (q (q (q (w 0x23dc385817b0846 0x68c27f804b0e12 0x23dc385817b0046 0x47a0a9c04b0e12) (w 0x4c0338a1f1892 0x1c1c14181a180ee 0x8c0b48347044a 0x12c38480c706ae)) (q (w 0x1cfa0a9c1530e02 0x6444db4169884e 0x764145803e8323 0x2b220d1c28f007f) (w 0xa5c11b42398afe 0xa666078236847f 0x24c1318083019d 0x29c04188028127))) (q (q (w 0xae60c580cf0196 0x5608880150111 0x2e401a813d02b1 0x29c0c584a7002a) (w 0x563b880ab0456 0x13540a486110915 0x541f38c350936 0x2b405587710456)) (q (w 0x14942c58388802b 0xdc01c8035174a 0x540888089019e 0x2b405380cf0572) (w 0x2b44d0818b0196 0x54a00ac18b0196 0xb3c445803783ae 0x171a065c29d1a3a)))) (q (q (q (w 0xa1411541498512 0x2dbc0a9418b84ca 0x15f41ae85268573 0x1fc406f8c1a857f) (w 0xd7467c42c9953a 0xb6620a84a705af 0xb6216dc6c911d9 0x11c05242d98afa)) (q (w 0x27c33b8169026a 0x246c18386af03ee 0xba412f80450fe2 0x1f94433834305fa) (w 0x2f41ee827f02ee 0x15f41e9808f0176 0x1c940bb827f0826 0x11b43a0807705b2))) (q (q (w 0x11623584a706ba 0x2e940d382c90371 0xa2418b85270bba 0xd741d0839d0afa) (w 0x116022846b094e 0x712047c2470389 0x14941e982470076 0xd601a80888077)) (q (w 0x78c115814102a5 0xa43a1409f83be 0x260c13382ac814b 0x1a5c3538303052a) (w 0x196032817e8177 0x2f61b081c10ea1 0x2b420a0c4231565 0x19cc109416980ae)))))) (q (q (q (q (q (w 0x8aa0bfc2cf059a 0xa8416781c183a6 0x4d20efc7b10652 0x5c409d813d19a2) (w 0x11bc2d8416d82da 0x97e2ae837c848f 0x7d2133c3b30dad 0x21cc5f588cb1702)) (q (w 0x6242fe836910d2 0x13a43eb87d10f4a 0x1524221825f0faa 0x191a164c25f0faa) (w 0x26c429e42d98372 0x1f3c0ec82a50f4a 0x764152877685c7 0xb2417182c90f9e))) (q (q (w 0x1f5422184e90fae 0x21415c42e384be 0xb2405042b980fe 0x15dc1b08c0085d3) (w 0x1f5c17485fd116e 0x97c3ea844309d2 0x372177c2c90f9e 0x54c63a84270c42)) (q (w 0x289c316851505de 0x1e94174853d063e 0x13a43eb82c90f9e 0xbbe12f87d50886) (w 0xa4c179c80f02d5 0x89c1de82ef05ef 0x14f445b83210c36 0x1e9417182e9060e)))) (q (q (q (w 0x1f5427487d70bfa 0xb26164844304be 0xb9415b829b0379 0x6f6129875d01ee) (w 0xa240b181b503bd 0x9d413c871d010e 0x4a2043c2a50eba 0xa8c63a8153010a)) (q (w 0xc7c167882f03ae 0x21c472833d02ea 0x7ca043c307054a 0x5bc66142538a9e) (w 0x1f3a0b7c5230a42 0x5bc28985150a5e 0x153c03a871d0a16 0xb243ec825f0faa))) (q (q (w 0x197c349806484eb 0x9c3d986f10dee 0xaac15885d3052e 0x4443d28275034e) (w 0xc7c12988e502ea 0x13a43eb8307067a 0x9e12f87d50886 0x151c4d485510f9d)) (q (w 0xcf412d8261004e 0x6f4183808704ee 0x1f5422184e90fae 0x85c16487d904be) (w 0x1961818c2c804f 0x1fdc05d83e51529 0x9c16487d11352 0x1f5422184e90fae))))) (q (q (q (q (w 0x67c3e7408784be 0x1f642f2829b010e 0x21c16c419f8592 0x7640eb87cf18ea) (w 0x77c116819f059a 0x1d7416487d9054a 0x165c0ec8bd0810f 0x20b43ec419f8516)) (q (w 0x25d404341bd8592 0x1f3c1b481bd038e 0xa9416487d9033e 0x67e0ec8d24810f) (w 0x151c0cf82b90425 0x97c3ea82a5010e 0x1d740fe81de810f 0x1f620cfc2c90fb2))) (q (q (w 0x62c0cf82c90d52 0xa9404382650eba 0x2f7465183fc810f 0x6040f985b3038e) (w 0x67e2a7807504fe 0x29c2f281e516c9 0x5c40b787ab0156 0xafc44a81870a16)) (q (w 0x1f64221819f0e3a 0x97c3ea80870592 0xcc43ec40ab857e 0x311c52d416f8592) (w 0x144c2bb83bd0a4a 0x211434488b70c36 0xda43fb84bb0bfe 0x1e9405585510f9e)))) (q (q (q (w 0x13a43eb83070fa2 0x153c16487d90886 0x2ae12f87d5010e 0xef40b5827b079d) (w 0x35c6368983052e 0x2ac0d3805316a6 0x9c088854f02de 0x1f5427487d7060e)) (q (w 0x14e12f80870886 0x153c549836f092d 0x2b2436586c70f9e 0x69c2bb83bd0dea) (w 0x203c45b861b0f66 0x17442ea841f16a6 0x1f443d280530bb2 0x13a43eb8307010e))) (q (q (w 0x14e221825f0faa 0x14e02980df03c1 0x252c03283bd02d5 0x1fe418388531936) (w 0x1f5c013808700a6 0x110c12f87d509d2 0x14e03e8a82804f 0x231409a8263012e)) (q (w 0x2e62043c183118e 0xc8c09340ab87be 0x49e261837081af 0x138c320886313b5) (w 0x1d945ee416f89d2 0x13a4420860702de 0x12d450a416f8fae 0x754655419f9986)))))))) (q (q (q (q (q (q (w 0x10c0e241bd8516 0x15fc13285cc8087 0x640a941c58512 0x2b6200cc021003a) (w 0x1fdc2ec841f054e 0x860da8238803b 0x16240eac1b50a41 0x1fc042802283bf)) (q (w 0x5fc0d9803680ff 0x1adc1b183b4806f 0x9f40eb8776810b 0x9e01387c082ff) (w 0x7860d686990de5 0x16fc57181f50865 0xa0405d86b283fb 0x2384472812b04ae))) (q (q (w 0x192c0b7421382f6 0x5543f0416f8fae 0x7860f087b28473 0x62129c4831935) (w 0x3ee329855b01f6 0x328a12dc0ad0031 0x9745ed425f83ae 0x18040f0898284c3)) (q (w 0x5ac64d4275843a 0x38c13a427980ca 0x1acc14083a304f2 0xd0419f82570176) (w 0x2ee183817b0256 0x61c4c5850b0031 0xa9e013873884eb 0x20d215cc1d91739)))) (q (q (q (w 0x165c3258ccd049a 0x25c13180ce849b 0x62c46c40cf8306 0x13840a6882b14ba) (w 0x194c402828b0b2e 0xcbc6648bf284c7 0x72c118421f843e 0xafe50589e48463)) (q (w 0x14ea134c26903c9 0x20bc2f0882d0bce 0x4044dc82408593 0x4b609684508203) (w 0x28202cc05904d1 0x1e3407d40a18a96 0x275207dc6530662 0xd64273426980e6))) (q (q (w 0x125a171c2f91512 0x11dc17142e98d8e 0x18b42818501091a 0x62171ca050886) (w 0x1b4442085f90942 0x56409d802285df 0x12d404c807d0106 0x14a011c28f16aa)) (q (w 0x40c00c81530132 0x4ee1b0854280a7 0x48450d85350ce9 0x60c02942f9823e) (w 0x5c00d815280a7 0x5e46824017803e 0x74c65186e08037 0x14b200fc0170446))))) (q (q (q (q (w 0xa842c6863b0a26 0x7c46d822b0c92 0x5c2118935138a 0x8640fa8c06803f) (w 0x7c2bf81d482f3 0x1f8434485130512 0x11741b1833105de 0x78200fc0170846)) (q (w 0x260c0328601005a 0xcfc12b812b043a 0x5d43168307068a 0x124c0b88443001e) (w 0x7c198842308ba 0x2ec2c9401f8572 0xbbc31687bf1a4a 0x7c221800f0442))) (q (q (w 0xaf200fc2b9002e 0xb60bf827d01e6 0x108c15e86bb08b9 0x7c13e817f002e) (w 0xe6422e401f9326 0x87c16481e481e7 0x20bc41685e100ba 0x79c0eac33108ba)) (q (w 0x7c21185eb0442 0x6bc3ad41e1802e 0x1b2432f869d0462 0x1264017835b0d86) (w 0x101408f853501a6 0x4c3f08a1f0566 0x13343dc8077044a 0x7c211854f05de)))) (q (q (q (w 0x40a0d7c1e1002e 0x54a081c183048a 0x60c10a81030326 0x108c20084090e1a) (w 0x1b22081c017063a 0x447680e70d02 0x27bc17c80d30a6a 0x40c1714193943e)) (q (w 0x153c221800f0026 0x7841108007003e 0x4c0c94103835e 0x18bc00f80770a9e) (w 0x40e0f08103003e 0x1e620c9c0170649 0x7c433f8a3d0186 0x13c073849912c6))) (q (q (w 0xbe406985350002 0x4c50f82b3023e 0x2843d287d10846 0x1ce40c987d700ee) (w 0x40c00f81e10442 0x12a00fc4ed11ee 0x330c50a404b81fa 0x62061c0df0143)) (q (w 0x76457c40fd833e 0x2d5412d80cc8207 0x104400c41938306 0x67e1478b550326) (w 0x6be31989050c71 0x2b444c84eb19cd 0x78600b81830822 0xcb40f2805d08b9)))))) (q (q (q (w 0x1f7416582cd0976 0xe6a02ec5df0bc2 0x12fc20284f907d6 0xd9c2e78586842b) (w 0x7c210ecc290b1e 0xfea10fc06b0396 0xd6c1f04221827a 0x1bd40d581f50d8e)) (q (w 0x86460387ad1306 0x6ae24784910bfa 0xb3c11682a10381 0xca40b641c18596) (w 0x88e00b8091012e 0x1840cfc183033d 0xf7c14e89268463 0x4841188724848b))) (q (q (w 0x17740ef42319a0e 0x22ec2bd8629149a 0x5c56341df802e 0x17e4368820284af) (w 0x13142ab4203802e 0x96e3da87e50d6e 0x231c14781e100a5 0xace4a8872480a7)) (q (w 0x5ec23a84bf00a6 0x2ccc3a082030fe6 0x2cbc24481348573 0x22a446389e90ef6) (w 0xae412d83b10846 0x2ccc3a0817b0c2a 0x4d624682030fe6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(3,548888),(4,572010485164728345),(6,137451705696443),(7,876630),(8,2435204416456364179460),(9,426017),(10,623989789551823229361815781401),(11,163),(12,14631420108),(13,53327991832593),(14,17614360265098335838291605338993270809),(15,17114521721),(16,15503564840),(17,7563885727534887116840),(19,123159664861280),(20,16979533911),(21,563017030140936269),(22,138546787024936),(25,17047003262),(26,684629066171596841),(27,70124486718681072291348520),(29,584376010969011970168548925481),(31,1040428281952796712),(32,972885832146034821),(33,887303695665373225),(34,123709622427768),(37,84122639941766),(38,3959857172),(41,119861197021224),(44,126455045546025),(45,2040039),(46,9261301471126339182633),(49,144294180267719673645361034118545182703620),(50,68723436593172),(51,391835709717291015),(54,238713322386694149),(56,17181909032),(60,17114833116),(62,79723788034088),(63,689131016530862120),(65,79723788017704),(66,492737616247167572035269935170),(67,8191084031590127304744),(68,684622468900487209),(69,83572548509737),(70,9334737104521325355032),(71,743171462944694313),(73,7674624745369370665000),(74,8707854109071897665669),(77,9335092953768107606161),(78,76170443977821176980406325),(79,8523170473009814397060),(80,990911779219030164),(81,14765719685),(82,684615321202122776),(84,8781505959783715446919),(85,140204444155944),(90,9335115471768526487716),(92,80273342496892),(93,38085775481314136763465753),(94,7969772643950848352316),(95,108307264618504),(96,66496380887076301768941647),(97,990911779219030037),(98,38388006936217794929664025),(99,108311694327940),(100,2150192938835204849946949157699650),(101,1126036808792047656),(103,936843839980765224),(104,4161118240),(106,16980386007),(107,69827377815599),(108,38388006936217795735076881),(109,270245117720600596),(114,140204444344510),(116,17181958363),(117,138548733771828),(119,10000425012),(121,569519521387309342758282723473),(122,65289779514856343071768721),(123,10268876852),(125,17114603742),(126,119861197521044),(127,81922609283096),(128,8117414167029421744180),(129,1148545463832068136),(130,68177841971287),(131,120960373006388),(134,139103322161238),(139,120960977658043),(145,860271100101074968),(146,572014334193311791),(147,4685936918815997894663),(149,68723033874464),(150,97868145918004),(151,257511477366028790703046410246),(152,14967038149),(153,2150192938532788860042512641310736),(154,76473708644025752330412072),(157,138003206013061),(160,126458334470278),(161,120960708673669),(162,122609976574048),(163,15101255732),(164,1071986467646341160),(165,122058542588046),(166,140203706269883),(167,123155504037921),(168,14698610836),(169,9798992004),(170,139103657795686),(171,15503933645),(174,1153045214430617745),(175,123615875086331373792002073),(177,8560118009300698333224),(179,7674683292164526555269),(180,118761685328007),(181,490934144717930540),(182,67102393526068135913881720),(183,1148541058604277856),(185,12752191540),(188,37782252628212986235281461),(191,9060122664),(196,572025879065714767),(197,102266460979240),(200,1013406682913538184),(201,981899079788404872),(202,391835709247488007),(203,53330340814865),(204,120409141018772),(205,936861434180272273),(206,1013422626436186257),(207,119856499327016),(208,3210044253487124258841),(209,1040421683607961640),(210,33551455035463848864268334),(213,2576175536109233886111737078784041),(214,1315075283132653572),(215,4685968442361840410644),(216,138555176222816),(217,95118829854760),(218,11611185192),(219,15101100185),(220,11073388584),(221,9335043405928150999180),(222,127008761045032),(223,11611185204),(224,855785095142154280),(225,855771900466569351),(226,140751448416296),(231,1324083581899038726),(232,20771337609746078179342376382230691865),(233,11745419304),(234,77077212323190717883367465),(235,11208286248),(236,15503515688),(237,1787965337627672585),(239,1139538263838933032),(240,14430101649),(242,1035923583015108649),(243,1116994422614433833),(244,14647012049694654382098),(245,16644776003),(246,139103322169365),(247,12616892456),(250,4021795574921199894572),(251,1220660),(252,101716034101288),(253,8338874184998993756213),(254,1393940871913791697834237968652011087059058720),(255,15973802024),(256,101716033871912),(257,9408979024651803615352),(258,468430992404308006),(259,101715899654184),(260,495453140528382039),(261,15503843526),(262,66527634972742),(263,20937592538597162213959809439333818386),(264,1117016417478754424),(265,37782843009579091732144144),(266,2576128492272047016322797029204009),(270,4686017986908496977961),(271,468430988847120391),(272,113812205691040),(273,9408839364679809736824),(274,1892404),(275,69827377463343),(276,554003234286264358),(277,102266259734690),(280,74961444136977093860990996),(283,10773137257317103992836),(284,126458937704550),(285,7315234848),(286,2515281263461055165612601259868192),(287,10773137251818203668484),(288,846774597487591476),(289,1153052362061512877),(290,16980582440),(291,17114800281),(292,8560307171478016008233),(294,1148557008771539106),(295,1067474069577007252),(296,140200082030764),(297,562982942327283732),(299,139104999932078),(300,136901614051368),(303,138001461076008),(304,33551602465282556351012870),(305,1148544913673306152),(306,11879686184),(307,262472305868950137101928120336),(308,163422896224259110650868023305),(310,8191345249715840295060),(311,1139508573870653492),(312,1076477970430886023),(314,1148530067917447313),(316,4612028321139213565972),(318,12415565864),(321,463918594938707993),(322,11879702568),(324,1908776),(325,15638257704),(327,11879456808),(328,68725651185684),(332,2150079035051746160541279254118404),(333,1466420),(334,16711622696),(335,9933316148),(338,12416393256),(339,123159664394264),(345,9150233644883486949408),(346,29140346839060),(347,12416393268),(349,38388006927186405009727496),(351,257522661627163358180719869956),(352,1010196854899879905402200621122),(353,17614238560737193540154000016945651734),(354,468412297619251205),(355,123709555318932),(361,1135011022429847605),(362,16980090932),(363,1062970472298815633),(364,101165002293288),(365,1837525827269492740),(367,8117549291514004873361),(368,12617719860),(370,103915527094324),(371,923341288442593425),(372,1824015029059027014),(373,11007107124),(376,122106193817080500435755025),(377,309517955854095904492445089833),(378,139103724847310),(379,443220317017761609105352802345),(381,16711868468),(384,3173159772537013551108),(390,1139537709519003701),(392,1139514621251829812),(393,2072825),(396,1044962122311278799),(398,14429610036),(404,140200551743650),(405,140202632241312),(410,139104931455017),(416,53330340872217),(429,178125984538628),(431,191323345518685),(437,32039855025575894637199399),(441,2039860),(443,1044962121573064870),(444,14497194132),(445,126458200178887),(446,16712007833),(447,7674638256168252833927),(449,15089733919008555704326),(455,1153045214162165920),(458,68177841807427),(461,15053020595190753755202),(467,2576128482901322207637952708886534),(470,14094074003),(474,57180846399558),(475,9150242665829321605160),(479,53332153065504),(481,136903963369668),(483,77078245444443837413441622),(491,468430991934496847),(493,102266460979345),(495,16712015912),(499,14161658060),(500,68725651234869),(503,166646381895917574),(504,2515281265576786003375548444966920),(506,21442624430087),(508,74961702679690480228294776),(509,113812205469850),(510,1148555357826039968),(534,563017027187785773),(535,15101264019),(538,8275485593014081778220100504617026),(547,136903627743428),(550,563017029201076269),(551,468399103009914905),(563,572025877991931983),(564,32040297616812779986280454),(568,623988277988702335302102024245),(579,628941247698933842577433174152),(580,14765711493),(585,15436669071),(587,1459223459242016838),(588,544974042382540825),(590,572025875709927444),(591,140752589643984),(594,139104060399804),(599,9408965495159814340742),(615,127008090284167),(620,9298280511169976664088),(622,1139537163924217958),(642,8523726907),(643,15101255888),(645,1148531717184946321),(651,309514329667076999896671682592),(668,936832844864536709),(670,4686036000755170132021),(673,138003206406292),(674,17181909145),(681,29138736037893),(684,9408911450314413629510),(685,140202833731774),(690,17114652897),(695,31435871780660139377500169),(696,727940178934488086356751859717),(697,2150158270771006118239077379776518),(698,16980385844),(700,200118431744044),(714,1648386740299874350),(717,120960776290457),(719,16712007905),(721,140203303690415),(723,140204511453359),(729,2089179),(730,127006345199751),(735,468430990793367584),(738,117658012811350),(753,14905541226987667136544),(759,17114267700),(760,17114652743),(762,2150158270771006118242927549612052),(763,9297848144166682435708),(764,1148557008100360354),(783,8191322758102626467848),(786,25994340362177373765050388),(787,1139548160719028412),(789,2576128482901322207637952239026180),(791,8120721449),(799,140754468741339),(808,17114800353),(811,468430990793498671),(815,1751936540138848260),(817,1002769214664167623753611198530),(820,1787965337157812228),(822,1823994134176776196),(823,3318039),(828,108097937136992260),(829,3252501),(830,563003286044237856),(835,3252503),(837,262470492037476332793191841836),(838,3350807),(839,3219739),(843,3219749),(844,3252517),(848,3252519),(849,2576128482901322207637952708911110),(850,3350823),(851,1769972931565568044),(853,1783483730447679532),(855,1819512527466643500),(856,1842030525603495980),(859,37480611536681379444654146),(860,109414159106183),(863,16979796020),(867,3318085),(869,14942340130748496445506),(870,1751969531729395758),(872,17114833101),(873,81920126165017),(874,860256254814494745),(875,262472305868950137102397882384),(876,2435235959247418310662),(877,14499438108649850052614),(879,3318111),(881,16711868613),(884,1580799754298769412),(893,544979540074897433),(894,1148513574035144756),(896,963850593599782998),(903,15101206595),(917,16980361435),(921,8389484597),(922,68722496970784),(945,981903480117117076),(948,2150098844208105591415721020260358),(949,101167016222772),(951,69825095983126),(957,1117012568181407864),(962,139102650925108),(967,38388006936220543708807228),(969,38388006927186405009727526),(970,1182071540700742911100902374766373612128714758),(971,138546787385430),(974,995413171164913717),(975,2576175536713918174862334287487001),(977,1153052362061652173),(979,69822142816288),(981,140203236442318),(982,1639378990081204277),(983,15235268774),(987,1116972980930379896),(989,1787980734951243780),(991,1135033558257049705),(1001,17114652807),(1011,551278538441917069414191843611657147613216),(1013,468400752277233669),(1019,56631157776466),(1020,1253428),(1021,139105000063164),(1022,1139532216121892960),(1027,56631157776406),(1028,1071984270166614182),(1030,140754468946140),(1031,562979093835259945),(1032,53327991848977),(1034,51682885394454),(1035,16779034843),(1036,138003475005588),(1040,120407261872268),(1041,8707854109071898083461),(1044,15100747912),(1052,140204712927420),(1053,2875675),(1054,104463940657294),(1060,15503909071),(1065,29140078370836),(1066,139102718148756),(1068,77380661150554969770483750),(1070,1841985443277717510),(1075,32988100501521),(1076,69825901322327),(1080,118759605084308),(1081,572025879132741702),(1083,1144045712428294318),(1085,120958896832659),(1089,69827377725500),(1090,77380661317235435050426455),(1092,69827377725493),(1095,45633759518740),(1096,391850002898657289),(1100,936843840987472014),(1101,572010484829143110),(1104,108308875313222),(1105,572010485164728352),(1106,123708749963454),(1107,56630687506451),(1108,16980336855),(1110,2150190453584585897409895756611588),(1115,68727664902197),(1117,139100905914530),(1118,468418346275381273),(1121,137454121795771),(1122,122057334734993),(1123,147),(1124,314474552821491685659997913148),(1126,69825498677327),(1127,108099036648620036),(1133,1148555905367113890),(1135,53330475188249),(1136,563003283896442905),(1140,53327991832584),(1142,1459223458570371076),(1146,69827377856572),(1147,1843415),(1149,626467786099326724928628375679),(1151,16980435108),(1152,140204511707358),(1153,6510313489),(1155,139103322169489),(1156,29139474259987),(1157,14610298737421724516418),(1159,68725651431484),(1160,141303955308668),(1162,139103792021668),(1164,69521204589670399416148116),(1165,68722496839697),(1167,15503655084),(1174,136904768676024),(1176,238708374114467845),(1179,891803995416363143),(1180,8302034753247350743200),(1181,17114652870),(1182,572010484829044758),(1183,127558516768901),(1186,29140078297108),(1188,7674638263316085088398),(1189,563000534983155732),(1195,51133398310982),(1197,67294743390343628106073905321132367893),(1201,468400752277372953),(1202,4058752127208035762198),(1203,936844940499099784),(1207,16912310325),(1208,8338919220998489505940),(1209,314470321470415540720478142508),(1228,2150175607069896720337864199553028),(1233,15503769766),(1234,468427692124217361),(1235,56630687973398),(1240,12349390911),(1246,495453140528414807),(1247,563009333156831302),(1249,69827377872958),(1250,1153061707238965410),(1252,572025878663061551),(1255,6788973833459308699735),(1256,7895895594564756512854),(1257,140754468831420),(1262,1324083581899038729),(1263,4685972947612547407904),(1266,3173137230899041058820),(1268,1117015317564457080),(1271,22542136057878),(1276,1117014218254172280),(1277,69827176046639),(1279,109408386940936),(1282,68725986926624),(1285,468430992672219143),(1286,468430992672809039),(1288,8523702366),(1289,8523595835),(1290,120960709066900),(1292,69827377455136),(1295,22542136057876),(1297,563000536124137532),(1305,932341890627543180),(1306,140204712886460),(1308,2040033),(1312,69822209974304),(1313,127558852821167),(1315,14899929286),(1316,2576128491365168170659189658861612),(1320,7674638256168252850309),(1321,113809185407112),(1322,1044962118687047842),(1324,7969939277135114453000),(1325,311992929976338370547801489474),(1330,136904365940932),(1332,140204712632482),(1339,1677901841),(1347,468427692124086289),(1352,8560329672983143260247),(1356,32988368994321),(1357,53332622385169),(1364,104465954103431),(1370,972878684850626695),(1378,981897982155816976),(1380,15839584420),(1389,123709823836308),(1393,563003285842878496),(1395,69827377520690),(1398,1013423728363954336),(1400,69825498636355),(1402,5839020054),(1404,1148545463832068262),(1411,1035907085978312785),(1413,15089828501747556081668),(1415,118761685926095),(1416,16711925975),(1420,88859885128367218314510342),(1421,1076417492459208774),(1428,6308945987),(1430,981897982155882520),(1431,999917328870793351),(1432,139102718148761),(1433,16980304025),(1434,14496768136),(1440,8302025743848535875744),(1442,6979870728),(1443,2089213),(1445,1013431976714764496),(1448,123153825849411),(1450,923334691372802184),(1453,468427692728123400),(1454,9335043388883439091857),(1456,14698610903),(1457,11946737727),(1458,17114218662),(1462,16711614617),(1466,855785088297115668),(1473,136903694426260),(1475,53329065615382),(1476,562979093835227141),(1478,32988368936977),(1485,572025879535558743),(1490,124809335308436),(1491,1116971880478351369),(1499,57177356402705),(1502,138003474841748),(1505,119305065381912),(1514,1134986279256858705),(1516,163426221028544491710826299398),(1517,32038674249289998237229062),(1526,69824827506767),(1527,119687567288493311217205314),(1532,572025878663061566),(1535,1071984270166999175),(1536,15839584452),(1538,56631157776435),(1539,68726724976693),(1544,47830903496711),(1552,1153045214564843680),(1555,69827377356839),(1556,572024229798355023),(1557,554003234286264407),(1565,572013783833829438),(1569,53330475089945),(1575,468400752277356569),(1577,1819524075560099884),(1584,88859885128367218314510359),(1588,1819512527668027438),(1590,563000534983155748),(1598,12819202210),(1612,999894786331918496),(1613,68726724927508),(1617,16845881510),(1618,10773344424549230477316),(1622,1148554259388268664),(1623,1117016417612955768),(1624,1139534415548506272),(1625,1116971880478941276),(1632,6510329873),(1633,14631420101),(1644,104465954127911),(1650,9335183032362355490978),(1654,1121515065209725076),(1656,53329065615380),(1664,74959046177398833338679416),(1667,1677885457),(1669,9150593950447405703188),(1674,77380403053827703516528760),(1678,15235268792),(1696,16980312211)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2543215 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4d212dc1570ef5 0xa744964135848a 0x1f40eb8936848b 0xaf60108a548573) (w 0x2e9c20480bf1429 0x5c40a581830e4a 0x3e40c08918817f 0x108c22187411786)) (q (w 0x2e9c06181208297 0x5ec27584e500a6 0xfd429840c38296 0x124c36a80be8593) (w 0x52c061845d06c6 0x2f0c2cd40bf8846 0x108c22180c38e82 0xa2c0ec82bc8297))) (q (q (w 0x123405fc017017e 0xf0a09ac1350fe2 0xf7c12242bd8dc6 0x2ae14e80aa848b) (w 0x314a09ac2450269 0x70600b831f0382 0xa841654245867e 0xb3600b8c7d0456)) (q (w 0x75600b84ed03a9 0x75212dc84904b5 0x75608881e70846 0x178c3d3827b0fcd) (w 0x7543f98a19068a 0x1ed43f2830702f6 0xaf421184430186 0x30e24681350922)))) (q (q (q (w 0x96a0eac0f90e75 0x30c3f887df1152 0x26409881ba84b7 0x123425d82b313d2) (w 0x6ee06187f102f6 0x30c3f8848d0bf1 0x15c04442e3802e 0x10442d0819307fe)) (q (w 0x2840a182870166 0x1b4c00b88a916ba 0x5ec088848d0566 0x4d406181bb0fe2) (w 0x1adc1dc88bc8143 0x28425f84f5098a 0x15340dd82e30fe6 0x30c3da87e5026a))) (q (q (w 0x2ccc3f840a184b6 0x28605087410186 0x177448a80430a3d 0x10e2ae857b101a) (w 0x284061c48d0579 0x10e32a80428143 0x10a427280f31189 0x1f52079c0170306)) (q (w 0x28606180a111ee 0x36a061c07d02a5 0xdb42b940db8616 0xc41ad413586ce) (w 0x6ec07182ae8377 0x128c00c41bb86b6 0x28cc3bd425b896a 0x80e25b8202857b))))) (q (q (q (q (w 0x32cc171c8a900a5 0x1c94251805285df 0x1fc42818409017e 0x1f540bd80a105de) (w 0x2fe68580538e82 0x13fc28188cd0429 0x1f9405082030fe6 0x3f2101c17b0f6a)) (q (w 0x88c19583db1466 0x22243f985b309da 0xc1c0cb87250306 0x5c05082030fe2) (w 0x1f543a080bf01be 0x164168405380a6 0x166249845d0bce 0x236a050c0170455))) (q (q (w 0x5c45d40bf802e 0x85600b82e48407 0xc42111c0170651 0x5c136422b802e) (w 0xb9600b8c7c84db 0x3262177c0170df9 0x5c52a42f9802e 0xc2600b8ce48607)) (q (w 0x29a2187c0171189 0x5c5ae4311802e 0x26e00b809a862b 0xf6a18bc0171389) (w 0x5c07a4325802e 0x5b600b816c81eb 0x932043c017010d 0x5c0c5424d802e)))) (q (q (q (w 0x27e00b809e8317 0xc3a00bc01704c5 0x23dc029426389b6 0x16602c817080a7) (w 0x108c0a58b0f13f1 0x14c088846316c2 0x72409281f280a7 0x7260e585328297)) (q (w 0x1f82194c4470031 0xca2195c7e31112 0x2c445b08b0f0262 0xc3a194c42308c2) (w 0xcbe27280f3051a 0x282029c32900a5 0x7a45f74329827a 0x1141bc41e989ee))) (q (q (w 0x76c1c188e88667 0x2b8c2608bef0736 0x2a4194433982f6 0x226452887b707f6) (w 0x3452054c411015a 0x2452194c39d081a 0xb3c13882070f5e 0xcb40e980af04e6)) (q (w 0xa2405181df02a6 0x32051c4b71a82 0x62c101860b064e 0x363f880a3050a) (w 0xb0c585806f1261 0x228c61484910736 0x31a051c17b0bfa 0x24042a1836104be)))))) (q (q (q (q (q (w 0x16cc1bc877b0b3a 0xce2063c8c70662 0x1f243f287b5140a 0x77e3a0817b00a6) (w 0x81e3a0817b0461 0x31e1bc8cad018d 0x31a118c3b7033d 0x1fcc2d9820701be)) (q (w 0x1ed40068ae30146 0x1f540bd84730fca 0x14c3e487df0e82 0xa2c0ec8a90801b) (w 0x12ba051c0530f92 0x14fc40486b90bba 0x7641988af9018f 0x28c3f982078b2e))) (q (q (w 0x1f5400680530516 0xe6c1c18a1e801b 0x30442808869080a 0x28e0bd83bf0986) (w 0x12dc05180790fe5 0x1ed43f8830d0fbe 0x1d0402987c90fca 0x77a03cc00d0faa)) (q (w 0x1f545c3810b0212 0x1d0403c80530f92 0x15cc47441df801a 0x77c6088501080a) (w 0x1f943da8ae3077e 0x1dc0bd80530f92 0x1f5403c8741001a 0x32bc395877a801b)))) (q (q (q (w 0x1e4022838e80f3 0x196425481850652 0xb4a022c00d0fe2 0x20840cc86110496) (w 0xcb45764079902e 0x231c03c823083bf 0x24c043423181be 0x208c3bd4087861e)) (q (w 0x93c0ac8039027e 0x64410880350112 0xa344a48097015a 0x8c40118cae8127) (w 0x38433682f10e4a 0x304409080df01c6 0xc1c30a87e50f6a 0x1d04022800d030a))) (q (q (w 0x21a022c0530f92 0x231c1db4087830a 0xa3c0438caf16aa 0x1140bb87250832) (w 0x11600681850e82 0x1fcc043c4e101f5 0x482022c00d008a 0x24a07dcc110d46)) (q (w 0x792049c419030a 0x247c1678caf0336 0xfe404982e5061e 0x5dc3928419030a) (w 0x1f243f287b501f6 0x79c006874100a6 0x21c0064045808a 0xc3a022c0450fe6))))) (q (q (q (q (w 0x1840cf80cf09aa 0x1145d3841900ee 0xc0a006c00d0e82 0x1534102404583b2) (w 0x1fe03f81288127 0x1fa025c0ed0095 0x3e41528181118e 0x2060408d0080ff)) (q (w 0x96a04dc4b70135 0x2d5415e40cf94a6 0x3e4410809d051a 0xcb424340ed801a) (w 0x4a625b831481f7 0x20f2067c0cf01d9 0xb9405080a7027a 0x33c04880970f6e))) (q (q (w 0x231c04080fb0252 0x3304392818101f2 0x1f243f984c3001a 0x32053c4f300a6) (w 0x26406740ed80fe 0x65c39282750102 0x340c08331118e 0x29c5a387f1060e)) (q (w 0x4fc136408181da 0x32bc49c8caf0ef6 0x12ac0db80f906ba 0x2043ea818f08da) (w 0x3d421d400d801a 0x20607c846d085e 0x1f2a053c5c50e6d 0x13645b640cf8626)))) (q (q (q (w 0x96443840ed8e86 0x16c39d81d508de 0x132426388c881eb 0x123c36582448253) (w 0x5ec61483070922 0xa7418388830bfa 0x3402d87c3019e 0x56602987a10f8a)) (q (w 0xf7c0ac859f0f81 0x1f320acc053001a 0x3402981590156 0x1f143d0879e82b3) (w 0x33c0ac805b0f86 0x2720c8c053001a 0x26438080950b0a 0x6412d8047082e))) (q (q (w 0x231c072818313ca 0xc4c3d080e90662 0x1c6c029800d0c9e 0x37c070819713de) (w 0x6443e6806d19e2 0x33c183815902f6 0x1f0204ac053001a 0x14c00680951472)) (q (w 0x3ec01b82cc812b 0x30a01bc28f02c6 0xde01b80838106 0xda038c0710019) (w 0x1c9c0c180c3918e 0xda449e40cf8036 0x19b40e08c3a82b3 0x5ec60880e101c6))))))) (q (q (q (q (q (q (w 0x1fa43dc80cf0986 0x16c02981b10fc2 0x196c32a864f07be 0x3414e809500e2) (w 0x178401280ca819f 0x4240e082cb0cda 0x3044248831f0586 0x130c45188e10cfa)) (q (w 0x16c3d487db0f9e 0xe40b14025853a 0x10fc0c580a10366 0x179c15081d30196) (w 0x37c16582cf0bc2 0x2384246831f16ea 0xc1c14e83df1146 0xe604a800d019e))) (q (q (w 0x1840c18079033d 0x12ec53b811f0e3a 0x70203cc11b01be 0x1e461d8c110cda) (w 0x1e9408d80e301c2 0x19b412240798fa2 0xc1c090806f02c7 0x62c07181628317)) (q (w 0x1f4403c81090216 0x195401280390f4a 0xa7404a80710cb6 0x960678307001a) (w 0x5d408880c3029d 0x9402983df053a 0x34038865b0c9e 0x178449f80ca804b)))) (q (q (q (w 0xa741ef82cb1a3a 0x2444470831f0066 0x193c012865b0fb2 0x2992012c00d00e2) (w 0x9201cc0191986 0x18aa03cc00d066a 0x123c03682c30212 0x1e43f0832b0922)) (q (w 0x18b4012817b1822 0x3402d87db0f52 0x28e43e740c3812a 0x30e006805b0186) (w 0x12dc4e9831b0085 0x10e2bd800d0caa 0x28a065c5d91135 0x28e2618af11422))) (q (q (w 0x27bc084810b074d 0x58e190816a819f 0x1fda0c5c8691191 0x201c1838113111e) (w 0x6c418380cf0252 0x30c051800d00f2 0x1e9203cc095004a 0x1f42094c00d1472)) (q (w 0x28c09480791472 0x30c04a800d004a 0x96c20b82de80f3 0x37c12d8ba48147) (w 0x3a401c8cc311d2 0x1f8c327833101ca 0x1dc006805b00f2 0x2c2c16d40c3804a))))) (q (q (q (q (w 0x1dc5c3806d0253 0x30c2a6836902f6 0xa0a0c8c095004a 0x25406181910692) (w 0x19443e740c3804a 0x1e4006805b0fc6 0x28e43ec41918186 0x144c58d86428337)) (q (w 0x3a407280390bba 0x66c2a6864f0662 0x940c8836900f2 0x9600680c3012a) (w 0x88a03cc25d0a61 0x2562ad859d0486 0x30e006802501e9 0x3432a802501d9))) (q (q (w 0x5d401b814e81db 0x30a433181c0806f 0x21a401b8c3b1146 0x231c2fe84c309e6) (w 0xdf414e873d0e8a 0xf7c003807101da 0x9405380c3001a 0xdf43a2403780a6)) (q (w 0x940ac80a680e3 0x2e2446740c380a6 0x3b40e5809281db 0xda4261889b0842) (w 0x30c0298025014e 0x10c3a180938196 0x3402d873b06d2 0x14c01280a7006e)))) (q (q (q (w 0x16c0ea8b828087 0x34021846f004a 0x2ad40258cec8187 0xb7432a8727030e) (w 0x3304006846f0a8a 0x14c01280a70986 0xdc06183690126 0x10c0298025014e)) (q (w 0xdc2ae8070806f 0x149a01bc025001a 0x6d42bf84011142 0xda021c369038a) (w 0x1cea038c00d0156 0xdc012805b048e 0x221401c405b801a 0x29c19880e901ca))) (q (q (w 0x343278053004a 0x16c03880370a9a 0x9451c82a6806f 0x3601b800d00a6) (w 0x187a012c42310a9 0xe654d80378976 0x1a41c6405380e6 0xaa40fd405b86da)) (q (w 0xfd40a981f106c2 0x110c21189e5008e 0x1b403b862f0a9e 0x1c60068a1f01c2) (w 0x24e006862f0189 0x2662053c4dd0fc1 0x281403381d101c2 0x34317806d143e)))))) (q (q (q (q (q (w 0x43c2a940ab82f6 0x1bc00240c38006 0x23b2002c12100d2 0x39633680cb86da) (w 0x141c22d840113fd 0x722074c4db08be 0x15c433440ed86da 0xa43fa40f58d42)) (q (w 0x61e4488b4482b3 0x4a20c8cd070e3d 0x4a60718115822a 0x1bca031c6d900c5) (w 0xef42bc810901ea 0xa444298c9b023a 0x1dc006854f032a 0x1a2c32b89c281eb))) (q (q (w 0x21a4439849d12e6 0x1941b485490312 0x102401c4195801a 0x2a6c21180368073) (w 0x2dc3eb87cb17aa 0x4343e5403780e6 0x1f8c00f87c2816f 0xcc47f87f48337)) (q (w 0x1ca20d8c00d003e 0x1fd40f68d07120e 0x6ce00680b7003e 0xb8c38f8b0700a5) (w 0x14e21187cf0fc2 0x69c01f82650089 0x1a403789e51212 0xa2c090811b00c2)))) (q (q (q (w 0x47c180838a807f 0x11418d88fa836b 0x14c14581d9096e 0x8c41080188383) (w 0x1140c180df012e 0xdc0bd8727007e 0xddc0e087d70f72 0xde029828b03b2)) (q (w 0x26c1ac8a870e35 0xfc25b80df0882 0x29c3e587a102f6 0x17ac01b84730f82) (w 0x3543cb4037801a 0x2dc01b84f3007f 0x1840d14037806e 0x6e00d81210e52))) (q (q (w 0x6c43e5824d0f99 0xdc006819b0516 0x204402389e4806f 0x1c7c0a980e301c2) (w 0x122417188c70322 0x1f0c3d487cf096e 0x11e00687bf02aa 0x45c029c1570031)) (q (w 0x840de825b0142 0x11c04dc8490a2a 0xf9c46140b7806e 0x290c18485990142) (w 0x84600835d03fe 0x2dc3e585150af6 0xde01b80470a8e 0x11e3fa801f0f95))))) (q (q (q (q (w 0x8614580210089 0xdc0068443014e 0x3841ad81b4806f 0x287c0368b5b0d8e) (w 0x18bc2a7817b0bc6 0xdc3ed800d00ee 0x2dc11c87ce816f 0x71c1b189a2816f)) (q (w 0x69c1ac81f10932 0x153c2bd88ff1802 0x3401b811780ee 0x4c452340b7816e) (w 0x9241ac849906c6 0x14542a8825b0912 0x2dc3e587e11092 0x66a05bc00d006e))) (q (q (w 0xdc05b8047022e 0x27c06e40b7801a 0x15fc21382a301e2 0x69c49f8ac902a6) (w 0x2a440e381e303e2 0x1dc2a785150aa2 0x110c00680a7001a 0x3431780ce813f)) (q (w 0x57424f8052819f 0x52029c4190956 0x106448f828d012e 0x79c06781770e4e) (w 0x27c3eb81050bd6 0x110c05380370052 0x45204fc00d016e 0x287c03689ef0be2)))) (q (q (q (w 0xdc317854f02f6 0x27c3fa8443014e 0xde00680b70052 0x1fd401b85650fad) (w 0x110c01480a7013e 0x31201bc00d016e 0x2d8c470406d801e 0x1ea42ed81d90526)) (q (w 0x17f4036834d069e 0x114116816a80db 0x22dc4418045877a 0xc1c29e83230642) (w 0x1b43d287cf0516 0x7ca036c0370bfa 0x27e2fe89fb184e 0x2de16583bd05ed))) (q (q (w 0x22dc0f38883063e 0x17ac183853d0642 0x1dc04f862f0bfa 0x1b401b800d0a9e) (w 0x89c24e816a80db 0x220c2fe88b7077a 0x843e140cf860e 0x58a036c06d11ee)) (q (w 0x14f406ec883077a 0xaec04f8307116e 0x1b42a7862f00ee 0x1b600680370bfa) (w 0xef4113849d04f1 0x17f445b83071106 0x7641168302813f 0x256c3e78c530516)))))))) (q (q (q (q (q (q (q (w 0xef4399853d018a 0x17f445b83071106 0x2322078c09f16a2 0x44c2ec876f17da) (w 0x256c629812b085a 0x1ccc29e8321019e 0x22dc1838883077a 0x12ec5a540cf8bfa)) (q (w 0x33c0f5870f1652 0x12342f580f109e6 0x3c600683071106 0x3c43178093019d) (w 0xdc006806d0e66 0xe6039803880db 0x8600680210335 0x24e3e0801f0fb1))) (q (q (w 0xc7c4638d1d00e1 0x1f640bd88df13de 0x23dc006801f060e 0x60c28540718042) (w 0x1f3438d83310f56 0x17ac0f3819b00e2 0xdc010830710ce 0x40a010c00d00da)) (q (w 0x7a43dd4071818e 0x242c07180e11616 0x17d4063c39b0a2e 0x5ec57183bf140a) (w 0x1ccc18387a90f9e 0x2814063801a819f 0x5ec5718033077e 0x1ccc18387bd0fb2)))) (q (q (q (w 0x33c1458207019e 0x84221806d006e 0x31e04387e28037 0x18a041c0830345) (w 0x246c49880e10216 0x1cc683817714ee 0xcc46380830e52 0x6c06383070f7a)) (q (w 0x1b401080370e66 0x1b400d80c7002e 0x6e06380ce802f 0x12ba031c7330155) (w 0x15442d180bd017e 0x231c2da81531276 0xc1c23987d90662 0x20e00685eb03ce))) (q (q (w 0x24fc2d68bff02a5 0x14542a880531592 0x15940198729118e 0x37c00d80630106) (w 0x18bc183886701ea 0x1b40108443002e 0x310a00bc00d006e 0xa6200dc1250646)) (q (w 0x144f282ff052e 0x1a44a2811b001e 0x6c0bd812100de 0x284a002c00d0a92) (w 0x108c22b8bdb0976 0xd3c0f587a10a62 0x1a400d80050696 0x17ac0bd8121128a))))) (q (q (q (q (w 0x16006800f0a92 0x43c0008ca51415 0x342a481db023a 0xc11f40218d32) (w 0x1aac33786990042 0x8da001c0170d5e 0x1bbc34b868d0186 0x283426581cd0dce)) (q (w 0x174c2e786030452 0x164419186390c6a 0x3400b80050a92 0xe026800f0006) (w 0x1f2c010c10d0f81 0xb2c100819e806f 0x1f5c38e82d11152 0xab41498d07007e))) (q (q (w 0xad419e831f006e 0x5c0028003060a 0x1e8406a87b88007 0x1400180378f4a) (w 0x1b1c1ad4003802e 0x9a46298b5b036a 0x384071834111be 0x3c2a4801b02f6)) (q (w 0x76c0654005801a 0xfe35586c70cda 0x3c00282ff18d2 0x152400d80e101c6) (w 0xe144ef4005801a 0x1a7c0e78b190a5e 0x342a480690db6 0x13415f811e809b)))) (q (q (q (w 0xd0411782ab0bae 0x38c002830501a2 0x152400d817b01c2 0x943dc4005801a) (w 0x17ac00281eb0f42 0x392002c0df001a 0x314c134801b8d8e 0x152419f83450646)) (q (w 0xbb423e8138804b 0x1a9c14a8a130c0a 0xcf414086b30d1e 0x314c19e8125009b) (w 0x940bb81190036 0x384071800d0a92 0x152401f86ae80a7 0xfc0928a40807f))) (q (q (w 0x132a031c00d0a92 0x8a450681cd0dd2 0x18e431a85cf0c06 0xcdc00d8c690b22) (w 0x14c17f80630232 0x38c006800f0a92 0x18a029c00501c2 0x11fc09a406385fe)) (q (w 0xe041c286310782 0x277458c81370a5e 0x1a7c348811f06be 0x1b6c33489e50dca) (w 0x38c00685490706 0xdb4164406d81c2 0x174c2eb85d900da 0x8ec11782330556)))))) (q (q (q (q (q (w 0x152400780d1068a 0x3418282170432 0x354171871c80db 0x32c400c40838f2e) (w 0x1ff432c863f0046 0x5d404187c10e36 0xc145c6879700da 0x1406f800d00a6)) (q (w 0x1401b80170006 0xfa001c0170006 0x314a002c0d71432 0x5dc08c804d0036) (w 0xc1c06b8549000a 0x3404f80e101c6 0xc3c0118144800b 0x37c56d81750e3a))) (q (q (w 0xae413888768047 0x2440a9814900fa 0x231c04e828f0832 0x5d401187c10e36) (w 0x14116812b1236 0x18543168529018a 0x23d42bb8883091a 0xc04f80df060e)) (q (w 0x2f6a002c017001e 0x14c408c82950256 0x2c1a78b4515ce 0x35c04f80050696) (w 0x5c2a4800f0006 0x3cc0cf4003801a 0x1600f8729051e 0x143e6879d1469)))) (q (q (q (w 0x484030862505fa 0x341c294817b001a 0x340b787d88047 0x11c01181b3006f) (w 0x8e0018017001a 0xfe3e2801f0fd9 0x143ec806101d1 0x21c3e04005803e)) (q (w 0x84c002804d8f9a 0xfc2a485290046 0x3400b8d070006 0x1e8400f87bc8047) (w 0xe4171872880a7 0xf1a036c01f0846 0xcc418884b70c4e 0x1f63e686070da2))) (q (q (w 0x342a4804700da 0x1f34188883880db 0x11c036803703da 0xfc05d4047801a) (w 0x1cc074406d801a 0x13400f80050fb2 0x14c011804700da 0x5c2a485290006)) (q (w 0xa43eb4003801a 0x201c2c78794800b 0x152426181270412 0x21a41b4820d114e) (w 0xefc11e4023801a 0x26261817b0012 0xb940a988a50571 0x5404b80910132))))) (q (q (q (q (w 0x1c9c463828f0832 0x341c00480050052 0xda41068869032a 0x18c0124015801a) (w 0x4544d34025801a 0xd1411782ab0bb2 0x38c4538025060a 0x341b4820d0a92)) (q (w 0xe342648266804b 0x44c08c88070716 0x54011802502ee 0xda4106854910d2) (w 0x1a6c11b4015801a 0x1bc2b7866d0bae 0x152408d81210216 0x23b2011c00d114e))) (q (q (w 0x1a6c32f86c700d2 0x13c13040258d2a 0x17644de8531134e 0x15240d682af0bae) (w 0x11e0068369041a 0x175c4de82610a61 0xc415882af0616 0x1524000806f0716)) (q (w 0x340328369041a 0x13e18582528063 0x1940188025008e 0x34453854906d2) (w 0x8e0bd8022804b 0x8c002808702b1 0x1600a800d004a 0x107c1f28079041d)))) (q (q (q (w 0x201c4d389650baa 0x3445383690a92 0x1407181150047 0x342a48369002a) (w 0x1c1424e8594800b 0x19412e86a517b6 0x61c4de853118c2 0x2c1a7839515ea)) (q (w 0xda41068005072e 0x3400b85490006 0x6a415a8c4e8007 0x18d430184ca800b) (w 0x1b7c4b1852b035e 0x1da463483370676 0x1450f836d06ce 0x1dc0a5862f001e))) (q (q (w 0x2e678800d0a92 0x1da415685d71415 0x1b1c16288ec802b 0x2c24c8c690676) (w 0x3c0a58015143e 0x18bc03b811d000a 0x672002c00d0a92 0x1641bf8165006a)) (q (w 0x25c4a481930032 0x78419784db051a 0x1ca43ec841904c6 0x341c0bd804d003e) (w 0x14a450f8175000a 0x16001800d002e 0x18bc2a4801b0d5d 0x3840718077001a))))))) (q (q (q (q (q (q (w 0x132c41d81388017 0x237c176858f08fa 0x284c19086050a0a 0x113a00ac2ff052a) (w 0x54005801b8352 0x342a4814b001e 0x3f200ac0e100ee 0x7ca012c1e1065e)) (q (w 0x152400588ad04ee 0x38c03b800d0c5e 0x100c366400b81c2 0x6ec02d80ed0d86) (w 0x27bc5ad81b513ca 0x34317854902f6 0x23dc3ec403180ee 0xa54018804d003e))) (q (q (w 0x384071800b0436 0x6c0068015007e 0x3400b8549000a 0x5dc0af40058006) (w 0x21a4261839b0dae 0x18bc14183b3003a 0x8342a486fb07ae 0x3082005c00d06d2)) (q (w 0xa4401b81590ca6 0x5d427c8a5b12ae 0x7425d8401143e 0x1bec1eb82830766) (w 0x2c1b4820d0a92 0x8c094800d0c5e 0x18bc00283690016 0x3400b85490006)))) (q (q (q (w 0x1cdc04d873a8007 0x89c06e40058006 0x89c19080448017 0x1c29e888311ea) (w 0x1d0c183873b0516 0x560028003011a 0xa2c0ec812300e1 0x1d0c00a87450b2e)) (q (w 0x1cec0028443011a 0x291a002c003001a 0x12ec25f84c5010a 0xb8c3868cc11206) (w 0x1d1439e80070e72 0x340028549003e 0x1d0c06a80030e86 0x5600187370006))) (q (q (w 0x292434584f71431 0x5e2fe8c29091e 0xef400b88f70e71 0xc1c00dc883116e) (w 0x1c00a80d70bfa 0x7c3a280050e7a 0x56001800d0e6e 0xb8c386814f1531)) (q (w 0x1cdc00a830501aa 0x4c4293401d8006 0xb2c0e981f905f2 0xd14144817505a2) (w 0x48c2bb82350526 0x1d0c2fe88f5085a 0x541168305003a 0xc39b801f0e8a))))) (q (q (q (q (w 0x5c4644015801a 0x21cc434888301ae 0x342a483690312 0xed40644017860e) (w 0xda440389a7121e 0x301200ec00d0a92 0x252c15680238192 0xc6006854906d2)) (q (w 0xfbc5ec802318d9 0x34c006854906d2 0x8e003801d0062 0x8c2ac804914b1) (w 0xde40a880190b3a 0x15241b4803101be 0x76003801d001a 0x10142488a23070d))) (q (q (w 0x1d14091801c8047 0x11cc003873d002e 0x8c22185eb09e6 0xda400180a5060e) (w 0x340028549002a 0x642c687a2803b 0xc5c25d84d30412 0x156c32982890086)) (q (w 0x1d1400e87390047 0x1cf40038123002e 0x152400a8003014a 0x226a00bc00d000a) (w 0x1fda00ec5fd089a 0xe3427c84fb121e 0x1d142d9819f00c2 0xda4279814f003a)))) (q (q (q (w 0x29400b812b060e 0x5400180050a92 0x6240c54017801a 0x48c0114031860e) (w 0x5c39c80310e8a 0x142a48015014a 0xc39e8007001a 0x22a442482f4800b)) (q (w 0x2da00ac0030e86 0x220c113831f0642 0x79c183878f116e 0x1439e80070bd6) (w 0x1d1439d80150bfa 0x56001800d003e 0x95c0a9832d1551 0x17446384b70912))) (q (q (w 0x7c3a280150a52 0x79c0018005001a 0x3400285eb0e86 0xfa200bc0030e6e) (w 0x8e006854f0356 0x1c18380d70035 0x5c2fe80150e7a 0x3439b801f0e8a)) (q (w 0x48c16840158006 0x203c3c98293038e 0x7c3a28015002e 0x142a780030e6e) (w 0x2c47a4015801a 0x2240c9400b8f1e 0x2b40a68167064a 0x14542a884ef0632)))))) (q (q (q (q (q (w 0x1c340c187ab0fa6 0xc1c22181970b66 0x540068005014a 0x5e001873b0b2e) (w 0x1eac2a8840d0129 0x110c00b87390ca6 0x5e00a80030e76 0xc7c3c9829319b1)) (q (w 0x17f43c7800b085a 0xc1c0f380170e8a 0x29439e80070bd6 0x142a780150006) (w 0x8c357400b801a 0x52c34540179392 0x21cc099817900ea 0x1b2c00b800d0a9e))) (q (q (w 0x153c434818910e6 0x10d200bc369001a 0xda40b58497137e 0xba200dc6b10d92) (w 0x1eb40fa86f507ae 0xfa460383b512ae 0xc61b4800d0a9e 0xaec00e80750265)) (q (w 0x21a40c48873002e 0x5e1b4800d0a9e 0x7613b86570679 0x1c1430d85951855) (w 0x6c3588391076a 0xda4006854f0062 0x233c4d34017802e 0x87c2ec82970fd6)))) (q (q (q (w 0x6a406d880f04f6 0xda4183801d002e 0x153c00a80a50016 0xc003873d000a) (w 0x2cbc0a94003801a 0x108c66181430262 0x12dc1d688a9142a 0x124416040058846)) (q (w 0x5602782788017 0x273a00dc07f0005 0x5a459a401d8a92 0x1d8a018c0030282) (w 0xc4267804b16c2 0x118c0018423161e 0x21ec4e840318006 0x3401484b70e36))) (q (q (w 0x2a01ac0310006 0x226c233805110ba 0xbcc2ec8297102a 0x220c47a802b0642) (w 0x27242fe8bf90986 0x6c0018111000e 0xd4066400b860e 0x2c42dd85bd0e36)) (q (w 0x330c48a80b9134a 0x2d42ee803d06b2 0x274c3fd84a502c2 0x12dc07c857b0036) (w 0x60446380310f96 0x274407d40358006 0xbf410181970e36 0x60401880270036))))) (q (q (q (q (w 0xf404740378006 0x1fec0b08035177a 0x12dc4638181006e 0x15ec00d862d01f2) (w 0xc400180270f96 0xd601887cb00fa 0x154168832d04ad 0x1042f381531052)) (q (w 0x6dc2178b311032 0xc236818f01f2 0xd401887cb0952 0xc1c0cb801a806b) (w 0x1ac33c4037806a 0x9ec15d82970fd6 0x124400a816b05e6 0x89c44188f50046))) (q (q (w 0x6c0018111000e 0x28c13a4015860e 0x1f34198850b0b66 0xdc38d818d002a) (w 0x9c0018031006a 0x2d0200ac0030062 0xb1c21d83e7081a 0x11b425580f9031e)) (q (w 0x5600a80030047 0x226417282210141 0x6201ac0ad0822 0x54a00cc19905ce) (w 0x25c04882e50386 0xde463813f1042 0x330c1878ba512e1 0xde12d803709e2)))) (q (q (q (w 0x1c9c2fb80fb006a 0x130c66088c70302 0xc401380f90fea 0xc00680150052) (w 0x5f403a83f0807b 0x444003872717aa 0x5400d896f0006 0x105c2be82d6807f)) (q (w 0x1061988275096a 0x54014803d007e 0xc0188027001a 0xda456480a6807b) (w 0x2edc03a81a70716 0xc43938471049e 0x5401480f90036 0xd64255818f001a))) (q (q (w 0x12ac0408003036e 0x20201ec003007a 0xf2404e403f8956 0x2e944b8857d0076) (w 0x6c12d8cc3158a 0x79201dc00301f2 0x2c405983f71276 0x13bc1fe81711946)) (q (w 0xcc42d9801b0076 0xc1c0cb87290302 0xc4013803d0016 0x54014896f0006) (w 0x54a005c00d0036 0x2b44b3853900f6 0x231c01b8411006a 0xc0c680f90062))))))))) (q (q (q (q (q (q (w 0x2e00580030082 0x9dc00b820b0e3d 0xb4418f833d04fe 0x11c402b8055045a) (w 0x54c01f85e71052 0x5441b08cc30876 0x63c0db84ab085e 0x25bc088800701f2)) (q (w 0x3400a80290036 0x2c236803d060e 0x6c006854f0006 0xc16a87fa8007) (w 0x3ac00186be8017 0x894012400d8006 0x37c39380158006 0x1efc0168a1f0072))) (q (q (w 0x343a1817b044a 0x5e00187cb0846 0x1ee43f488690011 0x1d0c1128443014e) (w 0x260018017001a 0x126200dc0030bdd 0xda400d827d0342 0x1d0c3dc8225014e)) (q (w 0x1fd400b8443001a 0x1f2a004c0030012 0xc00487d7028e 0x5e001802c8013) (w 0xda408f802f0229 0x6e03b8283143e 0x4c05387bf002e 0x1d0c0048443044a)))) (q (q (q (w 0x2600187b9001a 0xb643b580ef02a5 0xc14d827d02fe 0x74c4d8833e802f) (w 0x7bc17e822b0026 0x96001800904fa 0x117435c831d02a5 0xb9421183610262)) (q (w 0x9bc3c280030536 0xc0fb8004804f 0x7dc00a40058012 0x2064005402d8006) (w 0x287c06f800b896e 0xa439b802502f6 0x1423980090af6 0x84279800d0bd6))) (q (q (w 0x160048029000a 0xc00282fb0fe1 0x240fb80268013 0x2a004c0030536) (w 0x11cc2bd800303ee 0x1fc4004800d09e6 0x15d43ea4009800a 0xc00287f10012)) (q (w 0x1cda002c00306e6 0xa7a004c0030ff2 0x3040d2400b8006 0x86001812e801b) (w 0x48c16781d701fd 0xc002827d05b2 0xc0dc82ea804b 0xb43864025804a))))) (q (q (q (q (w 0x1d1439c821d01b2 0x1c00282b70e76 0x24012801f001e 0x1fe2013c003044a) (w 0x48c0b940298006 0xc00280270052 0x260018009028e 0xac246848f0019)) (q (w 0x2724261801d1106 0x3dc2a785fd1736 0xc17082fd056e 0x341288032801b) (w 0x1417582b7037e 0x7f2006c0030536 0x4c1ea8a050e6a 0x7dc1bc8151165a))) (q (q (w 0xda439e854f000a 0x1c012800d0e76 0x342398003044a 0x110c0128007054e) (w 0x2864345400d8012 0x16fc0c4886910e6 0x194c42c401d86d2 0x743a282d1038e)) (q (w 0xa6c00380130e6a 0xc091873d0a9e 0x8c00182250e76 0x240128005001a) (w 0x39c000810e800f 0x1aac069867b0d0e 0x1cd43d38a19023e 0x1dc0078013143e)))) (q (q (q (w 0x600b80050006 0x7c00a80390e51 0x2600181f70846 0x9ac0a9813b078d) (w 0xbbc5b2837903ba 0xb9400487cd08e6 0x4b40888093118e 0x1c00081f70536)) (q (w 0x51c02640098006 0x1c000800909e6 0x77416840018006 0x17a004c0030536) (w 0x2bc1bd80190116 0x4f405081df03ba 0x61425581f702b6 0x19f41b5400d8006))) (q (q (w 0x12643f582550892 0x28140d080110042 0x4243178067143e 0xc03b8013023e) (w 0x95450c8468801f 0x4401087e30fd6 0xc3ed8013010e 0x4243ed800f0f9e)) (q (w 0x19c39a811f0036 0x18bc03b8013143e 0x89400280010006 0x153c0018007002e) (w 0xa43a04001802e 0x65c39240078002 0x5c12082fd002a 0x414d88f70faa)))))) (q (q (q (w 0x1c92007c00303ee 0x3c0d38015176e 0x1f7c00b854d03ee 0x1f240018001044a) (w 0xa1c054400f8002 0x2c01b82e5006a 0x16340c181f7025a 0x18b42618b9b0566)) (q (w 0x13cc00984430536 0xc000800f000a 0x169c09d87b6800b 0x231c177877b0012) (w 0x7dc096837902a2 0xc00083310536 0x13cc23980050fe6 0x3c00381110886))) (q (q (w 0x4043db40058002 0x231c255829b001a 0x41a004c003030a 0x12ac576816d07ce) (w 0xc0fb8333030a 0xb946578009042a 0xa6c0fb812d0666 0x110c00b8111044a)) (q (w 0x143ea8007001e 0xc1b980030002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h15 h28 h32 h36 h44 h58 h59 h64 h75 h78 h79 h91 h96 h100 h106 h114 h120 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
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
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2543215 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1023,Z2011,(R u57 Z3112 57)⟩,⟨Z178,(R Z1205 u56 56),(R u101 Z2304 101),Z3420⟩,⟨(R u78 Z502 78),(R u32 Z1504 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3823⟩,⟨(R u79 (R u78 Z804 78) 79),(R u36 Z1822 36),(R u120 Z2793 120),Z4027⟩⟩,⟨⟨(R u65 Z32 65),(R u85 Z1064 85),(R u57 Z2080 57),Z3188⟩,⟨(R u78 Z293 78),(R u121 (R u91 Z1274 91) 121),(R u106 Z2361 106),Z3501⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u32 Z1557 32),(R (R u114 Z2589 114) u122 122),Z3912⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1891 101),(R u120 Z2842 120),Z4083⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1104 85),(R (R u106 Z2169 106) u122 122),(R Z3258 u123 123)⟩,⟨Z385,(R Z1340 u122 122),Z2387,Z3613⟩,⟨(R u78 Z650 78),(R (R (R u32 Z1630 32) u64 64) u160 160),(R Z2644 u123 123),Z3937⟩,⟨(R u114 Z928 114),(R Z1931 u166 166),(R u120 Z2905 120),Z4124⟩⟩,⟨⟨Z141,(R u21 Z1144 21),(R u106 Z2252 106),Z3318⟩,⟨Z462,Z1436,(R u79 Z2418 79),Z3746⟩,⟨(R u78 Z723 78),(R u114 (R u106 Z1758 106) 114),(R u114 Z2688 114),Z4004⟩,⟨Z981,(R u37 Z1970 37),(R u121 Z2941 121),Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),Z1033,(R u36 Z2029 36),(R u121 Z3137 121)⟩,⟨(R Z191 u100 100),Z1220,(R u101 Z2322 101),Z3427⟩,⟨Z516,(R u32 Z1515 32),Z2482,Z3866⟩,⟨(R u79 Z810 79),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u114 Z2797 114),Z4032⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1073 85),(R u121 Z2102 121),(R Z3209 u122 122)⟩,⟨Z332,Z1305,(R u106 Z2367 106),Z3519⟩,⟨(R Z612 u75 75),(R u91 Z1592 91),Z2594,Z3917⟩,⟨Z894,(R u101 Z1896 101),Z2858,Z4089⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1109 85),Z2188,(R Z3263 u123 123)⟩,⟨Z402,(R (R u91 Z1389 91) u123 123),Z2399,Z3641⟩,⟨(R u79 Z660 79),(R u37 (R u1 Z1666 1) 37),(R u36 Z2655 36),Z3982⟩,⟨Z943,(R u101 Z1935 101),(R u120 Z2909 120),Z4130⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1167 85),Z2259,Z3322⟩,⟨(R u78 Z486 78),(R u21 Z1449 21),Z2425,Z3753⟩,⟨(R u79 (R Z771 u75 75) 79),(R u36 Z1773 36),(R u37 (R u21 Z2716 21) 37),Z4008⟩,⟨Z992,(R Z1983 u167 167),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4158⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1039,(R u120 Z2047 120),(R u121 Z3150 121)⟩,⟨(R u78 Z284 78),(R Z1229 u96 96),Z2343,Z3445⟩,⟨Z565,Z1533,Z2487,Z3899⟩,⟨(R u78 Z818 78),(R u37 Z1873 37),Z2824,Z4040⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1078 21),(R u106 Z2152 106),Z3231⟩,⟨(R u79 Z344 79),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u78 Z2371 78),Z3525⟩,⟨(R Z616 u75 75),(R u91 (R u79 Z1598 79) 91),(R (R Z2618 u59 59) u179 179),Z3923⟩,⟨Z920,Z1905,(R u120 Z2890 120),Z4093⟩⟩,⟨⟨(R u1 Z103 1),Z1128,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3296⟩,⟨Z406,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2409,Z3666⟩,⟨(R u78 Z706 78),(R u101 (R u65 Z1692 65) 101),(R u120 (R u114 Z2674 114) 120),Z3990⟩,⟨(R Z962 u27 27),(R u101 Z1939 101),(R u57 Z2924 57),Z4135⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1171 85),Z2268,Z3327⟩,⟨(R u106 (R u78 Z492 78) 106),(R u85 Z1481 85),Z2429,Z3810⟩,⟨(R u79 (R Z775 u75 75) 79),Z1785,(R u101 (R u85 Z2742 85) 101),Z4014⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1988 101),(R (R Z3099 u122 122) u123 123),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1046 21),(R u120 Z2057 120),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z288 78),(R Z1256 u27 27),(R (R Z2355 u14 14) u42 42),Z3491⟩,⟨Z576,(R u78 Z1545 78),(R u114 Z2579 114),Z3905⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1879 37),(R u120 Z2838 120),Z4045⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1083 21),(R (R u106 Z2164 106) u122 122),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z372,(R Z1336 u122 122),(R u78 Z2375 78),Z3602⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u32 Z1614 32),Z2636,Z3931⟩,⟨(R u114 Z924 114),(R u37 Z1910 37),(R u120 Z2900 120),Z4099⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1133 21),(R (R Z2220 u75 75) u123 123),(R u120 Z3304 120)⟩,⟨(R u65 Z440 65),(R u91 Z1428 91),Z2414,Z3690⟩,⟨(R u78 Z719 78),Z1712,(R u120 Z2680 120),Z3998⟩,⟨(R u91 Z971 91),(R u37 Z1960 37),(R u57 Z2928 57),Z4140⟩⟩,⟨⟨Z162,(R u32 Z1190 32),(R u37 Z2281 37),Z3412⟩,⟨(R u106 (R u78 Z498 78) 106),(R u85 Z1493 85),Z2444,Z3818⟩,⟨Z795,Z1811,(R (R Z2776 u50 50) u56 56),Z4020⟩,⟨Z1017,(R u101 Z1998 101),(R Z3103 u123 123),Z1017⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1025,(R u36 Z2016 36),(R u57 Z3117 57)⟩,⟨Z179,Z1214,(R u101 Z2310 101),Z3422⟩,⟨(R u106 (R u78 Z503 78) 106),Z1507,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3824⟩,⟨(R u79 (R u78 Z805 78) 79),(R u36 Z1824 36),(R u120 Z2794 120),Z4028⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1066 85),(R u121 (R u106 Z2093 106) 121),(R Z3205 u122 122)⟩,⟨(R Z296 u69 69),(R u121 (R u91 Z1277 91) 121),(R u106 (R u78 Z2362 78) 106),Z3505⟩,⟨Z607,(R u32 Z1562 32),(R (R u114 Z2591 114) u122 122),Z3913⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1892 101),Z2850,Z4084⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1106 85),Z2170,(R Z3259 u123 123)⟩,⟨Z392,(R u91 Z1369 91),Z2388,Z3632⟩,⟨(R u78 Z651 78),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z2645 u123 123),Z3938⟩,⟨(R u114 Z929 114),(R u101 Z1932 101),(R u120 Z2906 120),Z4126⟩⟩,⟨⟨Z146,(R u85 Z1156 85),(R u106 Z2253 106),Z3319⟩,⟨Z473,Z1440,Z2420,Z3747⟩,⟨(R u79 Z753 79),Z1765,(R u120 Z2691 120),Z4005⟩,⟨(R u91 Z982 91),(R u37 Z1971 37),(R u121 Z2942 121),Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z1036,(R Z2035 u56 56),(R u121 Z3138 121)⟩,⟨(R Z192 u100 100),(R u120 Z1221 120),Z2325,Z3428⟩,⟨Z521,Z1518,Z2483,Z3868⟩,⟨(R u79 Z812 79),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u114 Z2798 114),Z4033⟩⟩,⟨⟨(R u1 Z39 1),(R u85 (R Z1075 u69 69) 85),(R u121 Z2106 121),(R Z3210 u122 122)⟩,⟨(R u79 Z334 79),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u106 (R u78 Z2368 78) 106),Z3521⟩,⟨(R Z613 u75 75),(R u79 Z1595 79),Z2613,Z3920⟩,⟨Z897,(R u101 Z1898 101),(R u120 Z2886 120),Z4090⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1110 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z3292 120)⟩,⟨Z403,(R (R u91 (R Z1390 u75 75) 91) u123 123),(R Z2404 u15 15),Z3661⟩,⟨(R u78 Z698 78),(R u37 (R u1 Z1672 1) 37),Z2656,Z3983⟩,⟨Z946,(R u101 Z1936 101),(R u120 Z2910 120),Z4131⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1168 85),(R u106 Z2261 106),Z3323⟩,⟨Z488,(R u21 Z1458 21),(R u79 Z2426 79),Z3755⟩,⟨(R u79 (R Z772 u75 75) 79),(R u36 Z1774 36),(R u37 (R u21 Z2719 21) 37),Z4011⟩,⟨Z995,(R u101 Z1985 101),Z3052,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1040,(R u120 Z2051 120),Z3155⟩,⟨Z285,Z1235,(R (R Z2351 u14 14) u42 42),Z3475⟩,⟨Z566,(R u78 Z1536 78),Z2488,Z3900⟩,⟨Z821,(R u37 Z1874 37),(R Z2829 u56 56),Z4041⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1079 21),(R u106 Z2154 106),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z346 79),Z1319,(R u106 Z2372 106),Z3546⟩,⟨Z617,(R u79 Z1599 79),(R (R Z2619 u59 59) u179 179),Z3926⟩,⟨Z921,(R u37 Z1906 37),(R u120 Z2893 120),Z4094⟩⟩,⟨⟨(R u1 Z104 1),Z1129,Z2201,(R u120 Z3298 120)⟩,⟨(R u1 Z408 1),(R u91 Z1422 91),Z2411,Z3668⟩,⟨(R u78 Z707 78),(R u101 (R u65 Z1698 65) 101),(R u114 Z2675 114),Z3991⟩,⟨(R u91 Z967 91),Z1957,(R u57 Z2925 57),Z4136⟩⟩,⟨⟨(R u36 Z159 36),Z1180,(R Z2274 u100 100),Z3328⟩,⟨(R u106 Z495 106),(R u85 Z1482 85),Z2435,Z3813⟩,⟨(R u79 (R Z776 u75 75) 79),Z1808,(R u101 (R u85 Z2745 85) 101),Z4015⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1995 101),(R (R Z3100 u122 122) u123 123),Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1050 21),(R Z2059 u100 100),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z289,(R u121 (R u91 Z1265 91) 121),(R u106 Z2356 106),Z3495⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u78 Z1546 78),(R u114 Z2583 114),Z3908⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R Z1888 u5 5) 37),(R u120 Z2839 120),Z4047⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1085 21),(R (R u106 Z2166 106) u122 122),Z3239⟩,⟨(R Z374 u136 136),(R Z1337 u122 122),Z2382,Z3608⟩,⟨(R u79 (R u78 Z645 78) 79),(R u32 Z1620 32),Z2639,Z3933⟩,⟨(R u114 Z925 114),(R u37 Z1911 37),(R u120 Z2902 120),Z4100⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1140 21),(R (R Z2221 u75 75) u123 123),(R u120 Z3307 120)⟩,⟨(R u65 Z441 65),(R u91 Z1429 91),(R u79 Z2415 79),Z3694⟩,⟨(R u78 Z720 78),(R (R Z1737 u42 42) u50 50),Z2682,Z3999⟩,⟨Z972,(R u37 Z1961 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4148⟩⟩,⟨⟨Z172,(R u32 Z1193 32),(R u37 Z2284 37),Z3415⟩,⟨Z499,Z1496,Z2450,Z3820⟩,⟨(R u32 Z796 32),(R Z1812 u100 100),(R u120 (R u114 Z2790 114) 120),Z4021⟩,⟨Z1019,(R u101 Z1999 101),Z3105,Z1019⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1026,(R u36 Z2022 36),(R u57 Z3118 57)⟩,⟨Z181,(R u120 Z1215 120),(R u101 Z2316 101),Z3424⟩,⟨(R u106 (R u78 Z504 78) 106),(R u32 Z1511 32),Z2469,Z3825⟩,⟨(R u79 (R u78 Z807 78) 79),(R u36 Z1825 36),(R u120 Z2795 120),Z4029⟩⟩,⟨⟨Z35,(R u85 Z1068 85),(R u121 (R u106 Z2096 106) 121),(R Z3206 u122 122)⟩,⟨(R (R Z326 u5 5) u15 15),(R u121 Z1280 121),(R u78 Z2365 78),Z3506⟩,⟨Z609,(R (R Z1579 u15 15) u27 27),(R (R u114 Z2592 114) u122 122),Z3915⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1894 101),Z2851,Z4085⟩⟩,⟨⟨Z87,(R u85 Z1107 85),Z2181,(R Z3260 u123 123)⟩,⟨Z400,(R u91 Z1372 91),Z2390,Z3635⟩,⟨(R u78 Z654 78),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R Z2646 u123 123),Z3939⟩,⟨Z930,(R u101 Z1933 101),(R u120 Z2907 120),Z4127⟩⟩,⟨⟨Z147,(R u85 Z1157 85),Z2255,Z3320⟩,⟨(R (R Z481 u14 14) u42 42),(R Z1446 u96 96),(R u79 Z2421 79),Z3749⟩,⟨(R u79 Z764 79),(R u36 Z1770 36),Z2700,Z4006⟩,⟨Z985,(R u37 Z1972 37),(R u121 Z2943 121),Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1037,(R u120 Z2045 120),(R u121 Z3143 121)⟩,⟨(R Z193 u100 100),(R u120 Z1224 120),Z2329,Z3430⟩,⟨(R (R Z533 u15 15) u27 27),(R Z1525 u14 14),Z2484,Z3895⟩,⟨(R u78 Z814 78),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2806,Z4036⟩⟩,⟨⟨(R u1 Z43 1),Z1076,(R u121 Z2109 121),Z3211⟩,⟨(R u79 Z335 79),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2369,Z3522⟩,⟨(R Z614 u75 75),(R u91 (R u79 Z1596 79) 91),(R (R Z2615 u59 59) u179 179),Z3921⟩,⟨(R Z906 u50 50),(R u101 Z1901 101),(R u120 Z2887 120),Z4091⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1111 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3293⟩,⟨Z404,(R (R u91 (R Z1391 u75 75) 91) u123 123),(R Z2406 u15 15),Z3663⟩,⟨(R u78 Z701 78),(R u37 (R u1 Z1677 1) 37),(R u36 Z2657 36),Z3984⟩,⟨Z955,(R u101 Z1937 101),(R u120 Z2911 120),Z4132⟩⟩,⟨⟨Z155,(R u85 Z1169 85),(R u106 Z2262 106),Z3325⟩,⟨(R u106 Z489 106),(R Z1470 u157 157),(R u79 Z2427 79),Z3756⟩,⟨(R u79 (R Z773 u75 75) 79),(R u36 Z1775 36),(R u37 (R u21 Z2720 21) 37),Z4012⟩,⟨Z1001,(R u101 Z1986 101),Z3095,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1041,Z2052,Z3158⟩,⟨Z286,(R u57 Z1242 57),(R (R Z2352 u14 14) u42 42),Z3488⟩,⟨Z567,(R u78 Z1543 78),(R u121 (R u114 Z2516 114) 121),Z3901⟩,⟨Z830,(R u37 Z1875 37),(R Z2830 u56 56),Z4043⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1080 21),(R u106 Z2156 106),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z349 u69 69),Z1325,(R u106 (R u78 Z2373 78) 106),Z3551⟩,⟨Z618,(R u32 Z1608 32),(R (R Z2620 u59 59) u179 179),Z3927⟩,⟨(R u114 Z922 114),(R u37 Z1907 37),(R u120 Z2894 120),Z4097⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1130 21),(R Z2217 u123 123),(R u120 Z3301 120)⟩,⟨(R u1 Z414 1),(R u91 Z1423 91),(R u79 Z2412 79),Z3670⟩,⟨(R u78 Z709 78),(R u101 (R u65 Z1703 65) 101),(R u114 Z2677 114),Z3992⟩,⟨Z969,Z1958,(R u57 Z2926 57),Z4138⟩⟩,⟨⟨(R u36 Z160 36),Z1182,Z2276,Z3357⟩,⟨(R u78 Z496 78),(R u85 Z1488 85),Z2437,Z3816⟩,⟨Z777,Z1809,(R u101 (R u85 Z2746 85) 101),Z4016⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1996 101),(R (R Z3101 u122 122) u123 123),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 (R Z1059 u5 5) 21),Z2064,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z290 78),(R u121 Z1268 121),Z2358,Z3496⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1548 u96 96),(R u114 Z2586 114),Z3909⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1889 101),(R u120 Z2840 120),Z4048⟩⟩,⟨⟨(R u65 Z68 65),(R Z1102 u150 150),(R (R u106 Z2167 106) u122 122),Z3241⟩,⟨(R Z379 u136 136),(R Z1338 u122 122),Z2383,Z3610⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2641 u123 123),Z3934⟩,⟨Z926,(R u37 Z1913 37),(R u120 Z2903 120),Z4101⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1142 21),(R (R Z2222 u75 75) u123 123),(R Z3313 u96 96)⟩,⟨(R Z455 u75 75),(R u91 Z1430 91),Z2416,Z3742⟩,⟨(R u78 Z721 78),(R u114 (R u106 Z1755 106) 114),(R u120 (R u114 Z2684 114) 120),Z4000⟩,⟨(R u91 Z979 91),(R u37 Z1962 37),(R u121 Z2939 121),Z4149⟩⟩,⟨⟨Z173,(R u32 Z1196 32),(R u37 Z2291 37),Z3417⟩,⟨(R u106 Z500 106),Z1500,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3821⟩,⟨(R u32 Z797 32),(R Z1813 u100 100),(R u120 (R u114 Z2791 114) 120),Z4024⟩,⟨Z1020,(R u101 Z2000 101),(R u57 Z3106 57),Z1020⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1029,Z2026,(R u121 Z3132 121)⟩,⟨Z184,(R u120 Z1218 120),(R u101 Z2317 101),Z3425⟩,⟨(R u106 Z505 106),(R u32 Z1513 32),Z2478,Z3854⟩,⟨(R u79 Z808 79),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u114 Z2796 114),Z4031⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1069 85),(R u121 (R u106 Z2100 106) 121),(R Z3207 u122 122)⟩,⟨(R u79 Z331 79),Z1288,(R u106 Z2366 106),Z3517⟩,⟨Z611,(R u91 (R u79 Z1591 79) 91),(R (R u114 Z2593 114) u122 122),Z3916⟩,⟨Z883,(R u101 Z1895 101),Z2852,Z4086⟩⟩,⟨⟨Z88,(R u85 Z1108 85),Z2183,(R Z3262 u123 123)⟩,⟨Z401,(R u91 Z1378 91),Z2394,Z3639⟩,⟨(R u79 Z656 79),Z1659,Z2647,Z3981⟩,⟨Z936,(R u101 Z1934 101),(R u120 Z2908 120),Z4128⟩⟩,⟨⟨Z149,(R u85 Z1166 85),Z2256,Z3321⟩,⟨(R (R Z484 u14 14) u42 42),Z1447,(R u79 Z2424 79),Z3752⟩,⟨(R u79 Z770 79),(R u36 Z1771 36),(R u37 (R u21 Z2710 21) 37),Z4007⟩,⟨Z989,(R u37 Z1974 37),(R u121 Z2944 121),Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1038,Z2046,(R u121 Z3144 121)⟩,⟨Z247,(R u120 Z1227 120),Z2332,Z3443⟩,⟨(R (R Z538 u15 15) u27 27),(R u78 Z1532 78),Z2485,Z3898⟩,⟨(R u78 Z816 78),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2823,Z4037⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1077 21),(R u106 Z2145 106),Z3225⟩,⟨(R u79 Z343 79),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u78 Z2370 78),Z3524⟩,⟨(R Z615 u75 75),(R u91 Z1597 91),(R (R Z2616 u59 59) u179 179),Z3922⟩,⟨(R Z908 u50 50),(R u101 (R Z1904 u69 69) 101),(R u120 Z2889 120),Z4092⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1112 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u120 Z3295 120)⟩,⟨Z405,(R (R u91 (R Z1392 u75 75) 91) u123 123),(R Z2408 u15 15),Z3665⟩,⟨(R u78 Z705 78),(R u37 (R u1 Z1678 1) 37),(R u36 Z2667 36),Z3989⟩,⟨(R Z957 u27 27),(R u101 Z1938 101),(R u57 Z2923 57),Z4134⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1170 85),(R u106 Z2265 106),Z3326⟩,⟨(R u78 Z491 78),(R u85 Z1475 85),(R u79 Z2428 79),Z3757⟩,⟨(R u79 Z774 79),Z1782,(R u101 (R u85 Z2736 85) 101),Z4013⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1987 101),Z3097,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1044 21),(R u120 Z2053 120),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z287 78),(R u57 Z1245 57),(R (R Z2354 u14 14) u42 42),Z3489⟩,⟨Z570,Z1544,(R u114 Z2577 114),Z3904⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1878 37),(R u120 Z2837 120),Z4044⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1081 21),(R u106 Z2158 106),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z353,Z1328,(R u106 (R u78 Z2374 78) 106),Z3557⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u32 Z1609 32),Z2630,Z3930⟩,⟨Z923,(R u37 Z1908 37),(R u120 Z2896 120),Z4098⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1131 21),(R (R Z2219 u75 75) u123 123),Z3302⟩,⟨(R u1 Z420 1),(R u91 Z1424 91),Z2413,Z3689⟩,⟨(R u78 Z718 78),(R u101 (R u65 Z1704 65) 101),(R u120 Z2678 120),Z3997⟩,⟨(R u91 Z970 91),(R u37 Z1959 37),(R u57 Z2927 57),Z4139⟩⟩,⟨⟨(R u36 Z161 36),(R u32 Z1187 32),(R u37 Z2278 37),Z3388⟩,⟨(R u78 Z497 78),(R u85 Z1490 85),Z2439,Z3817⟩,⟨(R u32 Z794 32),Z1810,Z2753,Z4017⟩,⟨Z1016,(R u101 Z1997 101),(R (R Z3102 u122 122) u123 123),Z1016⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1060 85),(R u57 Z2076 57),Z3187⟩,⟨(R u78 Z291 78),(R u121 Z1271 121),(R u78 Z2359 78),Z3500⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1553,(R (R u114 Z2588 114) u122 122),Z3911⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1890 101),(R u120 Z2841 120),Z4049⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1103 85),(R (R u106 Z2168 106) u122 122),Z3247⟩,⟨Z383,(R Z1339 u122 122),Z2385,Z3612⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z2642 u123 123),Z3935⟩,⟨(R u114 Z927 114),(R u37 Z1914 37),(R u120 Z2904 120),Z4102⟩⟩,⟨⟨(R Z139 u75 75),(R u21 Z1143 21),(R u106 Z2250 106),Z3317⟩,⟨Z459,Z1434,(R u79 Z2417 79),Z3743⟩,⟨(R u78 Z722 78),(R u106 Z1756 106),(R u120 (R u114 Z2686 114) 120),Z4003⟩,⟨(R u91 Z980 91),(R u37 Z1969 37),(R u121 Z2940 121),Z4151⟩⟩,⟨⟨Z175,(R u32 Z1199 32),(R Z2299 u173 173),Z3418⟩,⟨(R u106 Z501 106),(R u32 Z1501 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3822⟩,⟨(R (R Z799 u14 14) u15 15),(R Z1814 u100 100),(R u120 (R u114 Z2792 114) 120),Z4025⟩,⟨Z1022,Z2009,(R u57 Z3111 57),Z1022⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
