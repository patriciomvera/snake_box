import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2677677 : Store4 := (node (node (node (node (node (lf 57349) (lf 10994736881380318609442) (lf 6107586579) (lf 3195173)) (node (lf 756688309476966532) (lf 3959873587) (lf 53332690051153) (lf 3252619)) (node (lf 87421443301511) (lf 16980091061) (lf 1941739) (lf 1335403)) (node (lf 88255274378863047984037892) (lf 5369282568) (lf 140754200477928) (lf 15301697636))) (node (node (lf 1089541) (lf 7315365933) (lf 51682885550102) (lf 3326257)) (node (lf 1187857) (lf 29140413874196) (lf 15504023779) (lf 10939990040)) (node (lf 119307280507017) (lf 12819226783) (lf 9298226494919463764140) (lf 100067638165556)) (node (lf 25841275035655) (lf 1053962173398220994) (lf 68726792364093) (lf 25841275035655))) (node (node (lf 1543577607) (lf 4228243471) (lf 1810525) (lf 3162443)) (node (lf 7748434236364146507923) (lf 34088551759894) (lf 1062977070777794724) (lf 11275583528)) (node (lf 12684796045) (lf 680003) (lf 17248886993) (lf 12214689846)) (node (lf 127005875364007) (lf 6376005711) (lf 7382745150) (lf 127005875364007))) (node (node (lf 22541666164743) (lf 11879702697) (lf 1810637) (lf 3318163)) (node (lf 12147925125) (lf 12819341499) (lf 9076870067985174806694) (lf 12080930868)) (node (lf 319523) (lf 5839118407) (lf 2056439) (lf 16644595832)) (node (lf 128104984289447) (lf 8781650092566125265038) (lf 3293443) (lf 128104984289447)))) (node (node (node (lf 548871) (lf 1433763) (lf 14564352149) (lf 3227943)) (node (lf 11610988677) (lf 12550840499) (lf 53332622934096) (lf 10604380176)) (node (lf 100615985488007) (lf 12685058221) (lf 1941613) (lf 16912769148)) (node (lf 99517145063557) (lf 876621) (lf 2056315) (lf 15772467302))) (node (node (lf 2483200005) (lf 12684992677) (lf 136354476007576) (lf 3309885)) (node (lf 936845489248256136) (lf 103366241173668) (lf 59930162274341) (lf 10201096216)) (node (lf 118757524684936) (lf 17248542909) (lf 13503516619794991923246) (lf 123157382692916)) (node (lf 56627600613383) (lf 7315529805) (lf 563017030879117372) (lf 56627600613383))) (node (node (lf 4764917767) (lf 12819243183) (lf 1567320846287716428) (lf 3293515)) (node (lf 1243006692703223812) (lf 1107989974220161190) (lf 56631493189671) (lf 1597598)) (node (lf 120958896783500) (lf 1728707) (lf 1153052362330144944) (lf 704579)) (node (lf 8486322024707295297670) (lf 5302181903) (lf 17249050849) (lf 8486322024707295297670))) (node (node (lf 1677795333) (lf 11879686313) (lf 53332690034775) (lf 3309923)) (node (lf 30238247673875) (lf 9224227824150620029082) (lf 16712016103) (lf 1597475)) (node (lf 1368227) (lf 6912794631) (lf 2056419) (lf 15301640278)) (node (lf 1044931881915957412) (lf 5436448785) (lf 3178773) (lf 1044931881915957412)))) (node (node (node (lf 1204357) (lf 1925307) (lf 120960373522580) (lf 3195179)) (node (lf 87420906365063) (lf 12550824083) (lf 9445746397716005191888) (lf 100065222246416)) (node (lf 18143619768341) (lf 1564735) (lf 13429788191944845393964) (lf 13087604776)) (node (lf 125906229502117) (lf 1695949) (lf 1007707) (lf 16644923512))) (node (node (lf 11074084997) (lf 15906218125) (lf 8255152219) (lf 3326271)) (node (lf 3422724115) (lf 103366241058964) (lf 59380406452260) (lf 125354526933016)) (node (lf 10671579283) (lf 140750240579760) (lf 131407143362735) (lf 15772057652)) (node (lf 88859811084653856798556166) (lf 14027432133) (lf 1153060609606779068) (lf 88859811084653856798556166))) (node (node (lf 13355786375) (lf 16040452263) (lf 1810651) (lf 3227987)) (node (lf 12147925139) (lf 9076653868811560468630) (lf 56631426072614) (lf 15436333158)) (node (lf 999903581552459926) (lf 5167947781) (lf 1153051262549885104) (lf 15302418532)) (node (lf 26391030841380) (lf 14027448519) (lf 2105593) (lf 26391030841380))) (node (node (lf 2751602697) (lf 11879653521) (lf 6510338127) (lf 3309933)) (node (lf 47832447000599) (lf 1423171021246464044) (lf 15638241449) (lf 1335382)) (node (lf 29140078370853) (lf 127007486173319) (lf 1859763) (lf 16643981398)) (node (lf 1044931881915941000) (lf 14027448465) (lf 3277079) (lf 1044931881915941000)))) (node (node (node (lf 1597575) (lf 4094042157) (lf 47834326425623) (lf 3326251)) (node (lf 96217938911367) (lf 29140480991253) (lf 1153045214430691536) (lf 15771762704)) (node (lf 17593863946260) (lf 12819325111) (lf 16980484301) (lf 11275165736)) (node (lf 8412490009117514285188) (lf 1695939) (lf 16846119099) (lf 8412490009117514285188))) (node (node (lf 11074183301) (lf 7449485359) (lf 4501428942933745877018) (lf 3293509)) (node (lf 10134659219) (lf 34638307581975) (lf 1062977070778040516) (lf 136349643374616)) (node (lf 14698373275) (lf 17181409456) (lf 17248936169) (lf 13087719478)) (node (lf 100616656707719) (lf 13758931085) (lf 7449862207) (lf 100616656707719))) (node (node (lf 11208417415) (lf 1450033) (lf 1843421) (lf 3293533)) (node (lf 1253525) (lf 4094124059) (lf 9076870068535266394278) (lf 16912728188)) (node (lf 158331889188880) (lf 13758931077) (lf 811091) (lf 1925187)) (node (lf 97318121824421) (lf 16040714439) (lf 3195139) (lf 97318121824421))) (node (node (lf 84122371432581) (lf 1466419) (lf 123710025195679) (lf 3260783)) (node (lf 10256777027746147745798) (lf 16980091067) (lf 893035) (lf 15302156388)) (node (lf 55528088969221) (lf 5436399625) (lf 16712130743) (lf 15033262176)) (node (lf 385059) (lf 1008921229322190992) (lf 3211553) (lf 385059))))) (node (node (node (node (lf 155653) (lf 1433773) (lf 12470404365078690807826) (lf 3227941)) (node (lf 9731940485) (lf 3691405331) (lf 53332690051105) (lf 3187075)) (node (lf 100615985504407) (lf 1548461) (lf 1958123) (lf 1925283)) (node (lf 88255274414894044026257412) (lf 5369266184) (lf 140754200477912) (lf 15772450916))) (node (node (lf 1409359877) (lf 11879686309) (lf 16711950553) (lf 3309875)) (node (lf 44533509529617) (lf 32988905898004) (lf 1876069) (lf 92369177608216)) (node (lf 84122707067016) (lf 105015911309471) (lf 1957999) (lf 12080144436)) (node (lf 56628003282983) (lf 1679437) (lf 68727664902236) (lf 56628003282983))) (node (node (lf 2617319431) (lf 7449600047) (lf 68725987057755) (lf 3195211)) (node (lf 1220629) (lf 105015642742935) (lf 1892455) (lf 12080889908)) (node (lf 103364428988556) (lf 811075) (lf 17248886961) (lf 15772074038)) (node (lf 127005875298439) (lf 7449747535) (lf 17249050873) (lf 127005875298439))) (node (node (lf 1677795335) (lf 11879702673) (lf 2072797) (lf 3162467)) (node (lf 1220741) (lf 16845873339) (lf 15638257893) (lf 12214255651)) (node (lf 417827) (lf 6912860231) (lf 2023651) (lf 16912449603)) (node (lf 128104447402121) (lf 1712209) (lf 3318163) (lf 128104447402121)))) (node (node (node (lf 286739) (lf 1532079) (lf 120960776290500) (lf 3309863)) (node (lf 13758472325) (lf 12148170899) (lf 53332622934048) (lf 10939924496)) (node (lf 711652314142883974) (lf 139100905971885) (lf 68726792429645) (lf 98967321215016)) (node (lf 125906229469349) (lf 745551) (lf 1024123) (lf 136354877866086))) (node (node (lf 4630683653) (lf 11611185293) (lf 1794139) (lf 3162431)) (node (lf 936845489248239752) (lf 103366241173652) (lf 59380406698052) (lf 13087473688)) (node (lf 118757524668552) (lf 17248542897) (lf 16040911055) (lf 125356405981236)) (node (lf 56628540203047) (lf 6241755205) (lf 68726725247036) (lf 56628540203047))) (node (node (lf 4765048839) (lf 16040468655) (lf 15101305051) (lf 3342667)) (node (lf 1243022085866012676) (lf 1107989974220161174) (lf 61029808136231) (lf 1294422)) (node (lf 120958896734348) (lf 1859779) (lf 1071986469257216176) (lf 1597526)) (node (lf 1384489) (lf 7449862223) (lf 2105597) (lf 1384489))) (node (node (lf 2751537157) (lf 11879686289) (lf 6510338139) (lf 3342691)) (node (lf 47830433718291) (lf 1548349) (lf 15638257833) (lf 1335363)) (node (lf 1466531) (lf 56630687948871) (lf 2056403) (lf 15435874390)) (node (lf 8560081976655523119240) (lf 6510223377) (lf 3227925) (lf 8560081976655523119240)))) (node (node (node (lf 1335429) (lf 1053944579064430754) (lf 120960776175764) (lf 3244331)) (node (lf 96216999387271) (lf 6863008549520194945170) (lf 1153045214564942040) (lf 13087408144)) (node (lf 13745439023113) (lf 4228341815) (lf 16980484325) (lf 11274993704)) (node (lf 125905692565637) (lf 1679555) (lf 1007675) (lf 16912449643))) (node (node (lf 13221568645) (lf 1433647) (lf 6241869851) (lf 3350935)) (node (lf 5570207763) (lf 1499191) (lf 130307766132933) (lf 126454038577176)) (node (lf 12550660251) (lf 17181425852) (lf 1076488969238724782) (lf 136351522422836)) (node (lf 88859811120685952352403462) (lf 15906513101) (lf 1139548160517701820) (lf 88859811120685952352403462))) (node (node (lf 10134610055) (lf 16040583343) (lf 16980353243) (lf 3277139)) (node (lf 1220755) (lf 1531963) (lf 60480052314150) (lf 1294443)) (node (lf 999903581552459918) (lf 6778560517) (lf 1007715) (lf 15435874371)) (node (lf 22542538801160) (lf 14966989007) (lf 2105569) (lf 22542538801160))) (node (node (lf 2751668233) (lf 1450153) (lf 6376087639) (lf 3342701)) (node (lf 47832446984211) (lf 1423205656064114732) (lf 16712016041) (lf 15033172003)) (node (lf 55528357437477) (lf 113263053914246) (lf 1728691) (lf 16912449622)) (node (lf 385069) (lf 15101206733) (lf 3293463) (lf 385069)))) (node (node (node (lf 1335443) (lf 7315267629) (lf 51682885648454) (lf 3178801)) (node (lf 113811198828687) (lf 33538661720085) (lf 1859683) (lf 136349106503696)) (node (lf 13745371906056) (lf 12819325087) (lf 16980484269) (lf 15771959336)) (node (lf 8412526040113556504708) (lf 1925327) (lf 1135045110511911098) (lf 8412526040113556504708))) (node (node (lf 13221666949) (lf 4228243495) (lf 14967087323) (lf 3342661)) (node (lf 10403094675) (lf 34088551858214) (lf 1062977070778040484) (lf 138548666662936)) (node (lf 981886983952621714) (lf 1597507) (lf 17248919785) (lf 12214517814)) (node (lf 127005875314855) (lf 8707854109071898083468) (lf 8188182622) (lf 127005875314855))) (node (node (lf 13355901063) (lf 26941055115281) (lf 15101305037) (lf 3342685)) (node (lf 99516071190661) (lf 8254890043) (lf 8781695141208057757862) (lf 11274616867)) (node (lf 158336117121040) (lf 15369543813) (lf 811059) (lf 1597547)) (node (lf 92919941079177) (lf 13893165199) (lf 3227907) (lf 92919941079177))) (node (node (lf 92919001325701) (lf 3691421747) (lf 123710025097375) (lf 3285391)) (node (lf 10256777044238822162438) (lf 16980091067) (lf 909419) (lf 15435874339)) (node (lf 55528894341157) (lf 5369282628) (lf 16577781943) (lf 15772418144)) (node (lf 483375) (lf 1728595) (lf 3293473) (lf 483375))))) (node (node (node (node (lf 286725) (lf 1532077) (lf 1794259) (lf 3309861)) (node (lf 11611021453) (lf 92484965266054652776169490) (lf 53332689952801) (lf 3219847)) (node (lf 100615582834823) (lf 16980091053) (lf 1925347) (lf 16644333688)) (node (lf 99517413531813) (lf 647245) (lf 136905708339416) (lf 136354743648356))) (node (node (lf 2483101701) (lf 12685025453) (lf 15101272217) (lf 3178813)) (node (lf 936828446616682632) (lf 103915996995749) (lf 59930162520133) (lf 98966247473176)) (node (lf 972861642219094152) (lf 105015642808479) (lf 7449927759) (lf 13087703092)) (node (lf 30239321546759) (lf 5436448837) (lf 68727664902204) (lf 30239321546759))) (node (node (lf 4764803079) (lf 4058562945784431820814) (lf 68725987057741) (lf 3244363)) (node (lf 29138736029715) (lf 135801968320663) (lf 61029808365639) (lf 12215107638)) (node (lf 120956615032972) (lf 1614019) (lf 15638077617) (lf 136351656640566)) (node (lf 6715398561535624495238) (lf 6375989319) (lf 141304224751841) (lf 6715398561535624495238))) (node (node (lf 2751537159) (lf 1450159) (lf 16980353229) (lf 3195235)) (node (lf 1482901) (lf 12819325083) (lf 136904835916005) (lf 12215148598)) (node (lf 811043) (lf 6912925767) (lf 2023635) (lf 16913031292)) (node (lf 128104984289445) (lf 6510223439) (lf 3326211) (lf 128104984289445)))) (node (node (node (lf 9518817198302440767492) (lf 1925295) (lf 120960776290452) (lf 3326247)) (node (lf 13758734477) (lf 12550856883) (lf 53332622835744) (lf 92368640737296)) (node (lf 819738705199775878) (lf 16980091061) (lf 68726792429613) (lf 100066832859176)) (node (lf 125905424130181) (lf 876635) (lf 8389615707) (lf 138553901154406))) (node (node (lf 4630814725) (lf 15906218149) (lf 6376104027) (lf 3211583)) (node (lf 1204243) (lf 99517749035156) (lf 59380406698020) (lf 10201251864)) (node (lf 155037179535378) (lf 17248526513) (lf 16040911023) (lf 126455917625396)) (node (lf 56628540137479) (lf 7315497029) (lf 1153060609606910172) (lf 56628540137479))) (node (node (lf 10134560903) (lf 12819226791) (lf 15101305051) (lf 3178833)) (node (lf 10268876947) (lf 1107986125593821334) (lf 60480052543558) (lf 15033679968)) (node (lf 122606218076311) (lf 1613893) (lf 1153052362329948336) (lf 15033172035)) (node (lf 22542605918217) (lf 7449731087) (lf 17249050849) (lf 22542605918217))) (node (node (lf 22541666230281) (lf 1450157) (lf 53332690001999) (lf 3178861)) (node (lf 30238247673863) (lf 68723570860085) (lf 136904835915945) (lf 1597603)) (node (lf 1859747) (lf 56630687883271) (lf 2056371) (lf 876630)) (node (lf 1044928033423917192) (lf 12396644407632502292496) (lf 3277077) (lf 1044928033423917192)))) (node (node (node (lf 1597573) (lf 1417261) (lf 52232641470535) (lf 3260715)) (node (lf 96217938927759) (lf 1482805) (lf 1153045214564942032) (lf 9664380944)) (node (lf 18143619768329) (lf 4228309039) (lf 15906676941) (lf 123156577386536)) (node (lf 125906229436549) (lf 1794253) (lf 16980599003) (lf 16913358972))) (node (node (lf 11074117765) (lf 3288719399) (lf 6376087635) (lf 3178821)) (node (lf 5570224147) (lf 34638307680279) (lf 128108474179749) (lf 10201423896)) (node (lf 14698143899) (lf 140750240579760) (lf 16040960233) (lf 138550545711156)) (node (lf 100617059377319) (lf 14832738501) (lf 1153060608667254972) (lf 100617059377319))) (node (node (lf 11208351879) (lf 16040452239) (lf 15101305037) (lf 3342675)) (node (lf 10268876933) (lf 4228358203) (lf 128108608413863) (lf 1925278)) (node (lf 999903581552427150) (lf 11953940561512599404548) (lf 1007699) (lf 15436636262)) (node (lf 26391030841352) (lf 16040730831) (lf 3162371) (lf 26391030841352))) (node (node (lf 84122371432583) (lf 11879653521) (lf 6376054863) (lf 3211631)) (node (lf 47832446984199) (lf 12685107381) (lf 1117020816129425576) (lf 15033720928)) (node (lf 29139809902597) (lf 5436399685) (lf 1126035161941164210) (lf 125359358771296)) (node (lf 368675) (lf 14027432081) (lf 3195163) (lf 368675)))) (node (node (node (lf 1597587) (lf 4094009381) (lf 51682885648406) (lf 3211569)) (node (lf 927828394321764486) (lf 32988906012708) (lf 6913040483) (lf 10604445720)) (node (lf 17593863946248) (lf 12819292335) (lf 139104127590605) (lf 136350717116456)) (node (lf 1368103) (lf 1794243) (lf 2072701) (lf 1368103))) (node (node (lf 13221798021) (lf 3154436111) (lf 14967070875) (lf 3211591)) (node (lf 10403111059) (lf 34088551858198) (lf 1044961022799544484) (lf 1294371)) (node (lf 10403094669) (lf 565315) (lf 15906709713) (lf 123157516910646)) (node (lf 127004935774343) (lf 1695823) (lf 8188182590) (lf 127004935774343))) (node (node (lf 13356032135) (lf 1369121227842879504) (lf 16980386013) (lf 3211615)) (node (lf 10268876933) (lf 4228341811) (lf 9076843046387410583718) (lf 11275624488)) (node (lf 1335331) (lf 1026932878448541828) (lf 679987) (lf 1925315)) (node (lf 128104447402149) (lf 16040845519) (lf 3252619) (lf 128104447402149))) (node (node (lf 92919001391241) (lf 3959857203) (lf 123160269373646) (lf 3309935)) (node (lf 87421443301523) (lf 12685058221) (lf 876643) (lf 15436374118)) (node (lf 55528894275589) (lf 43985163288584) (lf 136356019617974) (lf 136354475212896)) (node (lf 483363) (lf 6107619411) (lf 3326241) (lf 483363))))) (node (node (node (node (lf 155655) (lf 1925293) (lf 1728659) (lf 3211559)) (node (lf 13758505101) (lf 12282405043) (lf 53332555735073) (lf 83572547584016)) (node (lf 100615985488019) (lf 2072765) (lf 2056427) (lf 16912449571)) (node (lf 125905692598437) (lf 745549) (lf 140754200363224) (lf 138553766936676))) (node (node (lf 4630585349) (lf 15906250925) (lf 16711884953) (lf 3244349)) (node (lf 936845489248256140) (lf 103915996881045) (lf 59930162520101) (lf 100065759117336)) (node (lf 118757524684948) (lf 12819341489) (lf 7449927727) (lf 12080300084)) (node (lf 56628540153895) (lf 6241787981) (lf 68727664771132) (lf 56628540153895))) (node (node (lf 2617434119) (lf 11879702695) (lf 1567305453124927564) (lf 3260747)) (node (lf 29138736029701) (lf 855784546461073558) (lf 61029808365607) (lf 1294403)) (node (lf 120958896783508) (lf 1630403) (lf 1153052362330144976) (lf 138550679928886)) (node (lf 8486285992611741450374) (lf 7449731143) (lf 17249050873) (lf 8486285992611741450374))) (node (node (lf 22541666164741) (lf 11879702673) (lf 1826911) (lf 3228003)) (node (lf 1237015) (lf 16845889723) (lf 128108608659625) (lf 548899)) (node (lf 1351843) (lf 5839052807) (lf 2023603) (lf 15033172054)) (node (lf 792726454291169416) (lf 6510223437) (lf 3350935) (lf 792726454291169416)))) (node (node (node (lf 1106053) (lf 1532067) (lf 118761350267028) (lf 3162411)) (node (lf 918828891648401540) (lf 12282388627) (lf 53332488618016) (lf 98965710602256)) (node (lf 1253401) (lf 16980091053) (lf 13429720636300764741676) (lf 11274838056)) (node (lf 99517413499013) (lf 12175328519692063703106) (lf 8389615675) (lf 16643981419))) (node (node (lf 10000343173) (lf 15906349229) (lf 6241869907) (lf 3309887)) (node (lf 1543675923) (lf 846776247694688404) (lf 55531914428452) (lf 123155503644696)) (node (lf 155037179789339) (lf 12752224432) (lf 16040714415) (lf 12080472116)) (node (lf 88858040197222780681601030) (lf 7315628109) (lf 1153060609606910140) (lf 88858040197222780681601030))) (node (node (lf 11208302727) (lf 11745419407) (lf 16980353243) (lf 3162451)) (node (lf 10268876947) (lf 1107989974220062870) (lf 60480052543526) (lf 15302115428)) (node (lf 855771350710796430) (lf 6778626117) (lf 1153052362061512880) (lf 15033983072)) (node (lf 216195324652584968) (lf 4058707078566841466894) (lf 17249018081) (lf 216195324652584968))) (node (node (lf 1677860873) (lf 11879686289) (lf 6510338135) (lf 3195245)) (node (lf 47830433718279) (lf 68723570810925) (lf 16712016101) (lf 704547)) (node (lf 1351717) (lf 98531217821735768159698950) (lf 1859795) (lf 1925206)) (node (lf 1044931881915957384) (lf 15101206735) (lf 3211543) (lf 1044931881915957384)))) (node (node (node (lf 1335431) (lf 3288703013) (lf 52232641470487) (lf 3309867)) (node (lf 113810124972175) (lf 33538661834773) (lf 1153045214564909264) (lf 123154966773776)) (node (lf 18143619751945) (lf 1432179320012849198) (lf 15906676909) (lf 126455112319016)) (node (lf 6641602578041397330052) (lf 1925325) (lf 16980598971) (lf 138555109113976))) (node (node (lf 13221601413) (lf 4228259887) (lf 6376087579) (lf 3227973)) (node (lf 3025491222364862709779) (lf 30239992635415) (lf 130307497435301) (lf 15771828248)) (node (lf 12550627475) (lf 17181425840) (lf 16040960209) (lf 12214362166)) (node (lf 127005338443943) (lf 15906480325) (lf 8255168575) (lf 127005338443943))) (node (node (lf 13355835527) (lf 8781505959783715618958) (lf 16980386013) (lf 3178845)) (node (lf 12147957909) (lf 4094124083) (lf 9076870068535266394310) (lf 16644292728)) (node (lf 53328528744465) (lf 15369609413) (lf 1007667) (lf 876611)) (node (lf 26391030824968) (lf 14966972615) (lf 3187075) (lf 26391030824968))) (node (node (lf 92919001325703) (lf 1450129) (lf 12913153249393756520526) (lf 3244399)) (node (lf 10256632912558071889926) (lf 1548475) (lf 1925227) (lf 15301640227)) (node (lf 55528894308389) (lf 4765294601) (lf 16712130791) (lf 126458870415456)) (node (lf 483373) (lf 15101206673) (lf 3244315) (lf 483373)))) (node (node (node (lf 873787397950718084) (lf 7315234853) (lf 47834259308566) (lf 3309873)) (node (lf 927837190414786694) (lf 32988906012692) (lf 106993846205060452603936802) (lf 10200834072)) (node (lf 17593863929864) (lf 12819292319) (lf 139104127590573) (lf 138549740404776)) (node (lf 30239724216359) (lf 1925339) (lf 68727732019293) (lf 30239724216359))) (node (node (lf 1105927) (lf 7449468967) (lf 9224371956933029675162) (lf 3227975)) (node (lf 12013723795) (lf 30239925518358) (lf 1062975421309026468) (lf 1335454)) (node (lf 12684845197) (lf 581699) (lf 15906709681) (lf 126456051843126)) (node (lf 100617059360903) (lf 5436465223) (lf 8188051518) (lf 100617059360903))) (node (node (lf 1122313) (lf 11879702697) (lf 16980353229) (lf 3293535)) (node (lf 12147957909) (lf 4501284810151336230938) (lf 9076870068535266164902) (lf 12080021539)) (node (lf 303139) (lf 1630279) (lf 67076786634802) (lf 16643981379)) (node (lf 97318121824393) (lf 14966972559) (lf 3260675) (lf 97318121824393))) (node (node (lf 684626317392527492) (lf 3557187603) (lf 1843297) (lf 3342703)) (node (lf 100615582834835) (lf 1548469) (lf 1007723) (lf 1925155)) (node (lf 88253503491431971867082756) (lf 4698177544) (lf 2039929) (lf 138553498501216)) (node (lf 876603) (lf 5839151123) (lf 3178789) (lf 876603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ca3ccc3650835 0x159c167479b88c6 0xa1c16542c7858e 0x1e762c585be859f) (w 0x1e7e114822b0285 0x23a3d0c5550b7d 0xbfc15547a38772 0x1e9e1b284208f4b)) (q (w 0x80418a819f0575 0x17742ff86130302 0x342ea85db0bae 0x159c2b884d88f53) (w 0x144c01d835c8f57 0x16542d6840b081a 0x155c15e47ad880a 0x11ec23c83a08f5f))) (q (q (w 0x1ece2ae841c8f63 0x7a3dac27b0579 0x1caa3dbc0fd0202 0x84a3dcc7350a26) (w 0x133218dc31b0642 0x1a1432147bb893a 0x1efe2c585ba8f7b 0x16ea3e0c0230541)) (q (w 0x1f1620d87c38aaa 0x84a3e3c58b0b79 0x59c0c2818b0f06 0x17d634285f48f93) (w 0xaaa07bc5ef01ed 0x35c09147cb8ace 0x1f3e13482128f9b 0xaea3e8c27b0541)))) (q (q (q (w 0xce211ec241047a 0x144c2da424184e6 0x178e2f185f28fa7 0xe3c30b86610c91) (w 0xf343e245f38402 0xc042d843c98792 0x8042f38618879b 0x1f1606c81248c33)) (q (w 0x12ba3eac28f0595 0x165c10947d78ab6 0x1f6e231840c8fb3 0x7a3eec2230425) (w 0x16d23b0c7050ec2 0xb1a3efc4650a32 0x14242da47e1836a 0x1f962c885be8fc7))) (q (q (w 0xb323f3c5570b7d 0x185c10047e984f2 0x10ec1da83a08c2f 0x10ee24b849907ae) (w 0x7a3f5c7a10839 0x1b2a364c6bf0d92 0x1ede378874b0f6e 0x169a3f6c3070671)) (q (w 0x162c2d247ef8b16 0xf5c21e847c8fe3 0x106a21ec155029e 0x1ef433a47f388de) (w 0x1fde29487f5871e 0x176a3fcc0710d0d 0x1fee00686130d02 0x12b23fec27b0539))))) (q (q (q (q (w 0xbac2d247ff8aa6 0x200e09a843e9003 0xaea402c55b0575 0xc3c109480784f6) (w 0x5dc25742fb85f6 0x17962f385e4861f 0xaac19182290425 0x179e14382cf055a)) (q (w 0x432404c31f0d39 0x16242df40bd817a 0x5dc0e8480b8622 0x203e1468212901b) (w 0x12c2408c58b0b45 0x15dc2c0481382ee 0x205e18c8332902b 0x108240cc2eb0669))) (q (q (w 0x2076237881b81e2 0xc6a40fc0730701 0x208619c83370606 0x32411c5090b45) (w 0x14822edc5dd0bb6 0x14862a4854f0766 0x4722eec3e30a9d 0x11bc365482580da)) (q (w 0x20a6039837e904f 0x168a415c5090a95 0x203c165482d875a 0xaa2407c1690382) (w 0xa1c398482f850e 0x20ce18885bc9063 0x12f23fdc7fb0401 0x184c1004835869a)))) (q (q (q (w 0x1916322838e8c27 0xbd618482f50425 0x20de1e6856d055d 0x160241cc0390555) (w 0x1a322e3c5770b8e 0x147c25d483b80de 0x175c2ea800c907b 0x175e03981d28bab)) (q (w 0x47a41fc31f065d 0xbac197484180e6 0x2116078841e9087 0x472423c0e70841) (w 0x18b418b484981da 0x213614682e89097 0xdca427c46f0915 0x9ec15f4373868e))) (q (q (w 0x214e220840c90a3 0x2156208834d06f9 0x215e20f855d057d 0x107a42cc35b0979) (w 0xbfc197485b8aba 0x217e039811c90bb 0x47a430c0f110ad 0x5dc0e94863818e)) (q (w 0x219e188832e90cb 0x4c40a3486985d6 0x21b62ab85a690d7 0x4541c0486f853e) (w 0x11bc24448718842 0x211e1af884690e7 0x1042137c26f014d 0x1cc43248758186)))))) (q (q (q (q (q (w 0x21e6237871290ef 0x302427c443109d 0xa3c43dc0d30262 0x2f40aa487d880e) (w 0x17442c040bd82a6 0x16a62c585a882a7 0x161243fc0e70245 0x4d40a34585884e)) (q (w 0x220e02f81229103 0x1ef432e488581ce 0x93c04f465d871e 0xbdc18182128f7b) (w 0x221e1a6841285ef 0xa84444c55b0959 0x6c00b810a9117 0x107c2ac84cc911b))) (q (q (w 0x22462118582911f 0x42e008800f0215 0x20e61438839105d 0x12ac449c5530b45) (w 0xc043ca82f4912b 0x226624e84ce912f 0x81414481990551 0x149429385f2840b)) (q (w 0x22762ac84d09137 0x36c09580310559 0xce418e82f6913f 0xbdc40b48a1866e) (w 0x228413682650426 0x1cc43d886c2902f 0x9b418d47b18e4a 0x124a450c3330672)))) (q (q (q (w 0xd7c27048a3889a 0x49a453c523114b 0xc6a454c129005e 0x22ae199833904d6) (w 0xc6418e826d0425 0xb22456c3330672 0x227420f48af8382 0x22ce18c82129163)) (q (w 0xac245ac13305d1 0x51a45bc02f0062 0xd9420f48b98266 0x1f7612487dc9177) (w 0x3245ec34d0705 0x1c41c145e58bca 0x230613282f4917f 0xbd2461c1030da9))) (q (q (w 0x231619c8337063a 0xab2463c36509a5 0x93416648c9832a 0x22ba126c287059e) (w 0xd40a548af8af6 0x233624e84d09197 0xd941bf48cf86ca 0x234e18d833691a3)) (q (w 0x4ac46ac033081d 0xb1a46bc56501ba 0x40c09348d9863e 0x231446088ac91b7) (w 0xbf413683389183 0xd4115819885fb 0x1e8e01b87a2918b 0x23123dec0550f79))))) (q (q (q (q (w 0x5ac14948c582ce 0x166e283859a8527 0xd72299c5030a65 0x5a40e2435d868a) (w 0x7260b481c8838b 0x6620e3c169038d 0x59c0cb419982ce 0x66e0b3819a832f)) (q (w 0x1e923eec1670fb9 0x13e428848dd81ae 0x143e27c850e8a23 0x6ca0d7c161035d) (w 0x5840d841b382c2 0xa160b182848363 0xd52201c3410805 0xcfc1b74355867a))) (q (q (w 0x5fe0af817e86df 0x127a294c4fb0a51 0x57c0c0449f89fa 0x60e0af81828303) (w 0x203a21dc3450875 0x83c102480f8af6 0x1eb61ce87ac840b 0x226a1e4c4750791)) (q (w 0x9342f3489b89f6 0x179e0af87a8849b 0x322f0c5e10019 0x177c00645d98bb2) (w 0x177e3078200801b 0x802307c6110401 0x188c14242018c2a 0x1846320838e850b)))) (q (q (q (w 0xe3a30ac643071d 0x19241c746238c8e 0xe3e325838e8c83 0x100a321c6510805) (w 0x195420146478ca6 0x100e32784028c93 0x127a325c667093d 0x199424f464f8cd6)) (q (w 0x194e334849e8ca3 0x18aa24fc663093d 0x1a0c2ef462b8d06 0x184634186108bbf) (w 0x127a201c6830805 0x1a14300449f8d06 0x1956342866e8c03 0x183a2ecc6850bb1))) (q (q (w 0x1a1430a460f8d0a 0x194634286508c2b 0x180a2f5c6810bd5 0x1a0430446038d02) (w 0x18de34086368c13 0x190a31fc6810c7d 0x1a0432546438d02 0x198e33d86788c97)) (q (w 0x802006c67b0019 0x19ec31142018cf6 0x17ee33085fa8c47 0x196231cc6610c71) (w 0x198432f46598cc2 0x178633085e08cbf 0x18c2320c6610c81 0x18cc30646318c66))))))) (q (q (q (q (q (q (w 0x17f631985fc8c1b 0x7a310c6330c41 0xe6400f46338eba 0xd261a4801e8733) (w 0x7a1a2c345003d 0x1d6c00f46618dd2 0xcee19d801e8ccb 0x7a1a3c347003d)) (q (w 0xe4c00f434b8696 0xe761ce801e8727 0x7a333c711003d 0x1d9400f46698ea2) (w 0x19be3a5801e8cd7 0x7a33cc739003d 0x1aac00f467b8eaa 0x1a0e3a7801e8d03))) (q (q (w 0x7a342c725003d 0x741d0401f8d26 0x1a4e37683a0803b 0xe8200ac0150741) (w 0x1c0c34940198032 0x18ce38186328743 0x1992330c15d0cc1 0x1bac19d46658e02)) (q (w 0xd2e0b6834a8677 0x194a327c1650c9d 0x59424f465382ca 0x19460b28650893f) (w 0x199a325c1650c95 0x1be433446678dba 0x19ae384866a8cd3 0x19e2337c6f10cdd)))) (q (q (q (w 0x1bf433d46798dca 0x1a0635086808cf7 0x1a12341c6f50d05 0x1a2c00f46858dc2) (w 0x1a2e40782c6803f 0x222a349c3950f59 0x1f5c14e46ab82ee 0x9f43fd46e982ee)) (q (w 0xa7c0ba86ed84fe 0x743b047038546 0x1c463c880150032 0x1c9608280ff0689) (w 0x137239cc8890539 0x1d3e0dd874b8af6 0x17ca3a8c27b053d 0x12bc27c821b075a))) (q (q (w 0xd943964755895a 0xffc1b385da8eb7 0xd123aec41d0842 0x6ec26c4765880e) (w 0x1ea60bb829c8f23 0xccc131826b1165 0xc7419b47ad8672 0x1eb417d8263101f)) (q (w 0x222e1a684109113 0xaa2459c2790579 0x81610282890072 0x237e15888c50295) (w 0x12ba449c8930959 0x89c3ec48e182de 0x1fea113c5b50b62 0xaaa3ecc1a30352))))) (q (q (q (q (w 0x84a102c289040a 0x176a135c26b04c6 0x11ac3f248e381d2 0x10e62c884388fcb) (w 0x22d244cc1a71131 0x9ac45ac5970512 0x57c0e848e5866a 0x342f848e782c2)) (q (w 0x22cc15745f181f6 0x1792459c0c30222 0xaf2474c06700c2 0x18642f2828101d2) (w 0x5e40b981a5033e 0xaf2475c1d703aa 0x23be07488ed8506 0x23a647788e911d5))) (q (q (w 0x1b2a475c31f0595 0xaf2478c32f063e 0x165c2d848f38aba 0x23de00685ec91eb) (w 0x66247cc0cb01da 0x195c22442238446 0x134247dc42d0c22 0x1cc0eb48fd834e)) (q (w 0x2406072840c91ff 0xafa481c5570575 0x3b44714905834a 0x241e065811a91c7) (w 0x13e427f85a50f25 0x242e31282f09213 0xdc1ae490d8bbe 0x3940a584110772)))) (q (q (q (w 0x244627f85a2921f 0x169a489c2810abd 0xbfc46f49158b1e 0x246622080e5122f) (w 0x246e11b82390b79 0x187248ec5230a99 0xea412e85110caa 0x19b428846558436)) (q (w 0xe02288c4f90c22 0x240c48d491f86be 0xdba481c237046a 0x1d540e9849d0096) (w 0x240c12e81f7042e 0x11ac30a861d0c7a 0x177c30d463d878a 0xac258475584ba))) (q (q (w 0x248e308864c9243 0x249614083130575 0x972493c2870555 0xd4c10b85d50c36) (w 0x186e25584ad067a 0x18f42f283531051 0x186c27e8343071e 0x47c08e80af01da)) (q (w 0x195423583c100e6 0x20a230dc3e71206 0x12b231ec33f067a 0xfac30d465589fa) (w 0x974310838e8c37 0x246c10c84f90a16 0x1fbc23584710b46 0xb5c2af49038b16)))))) (q (q (q (q (q (w 0x1b9c3ab83430eaa 0x240c48d82190682 0xaea373c58b0fde 0x13e44884757846e) (w 0x5840af81d29223 0x123c1f586e69253 0x142c1d288948dcf 0x187e31c861e912b)) (q (w 0x1342065c8f70195 0x127425648f78092 0xf141e584cc9257 0x23de02388f6925b) (w 0x2482497c02b095d 0xebc258492182f2 0xc5c2de49318756 0x13fc27d85ba9267))) (q (q (w 0x24de0398928926b 0xac249cc5930b7d 0xebc255493b85fe 0x47c07488f8927b) (w 0x127447b48f9823a 0x12341e185ba927f 0x13e432a494188e2 0x143410c85a48cab)) (q (w 0x167c253855e9287 0x167e1f28380894f 0xd124a2c0af0195 0xfac1c14947807a) (w 0x14343ff89429293 0x250e01481d28fff 0x19a24a5c3e7071d 0x253600a801d0032)))) (q (q (q (w 0x253e0bc806703ad 0x25124a8c1cd057d 0x75408e811f008e 0x1c2444b494591ce) (w 0x119c3ce48978602 0x2556072841092a7 0x251a4abc3110b7d 0x19dc294494782ce)) (q (w 0x13e427e84aa92b3 0x25762c985bc92b7 0x143a419c5231065 0x14a24afc6410ce2) (w 0x70426c49618cfe 0x6433749638a5a 0x25963b7801d002a 0x246246fc0e511bd))) (q (q (w 0x39449349198396 0xbc24b4c2eb12cf 0x1cea178c8e90626 0xe3c31482f112d2) (w 0x1b9c44a850d0c82 0x123c3f785a308d6 0x162c4a089190916 0x1db43a486ef052a)) (q (w 0xc7419846e78ed2 0x47c49088f891d3 0x994474873b00e6 0x142428d85970426) (w 0xa5422085b50b62 0x1d2437786f10ede 0x23e62e583010ed2 0x1cea48cc31f0661))))) (q (q (q (q (w 0x1bbc12c89190c36 0x1b2c24785cb0602 0x1da43b988f90916 0x1354466876a8c37) (w 0x153c1f0819d06be 0xc6c297809b04ae 0x165c2ca89650426 0x16d42d885190a36)) (q (w 0x118c2e586f10ede 0xf8c24584670602 0x25121f0c6cb091e 0xf8413b869500da) (w 0x186c4a78749052a 0x1da4373877311f2 0x135622088de87c3 0x19041c7862905e1))) (q (q (w 0x1fbc238846b1206 0x162c2d1850d0a16 0xc4c18a890c85e3 0x168c28682f10f3a) (w 0xa542c584d50fde 0x1db43a486ef0396 0x9dc17f88f10e76 0xbc63b481570d2a)) (q (w 0x25942de83f11239 0x16bc23284530b12 0xc4418d851b0b6a 0xbc43b985cb11ca) (w 0x1b2c34a82ff04ee 0x1dbc37883e102ae 0xf861a9837e85e3 0xcd2229c2ff12cd)))) (q (q (q (w 0x142448e446584ca 0xb042dc889889ab 0x1b9e13b83348c37 0x29a46fc5230b75) (w 0xed41ae40838106 0x16ba472c40d081e 0x20e40cc48f18b2e 0x541ae4839905e)) (q (w 0x11c4235864091f3 0x11c423586449207 0x9b41328212921b 0x24761f5848c9233) (w 0x25160b581670551 0x25124b3c2770671 0x9440e2496985fe 0x52a4b5c4dd09ae))) (q (q (w 0x254053496d810e 0x1bc4a4426784ce 0xd3c28584aa9293 0x25c61db835c92df) (w 0x19c2496c92d0919 0x6b415f49738c72 0x184c2f088e312eb 0xefc26649778c2e)) (q (w 0x24b649689798786 0x166a0bfc21f02fd 0x19b428742e785ce 0x55c48e497b8bbe) (w 0x25fe2e485ac92fb 0x203a4c0c5130b59 0x22b417c82fb1232 0x2540a748ad8b96)))))))) (q (q (q (q (q (q (q (w 0x26161b184cc9307 0x261e01e84b50331 0x2626093804d0255 0x6744c5c89d0f31) (w 0x1e9c18880e7058e 0x263e1b2879d131b 0x264628b81910975 0x48a4c9c4a10975)) (q (w 0x16024cac0d500f2 0x1792272c57709ca 0xe3c3ae80eb01de 0xf241e749978c8a) (w 0xf3e135832e8793 0x16d24ccc31f0d81 0x5340a2499b88ae 0x5840b182ba829b))) (q (q (w 0xd0419f8844933b 0xccc17287dc933f 0xec20649a18672 0xa2c4a3403b8816) (w 0x268e20882b10556 0x269619e833f06fd 0x1d224d3c7f30e91 0xfdc24a49a9933e)) (q (w 0xd0419f87f29357 0x26be02f837e935b 0x26c61a0833f083d 0x26be19e833f135d) (w 0xc3a4d9c1d909b1 0x1d3219ec343067a 0xd0419f8425134e 0x26d618385b4934f)))) (q (q (q (w 0x10424dbc2730fd9 0x26a435449b9896e 0x26ee03e81229353 0x26f620683b5081d) (w 0xcda4dfc26b0669 0x9ec2af49c18622 0x17c13a81ea9387 0x144c28c835c938b)) (q (w 0x1d4e2688752938f 0x270e1a183411385 0x1d224e4c31b065d 0x26c43a449cb935a) (w 0x26bc3e249cd81ce 0x273421287c4939f 0x272c3a689a9135e 0x9cc2a847378e6e))) (q (q (w 0x26a62e984988f8b 0x10fa478c51311e1 0x26b43a6443f889a 0xfd404380aa889b) (w 0x26be1ea8548935b 0x1522313c5eb0c4d 0x72c27a49cb8a5e 0x274608186c6939b)) (q (w 0x102a2c1c4270b05 0x6ec16649d388ae 0x275e06f82ac93ab 0x1cdc4e889a7139d) (w 0x6740dd8752934f 0x1d4e39b8343067e 0x18f64d3863d0d51 0x39c163831f0d8d))))) (q (q (q (q (w 0xd0419f841f0ea6 0x18f438787490e6e 0x1b1e3d982be8683 0x1d260c582890551) (w 0x15223a9c25f0f9d 0x16d417d852d04c2 0x1f3e2bd82c884c3 0xe3a4e7c37309b5)) (q (w 0x17ca4e8c3af085a 0x65a4ecc313062a 0x12e411489db807a 0x16b42b484bb13bb) (w 0x170e2e185130fa6 0x1334268823f035d 0x2786250874e93bf 0x278e1c081150919))) (q (q (w 0x16d24f2c0e50559 0x1a024f3c3070b96 0x1adc00a8019003a 0x27ae3d982bc93d3) (w 0x17944e849ed81e2 0x169c14f85a50052 0x40c04e49d1853a 0x14e3de82c700a6)) (q (w 0x49204ec6ed053d 0x18644b046ed8202 0x16ec18a83130786 0xbbc2d349ef8b7e) (w 0x278627389e093e3 0xebc253821f12f5 0x6024bdc5a70b4a 0x178430180f5120a)))) (q (q (q (w 0x16aa4f9c6170c26 0x16ae177829d043e 0x3d415f804b083d 0x27de145866093eb) (w 0x1af20e7c1cf0db5 0x42435e49f9864a 0x38433049fb8cc2 0x1bfc0ae82f481c3)) (q (w 0x27fe18f86bc93fb 0x5940b0836509a1 0x280e14388dc9403 0x1fba4c7c46f131d) (w 0xbac2088a058882 0x1bba503c0df0556 0x13ac504c6fb1402 0x280c34f89370db6))) (q (q (w 0x283608186bc9417 0xb340dc80d101c1 0xbc0f640d1850e 0xb0c017c9fb0312) (w 0x382161c0b91416 0x2e416182c900b2 0xba068c28701a2 0x34450580b9058a)) (q (w 0xa1c4fe82a8805f 0xb1c12481e881c3 0xbc50580e1036a 0x6d44fc82c681c3) (w 0x6e405d86608587 0x1af419182c705d2 0xa9c0c282c30426 0x158401780e10072)))))) (q (q (q (q (q (w 0xa1c37f815d01a2 0x41c0848660805f 0x27f40da8325058e 0xa1c15582ad0312) (w 0x12b2017c6bd005e 0x110441140bb8a12 0x3864ff82ce81a3 0x2822153ca010df5)) (q (w 0x38650680e10af6 0x1a7a161c7c30839 0xbc36d80e1126e 0x386036811e805f) (w 0xb160b18161057d 0x5400c801d0cc1 0x208e07882c48f87 0x12224fcc3ad06f5))) (q (q (w 0x188c32349fb8882 0xcbc45a875293fb 0x22d618086ff02ba 0x1b6c4738259065d) (w 0x267418886bd116a 0x22d601786e30602 0x239e2c5846f0b75 0x48c03d80770cc1)) (q (w 0xafc442892893ff 0xbc371816302c2 0x1d24109492981ae 0x145c0f481b705ea) (w 0x12ec37f815d04e6 0x1d2627384a10316 0xbd415488b713ed 0x7a40f881bd036e)))) (q (q (q (w 0x1b8a0dec6ff02ba 0x27de01788b79046 0x27fc1528407140d 0xd3419780df037a) (w 0x39c4ce84af0622 0x1bdc4fb82c50d3e 0x57c13984eb0e92 0x1c1c01786e302ca)) (q (w 0x1a7a017c6ef116a 0x1b6c37789f71252 0xf444e7402f805e 0xd9437741bd89b6) (w 0x58401786fb09a2 0xf641b9402f82ca 0x1dc09142a589b2 0xa3c3304749820a))) (q (q (w 0x1d2409182cd00f6 0x73a330c57b0376 0xc44197825904e6 0x39c091805f133a) (w 0x73e0af8161058a 0x198402f81d30db5 0x28340af81610246 0x73c3718a010df6)) (q (w 0x57c06c829d05d6 0x5860b1802f0dbe 0x174437f815d102d 0x118422887c2839f) (w 0xcac16342c58dfe 0x16c0f681ef1342 0xdfc1b9805f028e 0x13641af834d07b2))))) (q (q (q (q (w 0x6ec25089e10822 0x1986152874e83db 0x7b437b888b095d 0x7b60b2815f0dfe) (w 0x1bdc257834d081d 0x136237bc16502be 0x1bdc25089e107b2 0x7b422c82c50852)) (q (w 0x1b6c37d81bb09d6 0x157c1fd89371402 0xa7417580c302ca 0x57c0b181cf0542) (w 0xbc36f81610d3e 0x73c2bd82a6839f 0x162c0b0869f116e 0x15dc274815282c3))) (q (q (w 0x7b617587e2839f 0x1b7c0af81630541 0x118c2d842a7805e 0x11bc1b2881a858b) (w 0x1b6e2b584108d3f 0x32237bc0c3110d 0x2c00282f30c4e 0xa840b081fd03ea)) (q (w 0x1b7c0af8163053a 0xf4c24c4005805e 0xff42c8855e8017 0x11220b2c16502c6) (w 0x26fc3d143d3874e 0x15ac118831f0822 0x16c42da81330dc6 0xc1c0a581471046)))) (q (q (q (w 0x1bfc0ae82a70186 0x1c1c22b85cd000a 0x1e820aec6bd02c2 0x189420e862b062e) (w 0xa7424582f30222 0x1bcc23782a71046 0x7d40af816302ba 0x1b7c0b081fd03f2)) (q (w 0x1faa224c005005e 0xf4c2468111062e 0x1894314862b0cb2 0x7f40fc81f505e6) (w 0x208c14e846f02c2 0x57c0b182a702ca 0x1124002802f0dbe 0x140ae86f2800b))) (q (q (w 0x108445382c2800b 0xb1c16480e70ae2 0x1bba017c46f0af6 0xfcc2a84005800a) (w 0xc1c3ef415d8a32 0x5864d386a882bf 0x192a0b1c3430ca5 0xd0c32741658686)) (q (w 0x7e61a1849e83eb 0x57a0fec3430ca1 0x267c0b0415f8b96 0xf4e2278692854f) (w 0x1ffa224c5cd1111 0x13ac130449f842e 0x136c2b184de84c3 0x137e27785c289b7))))))) (q (q (q (q (q (q (w 0x1f422e1c3a71129 0x1274187462782ee 0xbb41778754861f 0x15ac4dc4629800a) (w 0x118c2d885b5106e 0x25c2325c0e5061a 0x16d42b58411007a 0x39418683cd106e)) (q (w 0x1cc3fc464f88c6 0x2bc47b87fa8ca3 0xa8414e823705aa 0x9ec40382bf03a2) (w 0xa72329c005034e 0x9ec32981d10432 0x1cdc13d87c1034e 0x74c44c84fb0566))) (q (q (w 0x157a329c49d034e 0xad42f2869383ea 0x1e741b3836501e6 0xacc39b841b083a) (w 0x5f415042b5800a 0x6a403081d28d53 0x1af62bc858080c3 0x177236fc1a7057d)) (q (w 0x1cc08d45dd8a46 0x107a377c0f10dc7 0x1bce1b283ff01d6 0xaf40d582d512ed) (w 0xaea37dc005057e 0x133a37fc2d505ae 0x8de11c8237100a 0xf425ac4b506b9)))) (q (q (q (w 0x1c1e1b284cc807b 0xfec4454749893a 0x46a3e0c41b06f6 0x1e0c4a647c381e2) (w 0x146c18585b48fc7 0x1fae075841c8617 0x1fe60798283057d 0xfb20c1c2170305)) (q (w 0x3c4363425b84b6 0x1ffe212812a8ff7 0xcba402c46f0ee1 0x162c237881b92ae) (w 0x9042e587951047 0x20de13982ff0ede 0x209c2e5879d0db1 0x2724139832f0622))) (q (q (w 0xac40c28273106e 0x90417f894501be 0x2724366483785fe 0xac414481850ea6) (w 0x1bd43bd80df0556 0x1a0a41bc2ff106e 0x2392443c10101fa 0xac1c148898ae6)) (q (w 0xd844cb80690236 0x225600280f10842 0x6400a801d003d 0x2c24948998d32) (w 0x229e22e85b28017 0x22d61f9845b0929 0x22de21784350911 0x16ea323c4350c8d))))) (q (q (q (q (w 0x16f2494c59108e6 0x11d42f947af8f5e 0x104249bc00508e6 0xe9c24549458ade) (w 0x1444d494d891a 0x1c0e00287029137 0x17523ecc0050fb1 0x1400645d5800a)) (q (w 0x176600285d8801b 0x176a2f2c0050bc9 0x142f045db800a 0x185e00286168bc3) (w 0x184a30cc0050c31 0x142ef4613800a 0x183e002860e8bbf 0x1d72100c0050401))) (q (q (w 0x142f8475d800a 0x17ce00285f28be3 0x32a3aac0050ea9 0x1447140cb800a) (w 0x25de002897691c7 0x27ba4cbc005132d 0x144ec499d800a 0x276002809c933f)) (q (w 0x25ea4d0c00513a1 0x144f9497b800a 0x269e1f285f2800b 0x6c24dcc0e70839) (w 0x185a4dfc5e10c16 0x176c33b49cf8bc2 0x1fcc1e383670a52 0x18240d749d18f32)))) (q (q (q (w 0x11bc2e041af8c26 0x5400c868293b3 0xe3a4f0c77b003a 0xd841bd49ef8bca) (w 0xc5440349f387ca 0x5dc15049f78356 0x7bc01881e893ff 0x8c4117814a9403)) (q (w 0x184432b8446940f 0x106a219c4331413 0x3da505c47506c2 0x5ec14e40f78bb2) (w 0x283e11c8528941b 0xba24eac57b13a9 0xac2174c5690ae2 0x1382508c32701ca))) (q (q (w 0x3c0e28a1386e6 0x83428182070332 0x28441cd85770a0a 0x160427284ed1072) (w 0x15dc193832b040e 0x20e607882bc8333 0xc7c36a4a1184f6 0x75a50bc743142b)) (q (w 0x286e0398a1982ee 0x27a43f184ed0e36 0x9642c184e5102a 0xcac1cf839b072e) (w 0x6660cc87310aee 0x16ba272c1bb09c1 0x1e72276c5010a0e 0x205618885af88de)))))) (q (q (q (q (q (w 0xfac50ec2770d31 0x278440a8964943f 0x1e541cf83970736 0x2056195832709da) (w 0xc444a984590925 0x2886028837292a7 0x13b43ca89531029 0x1e4240ac32b064e)) (q (w 0x138c26c47918af6 0x5dc0ce857b0f06 0x28440eb81d50e86 0x140c212876f13d2) (w 0x14141cf839b072e 0x138c50c87e292a7 0x1c44a983f90a8e 0x9cc38d82771132))) (q (q (w 0xe5c2818259102a 0xc44280839f0736 0x20e43a1432b8656 0x2056154882f04f2) (w 0x136c03981e50e35 0x2114061835f0236 0x9e42ae819d0556 0x140c07882bd0582)) (q (w 0x10242ba4815902a 0x141c14389270af6 0x20544f444098a0a 0xe6c1cb84250ede) (w 0xc442148815873e 0xcac39884090e86 0xaf20ccc199064e 0x5bc13c81d7110a)))) (q (q (q (w 0x20dc15882ab0e36 0x205412c819901be 0x1cc420487430622 0x26ca0ccc3270656) (w 0x796282850303ca 0x17626c805d09ad 0x103c4a381e5130e 0xaac2b385730516)) (q (w 0x141428182070562 0x1414281805c83cb 0x66407281e480bb 0x6661958731064e) (w 0x1d0c0f2c1a7119d 0x1f8c0c4871b124e 0xe6c1cb839f032a 0xe5c4b280db0562))) (q (q (w 0xaea195c39f0736 0x69c15d4409898e 0x109441b871b102b 0xaac49382790e86) (w 0x1e24193831101ae 0x2fc31949538332 0x35c4c481270556 0x1e2419389530656)) (q (w 0x9ec40a40bf8332 0xcae0bb87e2864f 0x20561888327142d 0x4aa4a9c4ed0f29) (w 0x18ca05cc1290172 0x1e224c3c0ff020a 0x9cc398871b102a 0x287205fc0bf0332))))) (q (q (q (q (w 0x69c0ea881580da 0x27a412c831f0e86 0xe5c1cd839f017e 0x1c6c36a81990f12) (w 0x69c0ea40bf84e6 0xdfc1b289648333 0x75c0b784bf069a 0x14041cf839b072e)) (q (w 0x1c6c12c80710a0a 0xe7c1cd82771132 0xc1c27649b3872e 0x26ce4d98782942f) (w 0x1c6a511c1a70ff5 0xe7c4b24a2580e6 0x266a513c3970736 0x159c46e4a298a02))) (q (q (w 0x79450187429457 0x280e513871b1366 0x1c6c12c881503ad 0xa1c0b789e4902b) (w 0xe7c50189e9102a 0x186a40ac3970736 0x1d0c0d38a2301e2 0xe5c50189e9102a)) (q (w 0x289c38d839f0736 0x230c35b461b9366 0x75c0ce82c7144a 0x5dc05f825903a2) (w 0x186c398871b1366 0x1ffe06e87fe902b 0x20543a181a703a1 0x96430d873102ee)))) (q (q (q (w 0x1d4230dc71b1366 0x9cc30d481585da 0x186c27487888c37 0x5dc41887ce9367) (w 0x20c60ea81d7033a 0x26cc26b805d06e5 0x15dc282839b0a06 0x2f202ec61b0f12)) (q (w 0x8340e28271013e 0x55205ec0bf0736 0x2f44d9c05500b2 0x136a05ec4670daa) (w 0x11bc3fd49e586be 0x140c26d819d0ede 0x1bc13886989407 0x9c640f83810e36))) (q (q (w 0x21143e183ff0195 0x151a511c76f02ee 0x140c280827107c6 0x2f43634a2586be) (w 0x15ec3a1876f01e2 0x289426d84d7033a 0x2fc30d87890a0a 0xe6c1cf89e90a06)) (q (w 0x119c4d940bd872e 0x78436381c50daa 0x3c405f820d033a 0x159c15649b38e86) (w 0x6c403988bc944b 0xe3c305841107d2 0xc542f285e108b2 0x13dc50880c5018e))))))))) (q (q (q (q (q (q (q (q (w 0x1f0a45ec0c30eb2 0x12d245ec8bd00de 0x32c2088a250042 0x30c45e84590e62) (w 0x1d641cb806f0f86 0x1b1c02585650c36 0xd8420e83ff07fa 0x32e50e80f10842)) (q (w 0x119c22c85450929 0x14144d984e10196 0x140c30d87890e86 0xe6c1cf89e9017a) (w 0xe6c1cf8965072e 0x17602e8429072e 0x7540eb81a51445 0x1c6c3f1806f129e))) (q (q (w 0x9dc13984e31132 0xe7c1cd839704b2 0xd7c30d87890eb2 0x27a405e874300ba) (w 0x1761cb839b073e 0x110422b88110f29 0x119c20d876e8197 0x32c205849107f6)) (q (w 0x20a40eb834d0952 0x226438d87e300de 0xf8c13b827309c6 0x186c3c4825904e2) (w 0xe6c1cf89e9017a 0x2582138c05d072e 0xb0c11084918c32 0x115c22087950fde)))) (q (q (q (w 0xc4c18a84990196 0x3c427b846713da 0x186c1b08545092e 0x2f413889650e86) (w 0xe5c1cd839f13d2 0x16b43ca405d80ba 0x122444a8441088a 0x1d6428084f7143e)) (q (w 0x11bc078841d07fa 0x1744f0876f0a0e 0xe6c1cf89e90e86 0x211c168405d872e) (w 0x9c62bd84e10197 0x138c3f186511061 0x2fc12c871b04ee 0xe6c1cf861b0f12))) (q (q (w 0x9cc02e80bd072e 0x1cc205ec54300bb 0x1eac15484bb0656 0x7540eb819d02de) (w 0x964139871b00e6 0xcb428285010a06 0xe6c1cf89e900ba 0x2f430d8789072e)) (q (w 0x2f60bb873080bb 0xcae28285010971 0x1e54106889709d9 0x1f8c0388a18865b) (w 0xe7c1cd839709c6 0x5dc25d8782896b 0x96403881d702de 0x1c6c13b88990a02))))) (q (q (q (q (w 0xe6c1cf850504e6 0x276c25c44ed872e 0xffc2af45438976 0x1946059855e8a8b) (w 0x96413b84b51131 0x1e241cf839b072e 0x12d638d84ed0c36 0x13b631989870fa9)) (q (w 0x12d23eac0f30839 0x230c16744b584e6 0x186c3c480bf0af6 0x2fe25a873100ba) (w 0x1cc2167c39b06e5 0x1743e6c4b50f9a 0xb3e167805b00a2 0x71402c804f0f99))) (q (q (w 0x28ac27084d703c2 0x140c25a80bf0e62 0x1e2402e8505041a 0x15d202cc2cf0c36) (w 0x176282850707f6 0x12ea05fc4590929 0x84410687830f92 0x1e420e2c5050a02)) (q (w 0xaea0f0c5050a06 0x23cc42242118fce 0x15ec27242cf81e2 0xb1a25ac5050a06) (w 0x88425644e58206 0x1e843cc461b843a 0x9f413f87d88f23 0x1f361b2898a8f93)))) (q (q (q (w 0x1f8e1b680f51161 0x1e623f3c6030c25 0x77c0e3483188ce 0x186433f41df809e) (w 0x211e0bb892a908b 0x152244bc4270b0d 0x1744280850300b2 0x182e2f0860a9133)) (q (w 0x110c44d48b193be 0x230e2748898917b 0xd9438d83e3103d 0x140428184f30a9a) (w 0x1adc3b7889900b2 0x174446187890b06 0x253e02c83369187 0x1c6a4b0c1a70f99))) (q (q (w 0x2264279836511fa 0x1e243a1876f093a 0x15de46185770af2 0x230e02c82ff0671) (w 0x261e3a18a15129d 0x22642bb84ef0f05 0x22660d388c68aef 0x231e3cc85590e0d)) (q (w 0x22524c5c0d9024d 0xbc423784890886 0xd3c3ac84f7065a 0x22563c180730706) (w 0x67c175862912a5 0x9ec432829d03ae 0x13dc44a873102ee 0x13ac38d83e300e6)))))) (q (q (q (q (q (w 0x2843bd84e30f06 0xe5c2a6839b07f2 0x140428180590a92 0x21944618730912b) (w 0x1d0c2bd84e1033a 0x138c3c18505112a 0xf8c40f835f00e6 0x1524275871b0a9a)) (q (w 0x2256280850300b2 0x22ca4a9c0f10edd 0xcd40a58311118a 0x2842459c0c305fe) (w 0x1cc44a7876f0622 0x46c08e84591166 0x1c6c35b807312a6 0x200441748b380b2))) (q (q (w 0x12a4398832d0b16 0x6740e9886502de 0x22cc3a1857b09c2 0x207c1c1835f112a) (w 0x13ac3c1871b00e6 0x152435b850509c6 0x1404281854d07c6 0x1a4471480180b2)) (q (w 0xaf4265890d0702 0x13dc40387c70f42 0x25da44ac27b0eb2 0x2834459c0c7018a) (w 0xc4c19a82eb053e 0x27dc2af88950622 0x285c3ca858b12de 0x1274461873104f6)))) (q (q (q (w 0x1d6427b84f10f06 0x15243c4877b07c6 0x16428085030a9a 0xc4c47785d89187) (w 0x97401687550c3a 0xe0c1b48217046e 0x1cc40f81d503a6 0x284461871b034e)) (q (w 0x13dc1cd839707f2 0x1e242a683e30eb2 0x261c280850300b2 0xe041b2876e8143) (w 0x2841fb869900de 0x15341f188010f12 0x1adc02c85010a06 0xa7c10e86128143))) (q (q (w 0x1a408988e30fa2 0xe5e13d875909ee 0x280c1af881d0edd 0x2006221848887f3) (w 0x1d6427b890d0c8a 0x46c14186509187 0xe0c1a988e30bb6 0xddc47081f08ca3)) (q (w 0xd8c461865100be 0x162c02c875906d2 0x7ba462c49d12de 0x23341c0819d00be) (w 0x152c1f181c5118a 0x1e24280850300b2 0xbbc50641c587f2 0x17cc44d8984918b))))) (q (q (q (q (w 0x22dc44a8313118a 0x13dc24e855f12de 0x162c4fb827b0eb2 0x44c40a8396912b) (w 0x31417786fa872f 0x7ac0b787d1053a 0x1a41cb82bf033a 0xcac1a6838300be)) (q (w 0x9ec4fb88950f06 0x1d6427b81c50e62 0x140c02c854b07c6 0x7161fc87890a02) (w 0x13043c182f10179 0xe0c0e9834d02de 0x1c6c0d3869f00e6 0xf8c1fc8789038a))) (q (q (w 0x140428180590a96 0x135c039891e817b 0x140c0f0857b0e36 0x263c3b741c58a0a) (w 0x1d0c0e2878903c3 0x140c2a583e3017a 0x174c3bd80590a02 0x157a05ec5cb0f2a)) (q (w 0x31413f811b016a 0x7161c183530bb6 0x9fc195c843053d 0x71403485db018a) (w 0x1d641b483631186 0x12744b7858b00b2 0x182446141c58f12 0x1334031852513be)))) (q (q (q (w 0x12744b781c50702 0x7163a18a150f12 0xa7c2af80c50c85 0x16ec322889b05ba) (w 0x1204221850d0f3a 0xcbc17587ef0b4a 0x28544c781c507ca 0x1643ac84f70e86)) (q (w 0x12744b781cb0b16 0x179432441c58f12 0x1fbc0628443072f 0x23ba1fcc7590ea2) (w 0xbb419789770622 0x12bc0be83f905d6 0x1d6427b836906ea 0x27dc44a869f00b2))) (q (q (w 0x162c13d855f118a 0x31c1fc4375893a 0xc443f243f98ea2 0xbac176832f0be6) (w 0xdd446681ad07f2 0x25bc02c875909ee 0x22541f289f70d3e 0x162c13d855f118a)) (q (w 0x7163c481c5093a 0xddc257817f0955 0x230c301865100d2 0x162c3ac836906c6) (w 0x18ca0bfc49d12de 0x176c05480ad0122 0x79c34c88c30312 0x17c034806f0a4a))))))) (q (q (q (q (q (q (w 0xe04266819d035a 0x1643ac817f119a 0x1b5424e896f0396 0x2b639881e10e86) (w 0x169c140861b0be5 0x191432184810abe 0x1f1c3f2879d0a4e 0xbfc197831111de)) (q (w 0x1d0c34f80ad07ca 0x25bc0e2873103c2 0x13c43c48783093a 0x1643ac84f709d6) (w 0x172c3ca85410b16 0x27ba056c5d30ef6 0x7843ca417f818a 0x7162e9877b0b96))) (q (q (w 0x5d407680e90bcd 0xc4c0e982bf02e2 0x1d0c13d8327034e 0x130c27a84a3038a) (w 0x1cc2bb875909ee 0x71639880ad0e36 0x1d541bac27d0539 0x18fc1b743778c52)) (q (w 0xd3c237890d0092 0x25f440f8941023a 0xddc1f581571292 0x5dc0eb891b093e) (w 0x7143c484e30f06 0x162c3ac84f70e62 0x174c3bd85cb0f2a 0x2f4056871b00e6)))) (q (q (q (w 0xdde4928754838b 0x85c25f834d1292 0x66411b81d302de 0x13d40f08743034e) (w 0x141428084f70986 0x78638d80730aee 0x15ec165805d1371 0x25bc3fa405d850e)) (q (w 0xd842ac83fd0a52 0x1d0c078881d083a 0x1e74188824300ba 0x1e0c178846f11ce) (w 0x7140f0878909c6 0x1d6427b80ad0e36 0x1dec2e58795017a 0x14942dd405d8ba6))) (q (q (w 0x17405040ad88e2 0x127c4e7405d8d6e 0xff4239841a8143 0x177c33640bd86ca) (w 0x78650487ee838b 0x21ea1f6c92307d9 0xfe6203828f020e 0x13060d4836d1199)) (q (w 0xf9c1c183ab091d 0xd3c49e848e8a0b 0xc34453454187ce 0x28a2283c5010a0e) (w 0x175a2a5c5cd060e 0xe9c5044577834e 0x18a603983828baf 0x194630981a50bb5))))) (q (q (q (q (w 0x1a662c6842d0b45 0x3ae07580ef0bc9 0x1a7e2c782ed0b49 0xdca198c3070661) (w 0x6ec25a82c700b6 0xd9c2ed405b8736 0x6c43078606896b 0x1bee18f83368d6f)) (q (w 0x106a283c5070f29 0x176a3fac5590b72 0x7440ea80f5004a 0x283c11f82c10ff2) (w 0x191430a86750a52 0xcda40ac75909ee 0x210e50a80590ba6 0x16442ec31110b9))) (q (q (w 0x225606b805c90f7 0x225402e8425024d 0x25bc28685f2914f 0x174c19c82eb0b4a) (w 0xa0411f88c90f06 0xb0431982790ab6 0x39c07e8101057a 0xf2c2398895114e)) (q (w 0x1b5443d879d0b7a 0x162c02c875909ee 0x141c421874300ba 0xcc20945078ede) (w 0x173422e89b490f7 0x229e212805c912b 0x267c322832702c9 0x157c15a8a0b085a)))) (q (q (q (w 0x13dc0bb840d07f6 0x110413d858b0eb2 0x18ca15ac0290186 0x262409580fd00f6) (w 0x229c15a871b024e 0xa74061821f075e 0x1742d387510b4a 0x1e5436a827b0b16)) (q (w 0x1d0c28387310a96 0x1d437642b59086 0x4c401b87a30c66 0x36420981470296) (w 0x229c02e820708b2 0x1dbc36a82b505d6 0x67416042078ef6 0x16442e879c856b))) (q (q (w 0x1e542e5832c8a0f 0xcb6103846f0a0e 0x1e22283c553099d 0x139402d819d0f9a) (w 0x2654276405b80ba 0x14c02a81c70af6 0xc7c0818155058e 0x14e02e839b041a)) (q (w 0x1562ef862505e5 0x1430980f30eb9 0xa74014817702e2 0x11bc3ac84f70ea2) (w 0xc54189827b040e 0x13960388380841b 0x14a4246836102b2 0x17408784f7133a)))))) (q (q (q (q (q (w 0x19fc4b0820708de 0xbbc30b86190bf6 0x172c3ca858b11ce 0xc5410682eb066a) (w 0x16427b83110626 0xcb4398820708de 0x1e0c4988488841b 0x274427183e702ea)) (q (w 0xd7c1e384db102a 0x67c3f9878901e6 0x1f9419382bd033a 0x83440387a10b82) (w 0x140c029874304f6 0xe6c23f847d0eb2 0x1cc4103846f073e 0x14e36a871b065a))) (q (q (w 0x81c237831f00b5 0x184c2f580c880b7 0x16944bd821f07fe 0xa743ca80290b16) (w 0xcdc17585cb0ea2 0xc441898315065e 0x174087805909ee 0x13ac2a4405d84f6)) (q (w 0x1e543cc85cb0f12 0x1d0c02e879d0f42 0x164280850300b6 0xcb4398820708de) (w 0x176a029c6d500a6 0x6b43f1405981ea 0x8ec12184ce80b7 0x14e029876e80bb)))) (q (q (q (w 0x3ac2f2836d083d 0x836218855e840f 0x106c196c3c70f7d 0xf14196439b88ea) (w 0xa1616e8284865b 0x74c0eb82350365 0x10c618887c6873f 0x1692276c04b03a5)) (q (w 0x60c0ea44f78b1e 0xd9c2f2418383a6 0x86402a4501871e 0xb5412183168a07) (w 0x185a2a5c7bf0f3a 0x35c48b45eb8502 0x1b5616d855e8c67 0x75a376c0231285))) (q (q (w 0x157a38dc0230052 0xe7a27fc4ff09fa 0x16441c7439f8c0e 0x1cc610d81d68b23) (w 0x179a3a1c3131271 0x179e0bb827b02e2 0x1d662c982d50b7d 0xfdc1f98019013d)) (q (w 0x14c24a815507de 0x58e3208162813f 0xdd23b7c36106ca 0x18340d9437585da) (w 0x18361b08365071e 0x74a276c04509d9 0x13b420f80470082 0x5ac0b482c889db))))) (q (q (q (q (w 0x1e0e13f85e48ef7 0x134a05bc0f3016d 0x1e260d383270b72 0xaf40d385b70d25) (w 0x1041c045b7857e 0x181631c86048d27 0x12e23cac5690971 0x3cc47647e389c6)) (q (w 0x1f8e25087e2902b 0x1ee6395872d0f72 0x10ea109c0530425 0x14c18d443b80a6) (w 0x1a2e029868a8637 0x2082126c0530499 0x14c290482180a6 0xbee02982fa8a43))) (q (q (w 0xbda17ac05305e9 0x14c45042f780a6 0x217602988c09087 0x22aa3eec0530fb9) (w 0x14c46948a180a6 0x560298014914f 0x89a3d6c0530f59 0x14c135422780a6)) (q (w 0x66029801884d7 0x23e200ec0530039 0x14c48c48ab80a6 0x22b602988ac9183) (w 0xf3a40bc053102d 0x14c22443cf80a6 0x1d4e02987528893 0x2722130c05304c1)))) (q (q (q (w 0xe9c1bd405380a6 0x231614086d49187 0x3de0b080af01ed 0x232607a8367083d) (w 0x244a469c0fd0cd5 0x174c42e458f8b1e 0x174c17f884291c3 0x23e600a868491db)) (q (w 0x1f1a489c109058d 0x242a48bc23f0476 0x7433c490b8bbe 0x6433d4919802a) (w 0x1bea48fc015003a 0xbfc120492384e6 0x249613d89f48483 0x174c13982fd114d))) (q (q (w 0x7400c88f885fb 0x24e617c875291f3 0x24f600a801d0ccd 0xce419983190ea5) (w 0xbec3a9880e9287 0x277a407c94305f2 0x2234166494f91ee 0x354341488d82d2)) (q (w 0x4cc10940cd819a 0xbec0a58147010a 0xc94191821281ab 0x1bee49c86fa92a7) (w 0x24f249cca070b65 0x6448c493d8032 0x25ee18c82129233 0x1d3e4ea85710e9d)))))))) (q (q (q (q (q (q (q (w 0x20544bec23b0361 0x15c416449858ff2 0x173437d8942930f 0x9062e982408df7) (w 0xccc19c82690635 0xbe43a988a69287 0x25ea453c943060a 0x13c40cd4943863a)) (q (w 0xe0a0f3c1e703de 0x11ec47c43a7874e 0x87c14e497b88f2 0x17241f78494933b) (w 0x26e62e988169367 0xc944a982fb1271 0x24e62b4857105a2 0x1d3a4e4c04901ed))) (q (q (w 0x144c3ca474f89d6 0x248a3cac98109e2 0x172c4db49238ba6 0x27464608334936f) (w 0x9324edc27b09fd 0x41c3b0424d8206 0xa9426e41078212 0xa9641a837e8213)) (q (w 0x242a41ac1030d85 0x27d612189df8442 0x20f2501ca2103dd 0x1bc34d483d830e) (w 0x3f40808760940f 0x283e29684d8941b 0x26ca50ac47b0e21 0xea41bd4a1788f6)))) (q (q (q (w 0x287e2e48980943b 0x288e28984f10975 0x1c4207ec0fd0cf1 0x1d4c5014a25826a) (w 0x1d3c14687ab07b2 0x46a3a7c1bb13aa 0x40446949d580c6 0x280e29184da91a7)) (q (w 0x3f2513c5630979 0xbdc19740fd8202 0x7160e2850e9453 0xb421ecc3d91441) (w 0xfcc24c4325864a 0x28b609a81449457 0x28be0b3816903d1 0x280a518c1ad139d))) (q (q (w 0x1f9c0c04a0386be 0x289651281508fcf 0x15c41468a0f0425 0x283e2bd895305a2) (w 0xb54519c21d00a9 0x28de1f58380946b 0x179a511c1671445 0x1e2420d45e782ea)) (q (w 0x28e612482268f13 0xf5e1eb83d10929 0x22fa02bc05706e5 0xc7c36648bf87d6) (w 0x28f60bb84ac9477 0x382412c1571049 0xbe413540e182ae 0xbe618f87ad066e))))) (q (q (q (q (w 0x7b615181ed0d55 0x84a3d6c51b0635 0x27ec1134a3f8132 0x29063f683330492) (w 0x1fa521c31b13a1 0xc7c3bd407f809a 0x23c647888c08ef7 0x1c42522c51b0425)) (q (w 0x51c0a58135011a 0x280e0ce8a02948f 0x50a4c9c4e31325 0x254c34542318462) (w 0x6ce30581b292a7 0x1b32192c1c10649 0x5c414e460b8206 0xc962bd83249493))) (q (q (w 0x1940ea4a4b8ada 0x26412a8a12949b 0x91c0ef42558136 0x3f608180fc83bf) (w 0x288a0aec5c902b9 0x15ec4b1424782da 0x1ee62ce87b892c7 0x223205bc283016d)) (q (w 0xd0c3b7488d82d6 0x93e12782548edf 0x261211bc1ab046d 0xc4c4ae4007800e) (w 0x1d3e275874e84ab 0x1832329c1770ca5 0x158c49c460d86ce 0x268c00789709273)))) (q (q (q (w 0x16cc2b98411096e 0xac423182ab0ada 0xd7225bc30d01ca 0xedc2c384b30076) (w 0x16b421185650816 0x1714448856108ae 0xede325864e8077 0x1dba05bc3ff016d)) (q (w 0xcfc306440b89fa 0x17160b689388967 0x291226bc3d109ad 0xbec2d885b50b2e) (w 0x1f7c2ca89188c1b 0x15b4168464b8b62 0x11e450a464f8ac2 0x1f7e09a81508edf))) (q (q (w 0x1252448c1750541 0x280c2e049198ede 0x84623787f30422 0x158e2b185710595) (w 0x24e625089dd1325 0x148c16883110b81 0x39c26e84db0ae2 0x15ec3f9841d06be)) (q (w 0x1174130497188de 0x9862e482470a26 0xc3618688f50425 0x7b247ac5690b61) (w 0x9fc15041ed82ee 0x268e077841c930b 0x1a32274c4e90b8d 0x26d217cc6c105f2)))))) (q (q (q (q (q (w 0x14b42a745c788c6 0xcd41318226936b 0x1fca509c30713bb 0xf941bc899707fa) (w 0x47c4a6848d00d2 0x2104387871910f2 0x1a4418388a086f3 0xc1c232860c8d23)) (q (w 0x15b4237827088cb 0x89c2d8824b0382 0x92e18388f5066a 0x5a416880e70dc5) (w 0x15ec18f824b02d6 0x277440585b08497 0x1afc344846f060e 0x92e0ab84630496))) (q (q (w 0x55c12586dd05f1 0x1b9434886c48497 0x92e1bc81570496 0xbe60b581690599) (w 0x92a1bcc27905a1 0x7041bc424b8b96 0xc1417d829f1286 0x84a182c57b05d6)) (q (w 0x1ac4168851f0382 0x14242df86ab0622 0x16d42b685890b2e 0x15ec35086a30b62) (w 0x1a84182846f08c6 0x1a9c35280e70b96 0x1d7430943798496 0xb0c3d087590486)))) (q (q (q (w 0xa8414f817102ea 0x11bc1bc841d0f66 0x58435286a30d6a 0xbe44a9424b8496) (w 0x70432743798af6 0x89e19a85b1044e 0x1b3418f84630b96 0x1ca437a80e7060a)) (q (w 0x92c38a86e30496 0x89c0b4864e8d13 0x5a416842278b62 0x15ec113830502d6) (w 0x147c35586ce860b 0xbec109899b0a12 0xc7c18e83190d7e 0x173422b80e7060a))) (q (q (w 0xc1c11346918dc6 0x115c07386c3063e 0x89e34886e30b9a 0xc1607389990609) (w 0x173422b89dd1075 0x1b0418f83070dba 0x89c38583050236 0x89e34485cd08ae)) (q (w 0xc161998a390671 0x115c344c5cd060e 0x89c372873d0d23 0xf5c27042278496) (w 0x84c4f481c10a62 0x1aac358851f0a3a 0x16c428485970b2a 0x1a8c352899b11ea))))) (q (q (q (q (w 0x115c35085cd0af6 0x89c35383070d5e 0x8b40cd42278496 0x84a125c1e91402) (w 0x15ec33042498492 0x20cc26c451d8376 0x16cc2b485890c9e 0x147e2bd8a0f0a36)) (q (w 0x14c6250818d10b1 0x148c26d87ab0195 0x15543d085bb0622 0x32e2bd846f12e2) (w 0x10e623983fd0871 0x5f435483530fad 0x193e1d8835c8b67 0xba330c77b1119))) (q (q (w 0x172c407402f863e 0x89e113857b0cc2 0x118c2e387ad08c9 0x1b943d6c5cb0ef7) (w 0x89e11387d78d8a 0x107421b85f5025d 0x10de13e829e825f 0xc4427085710f9d)) (q (w 0xb0c3d0835f0a46 0x17d62bd841d0842 0x1e8429188a50835 0x279416745c18b82) (w 0xad407887af0a46 0x4bc30342b581e2 0x26fc0d883ff016e 0x8ec031806905aa)))) (q (q (q (w 0x284415f87c30ea2 0x3c4159873704f6 0x17343708a12816f 0x202e27582b4825f) (w 0x26fa097c457025d 0x1b1c20e883387fe 0xc54097872908de 0x1bc347880b0622)) (q (w 0x1cdc3e1806300d2 0x72c05b80f10566 0xb0a097c4c3044e 0x2074363880b9406) (w 0x1f444a880b69077 0x1c2a446c0f104f6 0x4bc3e1888d0dde 0x21aa097c2270986))) (q (q (w 0xc54419486b81a6 0x1cdc4f686c7083a 0x20ea419c0f10566 0xc1241dc46f01e2) (w 0x1a94350875105d6 0x4bc11385cd08ae 0x1a1c1f58a40911b 0x1a84237869d1142)) (q (w 0x2234357875105d6 0x4be113812f0d4a 0x84623787a10421 0xafc113c04b0841) (w 0x172c097488d81ea 0x5c3a9815c825f 0x104429583731156 0x165c2ca84d909ba))))))) (q (q (q (q (q (q (w 0x115c2b085690ad6 0x237c13844d989d6 0x255c2b4856d0b12 0x22ac20842718b12) (w 0x1ce22b6c56b0b2a 0x741a2458982ee 0xd6c1ab83a10032 0x22860e0860c8e73)) (q (w 0x2282455c1bb0195 0x13ac45548a182d2 0xe041a785009157 0x44c4d845018706) (w 0xf1c4ac48df934a 0x1d7621082c30eba 0x1f6a47ac0630239 0x118c18249518852))) (q (q (w 0xe7a182c6e5060e 0x26cc214439f8bb2 0x15ac13887db08ce 0x57c3e985b10ada) (w 0x30c18384631142 0x57e2e58305025e 0xd52182c1170705 0x15cc192456d8c6a)) (q (w 0x228607788f48fa7 0xb0c20e82430f41 0xf8c42a475d8eba 0x25442e6845d092a) (w 0x12c1fd842108ce 0x72c4df89250086 0x3c415f82b30e6e 0x2156508831504f6)))) (q (q (q (w 0x160bb81710009 0x1a5a47ac5cd0665 0x75c099806d079e 0x179c2318259028e) (w 0x1bd4366832f034a 0xacc39b87150ef2 0x11bc3ae406d91ea 0xc4c42a830700da)) (q (w 0x30c50882bf0622 0x9ec159873701e2 0x352036c0c5018e 0x1b2131c32f04c6) (w 0x1b6097815f0986 0x3c436382271065 0x16c40db84d8844f 0x172c183860d04c2))) (q (q (w 0x13ac41d872908ae 0x1a42130c6e10186 0x118c13143cf8dc2 0x27b43478311060e) (w 0x3c4061846f104a 0x1ca2131c6c30dc2 0x9843858263079e 0x13a4097815f00da)) (q (w 0x1cdc13d800480db 0xff420e40058566 0x1a42130c47302bf 0x98e03686af0d42) (w 0xff43ae89c90835 0x3221e7c16108e6 0x13660b085d50bd2 0x1f52232c32108c9))))) (q (q (q (q (w 0xc9406a45e987fe 0x107445f80e70d0e 0x104c2b983fb069a 0x30c35084630fb6) (w 0x11fc214869d08de 0x1b409788ab0d46 0xbac4e3879a81ab 0xa4209856b053a)) (q (w 0x136423187db0042 0x17a423f84290186 0x1a9c13d846f111a 0x1a94097826301aa) (w 0xffc20e402180da 0x1362036c4d901ee 0x67c40340d5815e 0x13a401040f7862a))) (q (q (w 0x4be51d82c68043 0x1862052c0910149 0x20542f485b70476 0x179c1ff80f30ff2) (w 0x1d4410e827b0c4e 0x3d448242638fa2 0x98e13d8263064b 0xe841a4834513a5)) (q (w 0xfcc00c8015003a 0x115c24c800b07a6 0x84005c5c9084a 0x16c4525860c87a7) (w 0x10443e982128b6f 0x1042343c0370112 0xdc42b589e10772 0x14ec29c84e10f36)))) (q (q (q (w 0x1a0c0e1851f0b8a 0x4cc09a85b70d0e 0x36443e814b028e 0xdc62bd86f505d6) (w 0x16b43ba85090b11 0x30c445451f9302 0x1fa229cc1ed0dd2 0x30c066829f0386)) (q (w 0x13b44f745898af6 0xac1a783cf1416 0x1ba4151855d04fe 0xf3e0b081770f52) (w 0x150c11589390295 0x1284289899309c6 0xdc42c483cf0eea 0xacc3bc810f0986))) (q (q (w 0x1bd4305874f0e2a 0x8ae23186cd0042 0xdc637486f70545 0x290a1e7c9430d15) (w 0x16c42da85970a36 0xbac2c4c4630a87 0x16de36686f50b5b 0x5bc3ba85131325)) (q (w 0x1c542db829d0f52 0x9ec36685cb114e 0xf4c37a822b0e7a 0x8ac1e987288457) (w 0xf4e13d87a88457 0xb222dbc27b0dbd 0x106a2e2c5650ae6 0x1c143bd46878ab2)))))) (q (q (q (q (q (w 0xc1c162468b8dae 0x1b3a2b0c561058b 0x142436086d1108e 0x1a5e23184e913ce) (w 0x1bde164819d119d 0x1a5c26fc46309bd 0x1be442386fc8d2f 0x279c2a185090dba)) (q (w 0x1a5c23184e9060e 0x165439c44df89be 0x1dda274c9810f2a 0x1ca438a8775108e) (w 0x14e42b5851e8d2f 0x1d3e1a688128a3f 0x1e562b585090822 0x147c17585b10b6a))) (q (q (w 0x24f228fc1ed0186 0x2ec4bf45b587e6 0x14e43d4856b0ab6 0x16c229cc17708ae) (w 0x14e4175899b0f2a 0x7b622b81ed0186 0x146c2cb894313a1 0x1be4183899b0b62)) (q (w 0x207a28dc45703da 0x1cb43ad87490bba 0x14e6395870b09ea 0x177622b86dd0d11) (w 0x115c34481ed0df1 0x144c2e345dd8bba 0x1e5606f82aa8d13 0x1b223cdca170d39)))) (q (q (q (w 0x5400e83a10a86 0xd4c25745438032 0x1624366417982f2 0x2782257c6f5060e) (w 0x13a4227c44f08be 0x1d4c4e5821288bf 0x144c2b48597107a 0x6dc26d458989e2)) (q (w 0xdcc2ba857d09d6 0x44007849b0526 0x10441a6835d0956 0x1424175829f0186) (w 0x1654202897f0b62 0x461058457072a 0xa4e22b83070a85 0xa4c28c83f30a99))) (q (q (w 0x92a008c2730022 0x115c2ca897f0a6a 0x126e3a486b28497 0x314189897710a9) (w 0xd344ad849b1422 0x30c0be817b0822 0xbac2b5829f053a 0xa4c28c899b12fe)) (q (w 0x148c29682510496 0x2c139827b0022 0x1cdc22b860d0466 0x119436140118566) (w 0x1b3a125c4570c1a 0x1834125801108ca 0xc1c325401188ae 0x1fc0f3425188ae))))) (q (q (q (q (w 0x250c0da87e10216 0x80c13986fb0892 0x1fc008825080ff 0x4600584570c1a) (w 0xcc2085ca170d89 0x19820f3ca110622 0xaa2128c00b0ac2 0xa4e0b3816b0602)) (q (w 0x2182198c58909d1 0x1042224c1a706ca 0x186c28844658aca 0xc3c3d4892b069e) (w 0x125a24dc49d02ee 0xc32255c3ef08f6 0x22743c4430b8616 0x185a186c1a706ca))) (q (q (w 0x13b42f044e98626 0x1e6415c87a08a23 0x21e428cc7cd0f4e 0x248229ac6530e2a) (w 0x189c26c85c70a12 0x1b44010810f0d82 0xa5441385e9111a 0x16b43d4456184f6)) (q (w 0x158413d87170dfa 0x15f636e877a8ad7 0x140e26c85030e35 0x11bc07b87590bd2) (w 0x1ea432a827b064a 0x43c2be81770c4e 0x16742b0856b0042 0x1dda2b0c27b052a)))) (q (q (q (w 0xa5429a85610456 0xff4292849a8a6b 0x15863cc87490aba 0x15ae36e88ad0e19) (w 0xcf42ce846f0ac1 0x22b4362433d8ad6 0x1bf413882c48ad7 0x209c2b581690dca)) (q (w 0x15ae3bd8271867a 0x5a4372802f0df9 0xbe19e82710ad6 0x11cc1c787830935) (w 0x13042b083ad06a6 0xef43bb8697061e 0x1c5428f844f0456 0x14d4017874d0ef2))) (q (q (w 0x1b3a017c2950b3a 0xbe01786f90ef6 0x1dea138c3b70d85 0x9c41db833d8dc2) (w 0x1362017c689005e 0x40c46c42718bd2 0x93606f824c889f 0x11fc24dc5cb005d)) (q (w 0x14d603a81228a3f 0x218a2b0c06701d5 0x90c294406780ce 0x15543d0856b8b76) (w 0xaab 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(3,10847144930335655264275),(5,16980385945),(6,1805979735667294212),(8,42540427928834208364768408456396030039),(10,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(16,1139537711398584407),(23,1153060607861522519),(29,16980582625),(30,128106796458149),(41,846773498512949407),(42,4575269945379467411500),(43,13826056335),(44,119989097627488584571437060),(45,56630687752199),(46,56631426015279),(48,463893304023654407),(51,238713322386694149),(54,28412966737620186494451716),(63,626465668708074817119266816152),(65,936845489248256133),(78,2150098844208105591415719610859524),(79,5192853998656006587547736383676566),(80,20771337619641134942900394858547036164),(82,7674561686727914750087),(86,67077122302031),(91,30830818381368988665061396),(92,118757524660360),(93,130298906689572),(94,6912958551),(95,140752589668560),(101,8560329682331609342039),(102,1008890439170834528),(104,130306959974522),(106,108099036849946628),(112,436871705521192977),(117,15089828501747556081668),(123,30240126918697),(126,716156463525953590),(131,9150409306713055330424),(132,9076843046387410321542),(133,9335065932173363560502),(151,1008906932986232928),(166,8228238736213790589068),(169,16712122600),(174,1139538264174731440),(175,51683154124822),(176,548888),(177,262474119626695511910847709250),(178,218259904036963),(188,55531914207237),(191,17614096554156082120614521895129235460),(192,10773348923201055662084),(193,88255274414892394825711620),(203,810742502202318980),(204,463901001410486280),(205,1026919682631049348),(215,262460819745340580137078677510),(216,10847144907794660253702),(217,252559717282696764445979361284),(222,71939646596776409890603142),(226,32947139744644019507281964),(227,1035923583082487942),(228,1035927981531652230),(231,2040039),(239,126455716831369),(240,309517049897745085402662322236),(242,463926292795285545),(243,77380587300518931078750233),(246,9445872500146851717161),(250,224307217989731),(252,213861857525859),(254,216060880781411),(256,1806001728584532012),(258,1026924081684324520),(259,1012666085185398941849200246788),(262,441403896880578610),(264,8560329635047307460663),(265,102266259734690),(273,1026918033095172228),(275,30831076779902308186267652),(277,1139537711398125655),(280,1067456477390913684),(283,56628540219439),(286,30239925592079),(288,15100977321),(291,139103590228131),(292,860289795288826018),(293,9445872500152154210356),(294,9076622342513583448217),(295,9076838540035581272207),(296,1153060607928754339),(298,7382458423),(301,831924723608170158329017245737),(304,6107619350),(305,262469584900308693211339366420),(307,936844940431990924),(309,102266460979345),(311,936843839980814476),(312,28412966742123786121822212),(322,14905252968024146075666),(329,16980025507),(338,8560320698771720159240),(339,5839020087),(346,8560329629548071542809),(353,60479448473622),(354,17181942010),(355,104465886920854),(359,391851654649405465),(371,138555311210687),(372,1022421581635739802),(376,8412530502476195242009),(378,103915996954786),(379,12685000866),(380,135252212474006),(381,139100905914530),(382,1013409433303400607),(386,360325355799781397),(389,9445872497403442348194),(390,463918594066391081),(391,463926291520200745),(397,105014904504479),(402,391843407506776071),(403,463904850171043881),(405,855780689780817940),(406,8389255239),(408,77380587638366979531022498),(413,80273342496835),(414,1153060604908658740),(416,67),(418,887298196832829572),(419,896305396087570564),(420,950348591616016516),(421,124804368744580),(426,1459221259950268420),(430,125358017388676),(439,12027736550504854511622),(440,66498889527140998405496868),(441,13826056326),(442,68723436593188),(443,32038563582337454642085904),(444,1040432130780553366),(455,15053020595190753755202),(457,923326993851793540),(459,27204004155144888637243396),(460,932334193106534532),(461,68725315878991),(462,986377388634980484),(463,2068969203979667413389927084244996),(464,119860593524899),(467,51132458631176),(475,17181941941),(484,4058707082415199346758),(486,1153060609606779061),(487,1040432130780577942),(489,454896551404675113),(491,1153045214430617799),(492,16040648841),(496,55530034888709),(502,262472305868950137102397882384),(508,12282224787),(513,1751949738842415122),(516,4095641109555126394930),(517,3689794720588882346055),(536,12818817134),(537,32040076413527476763377691),(539,32989308690452),(540,50583642497050),(541,9445746394416664862917),(542,8265037665812002029710),(543,9224385468831423414426),(548,463918594066292761),(550,15033098307),(551,100616455315609),(553,1499317),(559,77380587539285038010277984),(562,135804451586196),(584,33551602663459632861003820),(589,139103254675543),(591,68726255132717),(595,37782953708079925550268453),(597,1153045214162182303),(599,140754468733024),(601,262470492369517728868474404903),(602,14647106646730057334788),(603,2072757),(608,463926292795170823),(618,1153035865628205165),(619,74357719601440902302277839),(620,108097937136992260),(621,1071984270166769830),(623,9445872513346293792821),(626,43985163067409),(628,14905446627756126617644),(630,391858250309730311),(635,68726724984891),(639,7181320242),(640,17614319690375608294463698737041571844),(641,20605184021130399021559869065257959430),(642,53331481591816),(643,67627347927078),(647,1639370194458083372),(648,1002757728983297929059017834500),(652,56631157776439),(653,77380587534781986594267177),(654,8560329705972250779782),(655,139099495997527),(656,77380550686333686760472748),(660,1648378493358686254),(664,1044962122512277637),(665,131407076245678),(666,689133216293068935),(668,42540326472220347031800517598516772889),(672,454917444944371744),(673,77380587498749342829347004),(674,549493036447842323),(677,1432213407289286710),(682,1648373545019531342),(688,123615875086324775648419849),(689,124807321936022),(693,13503566157191332872255),(694,1747451636101980164),(699,463901000940683289),(705,140754200477849),(706,136905708339353),(711,563003834994483255),(712,15053097165180512075842),(717,138555311210682),(719,53331616120840),(724,68726725247036),(725,563000534513369133),(727,68725987008574),(729,55528894136325),(730,8302016732800855900200),(731,463901001746030614),(736,74357461319966529617059902),(737,68726255394893),(738,116011228913830),(739,17181941996),(746,1751936540138848260),(747,32040076413534074168787010),(748,1769950938648330244),(749,1787965337157812228),(750,9445872501804441600053),(751,1751958533056086060),(752,1823994134176776196),(753,3318039),(754,1842008532686258180),(755,2150098843603716500108249126813702),(756,51682885427219),(757,14905446623357811671084),(760,25994340335139282386731012),(761,262470492037476332793191841836),(762,8523220012051395698710),(765,3318049),(766,3350817),(768,3219749),(769,3252517),(770,2662693),(772,3252519),(773,1008906932113825888),(774,1153060607593136290),(775,1769972931565568044),(776,14352044320389790793794),(777,1783483730447679532),(778,14499618272979467206722),(779,1819512527466643500),(780,1842030525603495980),(781,55531914371117),(783,2662705),(784,3350833),(785,14794766178158820032578),(787,454893802491289620),(788,43985028849689),(789,3187007),(792,3350847),(793,1026941673467609241),(795,3252549),(796,3318085),(798,548905),(799,3252551),(800,14942340130748496445506),(801,1787978535861379090),(802,14610298737421724516418),(803,1801492083522560018),(804,1837518131762454546),(807,125358352932996),(808,17613609726801645310645872814238875652),(809,463926290647785513),(812,3318109),(814,12950091770787864870978),(815,3318111),(816,135252212474008),(817,3285359),(818,80273342496875),(819,756685010740740136),(820,1026900988382969956),(821,1134987379439861884),(823,80273342496854),(828,819735405523927094),(829,1035908187637710950),(832,684627416702812184),(833,1008886589873487968),(834,810728206269186100),(835,54432134520902),(836,17181941989),(837,140754468929656),(840,16980385954),(841,43985162919943),(844,68726725271643),(847,68726724976693),(852,454892702778163205),(853,486444288650321940),(859,262474118076930293647676858374),(862,140754200363191),(867,423386197419933718),(868,86871217586308),(874,441397847553171506),(877,138003474841748),(879,463901001544704022),(881,22541666271252),(883,140750240579729),(884,454900949786730537),(886,22542538678277),(887,391843406902665236),(889,56630687506451),(891,74355948493304299130757207),(895,33539064520742),(897,2150098844208105591415721020260358),(899,60480052543575),(904,1117012568181407864),(909,26391030702085),(914,7268841412844082880644),(920,490917101146767368),(923,1491011),(924,125908712800453),(929,6308716599),(933,8560329705973257527462),(935,887268506998317097),(936,32989040254996),(938,3910970979345934680080),(939,247725470584791078),(940,6308732987),(941,1035926876180766772),(942,3763559177234906529796),(944,1116972980930379896),(946,950367834143244420),(951,9150598493085333971064),(968,56631157776446),(970,103366241173657),(972,56631157776466),(973,9335065932173363314712),(974,8389378110),(975,95118830026900),(976,6308913214),(977,108313439240333),(978,12148162708),(979,56631157776406),(980,454896551270432809),(981,1071984270166614182),(982,16979869855),(983,60477300727830),(984,1013432525396541492),(985,51682885394454),(986,34088551882774),(987,84122774044758),(988,9334935305786890158132),(989,60480052568134),(990,113260906021007),(991,8389509214),(992,8117233976859939176518),(993,391843405828882440),(994,1153051262549885097),(995,8389509182),(996,2150190453584401461496005454520324),(997,135802303979668),(998,56631157776422),(999,1040435979809603750),(1000,30240126828564),(1003,16980033590),(1004,2150190453584585897409895756611588),(1006,105015844151461),(1007,999919526551478422),(1009,129757876101316),(1010,6510305342),(1011,262473513614020486333089488900),(1013,423386199231766547),(1014,17181941936),(1015,8389361724),(1016,8389492796),(1017,53332153090118),(1018,499953990302744639),(1019,274854729019115366590001463342),(1020,47832447107091),(1021,423386197419933721),(1022,32989040255012),(1023,123705326895237),(1024,563003286044237904),(1025,9224371956933029675167),(1026,136347495702623),(1027,34088551882790),(1028,105015642619928),(1029,70126220356796744439488534),(1030,454892702644117542),(1031,1153060605110067362),(1032,8389492828),(1033,486444289657053225),(1034,47832917008403),(1035,17181368482),(1036,140750240481341),(1037,103365905170526),(1038,436896997308817433),(1039,43985163067417),(1040,140749300842655),(1041,846773495358300247),(1043,10603995231),(1044,38487470710809),(1045,1071984268623085677),(1046,563017029805252677),(1047,103366375415972),(1048,122602459422802),(1050,824257698124193844),(1051,123157450399897),(1052,391847256133091353),(1053,8560329635047307403289),(1055,103366375375007),(1056,22542136057876),(1057,140750106149023),(1058,1652879341253935148),(1060,247715573369208839),(1061,1765445692438265902),(1062,9224227824150620070042),(1063,563003285842878496),(1064,30240126844950),(1065,118761349873757),(1067,391851654179504150),(1068,1044961022799282309),(1069,47833453846550),(1070,140749770760354),(1071,22542136057878),(1073,238708374114467845),(1074,454892702174330888),(1075,12617908287),(1076,11811676221),(1077,120958896824467),(1078,68725651243059),(1079,563000534983155732),(1080,3468379743010139938841),(1081,53332488675408),(1082,120960373522453),(1083,454892702174330905),(1084,92365487071272),(1085,990910675210543237),(1087,84122572750871),(1088,990912327162519700),(1089,84122707066889),(1090,84122571825161),(1091,8264857501485405077600),(1092,1026939474309972100),(1094,423386197420032007),(1095,495452589698629654),(1096,238718270792957957),(1097,563009333827960868),(1098,16980476129),(1099,140754200363161),(1100,495452589698506793),(1101,33551491928950896100589612),(1103,972877037260972165),(1104,47830903496711),(1105,1153045214564933848),(1106,9076870067985174544455),(1108,118757524684933),(1110,16980041890),(1111,1040435979809603759),(1112,2089330846582459044890558647549956),(1113,144296838723706290810587421937615168020501),(1114,140752589668557),(1115,53332421533776),(1116,990895284665180308),(1117,56630687973398),(1118,2535576054278599099717986134999084),(1119,53330877685777),(1120,12483698850),(1121,51132458647620),(1122,441397847553171511),(1123,60480052510807),(1124,47834259185671),(1125,990895283188695173),(1126,56631627399206),(1127,56631627538470),(1128,56630687858696),(1129,9297875169613139968124),(1130,972892978166177925),(1131,135804182798469),(1133,972878135497531540),(1134,12148162713),(1135,47833252306965),(1136,123707340529826),(1137,14647012062339038109700),(1138,1026939476390346884),(1139,68726859505751),(1140,1153024870982221999),(1141,1107986125593763990),(1142,123707206156447),(1143,34088551653395),(1144,9445872502351714459810),(1145,45633893752854),(1147,56631425687559),(1148,981897982156111924),(1149,37480611545690227966836802),(1150,463924642386993193),(1151,26391030824985),(1152,120960776290485),(1153,14942340134597927993410),(1155,83417800127395165368287236),(1156,16912310332),(1157,3910984495093021786156),(1158,14610298741271156064322),(1159,1026941675413930165),(1160,8389484636),(1161,855784545655709831),(1162,68725651243067),(1163,8388993063),(1164,633900261816956547207403921528),(1165,8187682863),(1166,53332622442513),(1167,1035947774888738918),(1168,486444287844851717),(1169,123707340431519),(1171,103366375415956),(1172,7382720599),(1173,59380540940324),(1174,463924644199129120),(1175,454917440850272261),(1176,55531578957860),(1177,11732678730510846312494),(1178,876638),(1179,262472003526792244406432153644),(1181,12148048020),(1182,981897982156013608),(1183,56631627014151),(1184,67076719501344),(1185,105015642783906),(1186,124809335308436),(1187,108312969494662),(1188,53330877554705),(1189,123314344747334449559617602),(1190,53332622811168),(1191,88859848212345678522023959),(1194,120960373522613),(1195,12818792542),(1198,7382483003),(1199,269902968788186869195566759980),(1200,463922444504588329),(1201,1044962122311065775),(1202,119860593524822),(1203,17181409425),(1204,1482915),(1205,609136625549358428175966994566),(1206,990904630581035153),(1207,68726255534157),(1209,2990405),(1210,463901001544548359),(1211,144296838723706290810476723457673614475268),(1212,56631426162767),(1213,8302039248048468779060),(1214,10847144917140509089798),(1216,1153060609606852828),(1217,7010550965365929853073),(1218,29139474219027),(1219,1108010315655078054),(1220,118757524668551),(1221,14496768150),(1222,6751972253422200602687),(1223,824227458198544471),(1224,1044961022799421613),(1225,129757876101284),(1226,84122707042437),(1227,2150168177918503742550628370685956),(1230,490925348289396781),(1231,262470492037476332793527459884),(1232,170161456337575601869779096912309474443270),(1233,423386199231766535),(1235,2150175605558518084890695901233196),(1236,123709823844560),(1237,1153045214564941969),(1238,112711754195080),(1239,9445795942808726134960),(1242,9445777927860393476271),(1243,2072745),(1244,15100993698),(1245,761192459732680849),(1246,118761350340756),(1247,252559716987521837668862312452),(1248,17181311039),(1249,67074706038837),(1250,8560050449808729710601),(1254,1117020816129425449),(1255,262463237744553761983627837444),(1256,1153025970829476002),(1258,13745371906055),(1259,99517749035161),(1260,60479649800254),(1261,58829375463477),(1263,4021867623168180912174),(1264,1008926177124515936),(1265,3579091732649788776471),(1269,423386197889835030),(1271,262470492037476332790507159556),(1272,563017029805056045),(1273,53332153065540),(1274,33551713361930227492012084),(1275,56628540252207),(1276,59928753053766),(1277,121502545199184),(1278,262470492332655769768214151186),(1279,454892702778335252),(1282,14832083004),(1283,1116971880478351369),(1284,32040076413534073967444034),(1285,5839142991),(1286,9150301217023463555192),(1288,391847256133115929),(1292,454892702644117512),(1293,454892702644117529),(1294,59928551669828),(1295,1139548160047980764),(1296,13826056329),(1298,614085362469514625425756831864),(1299,1112516666678870180),(1300,104465417224354),(1301,1153045214430691533),(1302,990912325216272524),(1303,127555161366691),(1304,17614360195764928077432756408097587204),(1305,4575269945379467411493),(1306,4575269946479180365861),(1307,53331011706888),(1310,486444291670319145),(1311,6862963503626974257287),(1315,614084758006532751171282698360),(1316,270245118056177705),(1318,26391030841351)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2677677,get4 s2677677 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2677677 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x48a2bec0d90825 0x74a2c4c05f01b2 0x175431a45ad80d6 0x15644a784208c97) (w 0x147a32ac79906ca 0x172c3e2451f936e 0x16607980588d2f 0xe041bd802706a9)) (q (w 0x31c06285e48df7 0x9401384b08e2f 0x1d2601086b2804f 0xece1d983b10971) (w 0x1a922e3c5cb0b8d 0x2c35186b103da 0xbc1db81ed8b96 0x177429c47538b96))) (q (q (w 0xbc22b860d04ca 0x17763a9857f0b96 0x94c2a783ef0a85 0x9942ca815d066a) (w 0xc2c22b8301079a 0x172c01784570bba 0x5762e483b6805f 0x1be437281e50df9)) (q (w 0x15fc27a802f0dba 0x94e2898894805f 0x20a2017c49b005e 0x1a240f6430b86ca) (w 0x1b744dc41ed8b92 0x1b844608538879b 0xc1c2d885970a36 0xf342e484570afe)))) (q (q (q (w 0x94c017849b03da 0xbe24d815d0936 0x147c0f6c5cb095d 0x15fc3cd801084a7) (w 0x1a721e6c4570d42 0x1a842e583cd05fa 0x2e129802f0016 0x42a0f3c27303cd)) (q (w 0x15fc306801100fe 0x79c14a8457021e 0x4412886e48023 0x904125401183ce) (w 0x1fc14986e080ff 0x94c005802f0022 0x23cc45d400b8b96 0x1fe03483e08023))) (q (q (w 0x42e077836d0841 0x22c20f3c3ff0fd5 0x287a120c3650de6 0x91e12384570662) (w 0x92e44782b909a5 0x117a123c5cb048d 0x172c1398697135e 0x94628f84f10a26)) (q (w 0xa4e3d385b9111d 0x1082123c24704a1 0xa4c16742518b72 0x91c00542cf81e2) (w 0xc64426400b805e 0x147c115800a805f 0x2c0ae82528017 0x172c26f868b0017))))) (q (q (q (q (w 0x57419e86c282bb 0x5762e583b70b96 0x133a115ca3d0f01 0x1252123c4fd09f6) (w 0x13ec26642538ba6 0x67c32842fd89fa 0xcc61d6850e8633 0xcf64bc83c10d0d)) (q (w 0x31c18c88e3057d 0x5721b6c27b018a 0x1c120aec5cd101e 0x5760ae800b0076) (w 0x1cc432823503ad 0x1bc434843b782ee 0xbbc524415d82ba 0x1b6138806c879b))) (q (q (w 0x1342138c443071d 0x24fc08e8043008a 0x115e23a8a0887c3 0x205a22fc2f70295) (w 0x2c393449b8ba2 0x137e1398a2e895f 0x5b40b480170211 0xff4216841a8213)) (q (w 0x146e1d588c289eb 0x12ea28fc65d08ed 0x1e9a0b6c16d02ce 0xf142f945398572) (w 0x6b41b484d2878b 0x4c00d866e835b 0x17c51b4543802e 0x6c4dd8123003e)))) (q (q (q (w 0x23422cbc0170026 0x494209805f069a 0x165a092c42508b2 0x199a2cbc6a106ca) (w 0x49437a8597061a 0x5c009801b01b2 0xd9414941258d42 0x494073827b057a)) (q (w 0x3f436441258a86 0x6c18f86c881fb 0xb1a149c0170026 0x49433c829301fa) (w 0x5a400b80130036 0x59c4eb40fd8d42 0x1a84092c6e102d6 0x154c05640fd81fa))) (q (q (w 0xc362928363099a 0x273a2a1c46f0cdd 0x69417680c7018a 0x21943fe89ff079a) (w 0x5dc38086eb076e 0x104a2a9c27b00e6 0x11cc4d1459788b2 0x31422385e107fa)) (q (w 0xdca2d8c659018e 0x112c1d043d787ae 0x11044aa45c988aa 0xff434c841a8b9b) (w 0x2784212857c8bbb 0x165a2bec4410886 0x289c26e4597884a 0x19ba328c4e30942)))))) (q (q (q (q (q (w 0x176203ac07900ea 0xf42074079818a 0x1ea201ec2b1137a 0x18c120440f90da) (w 0x1114247424180d2 0x11c08e465987ce 0x114400a465d80c6 0x1154515468788c2)) (q (w 0x1a2e03188488d13 0xc62348c4a10e95 0xa24460431985da 0x1a5e17f88dd065e) (w 0x165a375c3a506a9 0x85c151459781b2 0xcc3b246f98432 0x165c4c4812b081a))) (q (q (w 0x1941b7470188b2 0xfbc1f988f886df 0x1d6c272868e8e97 0x1252272c3e307ee) (w 0xda41bf4753940a 0x151c13285328eb7 0x1d9617b83348a8f 0xbda2a3c5470aa1)) (q (w 0x1dee410884304ca 0x1e062e886e10d86 0x23c23c1c4411021 0x30217dc26505f6) (w 0x14543f142918522 0xe420847898e72 0x145c40881970882 0x1f8c25e87350a12)))) (q (q (q (w 0x128426184a30f72 0x18c2ed403989c6 0x1164394479b80d2 0x11041f1872710e6) (w 0x1f1631b86fa8f73 0xbea3e9c8f712e9 0x15ac2df42fb8b96 0x16ec1e3837a8ad7)) (q (w 0x12223eac47107ca 0x1efa238c47107ca 0x1fbc16a85a313ea 0x124a3edc58b0f3a) (w 0x23523dcc4970f72 0x37443d47e181ba 0x1fae13b80aa8fd3 0x16f2407c21d0961))) (q (q (w 0x18bc2a5481780ba 0x174c344454b8c82 0x200e2288802904b 0x562419c4511459) (w 0x31c03c483d80e2 0xcf61df833c80f3 0x89617082250491 0x218c06380250fa1)) (q (w 0xb863de814e8493 0xa36146813305a2 0x12a419889730dd5 0x21123dec02d043e) (w 0x1e742b587590486 0x21162c584731252 0x108420d8559129d 0x1d8e0058762908f))))) (q (q (q (q (w 0x12e2218c5230861 0xb544ef48498e72 0x1140218856909b 0x14d608085348087) (w 0x9e1a980270705 0x269a42ac55d1191 0x2534245848d0886 0xaf44be82be90af)) (q (w 0x20441a88a1c90c3 0x226c30b851b0bc2 0x10242c743518a4e 0x11cc1a884170502) (w 0x13ec3ce88150022 0x16c1b282b30e6e 0x1e641fe83508023 0x4418985b90bd2))) (q (q (w 0x1cdc27d836500b6 0xd4c1bd40118566 0x13ec32083c30a1e 0x10241c284908813) (w 0x13ec30c86730c2e 0xf0c01386fa870b 0xe14408851b0c82 0xc5430b86390bc2)) (q (w 0x3d420b83510f3a 0xffc159873709f6 0x20441d489f8804f 0x1a4c2ed43518a36) (w 0xffc2f984090786 0x1efc210841b07fa 0x186430989370ce6 0x90c3df43858c2e)))) (q (q (q (w 0x14c220bc79d0813 0x1014401441b89ce 0x14c627c884c8a37 0x902248c4fb0921) (w 0x24d42a5424180e6 0xbdc09c802e8a97 0x58c2af402f8b32 0x27c4287413989fe)) (q (w 0x11cc2b541639022 0x13fe2c8867f071e 0xbbc3f8821f0ff9 0x163421685a68b1f) (w 0x16463ab81d0885b 0xb5e16b82d50579 0x52206dc0db0561 0xf043df4599810a))) (q (q (w 0x2c38f43c18786 0x8ec12184d28787 0xe04375837e89a7 0x1c7e23c88a28d27) (w 0xb0a21fc135087d 0xdcc4b547578996 0x1f842b9889e86e7 0x10602080428fc3)) (q (w 0x109406f87090e01 0x22943c640438efe 0x1e440ce85230fe6 0xc4415d89d90f42) (w 0x9e42b8869708de 0x10c38488dd0ace 0x93436c40df8ee6 0x1a5e06f87470e12))))))) (q (q (q (q (q (q (w 0xd94237898d0f21 0x1a5c2bd878d0f43 0x10c06f87470ee6 0x4642b0811e8087) (w 0x143430d87f081bf 0x11bc22187da8ac3 0x200e23784168d2f 0xb3c292854b03c1)) (q (w 0x1cd4391872f06a2 0xd9426683fd095e 0x12bc39941e18ab2 0x21360758906899b) (w 0x13fc1c385c30a01 0x170c1c148638bca 0x129440845c3869e 0x11cc0588a090abe))) (q (q (w 0x3ac0f383ff0236 0x18a41b3835310c6 0x170c27f858b103e 0xd842cf40b180e6) (w 0x129642d82bc81d7 0x12521acc3590825 0x156c47e459f9062 0x216e45085e49063)) (q (w 0x19f4237858b0ad5 0x1c8c39789410c82 0x1114221858b0986 0x122c08780210e6a) (w 0x14c42d3486388de 0x21c2298c58b1022 0x1e742988487065a 0x1cd4431846f1006)))) (q (q (q (w 0x11143fb810f0042 0x200c3ce85310886 0x1c8c397846f11ce 0x43c01087350986) (w 0x219640f870a90c7 0x13ac0dd87ab05a1 0x148c21080e710ca 0x1efc19683c10622)) (q (w 0x8439a857b0f3a 0x1b0a432c475021e 0x10ac3a5486d9246 0x14241d7854d0fee) (w 0xb5427b88c10fde 0x148c318831705a6 0x15ac20b87bf0cfe 0x162c391872f0dc2))) (q (q (w 0xd3401c44f78ba6 0x2c431484050e56 0x1c8c39783e30e96 0x8439a87290986) (w 0x1e7201cc70b021e 0xe424a846709ee 0x1cd439484c30ba6 0x9ba010c10f0042)) (q (w 0x21b40104039810a 0x1164159872910ca 0x8639388630e52 0xb1c06781c30d09) (w 0x40c18f88db1152 0x8435286c3084a 0x1d6424840b18e52 0x1f52137c4710fde))))) (q (q (q (q (w 0x111420887f7069a 0x1a1406e826f0882 0x200c2b9828f0386 0xc4416582c711ce) (w 0xf3c10a86970f3a 0x130c391872f0dc2 0x2c4393846f0af6 0x1ccc25787350b16)) (q (w 0x20d401086a50f02 0x168a010c0210d4a 0x2c622284890752 0x1cd4010898f0e59) (w 0x1c9c3c08733095e 0xcdc0ef82c6842b 0xc7c21281030252 0x854436872883bf))) (q (q (w 0x1ef412c88fe84df 0x110417585a3066a 0xb2e2c584950ea6 0xb2c23381e10f31) (w 0x13941b2830b103e 0x1cb40ef86a5063e 0x9bc385815d0e6a 0x8410a87290ba6)) (q (w 0x1c9c36187810e66 0x57648187be8043 0x10403585e90c95 0xd84075846d0df6) (w 0x78619687f683bf 0x1084013856103bd 0x282c1b083e50ab2 0x1d0c05889610fee)))) (q (q (q (w 0x11bc40188e70d2e 0x1c8c397858b0e4e 0x8438587290e42 0x77e3c084cc804f) (w 0x9e0ef80270e69 0x84390883b0d49 0x85629c87cc83bf 0x13ac0ef858901d5)) (q (w 0x108407380270e5a 0x1a5c10a87f706c2 0xc54473858b0162 0x1c8439787230f3a) (w 0x11bc25787350042 0x1e0439987290e4e 0x77e4428420804f 0x722137c425004d))) (q (q (w 0xff40f041c9809e 0x1efc3d384170746 0x119c4bd841d0842 0x3c439a86c3092a) (w 0x1c8c3978727095e 0x8439080270ba6 0x1f0a0f0c7810e66 0xd34202872710ea)) (q (w 0x1d2c347806f0706 0x9c0f083e307ee 0x2752010c0210e42 0x117401341e181da) (w 0xbac42142cb8042 0xb2c39a858b0b4e 0x9c2e986e10d86 0x1ec2010c0210882)))))) (q (q (q (q (q (w 0x174c13787b9104a 0x8601086a5004e 0x2302013c0cf024d 0x9cc18082fb040a) (w 0x67c2c8426f8fda 0xbd617a80208597 0x1b2a162c6db0589 0xeac41642fb8642)) (q (w 0xe8e37882f68603 0xb3a03ac0750245 0x114c3a342cf86ca 0xf3e07287a48757) (w 0x10c35d88390ee5 0xeac1e782790622 0xf3e460832e8757 0x39415582890e12))) (q (q (w 0x26421d5c3ab05fe 0xb7a202c4a109c6 0xa062c982810626 0x1b222ec8550649) (w 0x1144440446d911a 0x4fc4c182f68913 0xc8619082f6827f 0x82090c1210fc1)) (q (w 0x132c40e42ff85fe 0x1f4408981d2895f 0xc4c07480ed0bce 0x13360d388070b6e) (w 0x267a21fc479087d 0x162c2c7879d0162 0x6ac11b824489cb 0x6ae18a823d0a4e)))) (q (q (q (w 0x245211bc24911c5 0x8ec519423d85da 0x91615f82bd05ae 0x11042d0874f0825) (w 0xafc11d8a3085af 0x53a27bc27b0f6a 0x15121efc15107be 0x2174010453984fe)) (q (w 0x162628487f08a8b 0x9b4197459185d6 0x16de18f810306f2 0x95a229c4530041) (w 0xa8a049c1bf0126 0x6fe17787f1043e 0x99446082f71171 0x192e02186ba843f))) (q (q (w 0x1fba0c7c18f01b5 0x1daa342c79d10d2 0x2c3b3468f8016 0x1a9622288bc8d2f) (w 0x1e74361c60f1095 0x12ec11782308dc3 0x31c0bf422f8f3e 0x31c062885a82ff)) (q (w 0x1aac06182d68463 0xdc216bc1771126 0x1104207437182ee 0xc74457437186e2) (w 0x37e11880de863b 0x82118c3dd09b5 0xc7c48942f185e2 0x116c045814c87bb))))) (q (q (q (q (w 0x53621f8015116a 0xe12207c65d073d 0x11a40af443f86c2 0x84072893a82bf) (w 0x54343835888b7 0x1184046814a86b3 0x3d41b3842088d3 0x1cdc177831881eb)) (q (w 0x1b2a18cc29d0566 0x1aae2e886878ef6 0x82155c2ab0041 0x23ec24640d781ae) (w 0x1c861f4838e8e17 0x23fa1a9c3530961 0x106c1b9417382e6 0x47a007c4a1001e))) (q (q (w 0x24343a1437382ae 0x9ec18c82be8837 0x12c62e8877a8633 0x1bba355c6f10d55) (w 0xacc39b861306da 0x9ec07882bf033e 0x15b6308856c8e47 0x1692393c4471221)) (q (w 0x1c8a2d2c2ef133a 0x12c2391c27b079a 0xb8c2cd47298dba 0x2094255893c85c7) (w 0x1b02255c6c10e3e 0x173401047298e52 0xd840ef80ea8b9b 0x1a4063811a83bf)))) (q (q (q (w 0x20cc181808e80d3 0x53a395c3950912 0x19d42b5472d826a 0x12061f284810c2a) (w 0x18543fb86070ca9 0x39607280208cab 0x1692145c28b0041 0x1b7422f472f8aba)) (q (w 0x8940a7445f810e 0x13413581330292 0x29604880a5014e 0x117c07180d30cce) (w 0x29e04386dd04ce 0x1b0418f84790fbd 0x2c3c9414981ce 0x99e1848020844b))) (q (q (w 0x820c2c1850041 0xaa4010426b91ba 0xab615680208553 0x82157c2af0041) (w 0x62401042b18562 0xa1e14380208313 0x82144c2890041 0x644010418b8316)) (q (w 0x6560ca80208323 0x66a0cbc295032d 0x20bc010419b852a 0x81610280208613) (w 0x8222fc90f0041 0x20dc0104479924e 0x18ce31980208ccf 0x82399c8e10041)))))))) (q (q (q (q (q (q (q (w 0x12dc01047358f96 0x1d2e3ca8020896f 0x8214ac2950e91 0x25a4010474991da) (w 0xf601e80208e9f 0x82126c24d0041 0x36c01040438086 0x192e325802081b7)) (q (w 0x82137c26f0041 0x63c01043ab8756 0x4860908020831f 0x82202c4050041) (w 0xcb41c040219202 0x238c08d47538782 0x1e560b882a28f03 0xe8a3cfc6f11371))) (q (q (w 0x174c19b833905f6 0x1a1a17dc71304e6 0x179a1d1c5d30de2 0x31c44845e78626) (w 0x1c0621287008d0f 0x1e96363880b0841 0x1ec607882b50b72 0x1f1a3dcc8310575)) (q (w 0x86c3f847bd933e 0x7460b882ef03a2 0x4442ed894d0c89 0x69c3dc421b818e) (w 0x18ce22086328f73 0x1e72398c1710e61 0x12dc3b947c3904e 0x1f7e1d7850e8f97)))) (q (q (q (w 0x1b2a3f0c90310ad 0x84c378826500a6 0xac415581910512 0x99617f80d70de2) (w 0x90e11f8243100d 0xdd434f81770fbd 0x132c3fb47df83ee 0x207449a82c3065a)) (q (w 0xc5422284430ff6 0xacc39b85af1022 0x89a405c0f108de 0x3c43fd881d0eae) (w 0x1d5e063822788de 0xb0a3fdc75900a9 0x174c25542c388de 0x1b742e988428957))) (q (q (w 0xc5a413c6c105d6 0xff4318841d01e2 0x1efc318c7f709fe 0xd8438c870f0786) (w 0x10b4504482d86ca 0x169c1d7882d105f 0x1a8c41387f10b16 0x1c3c23f83c3084a)) (q (w 0x1c4c25583610e32 0x1c3c38c882e905b 0x162c2d383af08fe 0x19f42d8829e9063) (w 0x1b742b585d30a8a 0x1c34418847f0e1e 0x169c1d7831305ba 0x1a8c41387f10b16))))) (q (q (q (q (w 0xd941b083c3084a 0x105a16ec4ab0e26 0xd8416e882d105e 0x1fc42c585a7075e) (w 0x11fc38983c3104e 0x115a16ec7190e1e 0x115e23f870f0e32 0x18ae18b862b0cad)) (q (w 0x105c21080f1088e 0x1a8c3f883af08ae 0xb7427a847f084a 0x12ac2c588270b4e) (w 0x1532255c7130786 0x23040a483bd0b6a 0xb4c291870d1412 0x12ac3df87430842))) (q (q (w 0xb7427a85d308ae 0x169c1d785090dba 0xf0c41387f10b16 0x1c64387847f0e26) (w 0x1e7421684568293 0x1fc42d383af0292 0x1c4c1e1858b104e 0x14c417685a68293)) (q (w 0xd943fb84430c62 0x200c473870f0e32 0x11bc2c580b10f3a 0x52438a83c3065a) (w 0x152c10d829e85a7 0xb741f289e285bb 0x15741fe80ef08a6 0x20743f984210e1a)))) (q (q (q (w 0x11bc0f380b105a6 0xf0c38787190b16 0x1792169c1490e2a 0xa241e74045808a) (w 0x1e74188826b05fe 0x1c541e186dd08de 0xb7616986a30292 0x29e23083f5014d)) (q (w 0x8563fb82150ca9 0xfac439844303be 0x1a8c06c870f0e32 0x1e7440188e705a6) (w 0x1c5443c858b0162 0x4fa0efc3c30292 0x1084244883301ce 0x1b741de8361127a))) (q (q (w 0xb4e16986a301b2 0x27c42d382d90921 0xff422184390f32 0x1c6405382d3042a) (w 0x200c47382dd0e1e 0x1e74188858b0162 0x21e41e181490e2a 0x77c34681490e2a)) (q (w 0x10243f240a78d82 0x19c44af85df1206 0x168428784710cda 0x77e12185bc8293) (w 0x25b2053c0a70e25 0x1ca438e421588c2 0x8d428340a7814e 0x11c3da42359236)))))) (q (q (q (q (q (w 0x1f543224243900e 0xb66110880e85a7 0x247a16ec7a70ee1 0x1b5a1e1c711039e) (w 0xec1e7c7050f5a 0xec00583a28077 0xf961ea84d68077 0x1f120efc31503bd)) (q (w 0xf221f6c64507da 0xf261e0852508ea 0x112204c3511205 0x1161c1837b0046) (w 0x3b607480ed0ba9 0x10b618a858f09d1 0x17c2170c3df05c1 0x4843db40498092))) (q (q (w 0x48606b81270256 0x1f1c15d81a70fed 0x1a14238831108d6 0x23040b782cb065e) (w 0x814158873b04f2 0xbac28584790e96 0x43c0b087ef1022 0x9943b486f10eda)) (q (w 0x11fc33380a701ae 0x199c13286328873 0x9963e5843908fe 0x9943b384250241) (w 0x7c60f880a68243 0x29a132c5710555 0x3f437e418b8316 0x63e133818e8873)))) (q (q (q (w 0x36a133c5cb04dd 0xa243ee40db832a 0x9ae13583390666 0x1d2c14488c11035) (w 0x162c090846f0e0a 0x9be3be84b70f2e 0x67402884e10eed 0xaec09181e50a46)) (q (w 0x1dd434181010f8e 0x9e414585af0e7a 0x20fc09082650e6a 0xcbc1888191031e) (w 0x59c0298185014e 0x1d2c00580430562 0x14615881210446 0xaac02982891181))) (q (q (w 0xac40b380510322 0x81446040518cce 0x1440c780db00a6 0x9bc15881670cce) (w 0x1614213803c80a3 0x1443a585730e6a 0xc443e186cc807b 0x1d2c14488c1065e)) (q (w 0xf40b382670086 0x174c135403d8562 0x1f0201ec2b1007a 0xf2021c4750782) (w 0x29a01ec0d705fe 0x11bc4b0405180ee 0x35e23a899e80ef 0x109c06c88d711c9))))) (q (q (q (q (w 0x225c27785830aca 0x36438040db8ba2 0x1a7c14d82628203 0x1ddc4c985090fe2) (w 0x1de4159873706ca 0x4860bb877502de 0x1a4c0e685e7100d 0x3cc2ea818f8c6a)) (q (w 0x5d40bb8121083e 0xc943bc82b30e6e 0x1bb402c40f384f6 0xacc39b81a70dbe) (w 0x20442ee84468323 0x186432d8351070a 0x142c40941cd8ef2 0x1054180855f03ea))) (q (q (w 0x162c1b0856b09fe 0x184c33f8191039a 0x1f4416583750c32 0xf343bc82b30e6e) (w 0x4840c7419184f6 0x5dc07983ff0baa 0x1cdc192819102ea 0x3ce13d87790566)) (q (w 0x1242090c2d512b9 0xa406a418f8796 0x165a0c8c24301ab 0xd8402141cd8e4a) (w 0x7d6005873a8087 0x1ec440889290bad 0x1bf44c984e30a12 0x19a42a982ac840b)))) (q (q (q (w 0xdfc06183bf040a 0x112403986ef0c52 0xd34053833b0cca 0x11fc1a2816b128e) (w 0x174c04f42058cde 0xad43d2831108ce 0xb3c08686fd09d6 0x19e4104810f01e2)) (q (w 0x10944d4409f8cde 0x27c102410d8d42 0xe5433c86bf021a 0xec33583b1076a) (w 0x248c35f409f868a 0x5ac3e78438821b 0x1f3c37e420982d2 0x5ac14982090616))) (q (q (w 0x27c08680a702d2 0x27e1a2866f069a 0x19ec037836506f9 0x5b429b81bd0872) (w 0xd140b4834d0696 0x27c1ae83e30cde 0x19ea086c3f7003e 0x138c05384390616)) (q (w 0xd7408681bd89e2 0x27c3378345069a 0xd141a681bc821b 0xd9434886fc837b) (w 0x814372882906be 0xd140b4834d014e 0x19bc01d866b037a 0x19bc0de834509be))))))) (q (q (q (q (q (q (w 0x10ec11885c8840b 0x10e42128499092e 0x5a40de82050d42 0x4342e9866f068a) (w 0xdfa04fc09f06ba 0x7c41480a7138a 0xd2c26e894906be 0xd140b48947069a)) (q (w 0x137a086c09f0d06 0x7a0dec43909d6 0xbac1ae88bf042a 0x27c34186e901b2) (w 0xd3433481bd014e 0x8161a286a1024a 0xee44a487eb003d 0x72c1ae864f0102))) (q (q (w 0x43c04f8683069a 0x20ec33c4209840a 0xd9437e84eb0a3a 0xd2c055805f06fe) (w 0x8240538273068a 0x252400f83b90c9e 0x27c3418205069a 0x112102c66f06ba)) (q (w 0xa5c1c781390166 0x1fc422284430902 0x162c3ea85091022 0x3f421c81251326) (w 0x19ba022c4a30d42 0x14242bd86791016 0x251c2718993021a 0x43604f8683040a)))) (q (q (q (w 0x31c3cd875b0bc9 0xe3c32282af018a 0x1fc4222844305d6 0x30c2c580ad1022) (w 0x43433d816b0a12 0x27c3418205008a 0xcec1a68947068a 0x251c15642098cca)) (q (w 0x58a0b5c34502d6 0x19cc1c784430b1a 0x5ac06280c70bca 0x18a41b1836907ce) (w 0x5b427880a71052 0x114086867b0412 0xd3419d86650186 0x128c04f8683128e))) (q (q (w 0x29a022c345040a 0x5b41d484f10c52 0xbb440885090292 0xcec332886f05de) (w 0xd3410283450946 0x2102086c09f0d06 0xe0a0a4c629090e 0x7ac02f811f090e)) (q (w 0x52405384f104ea 0x7c0b48947021a 0xd3410283451292 0x5aa086c09f0d06) (w 0xdba086c10d01ca 0xe0c1bd88030c7e 0x110c24085f30c8a 0x1424408869f088a))))) (q (q (q (q (w 0x29c2c581bf0faa 0x10e40de81251326 0x11408686a101fa 0x251c1a6833b0cca) (w 0x27c3418205068a 0x1c2428985c6808b 0x1161028345008a 0x259a04fc9b70cd5)) (q (w 0x1a0207ec5cb060e 0xb1406180d901c2 0x1a0c2e5804508c6 0x3f400f80a70076) (w 0xba04fc66b013e 0x38c1ac402f841e 0x3f61c8878881c3 0x1fda086c4f90389))) (q (q (w 0x13e44af411f89f6 0x4fe190813e824b 0x15f20a4c2390469 0xc8c14641638856) (w 0x5b61b583c882d7 0xf82002c1750009 0xe2c42241bd893a 0x7ae16b8370838b)) (q (w 0x29a102c4f3014d 0x614053420984d2 0x83e12f80a6830b 0x29a111c273014d) (w 0x139c053423189e2 0x8e627580a6846b 0x29a12fc275014d 0x1f405341d983b2)))) (q (q (q (w 0x1ee03d80a680fb 0x29a0c4c189014d 0x6d405341e383c6 0x6de0db80a6836b) (w 0x29a0ddc1bb014d 0x6340534187830e 0x76e0ed80a6831b 0x29a0eec1dd014d)) (q (w 0x7a405341b98372 0x29e0f780a683d3 0x65a0e3c1cb038d 0x72c04041978396) (w 0xbbc39887f08103 0x7be0c584bc8397 0x98e22088750fa1 0x12e425e822d032d))) (q (q (w 0x99e11180a684cb 0x165a134c1bb09b9 0x149c40b426b808a 0x9ce11884bc84df) (w 0x5a421c823903d1 0x28a213ac10f02ce 0x233c33742799286 0x2042144c19d0cd2)) (q (w 0x66c424850904c6 0xd2c022809f007a 0xe641ce834902de 0x219c403426382ce) (w 0xa2433d81bb0cf2 0x6740c38229030a 0x774131422983b2 0x6d413c41dd8452)))))) (q (q (q (q (q (w 0x76411481dd0cf2 0x207434141d982ce 0x15e421183650cf2 0xe741e185810b0e) (w 0x19bc0b383930732 0x1d842e88761040a 0x199423787da83bb 0x59c1a486830b9a)) (q (w 0x8a63378045013e 0x3563fe80d50ea1 0x1362131c8bb0cdd 0x35413142798166) (w 0x1d443fe817d04f2 0x43c24e827b0fa6 0x98e3d0866e81ab 0x4ea13cc5a9013d))) (q (q (w 0x14c197814305ca 0x1044220827905d6 0x29c03e808f01b2 0x14541a4839d0446) (w 0x59c0ec81870a12 0x11411882730972 0x150c342408f8696 0x21ca09dc09f0446)) (q (w 0x114208866f0882 0xfac06c81438692 0x58c2f94187803e 0x199419d82ed0276) (w 0x15841cc8393008a 0x2b424e896f04de 0x23c334809f0b16 0x19e44c7866e8277)))) (q (q (q (w 0x27c33d813b01aa 0x7c206ac08f0cd2 0xf8c05580850336 0x97c03e80d90286) (w 0x23c06a8239030e 0x23e1118274810b 0x214055c5970d05 0x15aa042c045011e)) (q (w 0x13b426c408f9206 0xa8c2ae827f0056 0x43c0bb87a90dd2 0x98c03b867881ab) (w 0x11413284e30cf6 0x2ac33780850696 0x98c33c40ab808a 0x1a0c05586690ca6))) (q (q (w 0x47a09dc08504d6 0x50e449850b08e2 0x168450585590959 0x239c0e281430922) (w 0xdd4177813b1006 0xcec135868301aa 0x5dc337809f0cca 0xf404280ab0cd2)) (q (w 0x2ae11881ee810b 0x28209dc57b04d1 0xedc50c8375008e 0x286039817710ee) (w 0xc7c0a1c223066d 0x1d44151867902ee 0xc7c508867882c7 0x19bc04286810622))))) (q (q (q (q (w 0x96450d8222830f 0x1a040b182eb066a 0x12fa0b1c187010a 0x9b413281970a7e) (w 0x162425f419b8446 0xcd417582a302de 0x61c0b186690336 0x174c04f834b008a)) (q (w 0x13543df41638d92 0x1b9c23382eb0fe2 0x27c1fb82771356 0x16442a641d98ba6) (w 0x286411141ef866a 0x148c0f7425984b2 0x27c24a84670f7e 0x14a4494425f8ba6))) (q (q (w 0x140403c82330cea 0xd941b0836705ee 0xfbc1f983810742 0x96419a825f07c6) (w 0x76400f872b00de 0xcec33486c9030e 0x314063866f0cca 0x1a040b185d30186)) (q (w 0x167c33d401f810a 0x12f425f86510a7a 0xfec1a4816702d2 0x174c1eb801f0822) (w 0x30c337834b008a 0x1f4200fc45902c6 0x183c316831706da 0x144431741638c26)))) (q (q (q (w 0x169418b80c70aba 0x200c0b1858f037e 0x162c237879d03ce 0xcec33280850d02) (w 0x1a0c337809f06ea 0x1ecc2d24163803e 0x18b403c860f01de 0x162c0638227062e)) (q (w 0x5a6237879d1006 0x5a43e881bf0d85 0x1e74401837502c6 0x19bc00f868308de) (w 0x199404f80850d02 0x3bc3d941638676 0x104a04ec29f013a 0x110404e80c30852))) (q (q (w 0x5f419782eb0fde 0x88c139866902f6 0x200c2bf834b008a 0x19bc237879d0622) (w 0x1a0c04f833b0cca 0x5bc0428681003e 0x14f429d81ee813b 0x19a413284bf0336)) (q (w 0x58c0b7809d02ee 0x239c3ce85230622 0x27c1a5804508de 0x276337801f0d06) (w 0x39c2bc82f90935 0x1a0440e84210cf2 0x73c33d8365010a 0x2743b0866f08de))))))))) (q (q (q (q (q (q (q (q (w 0x7a200fc01f0d06 0x6742a48521045a 0x174447388cf0a46 0x81405586690446) (w 0x27c2ce834b008a 0x11240e7867b003e 0x73c33d80850d02 0x11241028586813b)) (q (w 0x27434184230b9e 0x73c33d80850d02 0xc240e381dc813b 0x166c17182c90416) (w 0xd241ce857505ce 0x19e414385790e9e 0x27c2ce834b013a 0x1d840e780850d02))) (q (q (w 0xd1a04ec66f003e 0xd2c2bd813b0212 0x174c0a141098472 0x20ec188868302c7) (w 0x8e40848679056a 0x42604286810cde 0xd9407882510949 0x21320b4c49d0e0e)) (q (w 0x2f4311838f0bda 0x5a4120838112f2 0xd94379896f00fe 0x127400f86650676) (w 0x21434081090cf6 0xaa203fc66f013e 0x198417a87330452 0xa1c042857b063a)))) (q (q (q (w 0x27ba084c01f0cf2 0x1bcc0b680bd02f2 0x42433d849d0982 0x199419d80730b86) (w 0x19bc04f80850d02 0x18c2084c66900fe 0x20740588743078e 0x11bc2d7880311ce)) (q (w 0x25bc08f41698b16 0x11cc11f855b02f3 0x1ebc16082bd08ea 0x3c404f833b13d6) (w 0x1a0403f866f0892 0xff40bc4187810a 0x108420e83610ab2 0x3c404f833b0b72))) (q (q (w 0xc5404286810cde 0x1fc416c890a82f3 0x66e2c5850b0602 0x66c49b849f02e5) (w 0xc5418981790f7e 0x1fc0848449030e 0x27c00f86650676 0x19a404286810cde)) (q (w 0x42600f845280ff 0x59c1a487830821 0x1f8c2718509097a 0x1124377867b0186) (w 0x1fc05581090cf2 0x214340801f0cde 0x11604f80450696 0x26fa01bc0370db5))))) (q (q (q (q (w 0x1fe025836500d2 0x2160e780db0d65 0x88c2e982310aa1 0x2ae1f98515013f) (w 0xd601a819708a5 0x50409e82e913a1 0x250c01a84bf128a 0xfcc1dd808d0ba6)) (q (w 0x2ac22487450e0a 0x1dc43c584250d72 0x1454211845506ae 0xd41ca80fc806b) (w 0x2360718106806b 0x112055c07b0ffd 0x2e605c8129020a 0x732013c0ff004d))) (q (q (w 0x3644c5812b0066 0x112019c4250b2e 0x7040e18213026e 0x3fe00586ba81fb) (w 0xb3418885710b81 0x6ec2fa80e7058e 0x14402241058af6 0x109405580270172)) (q (w 0x2e6212898a804f 0xdd414f80290301 0x180430782ed04fa 0x1f24023839e8213) (w 0x27fc2d9811b04fe 0x11e43b807302ee 0x51a09ec0c51309 0x4dc148414185d6)))) (q (q (q (w 0x12840c68858826f 0x28fc04e4147846a 0x5440aa81310266 0x4412587c6813b) (w 0x1dfc39e858f06ca 0xf406d877d0d2e 0x78c0ed82a482a3 0x3343ba812300be)) (q (w 0xb1c0ce81b9119a 0x1b3418f81030ac6 0x1a4a0a8c15106ca 0xb1c02f819d119a) (w 0x1b3418f81030246 0xd4405e86450c6e 0x1a5c3bf816d06ca 0x1de43a680db0efa))) (q (q (w 0x68c12d85f280bf 0xdd40e9838103ae 0x1844326817500d6 0x17a0aac74d0ef2) (w 0x2f41a8815501b2 0x1a5c3bf816d06ca 0xf406d877d02a2 0x179c2d685e080bf)) (q (w 0x16c19387f9085a 0x54402f873d034e 0x1dfc3bc874d007a 0x16e06d877d0d2e) (w 0x1ddc0dd860b025d 0x934366405f80b6 0x16c3bb857b0dea 0x74c066888282a3)))))) (q (q (q (q (q (w 0x40c097819d0386 0x5dc02d87770d9a 0x104202fc05f02a2 0x3341ad84bf01a2) (w 0x15cc14786830326 0x128434b877f0b16 0x70c1bc805f0eea 0x1df43668103025e)) (q (w 0x23ac02d877701b6 0x1ddc2bd86cd0206 0x3cc39e405f80b6 0x1df434b877f00be) (w 0x93c0a740cd81b6 0x8bc2b3831b0426 0x101c09881370182 0x36409180510d06))) (q (q (w 0x33411a8147110e 0x1ddc25086cd0dea 0xd4a066c03d00b6 0x1dd400385e102fa) (w 0x185c02d874d019a 0x162c0ef86130c12 0x17c39e858f0ef2 0x36c3be86970efe)) (q (w 0x24c449b806c81a3 0x34431381771242 0x162c0ef810f0b46 0x1dd43a6858f0ef2) (w 0x1cf434b877f019a 0x1b606d877d00be 0x162c28589370ad5 0x84a068c6190cfe)))) (q (q (q (w 0x4cc044832f041e 0x5040a586830622 0x90c19280d910d6 0x1104175806d007e) (w 0x1bd406885a30fe2 0x3343ba86cd0ef2 0x162c0ef827b0b1e 0x1a5c3bf805b0e9a)) (q (w 0x17c39e80db0efa 0x1aa40be892e807f 0xcb42ac842100b2 0x184c01f839b08ea) (w 0x163c06687750ef2 0x1d342c581df04f6 0x1a5c3bf805f0e7a 0x268201fc0db0efa))) (q (q (w 0xbb423a88150486 0x9ec01f87430626 0x1cf42c587790e9a 0x1df434b877f00be) (w 0x29a01fc03d01b6 0x1f4202cc1bb0472 0x12015c02d0056 0x16e3e8875105da)) (q (w 0x1e6a02fc2ed086d 0x1741e2406d8de6 0x226c2de87bb0f7e 0x12b202ec58b093a) (w 0x42a044c50d02f6 0x88c3f640cd88de 0x1e34224874681a3 0x42e44c86b281e7))))) (q (q (q (q (w 0x7400c80150089 0x125a00cc3ef002b 0x5c00f401d884a 0x52097c01b0026) (w 0x1a2424983ef0896 0x265a00ec425003a 0x1e642ae83fd0d0e 0x1c7c23d8014826f)) (q (w 0xb44071814c8283 0x15a42b8856f003e 0x95c127809b0132 0xfe43b2852d0382) (w 0x26618f857b025e 0x7e028807b003d 0x83201fc03f0ecd 0x25c00a4051885e))) (q (q (w 0x1cdc11b81188137 0xbbc3f340e38566 0x4be3a887d100be 0x29a0a3c03f0d5d) (w 0x53611c820f036e 0x1e30480070bb5 0x67442880d910fd 0x5560d48a4c82a3)) (q (w 0x3b408985ff0305 0x136402d41138dda 0x1a9a0b3c27b064a 0x2bc15f4173807a) (w 0x9ec1e641798506 0x169c11085a2830f 0x64e01e86b0831b 0x1120cbc7810c25)))) (q (q (q (w 0x4e00d8013002e 0x5e50485ab0be5 0x123a00dc79b06fd 0x238c428419b8e16) (w 0x7dc092869e8353 0x3462e580d0838f 0x7363e88a330ea1 0x26e4d6809b0151)) (q (w 0xb82054c0130f59 0x48402a41d78266 0x76600988ac8243 0x76e14f8a350541) (w 0x49431c83550fa9 0xdd43d4867102ea 0x9f434f82ed0fbe 0x110c222858b03ee))) (q (q (w 0x78e47b80fa83bb 0x15a429783b30029 0x1a6a0f7c5510a92 0x8d425d420b923a) (w 0x886009849a841b 0x7be4c0851303dd 0x5fa113c2ef0f29 0x23a20bfc36306d2)) (q (w 0x55c1054229841e 0x7be2ca81ee8417 0x1dea116c02d06a9 0x4fc0a2422f8026) (w 0x4c069813110d6 0x8d61818598827f 0x4c1fa80870149 0x296105869a810f))))))) (q (q (q (q (q (q (w 0xd5411680c70541 0x8b600989b88417 0x8de23084510029 0x90617682ef0c25) (w 0x84a125c75503a9 0x4c18d42138026 0x93e0098820849b 0x1512128c01305ed)) (q (w 0x4c46042598026 0x14e009805284b7 0x87a12fc0130c19 0x4c258421f8026) (w 0x9a6009874884c7 0x272080c0130201 0x4c019409d8026 0x9ae00987648067))) (q (q (w 0x8ba009c01301f9 0x33c00f40fd8ba6 0x9441268332819f 0x826127820f0412) (w 0x33e09480cf024d 0x49e29a89950ec1 0x138c2db896304a1 0x5240ea420f8942)) (q (w 0xeb42f941a38346 0x9b613186d0849f 0x7260f481c903e1 0x832139c1330425) (w 0x24c139420d8942 0x20c083876107be 0xe61f880970072 0x1e2c041c46f05b9)))) (q (q (q (w 0xfbc48c40938ee2 0x119c16e41078722 0xdc28d425384a6 0x1dbc388872b1066) (w 0x46c061825307e6 0x116408386b9140e 0xfdc12940378ba6 0x1df43c58459006e)) (q (w 0x8e43d240378126 0x1d72049c46f0dde 0x11bc0498253818e 0x1ae43af87450986) (w 0x261c09d40938ee2 0x4ee2bd81bb0472 0x1ae4210835f0dc6 0x11bc129877108de))) (q (q (w 0x1dc426186b90ebe 0xde01b8093063e 0x87c083808d02d5 0x26422c827704b6) (w 0x1df2046c57b0ba6 0xcba01bc03701fa 0x21c3b0409384a2 0x21e11b80e10e22)) (q (w 0x53c04a802f0425 0x8dc0438135046a 0x148c13b83f90072 0x1e5c23788e7014a) (w 0x1d1418f80e70152 0x1dc435c803701e2 0x2892017c47f0852 0x151a01cc5d3116a))))) (q (q (q (q (w 0x273424e81770176 0xfcc41280350f0a 0x116408380390ede 0x50c04685d30f16) (w 0x39c017877d0ba6 0xdc0788745063e 0x9aa017c7710d72 0x97a01ac5d3136a)) (q (w 0xde18384630452 0x1b5a01cc6870eb9 0xf6c02b402f805e 0xf4c3c24057887a) (w 0x4ac06e8a0c810f 0xf3c3cb408d8252 0x20e0418770812b 0x5340f882511195))) (q (q (w 0x1104041878b0472 0x88c06c8123141a 0x20e2c585a7005e 0x10440a283030f45) (w 0x266098840710d6 0x1f434d83eb13f6 0x11bc06c8083003e 0x25436b802f0ee2)) (q (w 0xf1c1e684908107 0xc5418982c30842 0x1e9c052c27b0f3a 0x7043e6878a8177) (w 0x4cc12d809301bb 0xb1c093819d05c2 0x1d14081831f07f2 0x201401780d90176)))) (q (q (q (w 0x25404186d70ee2 0x25600f81228107 0xc1c23180d910d6 0x1e5c073802f0dae) (w 0x1f404c40bb8106 0x110406c8123003e 0x39c05d87ef005e 0x157a05dc6d70106)) (q (w 0x9ec1c084190816 0x200403883d30b16 0x239a070c46f07d6 0xef42df8315023e) (w 0x162c3b8846f0ebe 0xd6c232800e820f 0x1ce4048872c801f 0x41c0078265008a))) (q (q (w 0xbc06c86d701ce 0x1e2c27184a10e8a 0x1a6c09f8745010e 0x110c03b82b301c2) (w 0x2a43cb8441088a 0x255c3b886d701ce 0x2a43cb858b08de 0x162c2d387710dae)) (q (w 0x3e36b80a90f2e 0x37203bc1d90f2d 0x87c1638093033a 0x110436b80d9063e) (w 0x2ec007874508de 0x1dc4017808301ce 0x1d1403b858b0b4e 0x3e04180bb001e)))))) (q (q (q (q (q (w 0x1c440458a0d0139 0x267c1de847d148e 0x52c3c7875f0622 0x110422184450f3a) (w 0x36424482ef08de 0x11fc36b82eb005e 0xfac43940778ee2 0x20c0ac848a8107)) (q (w 0x1e7418a86170bf6 0xbbc03b846f0f1e 0x1b5c054879705da 0x1dc4007802f021e) (w 0x9dc0eb825a80ef 0xc7c08182c7065e 0x1dc3a286d70107 0x3e00782eb005e))) (q (q (w 0x36408183f90129 0x1df405c802e80ef 0x1fa40464087801e 0x1df4017842508b2) (w 0xbc36b8a0d001e 0x3c439f400f810e 0xf72017c1cf010a 0x21e1fc80450372)) (q (w 0x123442780df1295 0x23606d869c8117 0x502048c6ab001d 0x98c00740958d12) (w 0xb0c25786c6813b 0x270450840b988de 0x1b1205dc2230122 0x1af405d80db84c6)))) (q (q (q (w 0x3c2e8800f040a 0x116404a84928177 0x3760f78980812b 0x2ec007802f10bd) (w 0x11243eb40df8122 0x73c07980df01c3 0x41e04880bb001e 0x112405687410115)) (q (w 0x2ec083858b01be 0x22e048846f0e6e 0x37e07080a90da1 0x11bc39f802f0149) (w 0x73c04880df01e6 0x1e42017c0bb001e 0xa7c17682ef0d86 0x1e64210855d0222))) (q (q (w 0xd9447387410a4e 0x37c079802f0892 0x2ec00781cf0116 0x252017c09108de) (w 0x173c368808b8846 0x3c0e7802f0eee 0x174404586c4812b 0x2ec04a84490e7a)) (q (w 0xbe017800f0122 0x2340178221001d 0xb4a007c09d001e 0x110c25384a90c86) (w 0x1fbc3f8858b088a 0x1ff4159873704f6 0x22e3ab80b6805f 0x1bfa046c04b0d25))))) (q (q (q (q (w 0xbcc30381fb0362 0x3b407486250bb2 0x8741598737048a 0x25635b81a88123) (w 0x162c17681df0482 0xa84354821d0122 0xacc39b827b03c2 0x1cdc04a86128123)) (q (w 0x238c2fb40958566 0xb7c23587b5025a 0x1cdc2c987430626 0x3143fe80290566) (w 0xdca04ec27b053e 0x22dc201406f80de 0x6042ff81f90abe 0xda40318380814b))) (q (q (w 0x178404681d28177 0x169c30b829b0c72 0x1e32046c63d047a 0x3ec03440df8d1e) (w 0xec3b940e18006 0x78417780948077 0x17c0cb40ed8ea2 0xc640d285e681e7)) (q (w 0x3140888851057a 0x3ce13d868701e6 0x1c9a070c0e10301 0xdfa07dc389071a) (w 0x41e2b68645096a 0x3ca091c5b3073d 0x63c3e340f381ee 0xdf2093c6c30f3a)))) (q (q (q (w 0x4a6180815b07d2 0x19cc3ef412b8bf6 0x11743918717047a 0x6844d0412d8dde) (w 0x23fc0ea829b0532 0x1cc20b891b08ea 0x19c2099c58b018a 0x1a7c3ef83af0b62)) (q (w 0x4b4039808d024e 0x4cc2c580c5018e 0xdd449b875c811b 0x2340bb80a10b86) (w 0x31c03981330396 0x134c3e3408d818a 0xd440df889b0be6 0x17c1b2816d017a))) (q (q (w 0x8f42d5805c8143 0x81c50481070aba 0x19141c780c700da 0x5b405e83510142) (w 0xdfa036c6f306ca 0x942af88610832 0x4bc0b280010056 0x90430487d104f6)) (q (w 0x2a436541078ea2 0x1241bf41338ee6 0x2a43694049823a 0x6ec06541358f26) (w 0x3c06f808b0e8e 0x1b642e98208827f 0x37c11c813f0efe 0x3c099800b001e)))))))) (q (q (q (q (q (q (w 0x13e427e822a827f 0x18f4033840e8287 0x5dc09e887700e6 0x9ec078803880cf) (w 0x4c06040398c7a 0x39c203828f01a6 0x264c3ae80450a2e 0x74c0b7817510b2)) (q (w 0x138c065819d0386 0x11bc039863d0942 0x116034875c8027 0x11407781110245) (w 0x4c3c3817700ce 0x11bc0f380390e8e 0x3c06f80730c7a 0x1dfc07e86d88027))) (q (q (w 0x4cc09f800b0026 0x11ac3de4013801e 0x19644a0856b0a52 0x121c05240398b16) (w 0x1ff43f780c7018a 0x163c13d858b0ea2 0x191c1c5855480cf 0x31407640a58c86)) (q (w 0x5942af80a50006 0x19c17682410402 0x9ec08486750072 0x19e2c581df0b1e) (w 0x19d433b807901c5 0x77c2c780390d16 0x24401740a58b16 0x15aa017c0e90222)))) (q (q (q (w 0xd441c089030782 0x25433f81170096 0xc4c216861901da 0xbc03487b510a2) (w 0x1db4033402f814a 0x12c3b6802e8097 0x1cdc2c581df0b1e 0x129a017c0130ece)) (q (w 0x14343f8404b93fa 0xbc39d406785de 0x7a40188086805f 0x8e4365822304ce) (w 0xbe017876b0376 0x72c31e80f30149 0x49a018c76d00e6 0x72c0bb83b706ea))) (q (q (w 0xc439d408780e6 0xc63b3802f0026 0x162c48d891703a9 0x2560ee823c8123) (w 0x2440e5863d024e 0x14244c940a580e6 0x1dd41ba869f02de 0x2440e58087024e)) (q (w 0x21e052877700e6 0xc43b680130566 0xd2017c3a3005e 0xc62e9854f0862) (w 0x267c2fd80630251 0x178432e807f08ea 0x9844288045085a 0x77c3bc80c7018a))))) (q (q (q (q (w 0x2dc2c780f11422 0x24a01ac58b0116 0x39c02b84db036e 0x1e7402285230622) (w 0x8e423788e70446 0xd439f873d0d8a 0xd639b802f0026 0x162c216812b133d)) (q (w 0x88c40c40578b1e 0x197402b89090ba6 0x26fc03f847500c6 0x98442880450622) (w 0x28440ef80c7018a 0x162c2ce80b701e2 0x17c093404588fe 0x3f43624057837e))) (q (q (w 0x4c39b8035008a 0x11bc0824035805e 0x171442987ee808b 0x24c19781b505d6) (w 0x1143684063863e 0x88c03180458d9a 0xc7c119809280c7 0x13ec473877880ff)) (q (w 0x15c06180628117 0x88c159804500fe 0x3c2bf84290116 0x8b401a802f0026) (w 0x4b40434035806a 0x3ea022c63d0116 0x4b437787170cb6 0x15a031c63d08ba)))) (q (q (q (w 0x1cc048863d011a 0x18ac3e3405780c6 0x15c0ff84fb01f6 0x244022847f00c6) (w 0xbc009803500e6 0x118c06e85328027 0x144c2a4855107aa 0x38c20d402f8462)) (q (w 0xd61598737039a 0xe3c48680510915 0xd406287170bb6 0x6ac124892d0a82) (w 0x12743e982b30e6e 0xe5c462403584f6 0xa7c2d988ef0fca 0x1cdc13d81cd03b6))) (q (q (w 0x186c3fe40458566 0x1ed4189897702f6 0x11406380c50222 0x6ac24e80350fa6) (w 0xd6159873704f6 0x1b3a022c0a90ee5 0x172c111802f006a 0x130c02286d90d9a)) (q (w 0x172c01b402f8026 0xbc02286d90d8a 0x8b43a3402f826a 0xbe17d802e806b) (w 0x22ca01bc2ed0139 0x100402e404584f6 0x12744b7855f00af 0x11403484f7025e)))))) (q (q (q (q (q (w 0x6ac2c7858b1386 0x434408406384f6 0x1aa41c183e7090e 0x18c47181150056) (w 0x6ac309804501c6 0x162c4e1858f04f6 0x1c5c3244037806e 0x120c15c8119018a)) (q (w 0x276c3e381ad099e 0x13ec27e8911126a 0x162c4e18037071a 0x1efc2628050806f) (w 0x190408686991022 0xdfc1c1836307d2 0x4540ad802b0d52 0x18c2fd80e311c6))) (q (q (w 0x6ac02f86170c26 0x162c4e1858f04f6 0xebc292843280a3 0x1a7c11e82550502) (w 0x1de4028804505da 0x6ac2c789c3006e 0x38201bc58b04f6 0x20441f3850b0176)) (q (w 0x1f1c3ce86a51206 0x184c36185e30c06 0x6fc02f876d0c2e 0x1e6c0f1811a808b) (w 0x9bc30b86130bc6 0x1db409e82a10ab6 0x156c188832a80a3 0x114293826f0f8e)))) (q (q (q (w 0xdc111858b00a2 0xbc00981bf00be 0x134413781ae808b 0x11419f80090686) (w 0x1db42c5805f037e 0x116009802f006e 0x17843ce83690811 0xc12028c6170d86)) (q (w 0x18e1f386590602 0x1efc269846b02fd 0x162c03185270f8e 0x110c02581c680d3) (w 0x9f41ba869f047a 0x19142b6801a8097 0x19c4f8844302fe 0x18c06280c7015a))) (q (q (w 0x1a402580510b16 0x31406380ad0eda 0xd0400dc58b00c6 0x4c0178037008a) (w 0x1a4a017c3a30ece 0x17843cd8369037a 0x1a4a01bc6130c72 0x18e42f0804586d2)) (q (w 0xde01b86168097 0x1e442ae823b03b5 0x28423787f30f9a 0x1dfa028c36505fa) (w 0x2c01a40638016 0x284028803580c6 0x3c167836505fa 0x1e9c292821a80a3))))) (q (q (q (q (w 0x1bcc23780cd118e 0x1a605e836505fa 0x1a40368035001d 0xb3c1b282fd00a2) (w 0x1460fa8746806b 0x17c11f81bf035d 0x1d8c46f870709a2 0xd40048343054e)) (q (w 0x4c017836505fa 0x91c2664009801e 0x1be402a402f834e 0x23fc151827d0292) (w 0x1b5201ac1750d0e 0x5c40908055098a 0x9fc09e80b5053e 0x1db408d80350be2))) (q (q (w 0x1cc0d1863d005e 0x132c3e3403586d2 0x89c3aa86c303aa 0xbc3b6803500be) (w 0x1bc03981a30c7a 0x156c3ac829e80d3 0x1fe0aa88f70eaa 0x1fe03f87fb0e05)) (q (w 0x21e0b886f911fd 0x121403f805f0dc1 0x21040378069103e 0xbc3b680870236) (w 0x1a603981a30c7a 0x1c0c14f855b11ed 0x56c05181d480df 0x18ec2af85fd098e)))) (q (q (q (w 0x1a1c28f86eb086a 0x149413e82db0eb2 0x11c420812100aa 0x1db40d1806f00d2) (w 0x1cc08d8087005e 0x20a440f83a50c7a 0x43434c4035806a 0x197c2928477070e)) (q (w 0x185c36185bf0b7a 0x1bc01a82ed0b16 0x1db40d1804700d2 0x1cc08d863d005e) (w 0xd60048013010e 0x6f4105861f04b9 0x17c402483eb02aa 0xdc282827d0336))) (q (q (w 0x1db403981a310be 0xde186863d005e 0x157a023c7d90495 0x13242dd80498c8e) (w 0x187412e81d50996 0x9f41b48079001a 0x68c3b680470b26 0x18f403980c7018a)) (q (w 0x188412e8154801b 0x1a4c31a863b0baa 0x207c24287590f52 0x55c023827d001a) (w 0x314063801b006e 0xbc3b680730346 0xd8c7a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2150150837085366486082543937691666),(3,982955222011022847953982242820),(4,83566440808473),(5,16979533911),(6,255044967716992687037007208469),(7,983093),(8,4612185974616713781292),(9,83569729249305),(10,14631420108),(11,170158797678747556601492693161788345565230),(12,123709689569484),(14,140752589668505),(15,689131016530862120),(16,120960776290356),(19,123707340300328),(21,37936842579973),(23,3800326546999700955161),(24,8560329705424172744829),(25,15100993689),(26,684594425917284372),(28,60814716370834477160018575851522457632),(29,15100510294),(30,1253428),(31,15033639008),(32,47832446869511),(33,990873290271285327),(34,11953954085501526925316),(36,120897083408421898657611794),(37,122407539715656635935424516),(40,100063880618038),(41,103365905580191),(43,20771337624603474123422355836639739923),(44,1040432131048800296),(45,2535563670040953260794049395326994),(46,2535563674878353806357027938058284),(47,68723436593172),(48,463893304023654407),(49,1008874494372872279),(51,68726255165485),(54,309517050156026528979491397657),(58,5645379307872887906390),(59,824246153251299368),(60,14499438108649850052614),(61,84121834528808),(62,84122371432488),(64,684622468900487209),(65,103366375235737),(66,16710942744),(68,563005485335617581),(69,123153691795543),(71,8215282098463832087470172724101186),(72,68722631188488),(74,4612122903879086415913),(76,990879339129233552),(77,8043717261627552309384),(79,1062975421242015784),(83,1044931881714384936),(84,2072735),(85,123705326870568),(86,67077122302031),(88,563017030140936269),(92,3800466176180469571606),(94,6912958551),(95,140752589668560),(103,972861642218315816),(104,2072616),(106,5645158597950269988905),(107,2150170653798582304298481154973740),(109,16711598134),(111,126452159684710),(114,1220660),(117,53332153065480),(122,51682885427207),(123,30240126918697),(127,684615321202122776),(128,1843353),(130,1040432125545472040),(131,170161456337592939680195840849715919126548),(133,69518842933483376707182616),(137,2028404385075001378344305879605269),(143,33551455035463848864268334),(146,32946918338680239438708780),(147,37782843032099839587762220),(151,2535563673969962174541594146013188),(155,17614360265098335838291605338993270809),(156,2474706541639984282934696663859250),(157,1040440378325917736),(160,9445746398265492471967),(161,125351506649129),(163,15033171992),(166,127005338173480),(168,752185259537653813),(169,16712122600),(174,122408351417453870964113474),(175,53332421566486),(176,548888),(177,15101050920),(178,218259904036963),(179,20771337584975489112424852646787170308),(180,309517050119137544431699681305),(182,68726389661775),(185,100059182432280),(188,30239120072723),(193,88255274414892394825711620),(194,95118829191208),(195,562980193548214313),(196,90718635196456),(197,125905154768936),(198,68727664771117),(200,18740379584585983085174805),(201,125351036878872),(202,125905155432500),(204,463901001410486280),(209,56628003282952),(217,252559717282696764445979361284),(219,127005338427432),(221,127005875298344),(226,37782843032117983744335916),(227,309515236287600690278674423861),(228,70126183859674299409661992),(229,562979093499682824),(231,2040039),(232,562979093499682854),(239,67073900716079),(242,463926292795285545),(243,51682885181459),(245,7969556449176353939497),(246,16980377696),(254,216060880781411),(256,1806001728584532012),(258,16712015912),(262,1062976521021718568),(263,1040457420286189721),(264,8560329635047307460663),(266,112712559526033),(271,120958158626964),(273,1450024),(274,68177841971287),(279,2097311),(283,1810638),(284,15638257704),(286,68725651234869),(289,34088551882759),(291,7181492262),(294,12819202207),(295,2211045117290069521017846190424108),(296,1548462),(300,17181368372),(304,6107619350),(308,15100796980),(310,16711991398),(312,1010196854899879905402200621122),(322,14905252968024146075666),(323,12282388532),(330,9334737104521325355032),(341,103366039601204),(376,8412152194057900466201),(382,7181492294),(383,1548340),(384,68727664648261),(389,463918594938707993),(391,463926291520200745),(402,391843407506776071),(406,8389255239),(408,1639370194458026028),(414,56630687965263),(424,8389238854),(426,1459221259950268420),(442,68723436593188),(443,32038563582337454642085904),(467,51132458631176),(469,16912449588),(489,454896551404675113),(492,16040648841),(498,9076843046387410673871),(502,2150183035012474577000313448316944),(508,12282224787),(514,127008962355252),(516,122408351399434524518039618),(542,8265037665812002029710),(543,20771398479255693926203305536000475180),(548,463918594066292761),(550,15033098307),(551,100616455315609),(553,1499188),(557,1343540),(559,1026941675413930036),(564,112712559730836),(566,28412966742138079974432772),(580,120409141010580),(584,4095636594410358423596),(595,37782953708079925550268453),(601,262470492369517728868474404903),(603,2072628),(620,108097937136992260),(621,1071984270166769830),(626,2535563673064706822519151753879605),(641,20605184021130399021559869065257959430),(647,1639370194458083372),(652,56631157776439),(656,77380550686333686760472748),(660,1648378493358686254),(664,563000535184474158),(668,549493036447866899),(699,463901000940683289),(711,68723168157741),(722,563017027187785773),(727,68725987008574),(737,68726255362056),(746,1751936540138848260),(749,1787965337157812228),(751,1751958533056086060),(752,1823994134176776196),(756,51682885427219),(757,14905446623357811671084),(761,262470492037476332793191841836),(765,3318049),(770,2662693),(775,1769972931565568044),(776,14352044320389790793794),(777,1783483730447679532),(778,14499618272979467206722),(779,1819512527466643500),(780,1842030525603495980),(788,43985028849689),(796,3318085),(798,548905),(800,14942340130748496445506),(805,138546787024920),(809,463926290647785513),(812,68725986926624),(817,3285359),(841,1459221259547115524),(865,3910993502292410744876),(886,22542538678277),(891,74355948493304299130757207),(893,1459221260218761286),(907,15089733919008555704326),(909,26391030702085),(912,123314344715804304164274193),(919,563017029201076269),(920,490921499461754888),(923,1491011),(929,6308716599),(936,32989040254996),(937,8389255176),(938,3910970979345934680080),(972,56631157776466),(974,8389378110),(975,15100993622),(976,100612226949207),(980,454896551270432809),(981,1071984270166614182),(987,84122774044758),(988,463909248687333417),(990,2535573579304956571697381873475628),(991,8389509214),(995,8389509182),(999,1040435979809603750),(1000,30240126828564),(1001,463924641380319239),(1004,2150190453584585897409895756611588),(1005,563008233846571060),(1007,13429792686745225437225),(1008,67294702850284430108386867537387028512),(1010,6510305342),(1015,8389361724),(1016,8389492796),(1017,53332153090118),(1018,499953990302744639),(1022,32989040255012),(1025,68725987008559),(1028,105015642619928),(1030,454892702644117542),(1032,8389492828),(1039,43985163067417),(1041,846773495358300247),(1042,15101264077),(1045,1071984268623085677),(1054,1297059234885861385),(1056,22542136057876),(1059,88859848194340626935234600),(1064,30240126844950),(1067,2535563673064706714421764238442528),(1068,1044961022799282309),(1075,12617908287),(1083,454892702174330905),(1092,1026939474309972100),(1094,423386197420032007),(1129,9297875169613139968124),(1139,68726859505751),(1151,26391030824985),(1163,8388993063),(1165,8187682863),(1173,59380540940324),(1177,11732678730510846312494),(1202,119860593524822),(1207,68726255534157),(1223,824227458198544471),(1231,262470492037476332793527459884),(1272,563017029805056045),(1273,53332153065540),(1275,56628540252207),(1284,32040076413534073967444034),(1296,13826056329),(1307,53331011706888)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2677677 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1f6430b88770095 0x31406380730c7a 0x1dcc01d81ec8037 0x18e4022400d801a) (w 0x1f7c33686710baa 0x34176823d0f52 0x314063801b04fa 0x18f43b680730346)) (q (w 0x1a4c2658932801b 0xa7431d862d0aae 0x24ac10c871700f2 0x1cc447f806103a6) (w 0x31c00681f702e2 0x1cc0d1863d005e 0x360048013006a 0x1b403185d3017d))) (q (q (w 0x4dc23383e308de 0xcf431e830b074a 0x3c1b282fd103e 0x260098009001a) (w 0xe0c196834f011d 0x361f5858b146e 0x35a009c0090d59 0x10407a82430b86)) (q (w 0x5f430981c5000e 0x1f4402f8751020e 0x27ca003c58b03be 0x223424884d90056) (w 0x11bc47385e90e86 0x6e2c581df04f6 0x12a43df841506f5 0x1ac429183e3094e)))) (q (q (q (w 0x142410685490aa2 0x1fbc3fe87f102de 0xa5435d86b30472 0xbe13d80130012) (w 0xc424484690031 0xbc1758335049a 0x30c00d86af0ba6 0x1ad40b0869d000e)) (q (w 0xa5435d86b30472 0x1e00480130446 0x1f3c09d83d90f55 0x1a9c0dd880900b2) (w 0x1c00cc2230472 0x642c780090d66 0x4c14a86bb0d66 0xf9c0ae40078012))) (q (q (w 0xdfc1c188510996 0xac012801981f2 0x6e0b080030002 0x25bc2af80570bc1) (w 0x6c097849d0fa6 0x17c30786170bde 0x27dc13d81610fa2 0x8c00c401b8b16)) (q (w 0xe0b080030056 0x131c26484090f7d 0x162c0bc80b30abe 0x4001401984f6) (w 0x185c2f680190192 0x64fb81610402 0xc4c1ba81910579 0x17bc000400384f6))))) (q (q (q (q (w 0x600d80030c1e 0x1ef200cc49d0111 0xd941a8816d0022 0x58c3574011817a) (w 0x4435388090f42 0x4c07f86b502c2 0x6e004800f000e 0x1bec35783e3013d)) (q (w 0x1ac428486350f42 0x2f43f886110d4e 0x5b42c7806706a2 0xbbc1b286b502c2) (w 0x2400380ff0036 0x1fca003c013001e 0x3200dc58b0e5e 0x19d401c815900e2))) (q (q (w 0x3dc30786170bf2 0x360bb837502c2 0x162c48d89171019 0x24117869c8047) (w 0x20f2012c6af0ba6 0x124430780eb0bf2 0x11bc473809510ae 0x94017c1611006)) (q (w 0x1c009800f01fe 0x6ca012c0090d6a 0x74413f806500d6 0x16940f981cb030e) (w 0x3fc0b0858b004a 0x2400780070026 0x200c04a8616804b 0x1c40d185f28063)))) (q (q (q (w 0xd61a883ed038e 0xd40bb837500b9 0x5b41a886410062 0xfb2018c365017a) (w 0x640e5801b00e2 0x2f40b683510062 0x3fc012801986ca 0x58435a80070026)) (q (w 0x1db2003c00f0012 0x11141384009844a 0x24ac3f2824e8027 0x49c36180ad061e) (w 0x5dc011806706ea 0x40400340238b16 0x72012c007007e 0x762e988250282))) (q (q (w 0x1a013c027000d 0x1dc3654031819e 0x43c23640358e76 0xa7c14e8029000e) (w 0x88c197402984f6 0x1e74014831105d6 0x219c108403788de 0xa417582390446)) (q (w 0x92014c02508de 0x153a01cc2231046 0xf6c1e882570652 0x14b40db84db1442) (w 0x8e401c8251029a 0x4143a340398446 0x2c23780290072 0x20aa014c00f004a)))))) (q (q (q (q (q (w 0x8dc408852b07ca 0x159c2b880990882 0x101c36581310182 0x1ec00f807d0f6e) (w 0x36411182390052 0x544053401f800e 0x88c11c8007003e 0xe60688772803f)) (q (w 0x1b2a00fc01f0052 0x7c39d81bb089e 0x1b4200fc0070052 0x7c003873f00ee) (w 0x1c03b86d88053 0x185201dc00f0016 0xd444238607017a 0x1d043df83650a4a))) (q (q (w 0x58423780370e7e 0x9400f8007021e 0xde2378518804b 0x109405588d30061) (w 0x14436c8037007e 0x7c003802501be 0xa2012c00f0016 0xfa014c0250566)) (q (w 0x94014898f004e 0x96012803b000e 0x1db4003810f0001 0x943b5858f13ee) (w 0x1edc0184001803e 0x43b384250156 0x1c01a8007004a 0x60128039004a)))) (q (q (q (w 0x3c365800b0db1 0x1ff428187d0803f 0x11bc3a185e9000a 0x24003810f064a) (w 0x407b827b001e 0x1dcc054801e800b 0x3c02880050013 0x76212801c800b)) (q (w 0x14003803f003e 0x406a8006800b 0xcc41d48382804b 0x1d4c00988110a1e) (w 0x4e003810f02c2 0x85404d83f112c9 0x19643f040278912 0x19b4009807102b2))) (q (q (w 0x185c2ef86190bf6 0x1c0878161012a 0xc02f40138002 0x32001c007021e) (w 0x1c08780130ca6 0x1db400080f7030e 0x108419684e4801b 0x176c37682b902be)) (q (w 0xc2f4861300b6 0x3dc2d7846f0116 0x61c003810f02c2 0x413d832508fe) (w 0x74365400d801a 0x1c006803f000e 0xe0c39087548053 0xac035871b0ea6))))) (q (q (q (q (w 0x157c02d816707fa 0x184c30c81650a72 0x162c07b827b0006 0x58400081870022) (w 0x5a001c007021e 0xdd40e2850b087e 0xc0bb83d303d6 0x9ec08781610022)) (q (w 0x3401f8425030e 0xa400080f7000e 0xc00e86d28007 0x14003800d007e) (w 0x27c422184b28007 0x64017801b03a2 0x4003810f02c2 0x11bc05888030b16))) (q (q (w 0x1d04003803f001b 0x142c580030e76 0x1400e86c4800b 0x4a001c003000e) (w 0x1db403881cb0122 0x1d2002c0010012 0x1a54365810307f2 0x36400184a3000a)) (q (w 0x8c3b44005800e 0xacc0878161000a 0x1c00180090eda 0x1e7c003803f0002) (w 0x85400a40058006 0x83c00f40098912 0x1400187a101be 0x32008c007001e)))) (q (q (q (w 0x1400182b30b16 0x44002808b001b 0x7a008c007007e 0x1e1c01282eb0106) (w 0x1c00780050016 0x1c01f800d0006 0x600080110286 0x1c00080330005)) (q (w 0x116a001c03d0003 0xcd2002c0010316 0x422c82ff043e 0x12dc00083aa800f) (w 0x425b400b8002 0xf4134869c801b 0xf4356400f8002 0x1fd426840118002))) (q (q (w 0x42c1b281a70f72 0x10c08f40138d66 0x14c407284410886 0x16bc40188e70162) (w 0x56000858b08de 0x42e980e5000d 0x5400786ae800f 0x1cdc00580130986)) (q (w 0x4008803d0566 0x417f8008801f 0x3e00780048013 0x4e000819510b1) (w 0xb0415e819f0bd5 0x5e000845a802b 0xacc39b80b902d1 0x7f4024401981e2))))))) (q (q (q (q (q (w 0x1e7429486750cc6 0x6e2c587530f8e 0xae415b81a7033e 0x210408e80af0226) (w 0x403982b30e6e 0x91c10b8376803b 0x69c2bb81990346 0x18141aa401f80e6)) (q (w 0x18a401683010306 0x15dc0cc801f0146 0x42c58073034e 0x128c005801d0ed6) (w 0xae415b801a803b 0x4740578113033e 0xacc39b84a31082 0x7426180730016))) (q (q (w 0x10f426d401b8002 0x25c040804d009e 0x9dc00480270a56 0x1a5412680e505fe) (w 0x43c23f81570d96 0x12842718013080a 0x93400340098002 0x101400487670d96)) (q (w 0x1400e801b0002 0x22c00c4009801e 0xc041d3401388fe 0xc0431440199412) (w 0x20440c681250752 0xc44003401b8b16 0x1de436985bd000f 0x4c00d801909f6)))) (q (q (q (w 0x1cdc25180730ea6 0x3c4130858b0566 0x3c00480050016 0x3e4cf80148013) (w 0x4e000800902e5 0x4c00ac00108a5 0x76004873a8027 0xfec14287990271)) (q (w 0x110c072840d0c82 0x1f6c0f380b10882 0x128c2c5846f0b5e 0x43a087370016) (w 0x43c214807301d6 0x4c39e801d000a 0x6400d401f8012 0x1e7200dc58b00e6))) (q (q (w 0x6c23986c5000e 0x1d0439b84a30086 0x1164072800b08fe 0x4c00f80050002) (w 0x36c00a8009003a 0x1600084530012 0xaaa003c00105fd 0x407240098002)) (q (w 0x6e00082868027 0x117a00ec00104b1 0x4178401f8002 0x9600085308047) (w 0x82013c0010c95 0x40c440218002 0xae00081848053 0x5ca016c0010325))))) (q (q (q (q (w 0x1c00440018002 0x88c00380528013 0x722017c0170056 0x4c004402b8056) (w 0x1b2c011802e8013 0x4600280110ece 0x22011c20502a5 0x2222011c0230ace)) (q (w 0x5c00980090052 0x5e0018429000a 0xfec0218799023d 0x110c21480130042) (w 0x1e7405880250882 0x11bc22688e71006 0x44005858b0006 0x1484101802a8017))) (q (q (w 0x148c0f28223040a 0xacc006802711ce 0x17440168085039e 0x202437b4013800a) (w 0x4c000801b0af2 0x140018085005a 0x8c224826c8003 0x440058001039e)) (q (w 0x400a80da8003 0x343bf40018016 0x63400740038002 0x1d4c2e180190c82) (w 0x3c4130801700e6 0x1de43a68011028e 0x43ba80030b16 0x5439e4003800a)))) (q (q (w 0x8a001c0010006 0x1ddc00881470892 0x2e0018001039e 0x1744005801d0e79) (w 0x7a000c0010006 0x1c22c80090ae6 0x1000a 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h36 h44 h52 h58 h59 h63 h64 h78 h80 h92 h96 h100 h106 h107 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2677677 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 (R Z1059 u5 5) 21),(R u57 Z2083 57),Z3489⟩,⟨(R Z191 u100 100),(R u57 Z1248 57),Z2437,Z3854⟩,⟨Z543,(R u96 Z1539 96),(R u101 (R u85 Z2736 85) 101),Z4007⟩,⟨Z906,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R (R Z3100 u92 92) u122 122),Z4142⟩⟩,⟨⟨Z35,(R u21 Z1085 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3551⟩,⟨Z353,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2516 121),Z3921⟩,⟨Z600,(R u96 Z1587 96),Z2804,Z4034⟩,⟨Z942,(R u101 (R Z1904 u69 69) 101),Z3178,Z942⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1143 21),Z2329,Z3661⟩,⟨Z455,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2593 u122 122),(R Z3963 u15 15)⟩,⟨(R u78 Z714 78),(R u37 (R u1 Z1677 1) 37),(R u120 Z2902 120),Z4059⟩,⟨Z980,(R u37 Z1960 37),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z980⟩⟩,⟨⟨Z149,(R u120 Z1215 120),(R u106 (R u78 Z2373 78) 106),Z3756⟩,⟨(R u78 Z502 78),(R u85 Z1475 85),Z2646,Z3984⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1770 36),(R u121 Z2935 121),Z4098⟩,⟨Z1022,Z2009,Z3325,Z1022⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u85 Z1065 85),(R u106 Z2147 106),Z3501⟩,⟨(R u78 Z290 78),(R u121 Z1268 121),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3897 u15 15)⟩,⟨Z555,(R u78 Z1543 78),Z2753,Z4014⟩,⟨Z923,(R u37 Z1876 37),Z3105,Z4149⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1107 85),(R (R Z2274 u100 100) u107 107),Z3603⟩,⟨(R Z404 u80 80),(R (R Z1336 u92 92) u122 122),Z2560,Z3926⟩,⟨(R (R Z616 u80 80) u92 92),(R u96 Z1636 96),(R Z2829 u56 56),Z4041⟩,⟨Z946,(R u37 Z1908 37),(R (R Z3182 u64 64) u190 190),Z946⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1157 85),(R (R Z2354 u14 14) u42 42),Z3668⟩,⟨(R (R Z481 u14 14) u42 42),(R Z1389 u92 92),Z2610,(R Z3968 u15 15)⟩,⟨(R (R u78 Z721 78) u80 80),(R u101 (R u65 Z1703 65) 101),(R u120 Z2907 120),(R Z4083 u107 107)⟩,⟨Z988,(R u37 Z1971 37),(R u120 Z3304 120),Z988⟩⟩,⟨⟨(R u36 Z156 36),(R u96 Z1219 96),Z2383,Z3773⟩,⟨Z515,Z1496,(R u120 Z2678 120),Z3990⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1775 36),(R u121 Z2939 121),(R Z4125 u107 107)⟩,⟨(R Z1037 u92 92),(R u36 Z2024 36),Z3412,(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1073 85),(R (R u106 Z2168 106) u122 122),Z3519⟩,⟨Z331,(R u121 Z1280 121),Z2482,Z3902⟩,⟨Z566,Z1553,(R Z2777 u56 56),Z4021⟩,⟨Z927,(R u101 Z1889 101),(R u63 (R u57 Z3117 57) 63),Z4157⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1112 85),(R u37 Z2284 37),Z3612⟩,⟨(R u1 Z414 1),(R (R Z1340 u92 92) u122 122),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3932⟩,⟨(R u78 Z645 78),(R u96 (R Z1654 u92 92) 96),Z2851,Z4045⟩,⟨Z959,(R u101 Z1932 101),(R Z3207 u122 122),Z959⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1168 85),(R u106 (R u78 Z2362 78) 106),Z3701⟩,⟨(R u78 Z491 78),Z1393,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3974 u15 15)⟩,⟨(R Z773 u80 80),(R u36 Z1725 36),(R u120 Z2911 120),Z4088⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1985 101),(R u120 (R u96 Z3308 96) 120),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 Z160 36),(R u96 Z1225 96),(R u63 Z2390 63),Z3816⟩,⟨Z522,(R (R Z1521 u14 14) u32 32),(R u120 Z2686 120),(R Z3998 u107 107)⟩,⟨Z894,Z1810,(R u121 Z2943 121),(R Z4130 u107 107)⟩,⟨(R Z1041 u92 92),(R u120 Z2047 120),Z3427,(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1078 21),Z2185,Z3525⟩,⟨Z343,Z1296,(R Z2487 u80 80),Z3913⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u96 Z1580 96),(R u120 Z2793 120),Z4028⟩,⟨Z932,(R u101 Z1894 101),(R u121 Z3150 121),Z932⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1133 21),(R Z2299 u173 173),Z3639⟩,⟨(R u65 Z434 65),Z1358,(R Z2588 u122 122),Z3937⟩,⟨(R u78 Z654 78),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u120 Z2890 120),Z4052⟩,⟨Z970,(R u101 Z1938 101),(R u63 Z3231 63),Z970⟩⟩,⟨⟨(R u65 Z128 65),Z1182,(R u106 (R u78 Z2368 78) 106),Z3747⟩,⟨(R u106 (R u78 Z498 78) 106),(R u21 Z1455 21),Z2642,(R Z3979 u15 15)⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u106 Z1756 106),(R u57 Z2926 57),Z4092⟩,⟨Z1016,(R u101 Z1996 101),Z3319,Z1016⟩⟩,⟨⟨Z178,Z1235,Z2412,Z3822⟩,⟨(R Z534 u15 15),(R u96 Z1530 96),(R u37 (R u21 Z2710 21) 37),Z4002⟩,⟨Z899,(R u36 Z1825 36),(R u121 Z3029 121),Z4135⟩,⟨(R u21 Z1049 21),(R Z2059 u100 100),Z3470,(R u21 Z1049 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1060 85),(R Z2086 u42 42),Z3491⟩,⟨(R u78 Z284 78),(R u57 Z1251 57),Z2439,Z3866⟩,⟨Z544,(R u96 (R u78 Z1540 78) 96),(R u101 (R u85 Z2742 85) 101),Z4008⟩,⟨Z908,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R (R Z3101 u92 92) u122 122),Z4143⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1103 85),(R u106 Z2261 106),Z3560⟩,⟨Z373,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2541,Z3922⟩,⟨(R (R Z612 u80 80) u92 92),Z1591,Z2806,Z4036⟩,⟨Z943,Z1905,(R (R (R Z3179 u58 58) u64 64) u190 190),Z943⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1144 21),Z2332,Z3663⟩,⟨Z459,Z1384,Z2594,(R Z3964 u15 15)⟩,⟨(R (R u78 Z718 78) u80 80),(R u37 (R u1 Z1678 1) 37),(R u120 Z2903 120),Z4060⟩,⟨Z982,(R u37 Z1961 37),(R u120 Z3301 120),Z982⟩⟩,⟨⟨(R u36 Z150 36),(R u96 Z1216 96),(R u106 (R u78 Z2374 78) 106),Z3765⟩,⟨(R u106 (R u78 Z503 78) 106),(R u85 Z1482 85),(R u120 Z2674 120),Z3985⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1771 36),(R u121 Z2936 121),Z4099⟩,⟨Z1025,Z2011,Z3326,Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u85 Z1066 85),(R (R u106 Z2164 106) u122 122),Z3505⟩,⟨(R u78 Z291 78),(R u121 Z1271 121),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3899⟩,⟨(R Z560 u107 107),Z1544,Z2770,Z4017⟩,⟨Z924,(R u37 Z1879 37),(R u63 (R u57 Z3106 57) 63),Z4151⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1108 85),Z2276,Z3606⟩,⟨(R Z405 u80 80),(R (R Z1337 u92 92) u122 122),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3927⟩,⟨(R (R Z617 u80 80) u92 92),(R u96 Z1641 96),(R u120 Z2838 120),Z4042⟩,⟨Z954,(R u37 Z1910 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z954⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1159 85),(R u106 Z2356 106),Z3670⟩,⟨(R (R Z484 u14 14) u42 42),(R Z1390 u92 92),Z2613,(R (R Z3971 u15 15) u107 107)⟩,⟨(R (R u78 Z723 78) u80 80),(R u101 (R u65 Z1704 65) 101),(R u120 Z2908 120),(R Z4084 u107 107)⟩,⟨Z989,(R u37 Z1972 37),(R u120 (R u96 Z3305 96) 120),Z989⟩⟩,⟨⟨(R u36 Z157 36),(R u96 Z1222 96),(R u63 Z2385 63),Z3774⟩,⟨Z516,Z1500,(R u120 Z2680 120),Z3991⟩,⟨(R u85 (R u65 Z873 65) 85),Z1782,(R u121 Z2940 121),(R Z4126 u107 107)⟩,⟨Z1038,(R u36 Z2029 36),Z3415,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 (R Z1075 u69 69) 85),(R (R u106 Z2169 106) u122 122),Z3521⟩,⟨Z332,Z1282,(R Z2484 u80 80),Z3905⟩,⟨Z567,(R u63 Z1566 63),(R u120 Z2790 120),(R Z4024 u107 107)⟩,⟨Z928,(R u101 Z1890 101),(R u63 (R u57 Z3118 57) 63),Z4158⟩⟩,⟨⟨(R u65 Z65 65),Z1129,(R u37 Z2285 37),Z3613⟩,⟨(R u1 Z415 1),Z1341,Z2579,Z3933⟩,⟨(R u78 Z647 78),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R Z2858 u127 127),Z4047⟩,⟨Z962,(R u101 Z1934 101),(R Z3209 u122 122),Z962⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1170 85),(R u78 Z2365 78),Z3703⟩,⟨(R u106 (R u78 Z492 78) 106),Z1447,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3975 u15 15)⟩,⟨(R Z774 u80 80),(R u36 Z1728 36),(R u57 Z2923 57),Z4089⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1986 101),(R u120 (R u96 Z3310 96) 120),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 Z161 36),(R u120 (R u96 Z1226 96) 120),(R u63 Z2394 63),Z3817⟩,⟨Z528,(R (R Z1524 u14 14) u32 32),(R u120 Z2691 120),Z3999⟩,⟨Z896,(R (R Z1813 u100 100) u107 107),(R u121 Z2944 121),(R Z4131 u107 107)⟩,⟨(R u21 Z1044 21),(R u120 Z2051 120),Z3428,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1080 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3545⟩,⟨Z346,Z1305,Z2488,Z3915⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u96 Z1582 96),(R u120 Z2794 120),Z4029⟩,⟨Z934,(R u101 Z1896 101),(R Z3155 u127 127),Z934⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1140 21),(R u101 Z2304 101),Z3641⟩,⟨(R u65 Z437 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2589 u122 122),Z3938⟩,⟨(R Z670 u69 69),Z1659,(R u120 Z2896 120),(R Z4055 u107 107)⟩,⟨Z971,Z1957,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z971⟩⟩,⟨⟨(R u65 Z129 65),Z1194,(R u78 Z2370 78),Z3749⟩,⟨Z499,(R u21 Z1456 21),Z2643,Z3981⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u106 Z1758 106),(R u57 Z2927 57),Z4093⟩,⟨Z1018,(R u101 Z1997 101),Z3321,Z1018⟩⟩,⟨⟨Z181,(R u57 Z1239 57),Z2417,Z3823⟩,⟨(R Z538 u15 15),(R u78 Z1536 78),(R u37 (R u21 Z2716 21) 37),Z4003⟩,⟨Z901,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u121 Z3040 121),Z4136⟩,⟨(R u21 Z1050 21),Z2064,Z3473,(R u21 Z1050 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1062 85),(R u121 (R u106 Z2096 106) 121),Z3495⟩,⟨(R u78 Z287 78),Z1256,Z2444,Z3868⟩,⟨Z546,(R u96 Z1541 96),(R u101 (R u85 Z2745 85) 101),Z4012⟩,⟨Z920,(R u37 Z1873 37),(R (R Z3102 u92 92) u122 122),Z4145⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1104 85),(R u106 Z2262 106),Z3598⟩,⟨(R Z401 u80 80),Z1319,Z2547,Z3923⟩,⟨(R Z613 u80 80),Z1596,(R u63 Z2823 63),Z4037⟩,⟨Z944,(R u37 Z1906 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z944⟩⟩,⟨⟨(R u1 Z92 1),(R Z1154 u151 151),Z2343,Z3665⟩,⟨Z462,Z1387,Z2606,(R Z3965 u15 15)⟩,⟨(R (R u78 Z719 78) u80 80),(R u101 (R u65 Z1692 65) 101),(R u120 Z2904 120),Z4062⟩,⟨Z983,(R u37 Z1969 37),Z3302,Z983⟩⟩,⟨⟨(R u36 Z151 36),(R u120 (R u96 Z1217 96) 120),(R u78 Z2375 78),Z3767⟩,⟨(R u106 (R u78 Z504 78) 106),(R u85 Z1487 85),Z2675,Z3986⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1773 36),(R u121 Z2937 121),Z4100⟩,⟨Z1028,(R u36 Z2016 36),Z3327,Z1028⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1068 85),(R (R u106 Z2166 106) u122 122),Z3506⟩,⟨(R u78 Z293 78),(R u121 Z1274 121),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3900⟩,⟨(R Z562 u107 107),(R u78 Z1545 78),Z2771,Z4018⟩,⟨Z925,(R u37 Z1885 37),(R u57 Z3111 57),Z4152⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1109 85),(R u37 Z2278 37),Z3608⟩,⟨Z406,(R (R Z1338 u92 92) u122 122),(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3930 u107 107)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u96 Z1647 96),(R u120 Z2839 120),Z4043⟩,⟨Z956,(R u37 Z1911 37),(R Z3205 u122 122),Z956⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1166 85),(R u78 Z2359 78),Z3689⟩,⟨(R u78 Z486 78),(R Z1391 u92 92),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3972 u15 15)⟩,⟨Z763,Z1712,(R u120 Z2909 120),Z4085⟩,⟨Z992,(R u37 Z1974 37),(R u96 Z3306 96),Z992⟩⟩,⟨⟨Z158,(R u120 (R u96 Z1223 96) 120),Z2387,Z3810⟩,⟨Z520,Z1507,Z2682,Z3992⟩,⟨(R u85 (R u65 Z875 65) 85),Z1785,(R u121 Z2941 121),(R Z4127 u107 107)⟩,⟨(R Z1039 u92 92),(R Z2035 u56 56),Z3417,(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1076,Z2181,Z3522⟩,⟨Z334,Z1288,(R Z2485 u80 80),(R Z3908 u107 107)⟩,⟨Z570,(R u63 Z1571 63),(R u120 Z2791 120),Z4025⟩,⟨Z929,(R u101 Z1891 101),(R u121 Z3137 121),Z4159⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1130 21),(R u37 Z2287 37),Z3632⟩,⟨(R u1 Z421 1),Z1353,Z2583,Z3934⟩,⟨(R u78 Z648 78),(R u96 (R Z1656 u80 80) 96),(R u120 Z2886 120),Z4048⟩,⟨Z967,(R u101 Z1936 101),(R Z3210 u122 122),Z967⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1171 85),(R u106 Z2366 106),Z3706⟩,⟨(R u78 Z496 78),(R u21 Z1449 21),Z2630,(R Z3976 u15 15)⟩,⟨(R Z775 u80 80),(R Z1737 u42 42),(R u57 Z2924 57),Z4090⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1987 101),Z3317,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z172,(R u120 Z1227 120),(R u63 Z2399 63),Z3820⟩,⟨Z532,(R u96 Z1527 96),(R Z2697 u100 100),Z4000⟩,⟨Z897,(R u36 Z1819 36),(R (R u121 Z2945 121) u122 122),Z4133⟩,⟨(R u21 Z1045 21),(R u120 Z2053 120),Z3443,(R u21 Z1045 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1081 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3546⟩,⟨(R Z348 u69 69),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2490 57),(R Z3919 u15 15)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u96 Z1584 96),Z2796,Z4031⟩,⟨Z936,(R u101 Z1898 101),Z3158,Z936⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1141 21),(R u101 Z2317 101),Z3644⟩,⟨(R u65 Z443 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2591 u122 122),(R Z3961 u15 15)⟩,⟨(R u78 Z702 78),(R u37 (R u1 Z1666 1) 37),(R u120 Z2897 120),Z4056⟩,⟨Z972,Z1958,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z972⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1206 u32 32) u56 56),(R u78 Z2371 78),Z3752⟩,⟨(R u106 Z500 106),(R u21 Z1458 21),Z2644,Z3982⟩,⟨Z830,(R Z1761 u100 100),(R u57 Z2928 57),Z4094⟩,⟨Z1019,(R u101 Z1998 101),Z3322,Z1019⟩⟩,⟨⟨Z184,(R u57 Z1242 57),(R (R Z2429 u107 107) u127 127),Z3824⟩,⟨Z539,(R u96 Z1537 96),(R u37 (R u21 Z2719 21) 37),Z4004⟩,⟨Z903,(R (R (R u36 Z1840 36) u44 44) u164 164),(R (R Z3050 u107 107) u127 127),Z4138⟩,⟨(R u21 Z1053 21),(R u57 Z2076 57),Z3475,(R u21 Z1053 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1064 85),(R u121 (R u106 Z2100 106) 121),Z3500⟩,⟨(R u78 Z288 78),(R u121 Z1265 121),Z2450,Z3895⟩,⟨Z550,(R u96 (R u78 Z1542 78) 96),(R u101 (R u85 Z2746 85) 101),Z4013⟩,⟨Z922,(R u37 Z1875 37),(R (R Z3104 u92 92) u122 122),Z4146⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1106 85),(R u106 Z2265 106),Z3601⟩,⟨(R Z403 u80 80),Z1331,Z2548,Z3924⟩,⟨(R (R Z614 u80 80) u92 92),(R u96 Z1634 96),(R u63 Z2824 63),(R Z4040 u107 107)⟩,⟨Z945,(R u37 Z1907 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z945⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1156 85),(R (R Z2351 u14 14) u42 42),Z3666⟩,⟨Z473,(R Z1388 u92 92),Z2607,(R Z3967 u15 15)⟩,⟨(R (R u78 Z720 78) u80 80),(R u101 (R u65 Z1698 65) 101),(R u120 Z2906 120),Z4063⟩,⟨Z985,(R u37 Z1970 37),(R u96 Z3303 96),Z985⟩⟩,⟨⟨Z155,(R u120 Z1218 120),Z2382,Z3769⟩,⟨Z512,(R u85 Z1488 85),Z2677,Z3989⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1774 36),(R u121 Z2938 121),(R Z4124 u107 107)⟩,⟨(R Z1036 u92 92),(R u36 Z2022 36),Z3328,(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1069 85),(R (R u106 Z2167 106) u122 122),Z3517⟩,⟨(R Z296 u69 69),(R u121 Z1277 121),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3901⟩,⟨Z565,(R u78 Z1546 78),(R Z2776 u56 56),Z4020⟩,⟨Z926,(R u37 (R Z1888 u5 5) 37),(R u57 Z3112 57),Z4156⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1111 85),(R u37 Z2281 37),Z3611⟩,⟨(R u1 Z408 1),(R Z1339 u122 122),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3931⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u120 Z2842 120),Z4044⟩,⟨Z957,(R u37 Z1913 37),(R Z3206 u122 122),Z957⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1167 85),(R u106 Z2361 106),Z3697⟩,⟨(R u106 Z489 106),(R Z1392 u92 92),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3973 u15 15)⟩,⟨(R Z771 u80 80),(R u36 Z1724 36),(R u120 Z2910 120),Z4086⟩,⟨(R (R Z1010 u28 28) u148 148),(R Z1983 u167 167),(R u120 Z3307 120),(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨(R u36 Z159 36),(R u120 Z1224 120),(R u63 Z2388 63),Z3811⟩,⟨Z521,Z1518,(R u120 Z2684 120),(R Z3997 u107 107)⟩,⟨Z883,Z1791,(R u121 Z2942 121),(R Z4128 u107 107)⟩,⟨(R Z1040 u92 92),(R u120 Z2045 120),Z3424,(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1077 21),Z2183,Z3524⟩,⟨Z335,Z1294,(R Z2486 u80 80),Z3909⟩,⟨Z576,(R (R Z1574 u15 15) u32 32),(R u120 Z2792 120),Z4027⟩,⟨Z930,(R u101 Z1892 101),(R u121 Z3138 121),Z4165⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1131 21),(R u37 Z2291 37),Z3635⟩,⟨(R Z429 u137 137),Z1355,Z2586,Z3935⟩,⟨(R u78 Z650 78),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u120 Z2888 120),Z4051⟩,⟨Z969,(R u101 Z1937 101),(R u63 Z3227 63),Z969⟩⟩,⟨⟨(R u65 Z127 65),Z1180,(R u106 Z2367 106),Z3742⟩,⟨(R u78 Z497 78),(R u21 Z1452 21),Z2641,(R Z3978 u15 15)⟩,⟨Z795,(R u106 Z1755 106),(R u57 Z2925 57),Z4091⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1995 101),Z3318,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z175,(R u120 (R u96 Z1228 96) 120),(R Z2404 u15 15),Z3821⟩,⟨(R Z533 u15 15),(R u96 (R u78 Z1529 78) 96),Z2700,Z4001⟩,⟨Z898,(R u36 Z1822 36),(R u121 Z3027 121),Z4134⟩,⟨(R u21 Z1046 21),(R u120 Z2057 120),Z3445,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1083 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3550⟩,⟨(R Z349 u69 69),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2511,Z3920⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u96 Z1585 96),Z2797,Z4032⟩,⟨Z941,(R u101 Z1901 101),Z3166,Z941⟩⟩,⟨⟨Z88,(R u21 Z1142 21),Z2325,Z3645⟩,⟨(R u65 Z446 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2592 u122 122),(R Z3962 u15 15)⟩,⟨(R u78 Z705 78),(R u37 (R u1 Z1672 1) 37),(R u120 Z2898 120),Z4058⟩,⟨Z979,(R u37 Z1959 37),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z979⟩⟩,⟨⟨Z141,(R u96 Z1213 96),(R u106 Z2372 106),Z3755⟩,⟨(R u106 Z501 106),(R Z1470 u157 157),Z2645,Z3983⟩,⟨(R u21 (R u1 Z836 1) 21),Z1765,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4097⟩,⟨Z1021,(R u101 Z1999 101),Z3323,Z1021⟩⟩,⟨⟨(R Z189 u100 100),(R u57 Z1245 57),Z2435,Z3825⟩,⟨Z541,(R u96 (R u78 Z1538 78) 96),(R u37 (R u21 Z2720 21) 37),Z4006⟩,⟨Z904,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3052,Z4139⟩,⟨(R u21 Z1057 21),(R u57 Z2080 57),Z3488,(R u21 Z1057 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
