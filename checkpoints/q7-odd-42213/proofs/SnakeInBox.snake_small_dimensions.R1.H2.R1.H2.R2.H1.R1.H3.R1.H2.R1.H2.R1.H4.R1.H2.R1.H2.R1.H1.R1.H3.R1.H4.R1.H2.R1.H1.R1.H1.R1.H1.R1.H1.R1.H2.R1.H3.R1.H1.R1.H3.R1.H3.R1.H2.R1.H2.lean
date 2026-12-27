import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2652260 : Store4 := (node (node (node (node (node (lf 57349) (lf 106114751783081) (lf 6510338139) (lf 3285391)) (node (lf 113809185431687) (lf 1548349) (lf 893035) (lf 11275075624)) (node (lf 7010483411371519295630) (lf 1614019) (lf 1007667) (lf 131956831289446)) (node (lf 8560081976655523119240) (lf 7449731143) (lf 3227927) (lf 8560081976655523119240))) (node (node (lf 1089541) (lf 8855301943827497320592) (lf 14967062686) (lf 15771762704)) (node (lf 7674638247921714299016) (lf 8389107757) (lf 110016382146554406048989228) (lf 131953475846196)) (node (lf 1351717) (lf 12027664488512300269574) (lf 1007675) (lf 1351717)) (node (lf 1532067) (lf 12396644407632502292496) (lf 3244331) (lf 1532067))) (node (node (lf 4764803079) (lf 99517816152213) (lf 55531914428452) (lf 138549069316126)) (node (lf 3556941843) (lf 11732417495893935505438) (lf 62129856897071) (lf 15301640259)) (node (lf 125906229502117) (lf 630851) (lf 1153060609606910140) (lf 125906229502117)) (node (lf 12684992653) (lf 14832672917) (lf 3195205) (lf 12684992653))) (node (node (lf 1140924423) (lf 104465551376534) (lf 1071984270166999238) (lf 15302156388)) (node (lf 10671546503) (lf 141300197744817) (lf 62129722499121) (lf 1925206)) (node (lf 15503515783) (lf 7315529805) (lf 3195139) (lf 15503515783)) (node (lf 8781505959783715618958) (lf 14967070875) (lf 3211601) (lf 8781505959783715618958)))) (node (node (node (lf 286727) (lf 132504104607919) (lf 53332690001951) (lf 3187075)) (node (lf 113811198828687) (lf 4094124085) (lf 1941739) (lf 15771959336)) (node (lf 8191210140077751713934) (lf 1613893) (lf 67076786634802) (lf 16912449643)) (node (lf 385069) (lf 4058707078566841466894) (lf 3277083) (lf 385069))) (node (node (lf 1409392645) (lf 11289668610479358230546) (lf 6510329948) (lf 10940039198)) (node (lf 1543675923) (lf 139100906021045) (lf 132507057823949) (lf 12885606464)) (node (lf 55528894308389) (lf 15503777927) (lf 1135045110511911098) (lf 55528894308389)) (node (lf 3288703013) (lf 132505178595473) (lf 3178801) (lf 3288703013))) (node (node (lf 4765048839) (lf 846777897163571364) (lf 1062977070778040516) (lf 12080930868)) (node (lf 3556941829) (lf 12953575583) (lf 7449927727) (lf 876611)) (node (lf 8412526040113556504708) (lf 1695949) (lf 8255168575) (lf 8412526040113556504708)) (node (lf 4228259887) (lf 52232641372183) (lf 3162439) (lf 4228259887))) (node (node (lf 2751602697) (lf 106115288703145) (lf 1071983720075411622) (lf 1925155)) (node (lf 1476558856) (lf 141300197695665) (lf 62129655382064) (lf 15435874400)) (node (lf 22542605918217) (lf 5167947789) (lf 3293443) (lf 22542605918217)) (node (lf 62126769446959) (lf 6510321755) (lf 3162451) (lf 62126769446959)))) (node (node (node (lf 1335429) (lf 132504104607917) (lf 6376087639) (lf 10939924496)) (node (lf 44531361882121) (lf 4362575925) (lf 1941613) (lf 12080144436)) (node (lf 303139) (lf 1876165) (lf 1859795) (lf 303139)) (node (lf 385059) (lf 8781650092566125265038) (lf 3326245) (lf 385059))) (node (node (lf 10000343173) (lf 1532083) (lf 6913040483) (lf 10603749406)) (node (lf 10403094675) (lf 139100905971885) (lf 132507057627309) (lf 12885778496)) (node (lf 88253503491431971867082756) (lf 1908935) (lf 68727664771132) (lf 88253503491431971867082756)) (node (lf 7315234853) (lf 6107619411) (lf 3277107) (lf 7315234853))) (node (node (lf 13355786375) (lf 846777897163456660) (lf 1062977070777794724) (lf 1597475)) (node (lf 1237015) (lf 1581121) (lf 132507191861423) (lf 16107044931)) (node (lf 10846892702916925472774) (lf 1794255) (lf 8188051518) (lf 10846892702916925472774)) (node (lf 7449600047) (lf 51682885550102) (lf 3342663) (lf 7449600047))) (node (node (lf 11342520455) (lf 8254890043) (lf 16175145191) (lf 16107462768)) (node (lf 6107127827) (lf 9445602264933595480224) (lf 9445818464107210014928) (lf 16912449632)) (node (lf 26391030841352) (lf 15906480325) (lf 3178761) (lf 26391030841352)) (node (lf 35737416605713) (lf 8389402717) (lf 3162467) (lf 35737416605713)))) (node (node (node (lf 1597575) (lf 132503030800529) (lf 6376054815) (lf 9664380944)) (node (lf 97316511015049) (lf 8389140541) (lf 68727060930637) (lf 125356405981236)) (node (lf 1351843) (lf 15369543813) (lf 1024123) (lf 1351843)) (node (lf 1532077) (lf 62127843434513) (lf 3309863) (lf 1532077))) (node (node (lf 13221798021) (lf 32988906012708) (lf 1876069) (lf 126454441230366)) (node (lf 7748434236364146507923) (lf 4362592303) (lf 9298240007368015970476) (lf 704579)) (node (lf 125905692598437) (lf 1908945) (lf 141304224653533) (lf 125905692598437)) (node (lf 15906250925) (lf 1728659) (lf 3309887) (lf 15906250925))) (node (node (lf 13355901063) (lf 104465954128038) (lf 60480052543526) (lf 1335382)) (node (lf 5838725143) (lf 4362584112) (lf 1974385) (lf 786518)) (node (lf 15503532199) (lf 1053962173398220994) (lf 17249042624) (lf 15503532199)) (node (lf 12819226791) (lf 6376087635) (lf 3260747) (lf 12819226791))) (node (node (lf 1155085) (lf 16845889723) (lf 132506789388457) (lf 105564391079976)) (node (lf 32987093827596) (lf 565315) (lf 9445818464106941382832) (lf 131956697071716)) (node (lf 128104984289447) (lf 5436465223) (lf 3195149) (lf 128104984289447)) (node (lf 62126769446953) (lf 16980353229) (lf 3309933) (lf 62126769446953))))) (node (node (node (node (lf 155653) (lf 97318524493969) (lf 53332690034719) (lf 3309935)) (node (lf 96217938927759) (lf 35738222026805) (lf 909419) (lf 125355600674856)) (node (lf 8191075032088930599054) (lf 1630403) (lf 811091) (lf 138553901154406)) (node (lf 8560118005452542083208) (lf 5302181903) (lf 3277079) (lf 8560118005452542083208))) (node (node (lf 1409359877) (lf 1466419) (lf 14966964382) (lf 131951059927056)) (node (lf 7674638256168252850316) (lf 95509714830349899919687724) (lf 110016824881924623630434348) (lf 138550545711156)) (node (lf 29140078370853) (lf 12027736546106338197510) (lf 16980599003) (lf 29140078370853)) (node (lf 1925307) (lf 12396716465226540220432) (lf 3260715) (lf 1925307))) (node (node (lf 2617368583) (lf 103916265447573) (lf 59380406452260) (lf 11274616867)) (node (lf 172037) (lf 12953575611) (lf 7584211023) (lf 15302418532)) (node (lf 125906229436549) (lf 745549) (lf 1153060609606779068) (lf 125906229436549)) (node (lf 15906349229) (lf 120960373522580) (lf 3227973) (lf 15906349229))) (node (node (lf 2751537159) (lf 12953526453) (lf 1071984270166999206) (lf 15435874339)) (node (lf 86871553228934) (lf 106115557171377) (lf 62129789829200) (lf 16107044950)) (node (lf 8486285992611741450374) (lf 5436448781) (lf 3227907) (lf 8486285992611741450374)) (node (lf 1450033) (lf 14698569883) (lf 3260753) (lf 1450033)))) (node (node (node (lf 548883) (lf 106114751766697) (lf 6510338127) (lf 3219847)) (node (lf 927828394321764486) (lf 68723570860085) (lf 1958123) (lf 131952670539816)) (node (lf 106113677910161) (lf 1459208065340948484) (lf 2056419) (lf 16913358972)) (node (lf 368675) (lf 14966989007) (lf 3178789) (lf 368675))) (node (node (lf 2483200005) (lf 1482931) (lf 6510329936) (lf 92369580261406)) (node (lf 3422724115) (lf 106115557138605) (lf 132507057823917) (lf 12885688384)) (node (lf 55528088969221) (lf 127007486173319) (lf 2072701) (lf 55528088969221)) (node (lf 4094042157) (lf 16174948557) (lf 3211569) (lf 4094042157))) (node (node (lf 9597689991) (lf 846777897163571348) (lf 1062977070778040484) (lf 12885426211)) (node (lf 12147925139) (lf 106115691307167) (lf 110620845065368920025317422) (lf 1925187)) (node (lf 1368103) (lf 1679555) (lf 7449862207) (lf 1368103)) (node (lf 7449485359) (lf 51682885648454) (lf 3211591) (lf 7449485359))) (node (node (lf 9740061023700435124228) (lf 105565532881064) (lf 132506789404901) (lf 1335403)) (node (lf 180232) (lf 7121298999747529801888) (lf 141303419347121) (lf 876640)) (node (lf 26940786647049) (lf 7315628109) (lf 3318163) (lf 26940786647049)) (node (lf 62125695688721) (lf 8389369947) (lf 3342685) (lf 62125695688721)))) (node (node (node (lf 1597573) (lf 132503030833297) (lf 52232909938719) (lf 92368640737296)) (node (lf 44533509398537) (lf 68723839311925) (lf 68727060930661) (lf 13087703092)) (node (lf 319523) (lf 1613957) (lf 1859763) (lf 319523)) (node (lf 10994736881380318609442) (lf 1712209) (lf 3211559) (lf 10994736881380318609442))) (node (node (lf 11074084997) (lf 1466515) (lf 106993846205060452603936802) (lf 10603905054)) (node (lf 14161191059) (lf 1135012671898730668) (lf 139104127590605) (lf 15772155968)) (node (lf 88255274378863047984037892) (lf 1712325) (lf 563017030879117372) (lf 88255274378863047984037892)) (node (lf 7315365933) (lf 5839151123) (lf 3326269) (lf 7315365933))) (node (node (lf 10134610055) (lf 12416606375) (lf 1892455) (lf 1335363)) (node (lf 2080563219) (lf 35738356260913) (lf 131407143362735) (lf 16107724912)) (node (lf 10847144907794593103878) (lf 1925327) (lf 7382745150) (lf 10847144907794593103878)) (node (lf 11879702695) (lf 6376104027) (lf 3162443) (lf 11879702695))) (node (node (lf 9731907717) (lf 4228341811) (lf 132506789404841) (lf 16912449571)) (node (lf 10404369013426501148690) (lf 9445602264933327044768) (lf 9445818464107210014896) (lf 126459138850916)) (node (lf 26391030824968) (lf 15906611405) (lf 3211529) (lf 26391030824968)) (node (lf 62126769446957) (lf 8389369933) (lf 3342691) (lf 62126769446957)))) (node (node (node (lf 1335443) (lf 132504104607889) (lf 6375989279) (lf 9664462864)) (node (lf 97317584773257) (lf 4094074925) (lf 68727060930605) (lf 126455917625396)) (node (lf 1368227) (lf 1630279) (lf 8389615707) (lf 1368227)) (node (lf 1925293) (lf 62128917192781) (lf 3326247) (lf 1925293))) (node (node (lf 1105927) (lf 32988906012692) (lf 59930162520101) (lf 10604077086)) (node (lf 1220629) (lf 4362592287) (lf 1957999) (lf 1597526)) (node (lf 99517145063557) (lf 1712265) (lf 141304224653501) (lf 99517145063557)) (node (lf 12684992677) (lf 1810643) (lf 3326271) (lf 12684992677))) (node (node (lf 13356032135) (lf 104465954128022) (lf 56631426072614) (lf 786467)) (node (lf 5838659591) (lf 4362567728) (lf 62129856946257) (lf 15301640278)) (node (lf 11745419399) (lf 1679437) (lf 17248944320) (lf 11745419399)) (node (lf 11745419407) (lf 6376087579) (lf 3293515) (lf 11745419407))) (node (node (lf 9887797121270329483268) (lf 12550824091) (lf 15638241449) (lf 11274838056)) (node (lf 50579279872012) (lf 581699) (lf 9445818463007429755056) (lf 138553766936676)) (node (lf 97318121808009) (lf 6376005711) (lf 3293453) (lf 97318121808009)) (node (lf 62125695639569) (lf 138553297944780) (lf 3342701) (lf 62125695639569))))) (node (node (node (node (lf 286725) (lf 132503030849705) (lf 53332690001999) (lf 3342703)) (node (lf 113810124972175) (lf 4362575931) (lf 876643) (lf 126455112319016)) (node (lf 8191210140627843104910) (lf 1728707) (lf 811059) (lf 16107044971)) (node (lf 8560118009301034123400) (lf 7449862223) (lf 3293463) (lf 8560118009301034123400))) (node (node (lf 2483101701) (lf 3959857203) (lf 53332690051153) (lf 138548129792016)) (node (lf 7674638256168252850312) (lf 106115557187765) (lf 110016824868412175078228012) (lf 12885450816)) (node (lf 55528357437477) (lf 15503843527) (lf 16980598971) (lf 55528357437477)) (node (lf 1053944579064430754) (lf 16174948559) (lf 3309867) (lf 1053944579064430754))) (node (node (lf 2617434119) (lf 101716973625493) (lf 130307497681061) (lf 11275624488)) (node (lf 434197) (lf 106115691405471) (lf 7584210991) (lf 15435874371)) (node (lf 6641602578041397330052) (lf 745551) (lf 1139548160517701820) (lf 6641602578041397330052)) (node (lf 1433647) (lf 52232641470535) (lf 3293509) (lf 1433647))) (node (node (lf 1140924421) (lf 12416622761) (lf 1044962122311188646) (lf 15436374118)) (node (lf 1476558856) (lf 141300197728441) (lf 62129789829168) (lf 16912449622)) (node (lf 1384489) (lf 6241755205) (lf 3252619) (lf 1384489)) (node (lf 35737416622121) (lf 1810525) (lf 3293521) (lf 35737416622121)))) (node (node (node (lf 9518817198302440767492) (lf 132503030833321) (lf 53332689936415) (lf 86871082516496)) (node (lf 1187857) (lf 8389107771) (lf 1925347) (lf 138549740404776)) (node (lf 10805821584) (lf 1679557) (lf 2056403) (lf 138554572243056)) (node (lf 483373) (lf 16040730831) (lf 3227941) (lf 483373))) (node (node (lf 4630683653) (lf 12550840499) (lf 6510313552) (lf 98966650126366)) (node (lf 1812127763) (lf 139101174472885) (lf 139104396091597) (lf 125357211287616)) (node (lf 55528894341157) (lf 1035941177349128326) (lf 68727664902236) (lf 55528894341157)) (node (lf 7315267629) (lf 16174948497) (lf 3326257) (lf 7315267629))) (node (node (lf 10134560903) (lf 828761849185206420) (lf 1044961022799544484) (lf 12886237248)) (node (lf 12147925125) (lf 12819325087) (lf 132507192058063) (lf 1597547)) (node (lf 56628003282983) (lf 1925325) (lf 8188182622) (lf 56628003282983)) (node (lf 4228243495) (lf 51682885648406) (lf 3227975) (lf 4228243495))) (node (node (lf 92918464454791) (lf 4228358203) (lf 15638257893) (lf 1925283)) (node (lf 163848) (lf 9445602264933595545776) (lf 132507057660081) (lf 1925216)) (node (lf 26391030841380) (lf 6241755149) (lf 3326211) (lf 26391030841380)) (node (lf 35737416605737) (lf 68725987057741) (lf 3318163) (lf 35737416605737)))) (node (node (node (lf 1204359) (lf 106114751733905) (lf 6376087583) (lf 98965710602256)) (node (lf 360314359609671688) (lf 4362575917) (lf 62129722662989) (lf 12080300084)) (node (lf 417827) (lf 15369543813) (lf 137454121795762) (lf 417827)) (node (lf 1433773) (lf 62128917192783) (lf 3227943) (lf 1433773))) (node (node (lf 11074117765) (lf 1482805) (lf 15504023779) (lf 10603986974)) (node (lf 14161207443) (lf 1564735) (lf 139104127590573) (lf 131954281152576)) (node (lf 99517413531813) (lf 1908933) (lf 68726725247036) (lf 99517413531813)) (node (lf 11879686309) (lf 12470404365078690807826) (lf 3211583) (lf 11879686309))) (node (node (lf 11208351879) (lf 12416508055) (lf 61029808136231) (lf 1597603)) (node (lf 5838659603) (lf 35738289143856) (lf 1080995317913600174) (lf 16912449603)) (node (lf 11745435815) (lf 1794243) (lf 141304224686273) (lf 11745435815)) (node (lf 12819243183) (lf 6241869907) (lf 3195211) (lf 12819243183))) (node (node (lf 11342520453) (lf 12819341499) (lf 15638257833) (lf 16912769148)) (node (lf 119859250946194) (lf 9445602263833815416992) (lf 8892402629997261095088) (lf 15301697636)) (node (lf 97318121824421) (lf 15906480269) (lf 3227913) (lf 97318121824421)) (node (lf 62125695672337) (lf 12839492374438441861196) (lf 3178861) (lf 62125695672337)))) (node (node (node (lf 1597587) (lf 7084346957107568115856) (lf 105784551419033653416149022) (lf 125353990062096)) (node (lf 6493974569610265067656) (lf 68723570810925) (lf 68726792429645) (lf 12080472116)) (node (lf 1466531) (lf 56630687948871) (lf 8389615675) (lf 1466531)) (node (lf 1532079) (lf 53331750395921) (lf 3162411) (lf 1532079))) (node (node (lf 1543577607) (lf 29140413874196) (lf 59380406698052) (lf 15771877406)) (node (lf 172051) (lf 4228341791) (lf 7584211047) (lf 786499)) (node (lf 125906229469349) (lf 1044949476048404616) (lf 139104127525053) (lf 125906229469349)) (node (lf 11611185293) (lf 1728661) (lf 3350935) (lf 11611185293))) (node (node (lf 7305658333200028598407) (lf 101167016493206) (lf 60480052314150) (lf 1335392)) (node (lf 10256777031044682629126) (lf 106115691421873) (lf 62129856946225) (lf 15435874390)) (node (lf 15503581351) (lf 5436448837) (lf 3162371) (lf 15503581351)) (node (lf 16040452263) (lf 4501428942933745877018) (lf 3342667) (lf 16040452263))) (node (node (lf 112161729912964) (lf 16845856923) (lf 16175145129) (lf 13087604776)) (node (lf 414364152811913228) (lf 680003) (lf 1007715) (lf 15435915366)) (node (lf 128105521225897) (lf 7449747535) (lf 3326221) (lf 128105521225897)) (node (lf 91880723694654925561987088) (lf 1826911) (lf 3211631) (lf 91880723694654925561987088))))) (node (node (node (node (lf 155655) (lf 106114751783057) (lf 6510338135) (lf 3252619)) (node (lf 113811198713999) (lf 68723839311931) (lf 1007723) (lf 11275165736)) (node (lf 8191210140627843072142) (lf 1859779) (lf 679987) (lf 16108052592)) (node (lf 8560118009301034107016) (lf 7449731087) (lf 3326231) (lf 8560118009301034107016))) (node (node (lf 4630585349) (lf 3557187603) (lf 53332622934096) (lf 10603487262)) (node (lf 1204243) (lf 139101174472891) (lf 139104396091621) (lf 13087801408)) (node (lf 29139809902597) (lf 13893165191) (lf 16846119099) (lf 29139809902597)) (node (lf 1417261) (lf 14027448465) (lf 3326251) (lf 1417261))) (node (node (lf 4764917767) (lf 103915996881045) (lf 130307497435301) (lf 12080021539)) (node (lf 3556941829) (lf 12953575599) (lf 7449927759) (lf 15436636262)) (node (lf 8412490009117514285188) (lf 12175328519692063703106) (lf 1153060608667254972) (lf 8412490009117514285188)) (node (lf 3288719399) (lf 47834326425623) (lf 3342661) (lf 3288719399))) (node (node (lf 2751537157) (lf 12953526441) (lf 1071984270166769830) (lf 876579)) (node (lf 180244) (lf 141300197728433) (lf 62129789599792) (lf 15301640288)) (node (lf 26940786663461) (lf 7315497029) (lf 3260675) (lf 26940786663461)) (node (lf 62125695688745) (lf 68725987057755) (lf 3342673) (lf 62125695688745)))) (node (node (node (lf 1106053) (lf 106114751766673) (lf 6510338079) (lf 9663963152)) (node (lf 26939175837705) (lf 35738221977645) (lf 2056427) (lf 105565196386356)) (node (lf 1335331) (lf 15369609413) (lf 2056371) (lf 1335331)) (node (lf 876589) (lf 16040714439) (lf 3309861) (lf 876589))) (node (node (lf 9463472261) (lf 12148170899) (lf 1859683) (lf 105563719991326)) (node (lf 10134659219) (lf 139101174472877) (lf 139104396091565) (lf 126456722931776)) (node (lf 55528894275589) (lf 1630405) (lf 68727664902204) (lf 55528894275589)) (node (lf 4094009381) (lf 1728595) (lf 3227955) (lf 4094009381))) (node (node (lf 11208302727) (lf 846776247694688404) (lf 1062975421309026468) (lf 548899)) (node (lf 98966046916740) (lf 12819226783) (lf 132507192058031) (lf 1925315)) (node (lf 56627600613383) (lf 1695939) (lf 8188182590) (lf 56627600613383)) (node (lf 7449468967) (lf 47834259308566) (lf 3293511) (lf 7449468967))) (node (node (lf 9731907719) (lf 4094124083) (lf 128108608659625) (lf 16107044899)) (node (lf 1269787) (lf 9445602264933595545760) (lf 141303419314353) (lf 16107044960)) (node (lf 22542538801160) (lf 15906513101) (lf 3350935) (lf 22542538801160)) (node (lf 62125695672361) (lf 6510321741) (lf 3342687) (lf 62125695672361)))) (node (node (node (lf 1335431) (lf 132504104607913) (lf 6376054863) (lf 13087408144)) (node (lf 360314359609655304) (lf 68723839311917) (lf 62129722662957) (lf 12080382004)) (node (lf 811043) (lf 15369609413) (lf 2056315) (lf 811043)) (node (lf 1417379) (lf 53331750412305) (lf 3260711) (lf 1417379))) (node (node (lf 11074183301) (lf 33538661834789) (lf 8634112179769926238370) (lf 125354929586206)) (node (lf 14161240211) (lf 4362592315) (lf 8855504637150434525356) (lf 138551351017536)) (node (lf 95119098552453) (lf 1613961) (lf 141304224768237) (lf 95119098552453)) (node (lf 12685025453) (lf 1794259) (lf 3277119) (lf 12685025453))) (node (node (lf 11208417415) (lf 12013854871) (lf 60480052543558) (lf 704547)) (node (lf 2080563207) (lf 4362584124) (lf 1076488969238724782) (lf 16913031292)) (node (lf 11342766215) (lf 1925339) (lf 17249042672) (lf 11342766215)) (node (lf 16040468655) (lf 8255152219) (lf 3244363) (lf 16040468655))) (node (node (lf 11342585993) (lf 16845873339) (lf 16175145189) (lf 98967321215016)) (node (lf 6241624085) (lf 1597507) (lf 9445818464107209818288) (lf 15772450916)) (node (lf 101716168335525) (lf 1695823) (lf 3326217) (lf 101716168335525)) (node (lf 35737416572945) (lf 16980353243) (lf 3195245) (lf 35737416572945)))) (node (node (node (lf 873787397950718084) (lf 8855301943827497320616) (lf 14967062734) (lf 126453501706256)) (node (lf 7674566190327676371080) (lf 8389107765) (lf 68726792429613) (lf 15772057652)) (node (lf 1859747) (lf 56630687883271) (lf 1007707) (lf 1859747)) (node (lf 1925295) (lf 62128917192721) (lf 3195179) (lf 1925295))) (node (node (lf 2617319431) (lf 32988905898004) (lf 59380406698020) (lf 131951999451166)) (node (lf 3556941843) (lf 4228243487) (lf 62129856897103) (lf 1597536)) (node (lf 125905424130181) (lf 647245) (lf 1153060609606910172) (lf 125905424130181)) (node (lf 15906218149) (lf 1810581) (lf 3178821) (lf 15906218149))) (node (node (lf 1122313) (lf 104465954029718) (lf 131407143297191) (lf 15301640227)) (node (lf 10671546515) (lf 106115691323553) (lf 62129856716849) (lf 876630)) (node (lf 127005338427527) (lf 6241787981) (lf 3187075) (lf 127005338427527)) (node (lf 16040583343) (lf 16846135515) (lf 3178833) (lf 16040583343))) (node (node (lf 87420906365063) (lf 9224227824150620029082) (lf 1925227) (lf 11274993704)) (node (lf 88521357582479) (lf 811075) (lf 1007699) (lf 15772467302)) (node (lf 8560118009301034123428) (lf 6375989319) (lf 3162391) (lf 8560118009301034123428)) (node (lf 91882494649641645491191824) (lf 53332690034775) (lf 3244399) (lf 91882494649641645491191824))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1542387c22b04b5 0x13fc2a847118a32 0x1c5623a833c8e27 0x118a38bc40907a1) (w 0x12f42a747198a26 0x1f404080a08e37 0x141c1e6408186b2 0x1c7e28c85308e3b)) (q (w 0xa44390c0c50475 0x36438b47238a0e 0x165e30085968e2f 0xb1616282cb0349) (w 0x1752165c43108ad 0x56423247258c16 0x1ca628c854c8e4f 0xf2c395c4ff0a99))) (q (q (w 0x1cbe28c854e8e5b 0xbd2398c20b0349 0x12442a24733842e 0x129c2a3473587ca) (w 0x15ae2b585848e6f 0xd1c2d285ed0bb5 0x8bc12545858326 0xe1c39647398196)) (q (w 0x85c17643838706 0x1cb61568542870f 0x169e0c9856f0b4d 0x1cee164815704bd) (w 0x69239ec5050881 0x181c2c0473f8a4a 0x1d0625e85528b03 0x97a2c3c56f0b0d)))) (q (q (q (w 0x12442a3474382aa 0x1d1e28f85508e8b 0x64a3a4c5010aa1 0xe3c26b45a58b4a) (w 0x12bc10684fa8e97 0x46c08e825c8e9b 0x11f410b81848e9f 0x1d4e14f85308ea3)) (q (w 0x1464297475587e2 0xf861f0841e8eaf 0xf2a3acc3110899 0x141c11d475b880e) (w 0xd1c39285fc8ebb 0xb62392c2b90996 0x181c2b1475f8576 0x12e23b0c00d0b42))) (q (q (w 0x1d8e224844d037e 0xf0a3b2c2b10349 0xaa43b2476787ca 0x1da627e843e8ecb) (w 0x11223b5c22b0499 0x4a4220476d8966 0x15b62b7856c8edf 0x145205cc22f0171)) (q (w 0x101c214456f8462 0xad428b85508ee3 0x1dd6094816c8ee7 0x14b23bbc2310349) (w 0x4a422147798a32 0x13e40dc84f08ef7 0x1dfe1f884288efb 0x323c0c39f0855))))) (q (q (q (q (w 0x1d4a2b1c5650ac6 0x1a407545658a32 0x101c20786328ea7 0x1e162d386048f07) (w 0x14b23c3c0d101cd 0x1ddc12d478986ce 0x9223bbc11b02ba 0x9e428a478b8456)) (q (w 0x6943bb82310f1b 0x64a3c7c15d0236 0x16840c947618ec2 0x1e4627e843c8b43) (w 0x6922ebc5d7068d 0x17c0764793854a 0x1e5e25a844a8f2b 0x15762af855d0019))) (q (q (w 0xf422afc4070aa1 0x2ec073479981a2 0xb6a3cec0d10f37 0xadc3c2479f8502) (w 0x15342a881d10996 0x1e8606280ec8f0b 0x1dc23d1c3190899 0xfc429647a587e2)) (q (w 0x1ea606380ec8f4f 0x1d523d5c5070eb5 0x88c12d47558a32 0x1ebe0fc82da8f5b) (w 0x14523d8c4070cfd 0x14ca3d9c3b90466 0x2c408145338a32 0x1ed6207877e8207)))) (q (q (q (w 0x9ee13e827b0a29 0x9f624d829d0a5d 0x15323c9c2ab0f25 0x140c3ad47b7898a) (w 0x1eee034861a8f73 0x1ef622683710895 0xb6a3dfc49109c9 0xaec2a847c18532)) (q (w 0x141421f47c38832 0x38a3e3c23d0f8b 0x115a071c01b002e 0x1f2e1e787c98a06) (w 0xbcc17782070f25 0x143c0da82488f9b 0x2923e7c1b90a82 0x12f42a647d18106))) (q (q (w 0x1f5627e852c8fa7 0x1c2c3c947d7887a 0x10c422c47d9855a 0x170630585c08fb7) (w 0xe3c26a47dd8bc2 0x131c26485848fbf 0x1f8e21a84628fc3 0x115a3f2c4bd08b1)) (q (w 0x12f427247e7897a 0x1fae27e84568fd3 0x11a23f6c4930a5d 0x1fc625d87ef8636) (w 0xbca3f9c0d104b9 0xaac3c982c503a6 0xbd410782c48feb 0x20c0f047f785de)))))) (q (q (q (q (q (w 0x1fd416282070ff3 0x1fd63fb82ab0f26 0x9623fdc50f0495 0xb0c0d247fd82ba) (w 0x200618484408fff 0x1c42401c4a70a81 0x14423248058832 0x15b62b6800c80a3)) (q (w 0x962403c1430499 0x76412e480983ba 0x6940ecc22b0e1e 0xad412f480b8a4a) (w 0x10c422d480d8296 0x204628b8544901f 0x962409c0850721 0xc3c224481580ae))) (q (q (w 0xa9c0d248178952 0xb2412f4819855e 0x14fc285844e9037 0xd40de8146903b) (w 0x123c29441bd8232 0x135e24584d68a53 0x10da196c3030659 0x46c0b14437860e)) (q (w 0x135624584d482c7 0x12e225bc489096d 0x4640a344b98912 0x51608c8144828f) (w 0x1d2a0a4c1190291 0x122c3ef474b8916 0x129624084a48fbf 0x1282251c4810945)))) (q (q (q (w 0x44c0a844a18902 0x54e089815282a3 0xed2114c1150451 0xbec19043b585fa) (w 0xc8e17d83228643 0xc2a098c1110261 0x120c265430b85f2 0x10ce24284328997)) (q (w 0x1cea099c1110265 0xac43e7473b81c2 0x1fde08587f68f9f 0x1f821c1c4170705) (w 0x42c3fa47e18906 0x20600c80808feb 0x322b4c5690019 0x159c00645618ac2))) (q (q (w 0x159e2ce8192801b 0x64a2cec59f0325 0x16bc11441938b46 0x8a62d882288b3f) (w 0xd1a2d1c5d3068d 0x17641a345af8baa 0x174e2ed83468b63 0xed21a3c5dd068d)) (q (w 0x17cc21943b58bd2 0x10ce2f884328bab 0x17222bfc6090afd 0x18242b345c98c12) (w 0x168e30485a28acf 0x10ca1dac6090769 0x182c2bc44338c12 0x176630585f68af3))))) (q (q (q (q (w 0x16722b0c60b0ac1 0x182c2d7459d8c16 0x15d630385748b5f 0x16522c6c6070b19) (w 0x181c2e145958c0e 0x173630385cc8b87 0x178a2cfc6070b3d 0x180400645db8c02)) (q (w 0x64e3008192801b 0x15ea2d8c6010b61 0x17b42e2457b8bda 0x173e2f685ce8b8b) (w 0x15a22eec5ed0bc9 0x17b42e945698bda 0x16ee2de85ba8ba7 0x166a2c8c5bd0b21))) (q (q (w 0x16f42bb459b8b7a 0x16ce2de85b28aef 0x16b22bec5bd0af9 0x1b3c00f45ad8b7a) (w 0xd3e1a7801e8b7b 0x7a182c305003d 0x194400f43018602 0x1796366801e8bc7)) (q (w 0x7a17bc2f7003d 0xc1c00f43038606 0xd2e1a5801e860f 0x7a1aac355003d) (w 0x1b0c00f45e98cfa 0x17c6353801e8bdb 0x7a2f9c6d7003d 0x1aec00f45f78da6)))) (q (q (q (w 0x181e363801e8c03 0x7a304c6bf003d 0x185c00f460b8d26 0x7600e8358803f) (w 0xd6230bc65506b1 0x641ac40138026 0xd6633686168033 0x10da2dec66d0b79)) (q (w 0x43c2f14437823e 0x179633585e48bc7 0xc1a17bc65305ed 0x99c39d4307823e) (w 0x175608b85d48c2f 0x17a2219c1170865 0x19842f645e98c8a 0x17c632685f08bdb))) (q (q (w 0x17da2f9c6750be5 0x196430045f78ce2 0x181e33286068c03 0x182a304c65d0c11) (w 0x184400f460b8c92 0x18463bb825e803f 0x1f1a040c00f0101 0x1cf411c46518252)) (q (w 0x8943b046558252 0x8ec093866d844e 0xa4416d467d847e 0x1a9e3e282388d27) (w 0x1aee25b81c30a85 0x161235fc2bb05ad 0x110424081ad06ce 0x12f434d46c3887e))))))) (q (q (q (q (q (q (w 0x4ec12646c78d42 0x14fa367c22b0d9b 0x56423146bb8d76 0x7ec03481728da7) (w 0x1cee09482388daf 0xbbc103820f0ffd 0xb1c179473d85ea 0x1dde1f2842885e7)) (q (w 0x1cea3e3c3090785 0x9223ffc7ed0a02 0x16fc185481f806e 0x10f42d1812b1043) (w 0x1f5421f4823887e 0x20961cd842c8fab 0x151c2a181b90e7d 0x5340a787608373))) (q (q (w 0xdc0df81468e7f 0x150c28782490496 0xb442ad47618a8e 0x83c10381a4904f) (w 0x154c15e85a69053 0xfa41ca84df068e 0x103c214842b07de 0x1d1e20087469057)) (q (w 0x20b61ca839b068d 0x3b2417c49509c5 0x1cd427448318186 0x100c2144735885a) (w 0x120424184e48807 0x44c088816c9067 0x18dc085861c906b 0x3740068582906f)))) (q (q (q (w 0x129241dc0451073 0x97a41ec5d30bf2 0x39a41fc14b0f0e 0x2ec0b6814b0fe6) (w 0x21063c5824b0242 0x1d12421c4010851 0x211621684e907ca 0x12da423c2630f15)) (q (w 0x93a424c54106e6 0x8ac425c0bb0242 0x213e2928542909b 0x20b4421c3e91085) (w 0x2f4061883a90a3 0x20ee07680eb02e2 0x10f421f812b0615 0x3ea42ac4fd10a7))) (q (q (w 0xae42d34857817a 0x1ec07c826d0546 0xb6a07cc57d0b66 0x6340c482c1052a) (w 0x2f407380ad01f2 0x20ec03380630ada 0x210207cc5bb106a 0x3e4416418d8456)) (q (w 0x21141cd839f1086 0x136411a855b0ebe 0xb6435c88330a56 0x3e60c682630d52) (w 0x15a20c6c40f0855 0x10c43f342a3817a 0x6400e85f08b67 0xb6c354483b8026))))) (q (q (q (q (w 0x3e607c82ad0502 0x16ec420c5210581 0x216613182ea908b 0x216242dc26304b5) (w 0xad442c485d8592 0x78c21584df0aa6 0x217e15e855090b3 0x44408b843f0cbd)) (q (w 0x18cc207885890c3 0x7e435481e310ba 0x98c090878a90b3 0xbe417f86c10882) (w 0x216642c80f890c7 0x1864085882b0c65 0x195c35c86df0d52 0x79c0fc81fb10b2))) (q (q (w 0x1aa2415c0f903de 0x3e40fc882b055a 0x1b54249843c81f3 0x20ae17c82ff0d82) (w 0x20b242cc5190fd9 0x10b428d82710b4e 0x208a138c5350a5a 0xe6c3d384fd0a36)) (q (w 0x208e24984e9072a 0x9c4432c4870a59 0x9c4270842c84e3 0x19c185427187e2) (w 0x208a433c1730886 0x147429848239066 0x1de2435c28d10d3 0x7bc138486d8936)))) (q (q (q (w 0x1b94411865703ce 0x3e607c882b0db6 0x1162138c4930ef1 0x153a260c4c1029a) (w 0x154a411c1c90396 0x3b2437c1c90396 0x8ac12748718176 0x3ac022816e90e7)) (q (w 0x17642d5487580c6 0x6b41b081ff0946 0x168c2fa84a290ef 0x12040d6836110f3) (w 0x21e6240887890f7 0x159c2d4487d835a 0x168c2ef487f83fe 0x1b44440c3a30bbf))) (q (q (w 0xbfc42948838e0a 0xe8c2f085c10b5e 0x221e0d684a2910b 0xb4185856d0b8d) (w 0x98c125488985f2 0x1214429488b8456 0x17042ec8887110a 0x1fe22e0c3a30bc2)) (q (w 0x121421f45d9859e 0x9cc2cf85a0890b 0x7fc2d683468ff3 0x208c0d58481093a) (w 0x1c7c200840b0a5a 0x9bc28441ff8a32 0x193c36482ff10fe 0x7fc41181ab05fa)))))) (q (q (q (q (q (w 0x21920ffc5190e3e 0xdec440826f8902 0x14b424e8401085a 0x167c28445ad8a32) (w 0x193c00582ff0b42 0x7fc2d6828705fa 0x6ac28c882304de 0xa342c2400b8e3e)) (q (w 0x16c42c180dd0012 0x218c35241ff8152 0x7dc07680eb03fe 0x9bc11a800b00d2) (w 0x1004207842d06f6 0x1c7c0d582811046 0x3e428c852d093a 0x7fe0d585348017))) (q (q (w 0x215a2c1c28710d1 0x17842bc856100f6 0x15e603380630746 0x16b624e835d0fad) (w 0x116a3ebc7dd0745 0x71c3ed47dd808e 0x10c421f48578396 0xdfc1c2845690c7)) (q (w 0x21a6156888a90cb 0x1f72442c037028d 0xb42204045808a 0xd7418547dd8256) (w 0x223e218843c911b 0x224613182ad0f15 0x224e1b2836b0885 0x22562eb80bd0ac5)))) (q (q (q (w 0x1a9244bc2c10a9d 0x226636a86d10aaa 0x150a44dc4af0589 0x21f244ec24f0a1e) (w 0x169c2fd436b86d6 0x1532443c481110e 0x1532243c4870906 0x16141be885309fa)) (q (w 0x221c2d385c707d2 0x21cc14082d7056e 0x4440b580ed0176 0xd7c0f681e50242) (w 0x1d1a44fc4870856 0xdae443836b056e 0x10fc43184fd0f09 0x10fa1b5c48706d6))) (q (q (w 0x153415b84fd110e 0xd7c1b5837d0aa6 0x132c218885286d7 0x170c15b85210a9e) (w 0x16bc2eb85850bfa 0xadc29085508f0b 0x10ac44f836a90a7 0x116218804486d7)) (q (w 0x153244fc4910a7d 0x2286205842b06fa 0x14ba242c4810909 0xb5a451c49f0356) (w 0x8ac42d48a5856e 0x229e01c830090b7 0x1da624f87691145 0x18c43a884b01d9))))) (q (q (q (q (w 0x228e20784289097 0x4c00e80190bd9 0x7fe0d681fe9153 0x174c25188551141) (w 0x16fc2fa83e907de 0x9b441a85670b4a 0x171a42ac2d905b6 0x218c43381530b36)) (q (w 0x6cc0b6889310ea 0x215616d8855024a 0x219e095806702e5 0x1f6243ac0cd0be5) (w 0x5ca3ecc2ad0cea 0x1542426c0ed109a 0x4644534893856a 0x20ee359883a914f))) (q (q (w 0x1f5a455c1210885 0x54a3ebc88d06ba 0x7342d084310b2a 0x20d40b684850882) (w 0x15f42f348ad85b2 0xd8e1b1807b0746 0x176c00683410745 0x2b41ed80f30b12)) (q (w 0x2ec073836301f6 0xa54456812110e6 0x213403180690fae 0xb6c16c828104da) (w 0x10a41bd8867106a 0x14842a7400d885a 0xd060a5826081e7 0xd8e2e985f90941)))) (q (q (q (w 0x13ea2bec6050995 0x22922c4c2f11136 0x7b42d24287850e 0xae42c245db83ca) (w 0xb6c3ebc2d9052e 0x22842e982870bb6 0x213628c83ed07ce 0xdae0f681e506d5)) (q (w 0x7b40f2887d0f09 0x21341b583d30816 0xb6415c885486d7 0x195c42683ef06d6) (w 0xdae35486df0d72 0x160c2d6800b0fad 0x1b7c35c86570e3e 0x10a4200842d06f6))) (q (q (w 0x57423147858db6 0x21cc3b287d7899e 0x3b436e80bb08e2 0x4840b5842f0862) (w 0x17041ae8443087a 0x1b9400681f710f6 0xdec200840f0f0a 0x1b8c1b58429085a)) (q (w 0x1ae432c86e101f2 0x1802006c6db0d52 0x1b8400e80130032 0x2b4034857886d7) (w 0x2ec2b180ed01ce 0x195c115888b1096 0x175c43382810d72 0x100400585ad093e)))))))) (q (q (q (q (q (q (q (w 0x10a4216871f0a5a 0x1ae428c88a107e2 0x1b6c07c800d0dbe 0x98c16382ec8017) (w 0x12bc29281a50412 0x1b841f285470a86 0x15e62aa82ad0cb2 0x16b613182c905d9)) (q (w 0x22442d687cf1109 0x18cc156826310d2 0x15542bc8429081e 0x594006800b0dca) (w 0x14b2005c0f90dc6 0xa1416b400d893a 0x15e6429858481f3 0x86c2e0c10b05e1))) (q (q (w 0xeb408585888f0b 0x15322c4c5550436 0xd441fd484b8976 0x21562928540909b) (w 0x21ee1f483ef1101 0x174a43ec019114d 0x175a442c40b0802 0x1e4a44dc40b0802)) (q (w 0x1fdc3fa87cd03be 0xe7421647cd8216 0x84410481a48feb 0x47408c8248914b) (w 0x22b644d854c914f 0x10da457c0cb0605 0x103c2a94437891a 0x207c12548b18576)))) (q (q (q (w 0x22ce28c871a903f 0x1392294c3df0a51 0x22d621f87db02ce 0x93a45bc2cf0ff9) (w 0x12f445a43c18782 0x215c16c48b58862 0x2196432842a90af 0x115a45cc0490641)) (q (w 0x219445dc37d06f2 0x29401780a290cb 0x7c60f882da917b 0x962206c40d0855) (w 0x6c409848bf82aa 0x230e149852e9183 0x51a462c4090851 0xbc03e48c78622))) (q (q (w 0x97a017c0a3014a 0x12f4394407d81a2 0x232e253853e9193 0x142466c49108a1) (w 0x117c0b14051809e 0x10a222fc05b03ba 0xc4c46348cf8f62 0x23461c9833c918f)) (q (w 0x2022469c3b70785 0xad4402480983be 0x235602b8162900b 0x96405780570bd1) (w 0x130c2a648d784b6 0xe0e1c1838891b3 0x4221c4c0350139 0xffc214410981ea))))) (q (q (q (q (w 0x7fc16d48db87ce 0x9a439941ff852e 0x237621a85148e67 0x118246fc0c501cd) (w 0xbec3ad48e1864a 0xbe43b748e385fa 0x6fc0a248e585fe 0x23a622383c291cf)) (q (w 0x13d2475c31108a1 0xbec3f348ed899e 0xc4422447e785fe 0x23c6157854291df) (w 0x2152479c21709f5 0x7e42734855894e 0x23de1c684f291eb 0x144422688e70891))) (q (q (w 0x23e60ac825c91cf 0x23ee15a81e305a9 0x1ae447ec8e30d79 0x2406132824a91ff) (w 0x240e132813d0ed5 0x1352482c7e70da1 0x8b4124490783ae 0x8043984909827a)) (q (w 0xe601c81448e63 0x40a409c3a71025 0x19b411d4103815e 0x8e40d885348cdb) (w 0xde4191490b853a 0x243e1d78508921b 0xaec488c7130799 0xb1c45f49138832)))) (q (q (q (w 0x1f963f28662917f 0x44c23b846d0cde 0xec41904915822e 0x116422d84c70b46) (w 0x16fc23885c90cc6 0x1274249830b0cde 0x142432f88610882 0x1408a8113122a)) (q (w 0x193c08b81110012 0x1b32002c5190cce 0x11d43f24009819a 0x11f433781170226) (w 0x177443283a28b93 0x128c23885f90cc6 0x45c0fc842b0cde 0x5bc03488350316))) (q (q (w 0x10aa0c5c1110226 0x6460c884d910ee 0x1534327c3e51021 0x19bc27084dd084e) (w 0x62c32582ad0322 0x101c034849106ce 0x20d40b78441087e 0x190c48a865f0016)) (q (w 0x45c08881130b92 0x1632d80050ce6 0x4f40d284370f19 0x62e334810f026a) (w 0x99411582750491 0x6dc3ca81868323 0x62c0c881a50492 0x14334810f0166)))))) (q (q (q (q (q (w 0x56438781d90176 0x2ce132822b04ba 0x6440d281b7103d 0x178c09d8031030e) (w 0x76438781570166 0x8ac334810f04ba 0x2ec3c38265000a 0x2ce06c89128063)) (q (w 0xebc0c5c8010785 0x146438f850907ca 0x43c08a87650ce6 0xa0408b81110cd2) (w 0x37c07085e28323 0x6440aa82cf04be 0x8ac125824d0276 0xc4481865f04ca))) (q (q (w 0x64405986268323 0x1e4c12541918cae 0x9941158669021e 0x22fc0c8864b0062) (w 0x8ac13281910c96 0xf9446383c28063 0x64643486730e3e 0x13d419e84470379)) (q (w 0x19bc30783ad0142 0x7e40fb805f0636 0x44c41a816f08b6 0x28632181170222) (w 0x1405081910c95 0x24420c8c2810062 0x1f8a0dec2b50832 0x284325443782ba)))) (q (q (q (w 0x20d40f180051012 0x8ac12680310c86 0x146448781908143 0x93405088690ce6) (w 0x20240ca81150496 0x45c41a81e30456 0x2860ed80310c86 0x9642ec81bd0c4d)) (q (w 0x28433141919012 0x1a4307819102ba 0x44c41a816f03c6 0x190c068822b0222) (w 0x28632b81d90062 0x286050879d03b1 0x197c0c8c491087d 0x133c1d6843709ea))) (q (q (w 0x7e40fb866f0c1e 0x45c088883503c6 0xc4432f41bd8cc6 0x13d419e849110c6) (w 0x12ec337860f075a 0x7e40fb805f0636 0x5bc22d845903c6 0x45c0888113106a)) (q (w 0x192c0188643000a 0x192c0de80a104c6 0x190c00280a104c6 0x101c32d40a18062) (w 0x12ec28c854d022f 0x3443cd888a837b 0x43c05086690f26 0x172639583cc83b3))))) (q (q (q (q (w 0xeb427a84bb022e 0x76432581f90cde 0x20d40f1800501a2 0x44c0b780690c1e) (w 0x45e01886430222 0x1d942a6864f0851 0x43c32d8559080e 0x12ec27d80a10cd2)) (q (w 0x1a430783ad09ea 0x78c088811302de 0x192c41a81f90cde 0x176600280310c86) (w 0x98c2a882b50e1d 0x19cc3bb85448bc7 0x101c2f185170a32 0x45c2ec87930cb6))) (q (q (w 0x45e0508669021e 0xc6c22388d10855 0x13fc430875b108e 0x76432d84070bc6) (w 0x14334810f0f26 0x44c0b7805f0142 0x124401886430222 0x177430140a1822e)) (q (w 0x153445084cb0746 0x101c215842906be 0x6f42ac84f8821f 0xeb443084a70ce6) (w 0x28432581f90cde 0x78c00281170922 0x5bc034860f106a 0xc432181110226)))) (q (q (q (w 0xc614c852e800b 0x3b2002c0050cad 0xf9421340a180d2 0x45e09a817e8227) (w 0x6f628c84070a99 0x24220ecc3f10859 0x8f2152c269054a 0xc441e14447818a)) (q (w 0x1422386468bb3 0x962002c111022a 0xa043a241118462 0x80e10187d0822b) (w 0x22841bc84ff0eb5 0xf443f885c88bc7 0x97c12c80d10a26 0xa4411f4603880e))) (q (q (w 0x13ec1c684d68c1f 0xbfc2ea462789e6 0xbfe17f84328bab 0x20f2219c2650d9d) (w 0xd7c00646438902 0x191e0d48768801b 0x108a325c3491099 0x22421a8c42106a2)) (q (w 0x10c43b74421826a 0x1406182a28847 0x227428688e88547 0x21f2327c5430a8e) (w 0x4bc11e4657803a 0x53c031816e8cb7 0x12bc10984fa8cbf 0x17762ee85f88427))))))) (q (q (q (q (q (q (w 0x198e1d980d5079d 0x151a333c6f71151 0x2222334c4af0562 0x1407680eb0152) (w 0x19ce06a83cc8cdf 0xf0a366c0cd115d 0x1892197c6cd065e 0x1e0c21446cd87e2)) (q (w 0x4c00e801e8d9f 0x97a395c6210032 0x109a3a2c2c904ce 0x139a3b4c3d507b2) (w 0x23623b7c1c7039e 0x6b4321478d89fe 0x24023cdc4e309ce 0x125c2c2479d8456))) (q (q (w 0x14220843f06ce 0x147c208854c8fc7 0x36420c85c88fcb 0x36420983cc8fe3) (w 0x17462e883228827 0x1420884170b09 0x202628883c29003 0x10a2408c0d901d5)) (q (w 0x1f8241ac42b06be 0x1433e47e1800a 0x1cfe002873e8cfb 0x1572361c0050d85) (w 0x142b0455d800a 0x15b6002856c8ac3 0x15a22b1c0050ac5 0x142d24569800a)))) (q (q (q (w 0x169e00285a68b4b 0x159a2d0c0050b41 0x142ce4567800a 0x64e00281928b3b) (w 0x15e241cc0051071 0x142c24579800a 0x1fe600287f88b0b 0x21fa2edc0050bb5)) (q (w 0x14444483d800a 0x21860028894909b 0x19b243bc005110d 0x4a433f4005800a) (w 0xd9c251466d8db6 0x4a42188423087e 0x9740aa81a490fb 0x13d243fc50f0a4a))) (q (q (w 0x15c20dac1bf036a 0x163a2b8c06b0aba 0x542443c1330ad2 0x1822444c5a10b2a) (w 0x1bb400e80130032 0x22a62b68346912b 0x5fa457c1290479 0x3d2468c1850066)) (q (w 0x221a05bc0b707c6 0x3d611c823b0056 0x130c2a6837b09c5 0x221e06c80e687c7) (w 0x175a46cc2650f15 0x132a474c40507fe 0x99400449018396 0x242606683c28013))))) (q (q (q (q (w 0x243e244848f0a81 0x1234244846d11dd 0x244e3c187109223 0x245615a84070e21) (w 0x245e310821b0e0d 0x16fa48cc0d111bd 0x9c44681cf0ace 0x5cc22184e909ca)) (q (w 0x1ffc14e828b0eea 0x1bb248dc1290926 0x1b84487870b122a 0xc8a16ec2e105ba) (w 0x10b248ac5d70b9a 0x1a448b491d873e 0x123424488ee922f 0x96248fc47711df))) (q (q (w 0xc4422749218296 0x5b4492c1211247 0x249e344848d0912 0x66c0a2822b1241) (w 0x177e2ef83a09253 0x1f94203841706c2 0x12f43f485c909ce 0x111a495c6cb08fe)) (q (w 0x50c34f89210446 0x5a4188844f1252 0x111e344848d0912 0x249c223892502e5) (w 0xb74246848903c6 0x111e17486890dee 0x5c422e80630641 0x226c2c285cd029a)))) (q (q (q (w 0x126c13683950802 0x6f4273854d0932 0x146445987e90e3e 0xc86365847f097a) (w 0x126e24684891245 0x14041cd85631159 0x8e4273814f0182 0x8444a816d047e)) (q (w 0xab4140869f028a 0xd4c1a6819b121e 0x1a24365847f06ae 0xc82456c4bd0242) (w 0x12f42a684e7084a 0x22b438588950a32 0xd4c1a681e30936 0x1bdc48f870706ae))) (q (q (w 0x2132190c4470d12 0xd5c1b54425817e 0x1a7a223c34d06a6 0x124c48b449b84c6) (w 0xc840f1886302e6 0x235412c48ad8d12 0x67c46ac22b10b6 0x1c1a48bc45305ba)) (q (w 0x1a4310821b1256 0x344223868903c6 0x5b40b9814b04be 0xc8409482dd03c6) (w 0x111e48b869f0d12 0x22b4487c90f0e15 0xb8c17486890252 0x111c24d8321088e)))))) (q (q (q (q (q (w 0x22541cf84e68643 0xd4c10a872b03c6 0x1c1c25e834d06ae 0x8fa190c321042e) (w 0x126e0948447818a 0x244434f87750ccd 0x1a241e880d110b6 0x11840a581590636)) (q (w 0xd4c1a681e308c6 0x1b8416e840706ae 0xc8437f848b091a 0x1a40b8472b8dda) (w 0x17462b685d0915b 0x1e2c385828110b1 0x48434f889104c6 0x1c2a48bc16d0eea))) (q (q (w 0x98c2a0869f1236 0x245c0a5860305c6 0x1bfc244847f03c6 0xb7624782dd0642) (w 0x180e130831b0f31 0xb74333479988d2 0x11c423686890e0e 0xd5c1a9834d08ea)) (q (w 0xd341b583210dfe 0x1cac376835706a6 0x122c198846885bb 0xcc619086ff091a) (w 0x1dd4395c78b0d3d 0x5b4090846d0cce 0xcc40a581790d12 0x1bfc17482e703c6)))) (q (q (q (w 0xd4c1ab82dd0642 0x12342318179869a 0xcc619086ff0916 0x5b409081290e55) (w 0xcc40a589110cce 0xba417381e30d12 0xd5c19086ff05ba 0x1b4a16ec34d06a6)) (q (w 0xb74173c48b091a 0x5e619086ff02f2 0xe622580390891 0x10b216ec3b30a11) (w 0x11d410f432187ca 0x5e40cf819b08e2 0x122c24684608663 0x1c4c15c810e869b))) (q (q (w 0x1b84203875b09fe 0x136404684530636 0x66c10e821f0dda 0xd340cf81790d66) (w 0xa0414c890e821f 0x5e435981e305b6 0x43e198810e869b 0x14fa369c4070dc1)) (q (w 0xb9a395c489091e 0x24aa087c10f0662 0x154c27e84570792 0x86438384bd0e36) (w 0x43c37f81e30c42 0x1bfc0f1892a8433 0xf943b84331821e 0x5e414886b28e37))))) (q (q (q (q (w 0x5e435981e305b6 0x5e447d86b2921f 0x994115825891f7 0x243c34f88fb122f) (w 0x1e741de851491f7 0xef6246848f0456 0xef2098c02b0261 0x243c34f88fb0502)) (q (w 0x6bc0d9843e877b 0x23ee0e88584891b 0x1d6c40783b30e7d 0x172487c6cb08fe) (w 0x246e037807f01c2 0x158c3ed84c90b41 0xc7c2de80a70e7e 0x4ac487831b1236))) (q (q (w 0x1bdc2188441024a 0x1b2c23f88ef0626 0x214c0cf819b043a 0x1a243af863d080e) (w 0x1bb41de810f0dfe 0xc240f181790d66 0xee40818766814f 0x26c03985bd0ee2)) (q (w 0xeb419e891b0132 0x67c0cd821f043a 0x18f41ab8353083e 0x1acc37683bd0ebe) (w 0x1b8405381e302f2 0x26615a810880e7 0x1d6c00a807f0e26 0x1cc18d832d00b2)))) (q (q (q (w 0x107c203875f0c7a 0xd5c1a981a30dc2 0x67c0cd821d03c6 0x5e4359810f077a) (w 0x8ac13540738dda 0xd3204dc26104be 0x1f2053c07309de 0x864198807d856a)) (q (w 0x88410f808d02fa 0x67c0cd80a70e0e 0x1ce370817900e6 0x1d7c31e809905b1) (w 0xd5c1a981a3083e 0x540bc86b303c6 0x1cc0b1805500ae 0x1a7a046c10f033e))) (q (q (w 0xb6c140829111b2 0x5e4359817503c6 0x1662039c073011a 0xe4c216408d8ad2) (w 0x29e1f387e08133 0x1ffa081c121047d 0x59c22c4109853e 0x124c28c87a6821f)) (q (w 0x125c24a858482eb 0x5f6140872082f3 0x122c27b833909e5 0x66e38380730912) (w 0x7620d1c0370289 0x1cc27a82198726 0x1c2c37684890916 0x87e38386b30aaa))))))))) (q (q (q (q (q (q (q (q (w 0x88622088c10879 0xcc620584c70a99 0xce611e80c70615 0x158c1a6c0670f51) (w 0x1b2c2e18339044e 0xf9c21443398252 0xce444d85d706a7 0x108c431865f093a)) (q (w 0xcc4365847f0252 0x98c46a43398a32 0x2c2038711056a 0x1a2437f83390d3e) (w 0x11dc23e84710dee 0x1554376870b043e 0x1c1c0cf86b30336 0x4940f681728337))) (q (q (w 0x1cfc2ed8170843f 0x1f74365847f0ad2 0x3b410f80450152 0x203a19cc43101d6) (w 0x21ea1abc14f063e 0x214c215833900d2 0x1b2c23f84070ee2 0x11dc37b843110ca)) (q (w 0x1cc27a84710dfe 0x1b8438384890916 0xce6376819b0d12 0x10c014836d10c1) (w 0x25404b817101da 0xf4c20581f700d2 0xeb4216842b0c42 0x1b2c23f83390726)))) (q (q (q (w 0x1c1c376819b0d12 0xe4c369842a8053 0x1224245847d09ea 0xa438386ed00e6) (w 0x10e15b80f28053 0x1ce1bc878d0795 0x139a04ac0690741 0x1bda04bc37b0986)) (q (w 0x1bfc01484931222 0xce62da82c08337 0xdb607680670ad1 0x1cd21dec1cd02e1) (w 0x48c2d3441f8736 0x894416823f0f6e 0x5f442180c50a02 0x156c14087d90d3e))) (q (q (w 0x10ac1f2872b0a8a 0x11fc0cf848f0852 0xa426c86cb0912 0x1a2437686d30e16) (w 0xa43e9819a82fb 0x14643d386d30a32 0x14b20bec6ed02fa 0x20b20cdc51b07a6)) (q (w 0x67e214842b07ce 0x122606a80db0ad9 0x122e28e828b0a5d 0x1bfc173c47505cd) (w 0x123e0be8553097a 0x5f2277c1ab0b09 0x6b427142e785ce 0x5442cd882d09ce))))) (q (q (q (q (w 0x115c0e680491112 0x13f428f852108b2 0xb9c37f87d3097a 0x5f40b286cb08fe) (w 0xa424780290dda 0xb5a014c6ed0da6 0xd7c271417d856a 0x1692173c4990a5a)) (q (w 0x19f21afc2b9056e 0x117223fc23f0246 0x13f422c448f8296 0x147625e87d30933) (w 0x10aa2dec37d0b09 0xfb43fa462190a2 0x7340e884588c7b 0x1a7e0a481808d13))) (q (q (w 0x1ace03180db01d1 0xc8c020804902e1 0xd061a0816c82e3 0x1b2e16d829506bd) (w 0x12242b6831f079d 0x8a611485088da7 0x1ca21ebc3d70a11 0x1b8620b83cb0702)) (q (w 0x14ba365c6cb05b1 0x71c0a946ed893e 0x39a37bc16f02e6 0x1240b746ff81aa) (w 0x1c1e06d8063079e 0x1c2e2a285170a99 0x1cae156885d0c69 0x1cd632082631035)))) (q (q (q (w 0x1b2a3afc8690df5 0x74416047678bb6 0xa3c096823e8f1b 0x1bb614b86ec8f4f) (w 0x13ea3dbc1670fb5 0x7e441947d988ee 0xc740a685848fbb 0x147440687408feb)) (q (w 0x202e014880a8fff 0xbba406c16108c9 0x96a3b9c5430ee6 0x22aa40dc5171126) (w 0x20ce2a3889d0922 0x21ee091828f047d 0x154a42fc52110bd 0x1fc02e4893898a))) (q (q (w 0x1484136855080bb 0x129c23b845080ff 0x22ae280852c913b 0x1cdc14081031039) (w 0x15543554103894e 0x47408d82589183 0x48c14d823e91ab 0x243e0a6845c91df)) (q (w 0x1bc435588910d2d 0x246e28584489223 0x512235c46b0891 0x3dc16b491f896a) (w 0x11ae21a846a9243 0x2020d2c0290349 0xa416240818052 0x18460148610858b)))))) (q (q (q (q (q (w 0x1d8a3c7c0290f1d 0xa43c947638052 0x1fde01487f68f27 0x1d9240cc0291031) (w 0xa400947658052 0x1cf6014873c8027 0x20a20dcc0290371 0xa400c48298052)) (q (w 0x76014801c8033 0x1f322c4c0290b11 0xa445247cd8052 0x1cc60148730914b) (w 0x21fa32bc0290cad 0x38412f40298052 0x73c0e6872e90ff 0x248e257855a839f))) (q (q (w 0x1e4a492c01d0be5 0xb0c398492782aa 0xbca177c2f505de 0xbbc15388190e62) (w 0x4c00c892485df 0xa0c14785a485e7 0xbd621884408507 0x972221c4930885)) (q (w 0x692071c11b01c6 0x237a106c205041a 0x4f446c492581b2 0xb3c16681a49253) (w 0x6ee0dd8546859b 0x24ae147812d0471 0x23e2496c2c30349 0x21a4378492f8456)))) (q (q (q (w 0x46444886749263 0x38406f85f09267 0x1d940aa82cf04be 0x10ce32684330f3a) (w 0x1cb249ac15710fd 0x6923fdc2ad0ff6 0x17c40aa80b104fe 0xb34014893504be)) (q (w 0x193446c881f026a 0x1d0a014c4330456 0xa41588765059a 0x11ec39881868053) (w 0x24b2058c13d054a 0x384304427f858e 0x13142a7443381be 0x236409a82cc925b))) (q (q (w 0x208c16a49378eca 0x24e626284e485ab 0x232c23c84a71235 0x21160e688449237) (w 0x2346468814902fd 0xbc249dc1330479 0x1f7c231493d914a 0x22fe45f8792927f)) (q (w 0x22fa402c80504b1 0x133c23148bf8456 0x1fae25e87ea9283 0x6924a1c8231271) (w 0x92c128822d026a 0x251618e83d0845b 0xb52499c9330c99 0x7a449c42d58572))))) (q (q (q (q (w 0x251620b8944928f 0x11424a4c489068d 0x252e23d813f062a 0x253606f80e10be5) (w 0x44639882e10221 0x13ea170c2cf04c1 0x4b42c2494f8756 0x46408d817e92a3)) (q (w 0xc7c18e88a892a7 0x255626c855a9153 0x224a4abc0db01cd 0x692449c5a506be) (w 0x98428982311282 0x9411f4941859a 0x256e13f82ec92b3 0x25761338217095e))) (q (q (w 0x257e06d831f0f95 0x25862a384910ef5 0x258e1e680d10ffd 0x83c29288490371) (w 0x21261788829040e 0x19424b2c281047d 0xcf208ac23f022a 0xe544304967874e)) (q (w 0x25ae266846692d3 0xb124b6c15d1281 0x25be2a082ed095e 0x11324b8c4cd09f1) (w 0x113248fc449123e 0x13ea18ac3150286 0x22941878657074a 0x142c22584490a46)))) (q (q (q (w 0x195e253880310aa 0x11924b9c0bb10d1 0x9fc12c493f927e 0x195e23b865692eb) (w 0x1f4a4bbc42104fd 0x36c23f497989fa 0x1bbc32b86e692f7 0x235616488d492fb)) (q (w 0x2346133815511a1 0x25aa4bfc8551149 0xc3c3b6496b864a 0x25c61d289708edb) (w 0x6924c0c7770a85 0x1f5c2a38983895e 0x26162a1850b0a4a 0x13ca4c3c4cd11c1))) (q (q (w 0x101c4c0498983a6 0x26260ee89889303 0x142c29287d70349 0x263616686109317) (w 0x263e29f850b0071 0x3aa4c8c3950c85 0x3542b4499380c6 0x2360468152932b)) (q (w 0x1e5a170c15d05c1 0x16120ddc4b50376 0x7a414147978fca 0x26115800883d3) (w 0x25aa497c265125d 0x11c44c3496b88e2 0x21de0d68876930f 0x1742209c3b10825))))))) (q (q (q (q (q (q (w 0x47407145d185f6 0x22fe13488be81c7 0xbba058c2690161 0x229c11642ef84ce) (w 0x245617d8914845b 0x5e2088c2e90221 0xbec45441798902 0x25762aa895c9153)) (q (w 0x1fd240dc50f1035 0xdec03947f585f6 0x1f8e24287e280e7 0x260a08dc11b0ec9) (w 0x260e2a185470a4a 0x8724cbc50b0a89 0x6cc272421d9026 0x204e027833c8367))) (q (q (w 0x2666075805f0679 0x96a4cdc7650459 0xad42a9499d8a26 0x119c28984bb04c2) (w 0xf3418d80d108ca 0x6924cfc4070eb6 0x150a427c765109e 0x105c2e849a18a16)) (q (w 0x153445087249347 0x4a408a47258e26 0x2696113823c822b 0x124d3c35f05b1) (w 0x26a63d3823f025e 0x174c48683d50795 0x36c1e6490d8b9e 0x26ae2e9890d07aa)))) (q (q (q (w 0x26aa4d6c35f05ad 0xfc0a949af872a 0x176037805c82a7 0x26c640c84cf09f1) (w 0x6e22c4c5890436 0xa044d9c2f1040e 0xb6c0b5823e936b 0x261c2568358936f)) (q (w 0x151c4d08471130a 0x206a4dcc5430a46 0x26ee2a1881b880e 0x34438d89b70502) (w 0x26324dec0ed01ce 0x185406883ad0426 0x11c432480a101ce 0x2cc31689bd0d42))) (q (q (w 0x143c4c04213937a 0x39c15a80d104b6 0x7e416d828105b2 0x70c29f42138426) (w 0x1dc41f2881b0a86 0x39c31580d1131a 0x9ac1098645110e 0x11c42c4421385a2)) (q (w 0x10d423681ba8b13 0x45431786ad131a 0x9ac07380d101b2 0x212a0ddc68f0c9a) (w 0xb8c11d84f90a02 0x212e23889b90502 0x26cc17187d11031 0x212c33886230216))))) (q (q (q (q (w 0x206c47847d18592 0x101c16487d10c22 0x86c4d889848c23 0x18a431f860d08e2) (w 0x162430a460d8c22 0x183432486a10c5a 0x344203842b0726 0x28407680e700be)) (q (w 0xec42b6882c8b13 0xe542e8875b05fa 0x183620384870856 0x3b4073806701aa) (w 0x6ec22985890d66 0x221c109877107ca 0xabc4b688188377 0x8fa2c4c4711372))) (q (q (w 0x184c012810b136a 0x1624345839f0c1a 0x10ac01e80d107ca 0x1bfc07680e70852) (w 0x19e431587b10592 0x114c0dd86450cee 0x15ba0ddc8870426 0x20a421a85250776)) (q (w 0xba109c2f11092 0xe9c10982af05c6 0x15a44d6421387f2 0x8ec34e86910d1e) (w 0x248c2a282810adf 0x69c12d82230a1e 0x15bc280855e8c23 0x156c25785450502)))) (q (q (q (w 0x69c30882b51036 0x1acc0dd871b131a 0x1d3c06a80ed00ce 0x157e13580e701a2) (w 0x26dc14181e5134d 0x18b431d887b0ad2 0x3542af862f0c62 0x1acc07680e700ce)) (q (w 0xad43d6455f910e 0x34414882d70476 0x157c33b867901ce 0x178c215455f84d6) (w 0x15b420383470adf 0x1b4438283e907de 0x19c06a87710c1a 0x114c35980ed01ce))) (q (q (w 0x1e342a646118aaa 0x8f403f85010e92 0x243401285b9047e 0x10ac01e83950c1a) (w 0x3b40738429106a 0x19dc3d8868b0dfe 0x1554308867b0d0e 0x6ec229855f05a2)) (q (w 0xa444db41bb910e 0x584194805c8abf 0x1846111826080bb 0x23ea314c3810ba1) (w 0x17241d887130702 0x214c41a83cd07a2 0x5743084631880e 0xabc40c823b04fe)))))) (q (q (q (q (q (w 0x136c38546118502 0x157c355463b8922 0xa444d4455f81da 0x157e2af86808e17) (w 0xd7c16b81e905b1 0x1a5c0dd855e83d3 0x49c37b455f8376 0x1c744d183ce824f)) (q (w 0x263237bc507044e 0x214109474f8e9e 0x86c1fb83f9112a 0x197439e82f11366) (w 0x3bc07d42138592 0x21404f810100f2 0xfdc1fc8895074e 0xc2c220407987ca))) (q (q (w 0x194411e84950a0a 0x214009409f8252 0x176417483b7013a 0x12d401b80350e9e) (w 0x247c22487590eda 0x1b9c21a831108da 0x15543778079013e 0x186c24485c70426)) (q (w 0x3b402f806900ce 0x34430886bd0d02 0x18d416486970cba 0x11b43ac403581b2) (w 0xe2c0524079886a 0x157a042c085020e 0x1b9a01ac1bb006a 0x8f4090812900f2)))) (q (q (q (w 0x114c07480670dee 0x1eec076409d8d66 0x36401a86350216 0x157c3408697013a) (w 0xa4416b40358376 0x1e1c0be8260813b 0x60204fc23b0446 0x7540d240a5920e)) (q (w 0x5f60ac809e81df 0x118c39382e10fbd 0x5642a189a10a1e 0x15040df817e8377) (w 0x97c28782df04fe 0xbbc0ac826711f2 0x85c4ae84fa837f 0x84e38d898483ab))) (q (q (w 0x27a10dc6490d2e 0x56410d809f8522 0x193410986aa8437 0x1e1c4a042138436) (w 0x101c21583930e9a 0x5640be86490d2e 0x1aac3ae899e8437 0x221c31642df8d1e)) (q (w 0xa0416f821b02fa 0x27a0bec1590426 0x1e1c0dd409f82b2 0x221c316877107ca) (w 0x7ce0f9835e8377 0xe5416d82d71356 0x101c3b8842b106a 0x6ec140821388a6))))) (q (q (q (q (w 0x1a7434886970d42 0x26820ddc17d013e 0x169c231882d0226 0x15340d784bb098a) (w 0x141c27f83b1047a 0xb7c203899f00fe 0x1a3c35586b10d4a 0x44c14082de8227)) (q (w 0x5640be81bb0d6a 0x13fc1d887248227 0x1a5c2038835133e 0x136404f869d0d22) (w 0x44c2ad815908a6 0x1c64301409f806a 0x153415a84bb08ce 0x101c4cf84ff0e26))) (q (q (w 0x56404f86ab0227 0xe3c052409f806a 0x1c6411e87270242 0x2960ac82230a26) (w 0x110421f83671001 0x141411b8749125a 0x1d4181417d8a02 0x8cc052872700a2)) (q (w 0x5f2052c11d0a26 0x5f611f823d044a 0x6be14282950b49 0x6ee16b81f305b5) (w 0x27e04f84750069 0x10441d8851f07b9 0x8fc096800483e7 0x38e46a80e2825b)))) (q (q (q (w 0x39c0688611037d 0x2943f980e8837f 0x1554088818500be 0x2961338159037e) (w 0x56405281130d2d 0x27c13380e308ea 0x9c2204035806a 0x6ec0c48282813f)) (q (w 0x89411d40a583d2 0x11a4289825881c7 0x1c4c18d84bb056a 0x4461e683d10b92) (w 0x1c4c25d87ef0795 0x6a416d41bf8aa6 0x1a9a0f4c28f047e 0x74180421b8252))) (q (q (w 0xc6418b83590032 0x2964d780a48507 0x292147c1590225 0x10ac2038835090e) (w 0xa3a052c4070852 0xbf41e542df88e6 0xd8427242e985f6 0xbf6062803485f7)) (q (w 0xf442e480630c51 0x3dc3b8431781d6 0x1a4434e86a10426 0x206c257853e8427) (w 0x1dc406883e50e9e 0xb7c1358677062e 0x114c05e80c30426 0x101c059862d006a)))))))) (q (q (q (q (q (q (q (w 0x84e17e868f0d2e 0x84a18cc0db1325 0x69c1af42138ab6 0x36c490874f0546) (w 0x19dc18b877101a2 0x2f406182df04d6 0x1a4434e803508a6 0x1a5c20380b30c5a)) (q (w 0x84e17e868f0426 0x17241c083b11101 0x101c1e88753079a 0x1a5c23a828e8703) (w 0xc5c06d860c851f 0xa3c33b8697080e 0xd422980bd0186 0x1a5a147c2fd0d42))) (q (q (w 0x162431642df85be 0xc5c1f280d101b2 0x192405e80c30852 0x101c16f86770aaa) (w 0x84c147869708a6 0x224a109c03505fa 0xa3e0dd8295050a 0x25a216fc1d10f7d)) (q (w 0x3ac21588350082 0x36420487170826 0xe2e1f288c485fb 0xf762a5817909c9) (w 0x119e20883b10799 0x86a2afc2810ca9 0x232c29f86e70922 0x180e05d87c68b13)))) (q (q (q (w 0x15f2306c1150caa 0x32432d457d8b4e 0x8fc113884c8c23 0x1a7609488628c53) (w 0x25ea353c5030795 0x1bde06280e7018a 0x62a301c6030ef5 0x41a0c5c3af0a06)) (q (w 0x20c042810107c2 0x40619984f8810b 0xcce10b826905d9 0xf8613481350491) (w 0xf821e0c3c1089d 0xccc4b782c50a1e 0x1c4e156821704d2 0x1c663e7897f028d))) (q (q (w 0x4061e1847d0201 0x1c62036c06d0101 0x224411585ad103e 0x206156871304c6) (w 0x232c48d85230505 0x1b9c34e86e88e33 0x1c9634b869d8d02 0x1626306850d0b11)) (q (w 0x12441e183090ef5 0xa042a185470a1a 0x162608a80bb0b12 0x3c42ae80270cdd) (w 0xd9c43c85f503e6 0x1c94211887d06ae 0x111c14d86bd0dd2 0x1a5c34086e70252))))) (q (q (q (q (w 0x20640e286f681e3 0x198437a828103e7 0x11dc4c7429b8d82 0x13da392c2af094e) (w 0xfe444a84d1074a 0xb8c40c872507ee 0x13644be865d094e 0x1bda171c65d0872)) (q (w 0x1a5c34086eb0d7a 0x197440c81c50502 0x249416486348e4b 0xb8c392897f05da) (w 0x40a171c6970cba 0xf0a081c3c30176 0x51a0d1c44f0346 0x8ac4488263103e))) (q (q (w 0x2ec4434725855a 0x197404088690c6a 0x1364156897c8e4f 0x186a39ec4390cba) (w 0x78c0fb84f70752 0xab43e388328e9f 0x260a3aec72d0a1a 0xc4c34f477b9032)) (q (w 0x40419b833503ba 0x782080c1950786 0x18d4162808902aa 0x12b444a84d1124a) (w 0x40428683b70a7e 0x19743bd8195042e 0x1e1c3a140898d2e 0x1dec0ca826704fe)))) (q (q (q (w 0x22604480bb0cba 0x22541d4806d0c11 0x43425680cb019a 0x1ccc2a387fb0a46) (w 0xab413487130e5a 0x19743bd81950112 0xfe444a406d842e 0x40638c808987ee)) (q (w 0x85c133847d12a5 0xab4134824883bb 0x11a208ec119023a 0x57e269815f0656) (w 0x213a124c3590609 0x1c1c2b4432b8cd2 0x894113802d0bb6 0x1cec32a823f0a0e))) (q (q (w 0x84a19ac129090a 0x84c3744337846a 0xea6109868486b3 0x2222234c2130de5) (w 0x11428384ad9256 0xa4419a869289a7 0x1a4e06180e6866b 0x204334838b0c55)) (q (w 0x191433b86790e4a 0x19a61f7842c8717 0x24520f2c1e505b1 0x174c3b3469f906a) (w 0x30c24447139086 0x10ac2f187128e67 0xb6a3c6c8350ecf 0x1942b647ad835e)))))) (q (q (q (q (q (w 0x255c3ddc3471102 0x210c06280ed0dfe 0x1efe203842b106a 0x84c342843110ca) (w 0x19dc343867b09b2 0x1f1c11a838a8f8f 0x21341f289608717 0x157a3e3c8350852)) (q (w 0x1c1c05487c7109a 0x45405d818b079a 0x4a441a842907ca 0x1ccc05040a9880e) (w 0x219444083470317 0x1a6c21888430abf 0x238c26c82130702 0x101c2158835090e))) (q (q (w 0x28442188808e67 0x1d7428b80bb1142 0x10a41f287330e5a 0x238c26c88350856) (w 0xe2c0548407090e 0x1abc218855e8e5b 0x364068862f05c2 0x210c1f2832b0702)) (q (w 0x136441a842b0852 0x1934203848711c6 0xe2c054868f0456 0x31405040a98e5a) (w 0xe0406c82f1106e 0x1dec10482c70536 0x20d4215842907ca 0x1b0433086f509b2)))) (q (q (q (w 0xbc63568683080e 0x20405d88870c6d 0x1a64330852b0ebe 0x20605486ad05e2) (w 0xf94044837701e1 0x14ac11a85890426 0x204373868109b2 0x2a439386968153)) (q (w 0x2542040c0810d56 0x1a14218886310ca 0xb6c15c88770426 0x14ac148884305ae) (w 0x8d4429848711c6 0xcd4203883509b2 0xa540f840a991c6 0x178c440858501e3))) (q (q (w 0xf9419581c503e3 0x210c2158429106a 0x238c26c86450cee 0xbc62038853090e) (w 0x1e3210fc067043d 0x101c429848711c6 0x20405482f1066b 0xb6c0fb88808153)) (q (w 0x20d42f182911086 0x1b0437a84d90856 0x7c2178c4070d06 0x214c21588351086) (w 0xcac0e281f1880e 0x136436086610dea 0x101c3bb82f10d32 0xdb2054c0810152))))) (q (q (q (q (w 0x1eb2178c2a30dfe 0x36c18b436d8bb6 0x1c0008357062f 0xe2e429836d05e2) (w 0xadc2a587b70d85 0x157e21882db05ae 0x218c1e48169101d 0xa8c24880e701da)) (q (w 0x157c14081af0a8e 0xe2c208841706ae 0x1444189890882d3 0x11c417087d70866) (w 0x2cc31a81690dd2 0x1a5c19581c50456 0x197437586bd0b12 0x2a404086e70d02))) (q (q (w 0xc4e238897082d3 0x39a0f2c2b903c9 0xd5c16582a30792 0x1df40ae821c8657) (w 0x13344b8896b064a 0x1b0a10ec3a508e2 0x152c07682d902d6 0xa140d7832b0546)) (q (w 0x1ba421883570abe 0xe2c1fe8411043a 0xddc059863503ca 0x1af416881690112) (w 0x20437386810dd6 0xc440d140818152 0x143418881028153 0x11dc27841039196)))) (q (q (q (w 0x153425d842b0726 0x101c25388cb0a2e 0x28c0e0802e82d3 0x101c3bb8168805f) (w 0x91c1e141698102 0x1cf4171416b903a 0x2020d1c1690102 0x1d3c16d41038206)) (q (w 0x5ac14181c189a2 0x148c08186970eca 0x20425388cb0a1a 0x68c35586810cba) (w 0x1bda081c28102d2 0xa0437586bd03ca 0x5ae35586810d2e 0x2240b581c10ec9))) (q (q (w 0x20425382810206 0x68c35586810cba 0xe343ec410382d2 0xa4416d81e30e9e) (w 0x10cc130416b894e 0x18d40a582d9056a 0x13443a787c302da 0x4840a18141034a)) (q (w 0x2240b586970782 0x1cdc285850f0a2e 0x1aac081880310aa 0x5a432e86810346) (w 0x28a040c081094e 0x18ac051c0830216 0x20643098829124a 0x19e433b8781054e))))))) (q (q (q (q (q (q (w 0x40e20386450d16 0x86c0b4c29b0d59 0x54c0b6416b8502 0x7bc431815382e6) (w 0x121c42f85a7024a 0x68c051862c8347 0x210c2e983470b32 0x206430a81c51052)) (q (w 0x1a3c3248781054e 0x40c0b586a10d32 0xd6c248842b0bc6 0x70c25b837506de) (w 0x28e203848711c6 0x40e34587d30751 0x5a20b5c2130d8d 0x40c0b582810c1a))) (q (q (w 0x143428b84070a9a 0x28e051853f0207 0x90c1e683af0785 0x8ac17088b701a2) (w 0x20b42cd81a30c5e 0x1ac435288430856 0x22d43578407038a 0x124425b837102d3)) (q (w 0x1ab4326884f0d6a 0x68e15682b10cf2 0x10ac26d830d02d1 0x148c2a6883b080e) (w 0x101c0d1853f0a2e 0x193433c86b5109e 0x28c15682b10d5a 0x40c35d40a38102)))) (q (q (q (w 0x1ee421e41038692 0x5a42e6830902e2 0x210c26d84df0bae 0x1ac435288350856) (w 0x101c2a687d3080e 0x193433c86b5109e 0x40c15682b10d5a 0xd241bb86bb0a2e)) (q (w 0x233a051c0810146 0x1c6c051410387ca 0x5a613187608147 0x145c3e986850426) (w 0x1ddc3d8868b0a86 0x4520d1c6790f62 0x1f4c23441158c06 0x150c28b84070df2))) (q (q (w 0x70408a816a8383 0x153428685470922 0x5a42a18517080e 0x1c6c04080a30346) (w 0x10f4095888c82d7 0x5c43ad8503087e 0x137c2eb85c30b9a 0x101c21588351086)) (q (w 0x15341f18171916a 0x151c2a184910a2e 0x1ab435886a5080e 0x101c0b586b50eee) (w 0x28e04080a30346 0x6ec26f87e50ba5 0x1c4c345416b85b6 0x10ac41a85e302d6))))) (q (q (q (q (w 0x101c429848711c6 0x68e04080a30502 0x24341d880470eb5 0x69c318835f0b0a) (w 0x1a143cc815d034a 0x15343e982b50976 0x143c28b85250aa2 0x178c2a189a1128e)) (q (w 0x10ac41a83e50c76 0x1a1c322867b0852 0x11e34587b110a6 0x20d414788430ba5) (w 0x238c3c680468377 0x68c2038853090e 0x1762023c0810146 0x51440e40a38176))) (q (q (w 0x42c01788bd0966 0x249431581a38106 0xe4c3098311040e 0x2064203842b0f02) (w 0x19dc08182af0c8a 0x40e3458679055a 0xa04243867103e5 0x1f4a0e0c40711c6)) (q (w 0x1bda0f9c7411082 0x71420388e3090e 0x21143e9421d8502 0x19941a387410a3a) (w 0x206408c80791086 0x178c49281c1043a 0x238c243842b106a 0x1b1c3f841c1880e)))) (q (q (q (w 0x68c316421d8426 0xe4c30a8207043a 0x10a4215878107ca 0x1a8432488190622) (w 0xabc08184070382 0x145c44f4103855a 0x20408180468347 0x1f4c27f89628207)) (q (w 0x84c13586af0383 0x30c17e4207846a 0x11b4089421d910e 0x8740f986af02ba) (w 0x1d9441681c50b76 0x10ac103868f1086 0x1ac432686a5080e 0x11c04081030d6a))) (q (q (w 0x2ec01a86848207 0x143428b85d90fa6 0x8d421483e50a86 0x25cc4434035880e) (w 0x1fdc3c08612840f 0x19dc103862b04c6 0x101c322868b006a 0x10ac2f187be806b)) (q (w 0x1c1436884070487 0x220c05d80a084d7 0x20d442188690bc6 0x9ac35084070856) (w 0x2040238103006a 0x2ec4438638806b 0x19944d985d90216 0x9ae2a1850d0c3e)))))) (q (q (q (q (w 0x20a40dc88b70219 0x98c3b982ed114e 0x154415a826b0426 0x143c28b85250fa6) (w 0x10a43c083e50a86 0x40c2038047006a 0x4360b08258806b 0x2382135c8a70c91)) (q (w 0x20ec35784bb08da 0x145c29187d30a9a 0x151c2a189a10966 0x1ad4203842907ca) (w 0x11c0408103006a 0x1c143688712806b 0x10ac2f1883510a6 0xd4040868b080e))) (q (q (w 0x10ac1ca81ba808f 0x11c203848711c6 0x68c3f44035806a 0x143405440478fa6) (w 0x1fa4248853f0a16 0x8ec05b80a28153 0x11641fe8505020a 0x42c22381670a3a)) (q (w 0x249431a82c50106 0x12f405481fb0c36 0x1b9c15382130dd2 0x206415686970936) (w 0x1bbc14082af0cba 0x20e01a86810102 0x304064814f0ad9 0x190c09188ef02da)))) (q (q (q (w 0x1f942738361068e 0xba051c4bd0fd2 0x21c31a810b074e 0x78c0fd861b124a) (w 0xddc10986e90146 0x126c04183f90112 0x14ac15688190d2e 0x1a0432e86eb0d7a)) (q (w 0xa0404080350dde 0x1aac3d78680805f 0x2043778281005e 0x28c1ac402f806a) (w 0x4540b486968107 0x151c2a184910a1a 0xd4373802f0d02 0xb439f8358810f))) (q (q (w 0x8fc24b8225044e 0x1af410d873b0caa 0x4a43ba82350dd6 0x5343f287e2805b) (w 0xa241ac84bd0862 0xddc35e8775005a 0x1e5a016c129046a 0x1cec24a84dd044a)) (q (w 0x2de0f781e70436 0x249406282c102f9 0x2dc144859d0b6a 0x4a401681e703de) (w 0xb61bb86eb0d7a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(4,12148088965),(5,1026920227353051177),(6,563017030409265229),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(20,5131925054316224388109248872235072),(22,5131962171056017843502023606444073),(23,1153060605512712279),(24,68727664902209),(26,1153060604102844503),(28,71335183677961894102401192),(33,7382507579),(34,56631627014151),(35,77380587498691611555774512),(40,1044962122310688903),(46,1040418935164510343),(54,5192923329040899368926646853435479),(57,62128246104143),(60,15504023716),(62,101166210342935),(63,6308732987),(64,1153060609002373207),(65,23112001876161601638587479458873231692100956192809),(66,470470414121588637305318547592),(67,77380587534779238487228503),(68,139103053660256),(70,30830043577577798159613956),(74,101553310987325458780332041),(75,62128782958640),(76,14026547292),(77,864795593335423126),(78,4362584117),(79,454917440850173957),(80,2751627281),(81,168798831488416403676063999987534554071081),(82,34155917976801307974443061),(83,2535576054278599099717986134999084),(84,42540427881790067359924633129861308464),(88,8449478080004202184840),(89,5839003679),(92,7748447747163028619411),(113,32989308690452),(119,860289795288826018),(120,4362444817),(121,7382483003),(122,2028404386586195586886435954900998),(124,4362584123),(128,77380587593330982317793376),(132,563012082606710825),(134,1040435979876712583),(135,4058747620857078947877),(136,8523224515651023069206),(137,1044962118283829335),(139,70124486754715918436475046),(141,1139514621721690279),(142,1139516820744904867),(147,88859811116179601865359365),(150,2150185501824502583400235148558340),(152,10773132750418941878293),(153,10773348923201055662084),(162,810742502202318980),(163,1026915284316102788),(164,1026919682631049348),(168,1324083581899038726),(169,10847144908894574551076),(175,1040455772629491847),(177,1035923583082487942),(181,2292174754798092559005000313348156),(184,18777597055355030786724459809868365865),(186,68727060865121),(188,279807395833728110513388732462),(197,15089828501748629823505),(198,6510215199),(200,130298906689572),(201,1806001728584532012),(205,68726725271643),(207,123315045795675641727402050),(210,102266259734690),(215,1819512527936528430),(217,508967235126427693),(218,8892402627796626940069),(220,77380587498732848208527522),(221,34156065550757746746867777),(222,68726859505751),(223,8523413666835372630078),(224,828724460756123735),(231,8388993063),(234,5192923329041046888836042277068962),(236,8389402704),(238,132504104542371),(242,4362461225),(244,35737685041172),(248,33853834095850240357179438),(249,96113772087446120708816926),(255,68725651284013),(257,62870599741582824055120008),(259,1139516820744232991),(262,1085469776657326242),(265,139103724535895),(268,14026776673),(270,4169441595551012896799),(271,454899299512557573),(272,88255311515560969450618884),(276,120897083408414749952999442),(278,6936804533563708219540),(289,33853834095854090057170997),(292,65894242622850078675615876),(309,103366442377268),(311,8389484636),(312,68727060865116),(317,124258908332187),(318,563017031214342189),(319,106115691282594),(323,8389140539),(337,222655533981702),(338,1031430430090764457),(357,60480052568134),(358,105014904504479),(362,67074571862063),(366,549493036447842323),(367,1067415238322028591),(371,563017031214809165),(372,6308945987),(375,9445872482559229968544),(376,1824005682270380038),(377,1135026966690889852),(378,56631627382820),(379,80273342496835),(381,508967236468842544),(383,213861857525859),(384,887298196832829572),(385,896305396087570564),(386,950348591616016516),(387,124804368744580),(389,178125984538628),(393,1153054011261837488),(394,1044961022799421573),(395,30831076779894610128330756),(396,5838807047),(400,14831853648),(401,1468229558850871302),(406,126457663250566),(407,8117513257767505510534),(408,67077122302031),(409,77380144655278989490167977),(410,53332152950825),(411,139103723774005),(412,14462535618802949144606),(416,7010564471209895206948),(419,15053020595190753755202),(421,923326993851793540),(422,3557105669),(423,932334193106534532),(424,1826974),(425,68725987065947),(426,986377388634980484),(427,463926292795170823),(428,1139509668617125975),(433,2271899778577775274351287710793772),(437,119860593524822),(438,14905446628855839572009),(448,2271892348216976812057309395361814),(449,4058707082415199346758),(451,77380144655278989490192553),(452,53198824209243672341971077),(453,262473817173825622978498773033),(474,1751949738842415122),(478,283753167957860360),(480,584376917884796147473245946020),(491,441403896880578610),(494,18777394199067716696632022498709733422),(496,7121289988699581685929),(497,67077793480783),(513,53332488708127),(518,53331683303455),(521,6107619359),(527,76473782309401008938786864),(528,1139516820744937641),(529,463926291520200745),(530,342311508388257798),(537,87421308928096),(539,1071984270167023791),(545,563012082606833700),(547,4026966052),(559,131404995559591),(563,6107619350),(565,1085497268072390852),(575,262463237818372264576912883718),(578,7181475876),(579,876638),(580,1842020080779714564),(581,68726724976693),(582,55531914371117),(583,91816603738182),(588,67627347927078),(589,55529364168745),(592,13429734148748914294828),(593,13429788193594314162220),(594,13429788191944442740780),(598,17614319628469840621752187167046950918),(604,1135039063399170220),(608,508963389318750249),(613,13503521126143398363182),(617,144296839433652526962859185777622565314583),(618,131957436039342),(619,131407076245678),(631,2150158270771006118243477641109550),(654,62129319952422),(660,138555311235258),(665,68726725247036),(686,1751936540138848260),(688,1769950938648330244),(689,1787965337157812228),(690,8389361717),(691,1751958533056086060),(692,1823994134176776196),(693,3318039),(694,1842008532686258180),(695,53332622893135),(696,19948751844240868136501252),(698,3252489),(699,3350793),(700,2150168177918171692144604718940204),(701,3318029),(702,277332120402588641210264829996),(703,3186967),(704,3252503),(705,68725651284027),(706,262470492037476332793191841836),(707,3350807),(710,3252517),(712,3350821),(714,3252519),(715,3285287),(718,1769972931565568044),(719,1787960941393371154),(720,1783483730447679532),(721,14352044320389790793794),(722,1819512527466643500),(723,1842030525603495980),(726,9445602263833614090399),(727,14499618272979467206722),(728,14794766178158820032578),(729,62129320009798),(733,3350847),(734,2251609936497483573855380341899308),(736,77378373754336014173986961),(738,3318085),(740,60479448473622),(742,3252551),(743,3318087),(744,3763487110841554223108),(745,14942340130748496445506),(746,224307217989731),(747,14610298737421724516418),(748,125908847050900),(749,14905446628855839596585),(750,2990417),(751,262472305868950137102397882384),(753,53332153081935),(754,80273342496875),(756,756685010740740136),(758,1026900988382969956),(760,864771401797632064),(761,1134987379439861884),(763,1080944183911415920),(768,80273342496854),(771,1035908187637710950),(772,80273342496864),(773,810728206269186100),(775,35737684967444),(776,55528894382085),(779,106114214781063),(784,15053052129185513586754),(787,77380144848956866029813934),(788,22972136493605244360753158),(797,76472675504756587171135569),(798,68725986926609),(801,307042076661112988414421516332),(803,68726255132717),(805,16913244367),(807,77380587539282837779161236),(808,486444288650321940),(810,454900949786730537),(811,77380587593330981445533858),(813,454892702778163205),(815,56627600588807),(817,5839044627),(819,1026940575633997924),(820,6510215245),(822,1026913079789002789),(823,41786072432646),(825,51682885648403),(830,2150098844208105591415721020260358),(836,56631426015279),(841,180229),(846,8486529186987659493429),(847,262474119515992529470453506054),(851,54432134520902),(857,47831507435527),(863,4362567711),(865,2048766033420227578026672261546020),(869,222108462882864),(870,1134986277444886544),(871,10603995228),(873,123616465476733269268643844),(875,62125158727697),(880,68725315878991),(886,563017030409134125),(895,5838635027),(899,391858250309730311),(901,262473816140708868510860869638),(903,104465954152598),(904,8389378110),(906,8523332619641111781512),(907,53332152991775),(908,77380587593330983257620649),(909,14831853655),(910,51682885394454),(911,8389361724),(912,4026966066),(913,5570568245),(914,9335079428127093784744),(916,8389509214),(917,76471679349086047502598174),(919,8389509182),(920,869296994543542434),(922,76169447894176891979923486),(923,9445872508951536042172),(924,103366442524819),(925,454896551270432809),(928,62129319952446),(929,855785096015585430),(930,869287647956426902),(931,6510305342),(932,6308741171),(933,131407076188334),(934,77380587593332631719485609),(936,8892199939422498898056),(937,2751643665),(938,8389402677),(939,8389492796),(940,127558718603428),(941,53332153090118),(944,633901773084911518939671339176),(945,76171182117838041390874820),(946,1139514621721690274),(947,2150175606767665265434210060419113),(948,53332421533776),(949,101167217803412),(950,1139538264443338957),(951,62127776063527),(952,6510313559),(954,454892702644117542),(956,8389492828),(957,77380587593326033643094178),(959,8389402718),(960,62128917299217),(961,10603995231),(962,77380144655278989489987729),(963,1237012),(964,563017029805252677),(965,103366442524836),(967,69823804956923239918264470),(968,67627213692996),(969,869298644079460514),(970,1122324),(973,2515298598550835422096582739853378),(974,103366241099924),(975,12684107824),(976,434184),(977,1044961022799282309),(978,8389402711),(979,454899300049461268),(980,3556835333),(981,53332152991795),(983,62126769537065),(984,92365487071272),(985,16779067539),(986,8389402655),(989,18611342099260499994968268330653261830),(990,1044961022799618212),(991,33853834095850241162494005),(992,8389140528),(994,59380406312996),(996,60480052420678),(997,495452589698629654),(998,77378373727310567179542673),(999,9445872477612233072813),(1001,67077793439838),(1002,563009333827960868),(1003,1085495069049110703),(1005,60480052568102),(1006,62129588150313),(1007,131957435981998),(1008,33551491928950896100589612),(1010,7382720599),(1011,7584145475),(1012,62129655570480),(1013,67627549253702),(1014,563017031214735420),(1016,7382687775),(1018,17614360255194815450199064448174727207),(1020,32038858743756181790359570),(1022,1040435979876712623),(1023,828744802392399966),(1024,262472003526792244406432153644),(1026,6789203551126641369119),(1027,8449437547608159715461),(1028,124809335308436),(1029,76473819184912146277613718),(1030,1044962122311188615),(1032,5838725128),(1033,8560226107788530868359),(1034,855785096216764551),(1035,1085495068914893005),(1036,1139516821281816738),(1039,846777897163571333),(1040,213310356627460),(1041,8187682863),(1042,62128917282893),(1043,17248944193),(1045,138553766846531),(1046,123314603042287727034376258),(1047,508967237811044429),(1048,65541),(1050,6510329933),(1051,8412584580857035210768),(1052,25994340227052891329839108),(1054,277330607695589446404865884176),(1055,104465952989204),(1057,794715),(1059,106115490029732),(1062,342311506240749574),(1063,77380587498728999716487330),(1064,15053052129185513480258),(1065,6308765755),(1067,463926291318947887),(1068,68727060865084),(1069,106115624247446),(1070,7121289988699447361695),(1071,6308716575),(1072,262470492037476332790708486148),(1073,59380540940324),(1074,56631426293839),(1075,55528558764037),(1076,139101174407316),(1077,8389361723),(1078,68727060791341),(1079,6308634671),(1080,1220616),(1081,103366241058964),(1082,9297974246605583335548),(1087,855785095411523719),(1088,277330608654923736974124138512),(1089,72539681652918763341316112),(1090,14942340134597927993410),(1091,5838725140),(1092,32038674249289998237229062),(1093,106115490029716),(1095,59380540940356),(1096,139101174407332),(1098,119860593524832),(1099,96114104160348151795269662),(1100,1157493281471881280),(1101,14610298741271156064322),(1102,1139543212245418148),(1104,8188076111),(1105,6510313503),(1106,1085473625552068770),(1108,262474421489161483201370275844),(1109,68726725247027),(1110,26391030841361),(1111,454892702778335252),(1112,60479649619999),(1113,68727060881470),(1114,508966138433806377),(1116,1468220762757849127),(1117,56631426162767),(1119,869298644079419554),(1120,1157564208629153856),(1121,563017030878896181),(1122,53332488675359),(1123,108313439436965),(1124,68727060881502),(1126,1044961020786016365),(1128,574473094121388438569734209705),(1129,120960977502356),(1131,57430765635247113562521640),(1132,103366241099940),(1133,68725987041367),(1134,1126026915805282482),(1135,434198),(1137,6510272579),(1138,55529833930793),(1139,70126147096801536703266948),(1140,119687567288493311217205314),(1141,129757943210148),(1142,72846488539946319787458735),(1143,29140078370836),(1145,77380144848956864553558185),(1146,508967236401635369),(1147,77380144848956864620781744),(1150,712771),(1151,67),(1152,13503521126143398363185),(1153,125906229469332),(1154,16106971203),(1156,990907379897245829),(1157,563000534513369133),(1159,495452588557590569),(1160,738658515052658740),(1161,86869807996990),(1163,104465752727718),(1164,1237045),(1166,62128917282833),(1170,5838905375),(1171,7121294492298605027490),(1172,125906699329705),(1174,67077793103919),(1175,127005741097110),(1176,869294243817947232),(1177,99516742074432),(1178,855785095612850311),(1179,76471605562108653757284511),(1180,62129655119919),(1181,722987208043732522256977526788),(1182,633898145016045481903791554720),(1183,8855482117502895767718),(1185,67077793480751),(1186,56630687948822),(1187,62129655259183),(1188,262470492369526738817313333252),(1189,129757741392005),(1190,1134994527406293116),(1191,9445818463007429730480),(1193,1044936280432255139),(1194,17248551025),(1196,270245116042616837),(1197,77378373745326615896096930),(1199,60480052453383),(1201,6788910782514165637202),(1202,103907405889556),(1203,8560221604188903317640),(1210,7121271972651402051746),(1211,9334921801040624165026),(1212,62129319993438),(1219,132506655146191),(1220,9445818463007429484711),(1221,76473819441645366543745186),(1224,20605326116852563957543899932555493420),(1226,14942254549157745311748),(1227,1139540463332327612),(1228,1044949476048404502),(1229,76471347307691621823561876),(1230,124807321944214),(1232,1153060608063275196),(1234,29139474219027),(1245,633901772789619496370937012311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2652260,get4 s2652260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2652260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3c44385ad0c69 0x24c439282630176 0x22401686970a56 0x1bbc34086e7010e) (w 0xd4355802f0102 0x186c2e08634805b 0x78c0fd8419056a 0x12f405487d30a9e)) (q (w 0x12d428b82130dd2 0x1bbc34085470a86 0x21e0178081006a 0x249431a82c90b81) (w 0x28c0f181fb0c36 0x2241bb82130dd2 0x1af42958235010e 0xd437786810dd6))) (q (q (w 0x21e21c802f0102 0x18240af87e90dd1 0x32c066884f112a 0x124425a84b30a46) (w 0x151c2a189a10c9e 0x9fc41f40a38cba 0x4840a080bb02da 0x14ac488893104c6)) (q (w 0x2a635586970cba 0x2444131814112b5 0x21c34b80a903c6 0x1a0432e852b005a) (w 0xb601a86ab005e 0x139416c854b0715 0x1af42a38491128e 0xb40fc802f0dd6)))) (q (q (q (w 0x1b9c04086810dde 0x10441ee4087806a 0xb6c16c838b050a 0x21c044837703ca) (w 0x7e437586bd0dce 0x1a0404086ef005a 0x1fa41ac4087806a 0x1bbc01681f90922)) (q (w 0x20401a82350d02 0x2241bb80828153 0x14ac11a80a90a8e 0x7e401786eb0d7a) (w 0x1a0404086ef005a 0x20e0438439006a 0xbc40038001062d 0x13943f481af0a96))) (q (q (w 0x124416c81e505b6 0x1e0fc86eb0d7a 0x18d416684330681 0x4840a081430166) (w 0x1504285850f0782 0x20c34b80a3000e 0xb40fc802f0cba 0xd434080810dde)) (q (w 0xf1c2e44007810e 0xb625e85b312c6 0xfc2b885010cb5 0x1bfc25e87db0fa6) (w 0x314342878101da 0x8d433b867b0426 0x155434587b10d06 0x2172017c0070cf2))))) (q (q (q (q (w 0x42c01ac725041e 0x81c3c0862b0c26 0xbc33b82ad0d16 0x1c33c85550f62) (w 0x5442cb85b6805f 0x1fc418f81cd03e6 0x12f42d987db0e82 0xae443782d88103)) (q (w 0x19ec26c87b103e2 0xb7c2a240838d0e 0xb6c16c8281035e 0xa0420f85d2810f) (w 0x19a2043c2db010e 0x20c2ad40a38736 0xbe01782d1000e 0xd1c1c0818b1101))) (q (q (w 0x210c41a842b0bc6 0x226435880a9880e 0x1c29584d90aaa 0x1952060c02f016f) (w 0x326094873b0c52 0x20b4081c0670911 0x10ac42180e701da 0x12140548105818a)) (q (w 0x2a208ac2e90252 0x7bc2c240a98e0a 0x1534272852103ce 0xf942f1863b02e2) (w 0x20d4214842b1086 0xd20a6c48705d2 0xfbc2134035855a 0xb434d414f8736)))) (q (q (q (w 0x53417282ad0426 0xb617480a9022a 0x39c075806310c1 0x19c41841158912) (w 0x20b40afc115029b 0x10a421583e9072a 0x2a40a7802d0d62 0xd3408a402d85d2)) (q (w 0x187441b80350d32 0x1e0431b85e3105a 0x1ab410e842b1086 0x2a40a7802d0dea) (w 0xb2a016c40705d2 0xb201ac4bf063a 0xb6003802f0182 0x1c12060c8530ecd))) (q (q (w 0xcd401741158fba 0x101c060402d805a 0x306203856e805f 0x14743a081cd03e5) (w 0x8ac0a188d6829f 0x84c03c886904c6 0x18ac164814f0d0a 0x210c2d885b7043a)) (q (w 0x1a1c33d802d0ade 0x19e42aa868b0f62 0x59e3d88835000e 0x74426540b7816e) (w 0x57c1a341698a9a 0x2a41f48395090e 0x2a617484290856 0x2f403186d30ba1)))))) (q (q (q (q (q (w 0x12241e780e701d6 0x101c054415f829a 0x20d2054c167016e 0x10a2054c0a9080e) (w 0x20a05bc3ff07d2 0x1742017c487005e 0x2f41bc80411152 0x2dc44387171022)) (q (w 0x220c24487528107 0x17da0b3c705068e 0x32c066870100ba 0x3442ec88650d42) (w 0x188c1d785030e46 0xde41cb83cb07a2 0x534041863f02ce 0x10ac05b868b0e0a))) (q (q (w 0x10a41f282e9106a 0xb441a82e9005e 0xf244cc402d8152 0x101c016402f8636) (w 0x2a4168800712aa 0x145412085d8805b 0x10d4236846080bb 0x205440540838636)) (q (w 0x12f43f240a98456 0x5c615f855282cf 0x1c620bec55511e5 0x13cc1c9838d0642) (w 0x11e42aa821702fa 0xf14284418b894e 0x7ce10188188347 0x80e06380bf0ad9)))) (q (q (q (w 0xf441bc83e910c1 0x81e2158429106a 0x81c474839d0cd1 0x158c2b0857300d6) (w 0x2342011c023017a 0x85c23e877b0e9a 0xcf20c5c18b0aaa 0x442103c47b0622)) (q (w 0x83e497815901a2 0x86e28183c508ad 0x87617484870485 0x12f42da87e50b5d) (w 0x8741ca8241829e 0x121c2158835124a 0xf940c5421d85d2 0xb421584290726))) (q (q (w 0x70435042438c92 0x87434782670486 0x19940c5421d805a 0x10ac1c9802d0d5e) (w 0x874109842907ca 0x42c0f982ea8317 0x1dc49286390592 0x1c043c0861f042a)) (q (w 0x99c21583930316 0x87434d86af0cca 0x8a0c5c213005a 0x3ac07383d10082) (w 0x4bc04f402385d2 0x21bc365409f8f52 0xba405b81f10ba6 0x11a0f8c0c1106a))))) (q (q (q (q (w 0x5ac3a0855b05a6 0x121c06081f109b2 0x20d421582e905a2 0x11e0c5842907ca) (w 0x1a6c06080a50f7d 0x62c17480470dfa 0xcca023c4070426 0x29615689770aaa)) (q (w 0x34406c80290c5d 0xa6295893304ca 0x22a402f80c301c9 0xecc23e83d1030a) (w 0x8340aa80c3879a 0xa413282a90eca 0x3962958933014a 0x6e429284eb0a89))) (q (q (w 0x55c0618205041a 0x3943ce80cb0be2 0x99405288430052 0x11c29589330012) (w 0x10a41f28835005a 0x2a40c885448053 0x48437c85f70862 0x25dc44889290196)) (q (w 0x1ad415688690842 0x99421483e50052 0x14ac499802d0012 0x1fc40a74029808e) (w 0xa425e86210b76 0x11c13281c08053 0x1ac40528705005a 0x11c01680290cd6)))) (q (q (q (w 0x2a624381f08053 0x46c12f40c38052 0xa0416b82b50e86 0x145c04340e584ca) (w 0x1f4c3a087e505a6 0x30c06084bd02d6 0x10ac214883507ca 0x1d62014c029090e)) (q (w 0x101c014408788f6 0x104c34f402991c6 0x18e42b780d907a2 0x32c303803b0c2e) (w 0x2437e86af10d2 0x83c01680470052 0xa6023802d04ca 0x8c06880e51375))) (q (q (w 0x2a426c855b090e 0xa4168842907ca 0xb4023826502ca 0x26243a84023880e) (w 0xb6188889c8053 0x144c4ce817704c1 0x151405d89648077 0x159a023c50b1012)) (q (w 0x4cc2c5855d0d92 0x724112822701b6 0x8ec07381e9047e 0xa4406282db05ae) (w 0x30e4ac80ec8153 0x2a614880c50152 0x39603c813d0425 0x46e15186ff0ad1))))))) (q (q (q (q (q (q (w 0xb5c16d82b70bb6 0x1b9c090802c829f 0xb601183570cbe 0x7940a7811b035d) (w 0x1a04460802d029a 0x1af437586e9000e 0x8c340402d8046 0x3cc13981a28237)) (q (w 0x12543fa82410a42 0x16cc3ed87e5092e 0x10c425e87f1116a 0x1bbc3738827006a) (w 0x8c08d86bd0dd6 0x5ca01ac007005a 0x16bc0d885e1012a 0x139c1b080730c86))) (q (q (w 0x1ce25e87e50fd2 0x140427e810f0479 0x16742da82c10a9e 0x314359847f0512) (w 0x8c3f886eb0d7a 0x2543958696812b 0x7ec0f3861b0216 0x18d403981e303de)) (q (w 0x14ac35584bd0fe2 0x10e401186eb0d7a 0x8c3778007104e 0x1ba408d802d006a) (w 0x14f40ea402d8046 0x22423e83a509f6 0x1974355821700da 0xd601188c1005a)))) (q (q (q (w 0x14242c982270ac1 0x1b6344854902a2 0x10cc00488df0d2d 0xf240a586350e8a) (w 0x2042d987db0fe2 0x8c37386ef097a 0x1aac01a802d02ca 0x140425640358046)) (q (w 0x1f6c165854d063e 0xf2a039c2b9056e 0x20622a83d109a6 0x1b444480c70f4d) (w 0x1f6c165821b063e 0xae415b84310a96 0x1d0c065899a80db 0x2449a84330c12))) (q (q (w 0x1c2a004c65d04ca 0x20422d831f018a 0x2434b806d00e6 0x59415a82b70572) (w 0x18d421886eb0d7a 0x24da036c0230166 0x2632e8009059e 0x1b4004809d0d2d)) (q (w 0x8c37380b30c6a 0xf4201ac035005a 0x19ca036c0db063e 0x59405440738766) (w 0x5f447b81008103 0x11e425388c1042e 0x123c3a240958d56 0xea04ec0d10792))))) (q (q (q (q (w 0x252c22484510866 0xe4c017410188f6 0x1f2c080849109c6 0xb24188847b013a) (w 0x12f40e087f10c6a 0x25437786ab04ce 0x10e4040402f8046 0x2431a4081805e)) (q (w 0x20434b80098166 0xb401a8023005e 0x1822016c0230dd2 0xb241318037021a) (w 0x1aac48889310456 0x2ec498402f846a 0x32c0174035910e 0xd431a86ab1262))) (q (q (w 0x1aac016852b0426 0x84c016402f8046 0x20615b80f8806b 0x1684090859502a5) (w 0xb6c3cf829510e6 0x1d9204ac6810dd6 0x53a04ec53b11da 0x153c16985030e0e)) (q (w 0x21cc09086c309fa 0x17f41d68901013a 0x7b40fb859d0c36 0x1974229809503c6) (w 0x105c0a6821309b2 0x1bac0f2838b0822 0x11c404086810d7a 0x265204ac2d10ab6)))) (q (q (q (w 0x25405d80e70d66 0x7940a6808106da 0x1a0400386eb0d7a 0x8c373802f005a) (w 0x204004802e8103 0x245a004c0350046 0xca44b3402f82b2 0xedc1828051112a)) (q (w 0x1b5c30d805d0772 0x1a0437785390a6e 0x48408c8023000e 0x1124253876d01ca) (w 0x50c21a846d0622 0x240168079006a 0x262b385a8800f 0x230a011c0cd100d))) (q (q (w 0xdec353402d8922 0x1c35440359176 0x34c06b856c80a3 0x16c130405d868e) (w 0x25600386588103 0x154a04ec14b02dd 0x116a072c40b0986 0x114075803f0082)) (q (w 0x169c2fd84a4807f 0x3e61cd882e808b 0x484280802d08a1 0xb6149823f0476) (w 0x40613487930459 0x254a087c0070d29 0x6b40b6411b842e 0x14ca092c12510c6)))))) (q (q (q (q (q (w 0xdfc2c2415187ca 0x46423b875882a7 0x4643de4165823e 0x65c22584b9023e) (w 0x7f20b5c11f0232 0x22e422b40098012 0x171c185416f88b2 0x20b40af865882ef)) (q (w 0x10b427f851b072a 0x113c24883f10a5a 0x5ac23d85e90622 0x194c08f811909b2) (w 0x4404a86750cd6 0x5d433080170036 0x196a08cc0950cea 0x9aa08fc12f0f8a))) (q (q (w 0x57e0d081970566 0x14c208cc1190cb9 0x17340b7416b87ca 0x19420bac5d702df) (w 0x1304303418b8926 0x1d8c2b1846d0b42 0x199c06380bf0e0e 0x242c11e84fd09fe)) (q (w 0xf94455852d0faa 0xbdc2f2830709b2 0x1c2f9848b0602 0xd541a5834f06d6) (w 0x1c1c42641918232 0x10fc1b280bf0a06 0x17b4221818b0faa 0x17cc18281910bb2)))) (q (q (q (w 0xd3c1aa836b000e 0x17620c8c1190696 0x4a40cbc66707f6 0xd3c1b58007060a) (w 0x68608c83550696 0x6840c88493032d 0xdac00385f3060a 0x4641a5834f06aa)) (q (w 0x15c2067c235019e 0x3b4073803f01aa 0x10142c241918862 0xf9c0f581f5032f) (w 0x247431e84e90856 0xf9c0cb41a1873e 0x10b421581cb07da 0x6420cbc4e309d2))) (q (q (w 0x27c3378571017e 0x181c218888f007e 0xc041c9839b0e2a 0x68400f80770606) (w 0x1c2f984930916 0xd542f282f706d6 0x17a408c834b069e 0x191c0cb401f819e)) (q (w 0xbdc2f2801f09d2 0x1c2f984930916 0xd541a5834f06d6 0xd3c1aa88950232) (w 0x1d8a00fc1190696 0x7c333800708f6 0xdac180830709b2 0x4641a5834f06aa))))) (q (q (q (q (w 0x236200fc0cf0bd2 0x1f5429981210502 0x1d8c03bc5ed0926 0x182c44a83f109b2) (w 0x17cc1838301003e 0xd3c1aa836b000e 0x1da067c1190696 0x22541f880cf08f6)) (q (w 0xd3c1b580070be6 0x182c08c83550696 0xd541fd401f803e 0x1de29581190696) (w 0x39c1ca83ff1291 0x53421684290146 0x1dc2ec88950176 0x17a418282f70bca))) (q (q (w 0xd3c1aa836b003e 0x17b200fc1190696 0x225200fc01f04e2 0xd3c1aa801f07e2) (w 0x17ca00fc1190696 0xdac00f8077800e 0x4641a5834f06aa 0xa844a18584803f)) (q (w 0x1fb41f983eb051a 0x124c28c877907c6 0x10c43448856819f 0x65e1f6842c8323) (w 0x686062829f047d 0x5462ec828102a1 0x68e0d581a9047d 0x14720d4c4b1129d)))) (q (q (q (w 0x7e43e041af880e 0x7560fd88ac8373 0x13d20f6c4a908d5 0x4fc04341f183c6) (w 0x7ce255846a810f 0x15420fac7910aa1 0xc9c103416982d2 0xa5c16041fb80e2)) (q (w 0x1ca40e8807f0b0a 0x174c2dc85190aa2 0x81e0ef84d480ff 0x3ba01ac3790069) (w 0x1a52077c275036e 0x9c18541b7818a 0x34c06b8562841b 0x35e00386d481a7))) (q (q (w 0xbca107c3291019 0xdcc25c83df130e 0x1ecc22481410786 0xc4403c83b90196) (w 0x10d410783150be6 0x95405c407988da 0x98205cc22b0496 0x77e0ae843703be)) (q (w 0xdc425c89870039 0x7210ac44d0896 0x118c1c787df102e 0xee428a852708ca) (w 0x86e0ce84350456 0x2bc38782450429 0x149c13c821b0172 0x145413d852504ee)))))))) (q (q (q (q (q (q (q (w 0x8ac21a81990772 0x666065824e8173 0x6940a0844b0386 0x6c115843502ba) (w 0x12ac10342158172 0x9740d282450896 0x8ac05781df04c2 0x11941c780b90036)) (q (w 0x81e21a821508c6 0x50422581c3049d 0x1db4291801c8387 0x74294832e803b) (w 0x6940ef80b50a2a 0x118c1c782070386 0x6c05c821508ca 0x561158435002a))) (q (q (w 0x182200ec0b30c81 0x59433840b9837a 0x1e8c18041658232 0xc0c0a181c3889a) (w 0x10d4231846102c2 0x17da103c165002a 0x70c0a18215803e 0x1640ef87de8387)) (q (w 0x10d40e1816108ca 0x81c0b280150456 0x129c05c80788387 0xc5418886010892) (w 0x81c25d81c3041e 0x19c200ac015086a 0x11b400a40798232 0x1e4c0a08846802b)))) (q (q (q (w 0x7dc3e040b984fe 0x70e18881f28233 0x14d40e483610b09 0x7fc2c182db05ae) (w 0x53418c856283bf 0x1c440e8872883e7 0x1e608d807883ef 0x29208dc2ab07c1)) (q (w 0xb1c05c40a5823a 0x4762aa86568173 0x1120ffc5550ef5 0x120c2be40458902) (w 0x86e0ca88d0840f 0x1fa10ec0bf1349 0x9bc0ef407f890e 0x9fc398811683bf))) (q (q (w 0x1e40ac802f0586 0x1e618781ec805f 0x45e28d83d30a61 0x1c820f6c26312e9) (w 0xdec394422d853e 0x1c346424186fa 0x7340e8845c8487 0xa94398817e83a3)) (q (w 0x61a12ac269027a 0x204c0b1426b827e 0x40c076416388be 0x20b40cb410381ce) (w 0x10141ff8347032f 0x12343ab419f833e 0x101c0fb426f893e 0x9ce1f886a284e3))))) (q (q (q (q (w 0x53a13ac5a31041 0x142213bc14d0632 0x77c21640ab8156 0x22a20efc3f10532) (w 0x124401842798d26 0x109c1b0852c8063 0xfc4462427b87da 0x9e2141c10f0d46)) (q (w 0x102438b80d900e6 0xa0e141869484f3 0x9ca142c5551279 0x236c03f4273821e) (w 0x90428c827b0a62 0x43c35182830d22 0x1a541398407084e 0x43e03a826a80ff))) (q (q (w 0x2203fc07f0d2d 0x2627184e7035a 0x16f2135c7370ec1 0x217c41a842b0356) (w 0x1afc458886f0e8e 0x1fa139c2bb05b2 0xd943c44283855a 0x40439c8874851f)) (q (w 0x40613486750f26 0x19d4115811b03d9 0x55c080411b800e 0x406003811b02aa) (w 0x20d431080351101 0x19c244842b1086 0x101c07380ed00d2 0x1a3436a87090de2)))) (q (q (q (w 0x584381888b0176 0x1ce4115881f0be6 0x46e13186750f26 0x221c320894d0e69) (w 0x222c40f80bb0236 0x8ac13186750f26 0xbd41b3884c8237 0x58637d88630cbe)) (q (w 0xa56115867503d9 0x1bc214bc10b0711 0x17cc1dc83c30e36 0x48446381610046) (w 0x56c05d80bd049a 0x8ac3fe8703052a 0x1a340ca82c704c6 0x42c04240bd8236))) (q (q (w 0x253434680690c4a 0x1892042c05f058e 0x17c0348085052e 0x76c3468121013a) (w 0x32c43a408583a6 0x274042824c813b 0x216131822b02b6 0x2f404288870c81)) (q (w 0x1b9408d8195052a 0x16144968362810b 0x2f6388854f070a 0x1f4a08dc2230459) (w 0x68c41e415b8fd6 0x189c19d802882c3 0x1c32014c21709f6 0x74e37180070f4a)))))) (q (q (q (q (q (w 0x8520edc92704a9 0x9e42e842238466 0x10ac41a83790082 0x3ac34983d100e6) (w 0x74c377404191b6 0x956131807e83a7 0x6a213cc22705b9 0x124432841a98422)) (q (w 0x294156826a8423 0xe1a052c55504c6 0x6c411f426b84ce 0x24a214ac29d0eae) (w 0x5bc44d41db83b6 0x34150828d0fc2 0x1b6c218842d0e3e 0x101c28c86b90dba))) (q (q (w 0xbc0ed840b0802 0x1b7c131847d03ba 0x1774250400d880e 0x10b405083610746) (w 0xa8444580bb0ef2 0x2c29884390502 0x101c205800d0f62 0x146403f81d30852)) (q (w 0xbe06c8040801b 0x10615e82bf0b09 0x212006c3f10019 0x34042c6e50202) (w 0x5ac2ec400d80fe 0x93414088bf028e 0x182405a80af0e72 0x19740f6805704c6)))) (q (q (q (w 0x9d422040b58456 0xfcc1f58431128a 0x1ff438f81210dd2 0xa043c9824d0dce) (w 0x8440f80cd0046 0x1bac35e8263016a 0x197413f80d10a32 0x92a010c6d90456)) (q (w 0x2be1158263015e 0x182402b88050db1 0x8ac13184330c6a 0x8415580af103e) (w 0x8603f822b04c6 0x18d438884190db1 0x8442d82b50592 0x3603f800d0de2))) (q (q (w 0x3443483bf0149 0x1b62006c1d300fe 0x1c1f282c90d9e 0x155413f84af0a8e) (w 0xb1c04a881903a6 0x74c1f281fe8043 0x29600386dc80af 0x15c00388a30c65)) (q (w 0x2be00386d880af 0xd9c212405780ae 0x108c32f88630142 0x19fc36d866d0c32) (w 0x3a205ac0a5000e 0xc063810181ba 0x15fc2e2830b041a 0x123425185f50bf2))))) (q (q (q (q (w 0x197c43183670192 0x51e21881290846 0x3402b87850169 0x4742aa802104d6) (w 0x6dc108405783a6 0x47433f86db0a82 0x8d4109855504d6 0x13ec04c889482d7)) (q (w 0x229425781a907ca 0x148c4c581ff130e 0x11c40b5850b0a4a 0x1554010800d00ae) (w 0xeb4045405783a6 0x13e413080ff00a6 0x574189851303c2 0x14e23887d7099e))) (q (q (w 0x19fc36d81b70ca1 0x51c31c408b846a 0x266451862b0c6e 0x1c1f2852b0d3a) (w 0x26404440ff801a 0x3fc24884f709a2 0x14ac1d6810b000e 0x9ac1048053001a)) (q (w 0xf940e985550042 0xa14029800d016a 0x9ac02b8209033a 0x74c08e85550042) (w 0x34003808a80af 0x124408e802104d6 0x74c2aa80570a8e 0x3b401e847e80af)))) (q (q (q (w 0x1bd434180c511be 0x27c09640898d82 0x1a1421880c5007e 0x22424d86870cf6) (w 0xfe40c81c50502 0x84c27984910115 0x8d401f8471099e 0xfe40c82090aaa)) (q (w 0x15a044c0070db5 0xfe00681d3007e 0x2624289891904c1 0xfc23b84a70072) (w 0x842aa800d046a 0x74c02b8819055e 0x14c25380288073 0x99c23e82ef0436))) (q (q (w 0x15c40c82090072 0x74c2aa800d046a 0x832010c0950042 0xa643182f506ce) (w 0xce201cc3ed014d 0x2fc07a403f8b3a 0x2c03f40538476 0x15e164887e8017)) (q (w 0x41a045c22f0331 0x4c12440958216 0x207c03f40198032 0x1a043d8877e8133) (w 0x29c121867e814f 0x2d606988de814f 0xba07ac40f04e5 0x8bc03f402f8812))))))) (q (q (q (q (q (q (w 0x131441184e681ff 0x89442c8052820f 0x14e28c827d0516 0x1fa2085c0070e11) (w 0x3140f4411d8362 0x6041228184825b 0x4d609a807e828f 0x1fa0aec24d00fd)) (q (w 0x93c03f416b8e1e 0x606128807e82df 0x1fa065c0cb00fd 0x91403f40cd819a) (w 0x676134807e8333 0x1fa09dc13b00fd 0x8ac03f41a984ca 0x4f609e807e8363))) (q (q (w 0x1fa0a0c14100fd 0x8d40a241438286 0x52611a8148828b 0x1fa0dbc24700fd) (w 0x1e2c03f41db8562 0x7863b2807e83bb 0x1fa0f4c86900fd 0x211c03f41ed9122)) (q (w 0x8263e6807e83ff 0x1fa106c23511cd 0x1dac03f42119206 0x86e484807e8427) (w 0x1fa058c0b100fd 0xc5403f422b9252 0x8d639c807e845f 0x1fa05cc0b900fd)))) (q (q (q (w 0x5403f40238046 0x216042807e802b 0x1fa045c08b00fd 0x51c03f409d813a) (w 0x106c20a804080ff 0x38406f86008083 0x9b441184ee81bf 0x1d5c1f184e50336)) (q (w 0x146417387290e5e 0x51e140816e81c3 0x15e207bc0f70141 0x20d42eb416f906a) (w 0x1bc20cdc0c70ac6 0x91636c8243800e 0xc3c25484770891 0x92614886a8848f))) (q (q (w 0x1142125c8a10b09 0x1b92126c47b027a 0x1e4196424f8eaa 0xe940fd40798692) (w 0xee400c820d060a 0x7ee23b831102ca 0xbca106c0a10d19 0x9461d283ab07e2)) (q (w 0x2ec36683f10419 0x10b41f2825111a6 0x8361d683930622 0x1a41fb88710bb1) (w 0x19fc1b586190a22 0x83425380070892 0xeac1d684770622 0x484023420d874a))))) (q (q (q (q (w 0x129c44e824d0892 0x1b92128c4770622 0x10ac1f28251080e 0x8641068393085a) (w 0xee41db8018841b 0x43c0ab86088033 0xb435582170ea2 0x99c355410f88ee)) (q (w 0xc44062802d021e 0x2bc378833b08ee 0x6a40c3410f841a 0x43c09e824d09da) (w 0x43e19d84770622 0x136408c800d0d55 0x2bc37883ad0c36 0x1a43d0820d0d02))) (q (q (w 0x8341d6861b0d02 0x48413381868233 0xb435582170342 0xb623b8311018a) (w 0x32c045849102a1 0xc44016813d049a 0x43c19d80af0de2 0xe9400c820d0232)) (q (w 0x2334297402d8756 0x8b40d085010242 0x1bc423b8311053e 0x78c3e0408b815e) (w 0x2c402d86ab00fe 0x32c3048071067a 0xc440b285d90436 0x51c299405b88ee)))) (q (q (q (w 0xb402d83e5077e 0x93424880af0de2 0x4f43ac85130622 0x4f202dc4770116) (w 0x1d64123808703f6 0x11dc02d8511076e 0x13c026826080b7 0x164040404d867a)) (q (w 0x12ac0a08450809f 0x1bc428c803080b3 0x136400686ab015e 0x58c04d40318116) (w 0x13ec0a181d70866 0xb34018845109e2 0x1aac2ac80b30c6a 0x13640b28015001a))) (q (q (w 0x16c05786d9005a 0xc4423b808b00b2 0x1b940be82488063 0x1fe1db81fa80b7) (w 0x13d425d81bd049d 0x20610b87790922 0x204043c7710dc9 0xf94018802d08ee)) (q (w 0x204253817c8103 0x111a040c02d08ee 0x2274003812100b6 0x11dc188852b094e) (w 0x1d2c19e405b805a 0x13ec278817b040a 0x11dc23584510ab2 0x20402d8311005a)))))) (q (q (q (q (q (w 0xf943bc80868103 0x1244018805b0117 0x1244045405b8102 0x11dc188889d08a2) (w 0x95c3c740818062 0x10d408988dd04a6 0x4c19683df049e 0x1e41dd80310c96)) (q (w 0x11dc1888033067a 0x2040a2800f005a 0x192c26b400f80b6 0x6540e181b50027) (w 0x2040168477001e 0x144062860e801f 0x48426c800f0042 0x75c009400f8102))) (q (q (w 0x1de424884fb09e2 0x15641f2808707ca 0x5b425d81f08027 0xb3404d814b08b2) (w 0x10bc07a863301be 0x4840a186df0cfe 0x1c02880a50892 0x23fc00984a7113a)) (q (w 0x59400a800d0422 0xefc018802d09b2 0xc4423b800f00b2 0x4e027804c801f) (w 0x93c18d87ab0479 0x1343ca833c809b 0x129c09080bb005a 0x1d6418884490062)))) (q (q (q (w 0x11c127404d88ee 0x3c18881210062 0x512023c04d088a 0xad406881b50076) (w 0x15342a8871d0976 0x8f42808047080e 0x13405d802d08ee 0xde01880370242)) (q (w 0x30441a87bb0855 0x101c039884301da 0x1c0c203806d0077 0x11e05d86e50e12) (w 0x13e15a82cd1225 0x227447f8755008d 0xc440268435006e 0x169a01bc03109b2))) (q (q (w 0xa741a38039121e 0x1de43ab83e707da 0x1b9436e867f0916 0xc6c47f875b0dbe) (w 0xddc4c38033067a 0x1fc09f8491094e 0x112412383af0032 0xdc40485d90eb2)) (q (w 0xc401684770622 0x3dc13b4033801e 0x1c2434686b70c4a 0x12ec39784290dca) (w 0xd44037804b0722 0xad4166833d0f06 0xc14009832711fe 0x8bc1dc8019094e))))) (q (q (q (q (w 0x17641088449048e 0xc401681651012 0xc4423b8059001e 0xcc0d884d9001a) (w 0x59416680128033 0xc4423b8059005a 0x1adc00e80330362 0x136400686e5013a)) (q (w 0x265a00ec0190066 0x129c44e8449036e 0xcc00784770622 0x1e1c0b5400f8032) (w 0x1640b28199009e 0x6405d831108ee 0x3c00e80330062 0xc1c0278012806f))) (q (q (w 0x3c00e80370eb2 0x6c400c80cb019a 0xb4018803300b2 0x3e23b831102ca) (w 0x4e05c825504bd 0x67c08183190405 0xc743e483ca8033 0x92a00ec405097e)) (q (w 0xfb41f381ad050e 0x1c7c46182d505b6 0x1dfa016c5190526 0x146c21681df06f6) (w 0x2222018c3f10a62 0x1dbc24c40338092 0x126201bc4bd020e 0x5da01cc823038e)))) (q (q (q (w 0x9c24a80478ada 0xe0a013c441087e 0x12612084c7082e 0x1aa025c22b014d) (w 0x29a026c0dd0006 0x4f4053404f830e 0x16e0c180a680b3 0x81a037c26d01e5)) (q (w 0x7240024079870a 0xb6c01e82d7025a 0x31414880ed01ce 0x1274147888e800b) (w 0x20608b835280ff 0x9d203bc0770c01 0x72c01c408785f2 0x22e28c82d48073))) (q (q (w 0x29a024c31d0091 0x4dc053409b8416 0x2c609a80a6813b 0x29a06ec201014d) (w 0x11bc05340f3842e 0x40e23d80a681ef 0x29a087c473014d 0x99c053411788ea)) (q (w 0x4b60ce80a68233 0x29a038c071014d 0x6a405341358276 0x4ee0aa80a6826f) (w 0x29a09ec159014d 0x4fc05341398272 0x1d603a80a6827f 0x29a0a0c157014d))))))))) (q (q (q (q (q (q (q (w 0x614053414582fe 0x2f624080bc814f 0x1da0a3c3e70805 0x4f423241518eaa) (w 0x4f408c825e82ab 0x56614a803e82af 0xc0a0a8c1510c11 0x3409b815502be)) (q (w 0x1dc2958307003e 0x43e10a810f02a2 0x3b2043c0870441 0x4c60a88131004a) (w 0x4c417a80290cdd 0x163c2df80870002 0x179417b85d30b46 0x1fc218826f02a2))) (q (q (w 0x43c30380490a32 0x1fe2014c60100ee 0x1424264871100e6 0xa41d887e50822) (w 0x5442f2851904de 0x1dc08786070862 0x1cc11440298c02 0x1fc2e988010762)) (q (w 0x169428c84310092 0x3040b4407f8326 0x181403f8609080e 0x79414386ed0b4e) (w 0x179417b800d0be2 0xa43008151003e 0x7e2f680770a32 0x7a014c1f30bad)))) (q (q (q (w 0x8f200fc215001e 0x1de06380e9004a 0x16c12c809d04fd 0x30c002407f8232) (w 0xbb2002c0c50522 0x46412c4087825a 0xad428981be813b 0x444068825f04ba)) (q (w 0x42437840c3827a 0x11a084c6ef015e 0x8c403f404790ce 0x26c06e8149034a) (w 0x45c09e80a700b6 0x1fe02c821280b7 0xf3204dc28b01c5 0x512053c3cf06fe))) (q (q (w 0x54a071c25901de 0x153c16587290d12 0x3be28c84310fc2 0x112a036c40700d9) (w 0x772087c4b50272 0x2c609b81db0162 0x1032088c3d507ad 0x65c2eb412d872a)) (q (w 0x18c05f85630ada 0x4b41a680eb01ce 0xfb44124131828e 0x51c02e81308273) (w 0x17609c834d025a 0x7a018c2990061 0x4600d8011002e 0x1d4081813f009d))))) (q (q (q (q (w 0x6e07b844a802f 0xb340d2823104b5 0x97c087813b0022 0x7ac273404f933a) (w 0xa2c14e85a0821f 0x4c600881e0825b 0xb3209cc01104fd 0x4405c413f8022)) (q (w 0x51600882088173 0x16a009c0110025 0x44071405b8022 0x1ff400b82228023) (w 0x83c49f82c701ba 0x5e09e8117086a 0x104c38881f7007d 0x10d400d40dd8822))) (q (q (w 0x4f407b84628037 0x1c400f40e3886a 0x22c33e407180ea 0x22e0d581b280eb) (w 0xbfc28487690769 0x1207bc1330b16 0x24b20a3c6bd0dd6 0x1c0a0a4c1e7077a)) (q (w 0x1ae400240a5814a 0x68c08e823e82a3 0x158a08ec4bd0116 0xfa093c595024e) (w 0x26c459829503a2 0x55605486ae82a7 0x55400d80a90d59 0x4843f6852f0922)))) (q (q (q (w 0xa7c11d823f0a02 0x1c4403c872e8153 0x4f40894079807e 0x226c0b44155814a) (w 0x26c03c415f8bfe 0x46c12c4163852a 0x46413886e9027a 0x6f4375411b8592)) (q (w 0xbc37441658906 0x73c3ba41698dfa 0x10a20bbc5191046 0x2144274417b8222) (w 0x114442878103fa 0x16742d585a70b4a 0x22140bd417d8146 0x16441cd82ff105a))) (q (q (w 0x4cc07b858b0b1e 0x8e411d802b017e 0x5f41448521044a 0x2617d80088057) (w 0x1614069851f112d 0x24c1cc87a901d6 0x11427184e503fa 0x16742da85ab0b42)) (q (w 0xb0420e85528127 0x1b9c07186e8817f 0x1940fe800881d7 0x2fc46f80ed01a6) (w 0x12ec049833f0686 0x16ac2da80c501d6 0x169c2ce85a10bde 0x1bc39040098056)))))) (q (q (q (q (q (w 0x2411280eb0976 0xb2402740098056 0x1c0c37986390206 0x38c02d402b8232) (w 0x132015c1190056 0x1e6c2ba8581073e 0xac26a83770bae 0xf402f80d109b2)) (q (w 0x13e20781708057 0x28c421802b01d9 0x71402780c511be 0x261228009098a) (w 0x8ea015c43b0a11 0x188202fc2250512 0x17c2d385a5110a 0x402032c0c50146))) (q (q (w 0x1d240bc8027082a 0x196c08f812f0a0a 0x158a000c0030002 0x18446f80fb015a) (w 0xd7427481fd0f42 0x7d4062836506d2 0x17bc2c28179083a 0x2d42ce85ab0b4e)) (q (w 0xe062805f0b42 0x31446f803d01d9 0xae015823c804f 0xac28282370881) (w 0x7f403d84e901fa 0xac274406f8742 0x158c0478091044e 0x1bc3d0806101f6)))) (q (q (q (w 0xf641e983db0616 0xc1a1851f0aa2 0x179c2e385a10002 0x16942b5857b0b4e) (w 0x31402f859d0b56 0x27c282865a8003 0x1684000803f016a 0x130c000c0c500be)) (q (w 0x3ea001c0650012 0x237c2b183f5015a 0x7f43d08061011e 0x154c28080970c22) (w 0xae1a2833f0a9e 0x2d42a684fd013d 0x16ac015803f0082 0x169c2ce85a10bd6))) (q (q (w 0x314000805f067e 0x600480650006 0x1aa001c39f021d 0xd1c28085770cb6) (w 0x132015c0e5125a 0x139c41685770b0e 0x3b4013802b0392 0xc02788df1086)) (q (w 0x314001c4c501f2 0x1aa40048001048a 0x843544001800a 0x1437280010013) (w 0x90a000c8ff0dbe 0xae052811702aa 0x4e404e40018002 0x8cc038805a809b))))) (q (q (q (q (w 0x46402684d9002e 0x5e09e86a90012 0x69c00b818f0009 0x29400088ff066e) (w 0x401586e48003 0x89c45786428003 0x13c2738839072a 0xd340f384c51272)) (q (w 0x19405180271086 0x1ab200bc6df11be 0x18c04640218042 0x5cc0b6821d00ce) (w 0x9e091818903de 0x1b6406286b9002d 0xcdc35c8009004e 0x1ae40028001014a))) (q (q (w 0x9e05283370dbe 0x1b9438486d50209 0x1d240e481608057 0x52c4578775044a) (w 0x11c400781130df6 0x1c24050802b0e1a 0x406286e5080e 0x1b92000c027014a)) (q (w 0x1401380010486 0x601387090daa 0xe400189911271 0x210c08e8065006e) (w 0x1ae400480c50146 0xe00380010dbe 0x1f9c06288ef002d 0x1600380010006)))) (q (q (q (w 0x22bc01c82251079 0x2134023848d0142 0x87443183670192 0x4a421184310cbe) (w 0x74c007802111ca 0x400186df000a 0x42c36f4003800e 0xc0038150800b)) (q (w 0xca001c0af000a 0x66c2908689023a 0x1f4c3a0815b12f2 0x74c0d7801d02ce) (w 0x1cc03687090daa 0x31401d4009880e 0x1c2436a800909b2 0x400186e500da))) (q (q (w 0x314082803a8013 0x1b940368009080e 0x400187090daa 0x1d54000c0030de2) (w 0x2604d81588007 0x20200bc10311d5 0x80c2b18347025a 0x1c4413d8009018e)) (q (w 0x101c016802f00e6 0x238c198816504e2 0x10aa010c51900da 0x20e2013c405006a) (w 0x8b40d08227004a 0x23fc07380ed007a 0x1bca015c0c50002 0x3a4068801702ae))))))) (q (q (q (q (q (q (w 0xad42c68133004a 0x48428c80bd0bae 0x6c41540178922 0x5c054401b8d8a) (w 0xfcc24886e10036 0x1d5c42c85070242 0xa7c11681a10e3e 0xa5404d80dd0a56)) (q (w 0x1aac08d8634802f 0x4062801702c6 0x24ea00bc02b0006 0x1a241e4850500ee) (w 0x163410185a702a6 0x124c2eb834700a6 0x241407082e712be 0x59c25e88c904fa))) (q (q (w 0x12428c84d91166 0x3bc1f985648037 0x74c35e800f0dce 0xa5404d80dd0036) (w 0x40158017018a 0x5e00186eb0006 0x1f4a00dc0030db1 0xb9c13e89050082)) (q (w 0x146426c84bd1166 0x5c492801a804b 0xf2c06d8322802f 0xd1420883b108ce) (w 0x5c00181468057 0x5e14980748007 0x9e42b48067024d 0x169c2d088b30baa)))) (q (q (q (w 0x5c04d80090b4a 0x2628c827d0d66 0x105c03482e70bbd 0x7dc0a484c5020e) (w 0x26c00b80dd0012 0x2628c827d0d66 0x5e3598295002d 0x26062818b0011)) (q (w 0x194424e80ef00f1 0xb604d829502ee 0x58a017c00f0dcd 0xb401782710042) (w 0x26c00b80dd03a6 0x24940628165052a 0x5c0b28008802f 0x5c0b2801911fa))) (q (q (w 0x20c373400991fa 0x4241e884bb02d2 0x106402e87f1004a 0x5c26c800901b2) (w 0x400d88fd02ca 0x740dd40018006 0x54052800f0e1a 0x1b9438486d5080e)) (q (w 0x1ada001c6f10002 0xe0008003010a 0x6c402c81030021 0x26000804b026e) (w 0x4ec16b807d01cd 0x14414081310176 0x7b409b804b00fe 0x46000800300b2))))) (q (q (q (q (w 0x1fa41cd808b0089 0x10c47a81e50f5e 0x1e0a00bc4bd03f2 0x1ffc02a83fd012a) (w 0x186407380d10026 0x2ec06586d7003e 0x95405c81210286 0x5c02881ed03d2)) (q (w 0x1b8c21c8015014a 0xc0038011001e 0xc00386d90002 0x3fc065815c8007) (w 0x50400440118002 0x4dc0118011003e 0x2600080590362 0x4600181b90dc5))) (q (q (w 0x5b409081ff0d51 0x1384397803f039a 0x1c7c3bc828109b6 0x21b443586df0f6a) (w 0x24000800307e2 0x440e9800303b2 0x4636c800f0012 0x1b4414c814d029d)) (q (w 0xc00781150632 0x5e00180090372 0x75200cc7a50005 0x514009861b0296) (w 0x1fc401186350866 0x1aac2ab84bd04aa 0x6c400a852b0dd2 0x3c0e980030012)))) (q (q (q (w 0x40088019002e 0x26000815c8007 0x332007c0010301 0x40d840118002) (w 0x5600082828027 0x167a00bc0010261 0x43fc40198002 0x2e000800a8037)) (q (w 0x5aa00ec0010131 0x411a40218002 0x9600080848047 0x4d2006c0010019) (w 0x409b402d8002 0xce0008086805f 0x5ba000c0010161 0xd620380c1016e))) (q (q (w 0x76011801d003d 0x26008802d0011 0x4ec0a080170039 0x4c000813f04be) (w 0xc43724017805e 0x3d431980df002e 0x1ae4005802f0012 0x1b6400186df0026)) (q (w 0x155401940178d52 0x3a00ec01501e6 0x8c00f8011005a 0x1ae4067800c801f) (w 0x4600186df0db6 0xe541cd83e902e9 0x10c425e818d1146 0x15c36e86e30c66)))))) (q (q (q (q (w 0x4e40a0810d003a 0x1b9400a8001001e 0x1b6c36f86b90022 0xc009800b0232) (w 0x2202000c0170db2 0x10ac05b803501e2 0x1bec0138191106a 0x35c20380070d6e)) (q (w 0x30c052400b8006 0x14017800b001f 0x2002c001080e 0x16002800b8f4a) (w 0xf2c22a81250035 0xec43a387e50222 0xa2008c431080e 0x87c2b14015906a))) (q (q (w 0x1f94008815f040e 0x1dc441a80150a3e 0xc6403988530182 0x1bec38486d503ca) (w 0x40038003080e 0x5e00386b68023 0x2c00280010022 0x22437d4005801a)) (q (w 0x70400740118006 0x40028407005e 0x172c0b3802a801f 0x1cc0608561002a) (w 0x4436a831910ce 0x1c20381f9090e 0x40028017001e 0x1c01240058016)))) (q (q (q (w 0x1600580050002 0xad40104007848a 0x24219829905ae 0x4c0598635005e) (w 0x400286ab000e 0x14241d886c28013 0x15a400c812b10ce 0xecc05580e68017)) (q (w 0x10c4024800b01aa 0x16842d283190d7a 0x1b9c28c86ed03ca 0x1435582870dd6) (w 0xc8a005c0030002 0x3541d98663014e 0x173c00581f30632 0x240f285a50b42))) (q (w 0x1af437386ed050e 0x1aac00385190dd6 0x340018001000a 0x1bac35e80ce8003) (w 0x1437380070002 0x6 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h14 h16 h27 h28 h36 h44 h52 h58 h59 h63 h64 h91 h100 h106 h108 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u107 := (R u108 (R u106 (R u100 Z2251 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2260 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2263 100) 106) 108)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2652260 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1213,(R u63 Z2385 63),Z3823⟩,⟨Z333,Z1500,(R u37 (R u21 Z2710 21) 37),(R Z4025 u112 112)⟩,⟨Z771,(R u101 (R u65 Z1692 65) 101),(R u57 Z2925 57),Z4150⟩,⟨Z1038,(R u37 Z1970 37),Z3425,Z1038⟩⟩,⟨⟨Z35,Z1232,(R (R (R Z2431 u107 107) u112 112) u127 127),Z3913⟩,⟨Z402,(R u14 Z1520 14),Z2776,Z4046⟩,⟨Z883,(R Z1787 u36 36),(R u63 (R u57 Z3118 57) 63),Z883⟩,⟨(R u85 Z1069 85),(R Z2033 u36 36),Z3521,(R u85 Z1069 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1322,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3979⟩,⟨(R u14 Z465 14),(R Z1574 u27 27),Z2813,Z4087⟩,⟨Z927,(R u37 Z1874 37),(R Z3206 u122 122),Z927⟩,⟨(R u85 Z1110 85),(R u106 Z2161 106),Z3633,(R u85 Z1110 85)⟩⟩,⟨⟨(R u12 Z146 12),(R (R u91 Z1393 91) u123 123),(R Z2641 u123 123),Z4002⟩,⟨(R u91 Z555 91),Z1641,Z2875,(R Z4128 u107 107)⟩,⟨(R u91 Z982 91),(R u37 Z1908 37),Z3319,(R u91 Z982 91)⟩,⟨Z1180,(R u101 Z2317 101),Z3690,Z1180⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),Z1217,Z2389,Z3866⟩,⟨Z346,(R u14 Z1506 14),(R u101 (R u85 Z2736 85) 101),Z4029⟩,⟨Z776,Z1712,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4158⟩,⟨(R u21 Z1044 21),(R Z1983 u167 167),Z3446,(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z40 1),(R Z1256 u27 27),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3962⟩,⟨(R u1 Z408 1),Z1533,Z2791,(R Z4069 u107 107)⟩,⟨Z898,(R u100 Z1801 100),(R Z3155 u127 127),Z898⟩,⟨(R u21 Z1077 21),Z2047,Z3545,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1336 u122 122),(R Z2588 u122 122),Z3984⟩,⟨(R u14 Z476 14),(R u91 Z1585 91),(R u63 Z2824 63),Z4091⟩,⟨Z934,(R u101 Z1889 101),(R u63 Z3227 63),Z934⟩,⟨(R u21 Z1131 21),Z2188,Z3642,(R u21 Z1131 21)⟩⟩,⟨⟨(R u12 Z158 12),Z1431,(R Z2646 u123 123),Z4006⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1650,(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4134 u112 112)⟩,⟨Z992,(R u37 Z1912 37),Z3325,Z992⟩,⟨Z1191,(R u14 Z2333 14),Z3697,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1223,(R u63 Z2394 63),Z3899⟩,⟨Z366,(R u14 Z1512 14),Z2753,Z4036⟩,⟨(R u21 (R u1 Z836 1) 21),(R u106 (R u100 Z1752 100) 106),(R u121 Z2942 121),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1049 21),Z2009,Z3496,(R u21 Z1049 21)⟩⟩,⟨⟨(R u65 Z63 65),(R u121 (R u91 Z1274 91) 121),(R u57 Z2490 57),Z3967⟩,⟨(R u65 Z437 65),Z1544,Z2795,Z4073⟩,⟨Z904,(R u108 (R u100 Z1852 100) 108),(R (R (R Z3181 u58 58) u64 64) u190 190),Z904⟩,⟨(R u21 Z1083 21),(R u57 Z2076 57),Z3559,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1340 u122 122),(R Z2593 u122 122),Z3990⟩,⟨Z512,Z1606,Z2842,Z4095⟩,⟨(R Z957 u27 27),(R u101 Z1895 101),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R Z957 u27 27)⟩,⟨(R u21 Z1144 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3651,(R u21 Z1144 21)⟩⟩,⟨⟨(R u100 Z177 100),(R u21 Z1456 21),(R u100 Z2679 100),Z4010⟩,⟨(R u14 Z625 14),Z1656,Z2906,(R Z4139 u112 112)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1937 101),Z3351,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1196,(R u14 Z2345 14),Z3765,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1227,(R u63 Z2401 63),(R Z3908 u107 107)⟩,⟨Z385,(R u14 Z1516 14),Z2767,Z4042⟩,⟨(R u85 (R u65 Z862 65) 85),(R u106 Z1758 106),(R u63 (R u57 Z3106 57) 63),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1062 85),Z2021,Z3505,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2541,Z3974⟩,⟨Z455,(R u63 Z1562 63),Z2803,(R Z4083 u107 107)⟩,⟨Z922,(R u108 (R u100 Z1861 100) 108),Z3198,Z922⟩,⟨(R u85 Z1106 85),(R u121 (R u106 Z2100 106) 121),Z3611,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z129 65),(R (R u91 Z1389 91) u123 123),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3998 u107 107)⟩,⟨(R u12 Z519 12),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2859,(R (R Z4124 u107 107) u112 112)⟩,⟨(R u91 Z971 91),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3313 u112 112) u124 124) u127 127),(R u91 Z971 91)⟩,⟨(R u85 Z1166 85),(R u37 Z2287 37),Z3666,(R u85 Z1166 85)⟩⟩,⟨⟨Z247,(R u85 Z1488 85),Z2686,Z4019⟩,⟨(R (R (R u14 Z692 14) u16 16) u142 142),(R u37 (R u1 Z1666 1) 37),Z2910,Z4144⟩,⟨Z1022,(R u37 Z1959 37),Z3373,Z1022⟩,⟨Z1200,(R u106 Z2372 106),Z3816,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1214,Z2386,Z3824⟩,⟨Z334,Z1501,(R u37 (R u21 Z2716 21) 37),Z4026⟩,⟨Z772,(R u101 (R u65 Z1698 65) 101),(R u57 Z2926 57),Z4152⟩,⟨Z1039,(R u37 Z1971 37),Z3427,Z1039⟩⟩,⟨⟨(R u1 Z37 1),Z1235,(R (R (R Z2433 u107 107) u112 112) u127 127),Z3914⟩,⟨Z403,Z1522,Z2777,Z4048⟩,⟨Z894,(R Z1788 u36 36),(R u121 Z3137 121),Z894⟩,⟨(R u85 Z1073 85),(R Z2034 u36 36),Z3522,(R u85 Z1073 85)⟩⟩,⟨⟨(R u1 Z100 1),Z1326,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3981⟩,⟨(R u14 (R u12 Z470 12) 14),(R u91 Z1580 91),(R u63 Z2814 63),Z4088⟩,⟨Z929,(R u37 Z1875 37),(R Z3207 u122 122),Z929⟩,⟨(R u85 Z1111 85),(R (R u106 Z2168 106) u122 122),Z3635,(R u85 Z1111 85)⟩⟩,⟨⟨(R u12 Z149 12),(R u91 Z1421 91),(R Z2642 u123 123),Z4003⟩,⟨(R (R Z560 u76 76) u107 107),Z1643,(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4129 u107 107)⟩,⟨Z985,(R u37 Z1909 37),Z3321,Z985⟩,⟨Z1182,(R u101 Z2320 101),Z3692,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1219,(R u63 Z2390 63),Z3868⟩,⟨(R Z348 u69 69),Z1507,(R u101 (R u85 Z2742 85) 101),Z4030⟩,⟨Z811,(R (R Z1734 u36 36) u42 42),(R u121 Z2939 121),Z4159⟩,⟨(R u21 Z1045 21),(R u101 Z1986 101),Z3488,(R u21 Z1045 21)⟩⟩,⟨⟨(R u1 Z43 1),(R u121 (R u91 Z1265 91) 121),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3963⟩,⟨(R u1 Z414 1),Z1537,Z2792,(R Z4070 u112 112)⟩,⟨Z899,Z1810,Z3158,Z899⟩,⟨(R u21 Z1078 21),(R u100 Z2049 100),Z3546,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1337 u122 122),(R Z2589 u122 122),Z3987⟩,⟨(R u106 Z495 106),Z1587,Z2829,Z4092⟩,⟨Z936,(R u101 Z1890 101),(R u63 Z3231 63),Z936⟩,⟨(R u21 Z1133 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3644,(R u21 Z1133 21)⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z1446 u76 76) u124 124),Z2674,Z4007⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z1653,Z2900,(R Z4135 u112 112)⟩,⟨Z1001,(R u37 Z1913 37),Z3326,Z1001⟩,⟨Z1192,(R u14 Z2339 14),Z3749,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1224,Z2395,Z3900⟩,⟨Z372,Z1513,Z2764,Z4037⟩,⟨(R u21 (R u1 Z842 1) 21),(R u106 (R u100 Z1753 100) 106),(R u121 Z2943 121),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2011,Z3500,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z64 65),(R u121 (R u91 Z1277 91) 121),Z2511,(R Z3971 u107 107)⟩,⟨(R u65 Z441 65),(R Z1550 u78 78),Z2796,Z4074⟩,⟨Z906,(R u108 (R u100 Z1855 100) 108),(R (R Z3182 u64 64) u190 190),Z906⟩,⟨(R u21 Z1085 21),(R u57 Z2080 57),Z3604,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z125 65),(R u91 Z1369 91),Z2594,Z3991⟩,⟨(R u12 Z513 12),Z1608,Z2851,Z4096⟩,⟨(R Z962 u27 27),(R u101 Z1896 101),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R Z962 u27 27)⟩,⟨(R u85 Z1156 85),(R u37 Z2278 37),Z3661,(R u85 Z1156 85)⟩⟩,⟨⟨(R u100 Z180 100),(R u21 Z1458 21),Z2680,Z4013⟩,⟨(R Z644 u5 5),Z1657,Z2907,Z4141⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1939 101),Z3352,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1197,(R u14 Z2349 14),Z3774,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1228,(R u63 Z2402 63),(R Z3909 u112 112)⟩,⟨Z396,(R u14 Z1517 14),Z2768,Z4043⟩,⟨(R u85 (R u65 Z868 65) 85),Z1765,(R u57 Z3111 57),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1064 85),Z2025,Z3506,(R u85 Z1064 85)⟩⟩,⟨⟨Z88,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2548,Z3975⟩,⟨Z459,(R u63 Z1563 63),Z2806,(R Z4084 u107 107)⟩,⟨Z923,(R u108 (R u100 Z1862 100) 108),Z3199,Z923⟩,⟨(R u85 Z1107 85),(R u108 (R u106 Z2144 106) 108),Z3612,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R u91 Z1390 91) u123 123),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3999 u112 112)⟩,⟨(R u12 Z521 12),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2862,(R Z4125 u107 107)⟩,⟨(R u91 Z979 91),Z1905,(R (R (R Z3315 u112 112) u124 124) u127 127),(R u91 Z979 91)⟩,⟨(R u85 Z1167 85),(R u37 Z2291 37),Z3668,(R u85 Z1167 85)⟩⟩,⟨⟨(R Z270 u5 5),(R u85 Z1490 85),(R u100 Z2689 100),Z4020⟩,⟨(R (R (R u14 Z693 14) u16 16) u142 142),(R u37 (R u1 Z1672 1) 37),Z2911,Z4146⟩,⟨Z1027,(R u37 Z1960 37),Z3378,Z1027⟩,⟨Z1201,(R (R Z2379 u78 78) u112 112),Z3817,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1215,Z2387,Z3825⟩,⟨Z335,(R u14 Z1503 14),(R u37 (R u21 Z2719 21) 37),Z4027⟩,⟨Z774,(R u101 (R u65 Z1703 65) 101),(R u57 Z2927 57),Z4154⟩,⟨Z1040,(R u37 Z1972 37),Z3428,Z1040⟩⟩,⟨⟨(R u1 Z38 1),(R u57 Z1242 57),Z2437,Z3916⟩,⟨Z404,Z1527,Z2778,Z4065⟩,⟨Z896,(R u100 Z1797 100),(R u121 Z3138 121),Z896⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u100 Z2043 100),Z3524,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1328,Z2574,Z3982⟩,⟨(R u14 (R u12 Z471 12) 14),Z1582,(R u63 Z2815 63),Z4089⟩,⟨Z930,(R u37 Z1879 37),(R Z3209 u122 122),Z930⟩,⟨Z1129,Z2181,Z3639,Z1129⟩⟩,⟨⟨(R u12 Z152 12),(R u91 Z1422 91),(R Z2644 u123 123),Z4004⟩,⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),Z1645,(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4131 u107 107)⟩,⟨Z989,(R u37 Z1910 37),Z3322,Z989⟩,⟨Z1187,Z2329,Z3694,Z1187⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1221,Z2391,Z3897⟩,⟨Z353,(R u14 Z1510 14),(R u101 (R u85 Z2745 85) 101),Z4032⟩,⟨(R (R (R Z825 u76 76) u78 78) u112 112),(R u106 (R u100 Z1749 100) 106),(R u121 Z2940 121),Z4163⟩,⟨(R u21 Z1046 21),(R u101 Z1987 101),Z3491,(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z44 1),(R u121 Z1268 121),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3964⟩,⟨(R u1 Z417 1),Z1539,Z2793,Z4071⟩,⟨Z901,(R Z1817 u107 107),(R (R (R Z3179 u58 58) u64 64) u190 190),Z901⟩,⟨(R u21 Z1080 21),(R u100 Z2056 100),Z3551,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1338 u122 122),(R Z2591 u122 122),Z3988⟩,⟨(R u106 Z505 106),(R u91 Z1591 91),Z2838,Z4093⟩,⟨Z943,(R u101 Z1892 101),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z943⟩,⟨(R u21 Z1140 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3645,(R u21 Z1140 21)⟩⟩,⟨⟨Z173,(R u21 Z1449 21),(R u100 Z2676 100),Z4008⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z1654,Z2901,(R Z4136 u112 112)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1914 37),Z3327,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1193,Z2343,Z3756,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1225,(R u63 Z2398 63),Z3901⟩,⟨(R (R Z378 u16 16) u136 136),(R u14 Z1514 14),Z2765,(R Z4040 u107 107)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1754 100),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1060 85),Z2019,Z3501,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1288,(R u121 Z2516 121),(R Z3972 u112 112)⟩,⟨(R u65 Z447 65),Z1553,Z2797,Z4075⟩,⟨Z920,(R u108 (R u100 Z1858 100) 108),(R (R (R Z3184 u58 58) u64 64) u190 190),Z920⟩,⟨(R u85 Z1103 85),(R Z2086 u42 42),Z3608,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u91 Z1375 91),Z2613,Z3992⟩,⟨(R u12 Z516 12),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2856 u127 127),Z4099⟩,⟨(R u91 Z967 91),(R u101 Z1898 101),Z3305,(R u91 Z967 91)⟩,⟨(R u85 Z1157 85),(R u37 Z2281 37),Z3663,(R u85 Z1157 85)⟩⟩,⟨⟨(R u100 Z183 100),(R u85 Z1475 85),(R u100 Z2683 100),Z4014⟩,⟨(R (R Z669 u69 69) u78 78),Z1658,Z2908,Z4142⟩,⟨Z1016,(R u101 Z1941 101),Z3353,Z1016⟩,⟨Z1198,(R Z2350 u42 42),Z3810,Z1198⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1229,Z2404,Z3910⟩,⟨Z400,Z1518,Z2770,Z4044⟩,⟨(R u85 (R u65 Z873 65) 85),Z1782,(R u57 Z3112 57),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1066 85),Z2026,Z3517,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3976⟩,⟨(R u14 (R u12 Z460 12) 14),(R u63 Z1569 63),(R u63 Z2811 63),(R Z4085 u112 112)⟩,⟨Z924,(R u100 Z1867 100),Z3204,Z924⟩,⟨(R u85 Z1108 85),(R u108 (R u106 Z2147 106) 108),Z3613,(R u85 Z1108 85)⟩⟩,⟨⟨Z139,(R (R u91 Z1391 91) u123 123),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z4000 u112 112)⟩,⟨(R Z538 u27 27),Z1634,Z2863,(R Z4126 u107 107)⟩,⟨(R u91 Z980 91),(R u37 Z1906 37),Z3317,(R u91 Z980 91)⟩,⟨(R u85 Z1168 85),(R Z2299 u173 173),Z3670,(R u85 Z1168 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u85 Z1493 85),(R u100 Z2692 100),Z4021⟩,⟨(R (R u14 Z696 14) u142 142),(R u37 (R u1 Z1677 1) 37),(R u57 Z2923 57),Z4148⟩,⟨Z1033,(R u37 Z1961 37),Z3380,Z1033⟩,⟨Z1203,Z2382,Z3820,Z1203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1216,(R u63 Z2388 63),Z3854⟩,⟨Z336,Z1504,(R u37 (R u21 Z2720 21) 37),Z4028⟩,⟨Z775,(R u101 (R u65 Z1704 65) 101),(R u57 Z2928 57),Z4155⟩,⟨Z1041,(R u37 Z1974 37),Z3430,Z1041⟩⟩,⟨⟨(R u1 Z39 1),(R u57 Z1245 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3961⟩,⟨Z406,Z1530,Z2790,Z4066⟩,⟨Z897,(R u100 Z1798 100),(R u121 Z3150 121),Z897⟩,⟨Z1076,(R u100 Z2044 100),Z3525,Z1076⟩⟩,⟨⟨(R u1 Z103 1),Z1331,Z2586,Z3983⟩,⟨(R u12 Z473 12),(R u91 Z1584 91),(R u63 Z2823 63),Z4090⟩,⟨Z932,(R u37 (R Z1888 u5 5) 37),(R Z3210 u122 122),Z932⟩,⟨(R u21 Z1130 21),Z2185,Z3641,(R u21 Z1130 21)⟩⟩,⟨⟨(R u12 Z155 12),(R u91 Z1425 91),(R Z2645 u123 123),Z4005⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z1647,(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4133 u112 112)⟩,⟨Z990,(R u37 Z1911 37),Z3323,Z990⟩,⟨Z1189,Z2332,Z3696,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1222,(R u63 Z2392 63),Z3898⟩,⟨Z365,Z1511,(R u101 (R u85 Z2746 85) 101),Z4035⟩,⟨Z830,(R u100 Z1750 100),(R u121 Z2941 121),Z830⟩,⟨(R u21 Z1048 21),(R u101 Z1996 101),Z3495,(R u21 Z1048 21)⟩⟩,⟨⟨(R u65 Z62 65),(R u121 Z1271 121),Z2488,Z3966⟩,⟨(R u65 Z434 65),Z1541,Z2794,Z4072⟩,⟨Z903,(R u108 (R u100 Z1846 100) 108),(R (R (R Z3180 u58 58) u64 64) u190 190),Z903⟩,⟨(R u21 Z1081 21),Z2064,Z3557,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1339 u122 122),(R Z2592 u122 122),Z3989⟩,⟨(R (R Z506 u76 76) u78 78),(R u91 Z1596 91),Z2839,Z4094⟩,⟨Z946,(R u101 Z1894 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z946⟩,⟨(R u21 Z1142 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3649,(R u21 Z1142 21)⟩⟩,⟨⟨(R u100 Z174 100),(R u21 Z1452 21),Z2677,Z4009⟩,⟨Z618,Z1655,Z2903,(R Z4137 u112 112)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1934 101),Z3328,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1195,(R u14 Z2344 14),Z3757,Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1226,(R u63 Z2399 63),Z3905⟩,⟨(R (R Z379 u16 16) u136 136),Z1515,Z2766,(R Z4041 u112 112)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u106 Z1755 106),Z3105,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1061 85),Z2020,Z3503,(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1293,Z2537,Z3973⟩,⟨(R u65 Z450 65),(R u63 Z1557 63),Z2802,Z4077⟩,⟨Z921,(R u108 (R u100 Z1859 100) 108),Z3186,Z921⟩,⟨(R u85 Z1104 85),(R u121 (R u106 Z2096 106) 121),Z3610,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u91 Z1381 91),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3997 u107 107)⟩,⟨(R u12 Z517 12),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R Z2858 u127 127),Z4100⟩,⟨(R u91 Z970 91),(R u101 Z1901 101),(R (R (R Z3311 u112 112) u124 124) u127 127),(R u91 Z970 91)⟩,⟨(R u85 Z1159 85),(R u37 Z2284 37),Z3665,(R u85 Z1159 85)⟩⟩,⟨⟨(R u100 Z186 100),(R u85 Z1482 85),(R u100 Z2685 100),Z4017⟩,⟨(R u14 Z690 14),Z1659,Z2909,Z4143⟩,⟨Z1017,Z1958,Z3359,Z1017⟩,⟨Z1199,(R u106 Z2361 106),Z3811,Z1199⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1230,(R (R (R Z2429 u107 107) u112 112) u127 127),Z3911⟩,⟨Z401,(R u14 Z1519 14),Z2771,Z4045⟩,⟨(R u85 (R u65 Z875 65) 85),Z1785,(R u63 (R u57 Z3117 57) 63),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1068 85),Z2031,Z3519,(R u85 Z1068 85)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3977⟩,⟨(R u12 Z462 12),(R u63 Z1573 63),Z2812,(R Z4086 u112 112)⟩,⟨Z925,(R u37 Z1873 37),(R Z3205 u122 122),Z925⟩,⟨(R u85 Z1109 85),(R u108 (R u106 Z2156 106) 108),Z3632,(R u85 Z1109 85)⟩⟩,⟨⟨Z141,(R (R u91 Z1392 91) u123 123),Z2639,Z4001⟩,⟨(R u91 Z550 91),Z1640,Z2869,(R Z4127 u107 107)⟩,⟨Z981,(R u37 Z1907 37),Z3318,Z981⟩,⟨(R u85 Z1170 85),(R u101 Z2310 101),Z3689,(R u85 Z1170 85)⟩⟩,⟨⟨Z331,Z1496,Z2700,(R Z4024 u107 107)⟩,⟨Z755,(R u37 (R u1 Z1678 1) 37),(R u57 Z2924 57),Z4149⟩,⟨Z1037,(R u37 Z1969 37),Z3422,Z1037⟩,⟨Z1206,Z2383,Z3821,Z1206⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
