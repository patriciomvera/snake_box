import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s2753601 : Store4 := (node (node (node (node (node (lf 57349) (lf 32988906012708) (lf 14832804045) (lf 3162479)) (node (lf 2951695233922430500872) (lf 4362592315) (lf 66527500755045) (lf 2951695233922430500872)) (node (lf 15101075617) (lf 1679437) (lf 16712130775) (lf 15101075617)) (node (lf 1433773) (lf 50583239802900) (lf 3195179) (lf 1433773))) (node (node (lf 11074084997) (lf 4161159206) (lf 53332690051153) (lf 105564391079976)) (node (lf 5704425477) (lf 869298094524989600) (lf 201218077802542) (lf 5704425477)) (node (lf 125905692598437) (lf 5436465223) (lf 68726792364093) (lf 125905692598437)) (node (lf 3288719399) (lf 9076798002144061571222) (lf 3326269) (lf 3288719399))) (node (node (lf 11208302727) (lf 4228341787) (lf 194620404039779) (lf 125357211287616)) (node (lf 712727) (lf 56630687948871) (lf 1007667) (lf 712727)) (node (lf 6912598055) (lf 1513254010252525584) (lf 3252619) (lf 6912598055)) (node (lf 35737416622097) (lf 6376104027) (lf 3342663) (lf 35737416622097))) (node (node (lf 1207006484530069517) (lf 106115557187765) (lf 1099008066820260004) (lf 138553498501216)) (node (lf 1794203) (lf 14564253833) (lf 2056371) (lf 1794203)) (node (lf 468400752277356552) (lf 1728595) (lf 3195157) (lf 468400752277356552)) (node (lf 12953460909) (lf 68725718556749) (lf 3277149) (lf 12953460909)))) (node (node (node (lf 1204357) (lf 103916265447589) (lf 53332690034775) (lf 3342703)) (node (lf 7674638256168252850312) (lf 12953575599) (lf 1941613) (lf 7674638256168252850312)) (node (lf 1351717) (lf 6241755205) (lf 136905708437720) (lf 1351717)) (node (lf 4094042157) (lf 8117540287063797563540) (lf 3326251) (lf 4094042157))) (node (node (lf 13221666949) (lf 106115288703145) (lf 53332622934096) (lf 136350717116456)) (node (lf 12147925139) (lf 1459212463857246212) (lf 16040714415) (lf 12147925139)) (node (lf 99517413499013) (lf 7449862223) (lf 68726725247036) (lf 99517413499013)) (node (lf 4228243495) (lf 123709622509781) (lf 3309887) (lf 4228243495))) (node (node (lf 7305658333200028598407) (lf 1548349) (lf 59930162520101) (lf 1572928)) (node (lf 14429642887) (lf 1468229559387742214) (lf 67076786634802) (lf 14429642887)) (node (lf 127005338443943) (lf 15101206735) (lf 3350935) (lf 127005338443943)) (node (lf 35737416572945) (lf 6376087635) (lf 3260747) (lf 35737416572945))) (node (node (lf 13758505101) (lf 139100906021045) (lf 1099008066820014244) (lf 138553901154406)) (node (lf 990895282853150860) (lf 118761216065732) (lf 9224480056518695862450) (lf 990895282853150860)) (node (lf 101716705222821) (lf 6107619411) (lf 3195163) (lf 101716705222821)) (node (lf 11879653521) (lf 139103322218715) (lf 3211615) (lf 11879653521)))) (node (node (node (lf 4630585349) (lf 9002857885867424759972) (lf 123710025195735) (lf 3277179)) (node (lf 5570224147) (lf 35738289143840) (lf 1639378441399271468) (lf 5570224147)) (node (lf 55528894308389) (lf 14832771277) (lf 136905573990584) (lf 55528894308389)) (node (lf 7315365933) (lf 9003002018649834291348) (lf 3260721) (lf 7315365933))) (node (node (lf 1543577607) (lf 105565532881064) (lf 1013431976714764496) (lf 123157382692916)) (node (lf 14295408773) (lf 13758931077) (lf 15973843152) (lf 14295408773)) (node (lf 1026919682631073957) (lf 16040730831) (lf 1139548161054572732) (lf 1026919682631073957)) (node (lf 12819243183) (lf 136904298930391) (lf 3195205) (lf 12819243183))) (node (node (lf 2751537157) (lf 35738221977645) (lf 59930162274341) (lf 138552693194836)) (node (lf 2147663892) (lf 15503909063) (lf 2007251) (lf 2147663892)) (node (lf 26940786663461) (lf 14027432081) (lf 3326217) (lf 26940786663461)) (node (lf 106114751783081) (lf 9224371956933029675162) (lf 3244369) (lf 106114751783081))) (node (node (lf 1216014783430647814) (lf 12953559213) (lf 495453140528414790) (lf 1216014783430647814)) (node (lf 6510092321) (lf 118761216065672) (lf 16712114357) (lf 6510092321)) (node (lf 792726454291169416) (lf 14698586323) (lf 3178789) (lf 792726454291169416)) (node (lf 3959857203) (lf 16980353243) (lf 3342687) (lf 3959857203)))) (node (node (node (lf 4630683653) (lf 9002857885867424645268) (lf 15101321423) (lf 123154966773776)) (node (lf 1220629) (lf 869299194305118384) (lf 16980484269) (lf 1220629)) (node (lf 10773132750418941878276) (lf 15906611405) (lf 16980599003) (lf 10773132750418941878276)) (node (lf 12684992677) (lf 47834259308566) (lf 3195197) (lf 12684992677))) (node (node (lf 2617434119) (lf 4228358203) (lf 1013431976446263456) (lf 1474612)) (node (lf 188435) (lf 125908377247941) (lf 15973613744) (lf 188435)) (node (lf 3154452519) (lf 16040845519) (lf 3162371) (lf 3154452519)) (node (lf 16040583343) (lf 16711885013) (lf 3342661) (lf 16040583343))) (node (node (lf 11342520455) (lf 11658630518499585720364) (lf 486444291670442020) (lf 126458199326806)) (node (lf 155037179535378) (lf 118211393151111) (lf 2023635) (lf 155037179535378)) (node (lf 26940786647049) (lf 1843409) (lf 3326221) (lf 26940786647049)) (node (lf 11879702673) (lf 68725718605909) (lf 3162451) (lf 11879702673))) (node (node (lf 13892722831) (lf 139100905971885) (lf 1108016365720846502) (lf 13892722831)) (node (lf 1581217) (lf 745551) (lf 16443547861) (lf 1581217)) (node (lf 385069) (lf 1744981) (lf 3211559) (lf 385069)) (node (lf 12550840499) (lf 139103322218701) (lf 3244397) (lf 12550840499))))) (node (node (node (node (lf 155655) (lf 32988906012692) (lf 16980353237) (lf 3211631)) (node (lf 6493974569610265067656) (lf 4362592303) (lf 57731273498665) (lf 6493974569610265067656)) (node (lf 12953329809) (lf 5436448837) (lf 16577781975) (lf 12953329809)) (node (lf 1532079) (lf 46734747664404) (lf 3244331) (lf 1532079))) (node (node (lf 13221568645) (lf 4161159190) (lf 53332690051105) (lf 117659019165736)) (node (lf 5704687637) (lf 1613893) (lf 201218077605934) (lf 5704687637)) (node (lf 99517145063557) (lf 6376005711) (lf 68727664902236) (lf 99517145063557)) (node (lf 4228259887) (lf 9076770979996205891734) (lf 3211583) (lf 4228259887))) (node (node (lf 13355786375) (lf 4501284810151336230938) (lf 15504023779) (lf 126456722931776)) (node (lf 5838659603) (lf 56630687883271) (lf 811091) (lf 5838659603)) (node (lf 6912532487) (lf 15101206735) (lf 3260675) (lf 6912532487)) (node (lf 35737416605737) (lf 6241869907) (lf 3162443) (lf 35737416605737))) (node (node (lf 1207006484530044932) (lf 12953559227) (lf 1062975421309026468) (lf 1835104)) (node (lf 14832607373) (lf 14564335813) (lf 1859795) (lf 14832607373)) (node (lf 97318121824421) (lf 5839167571) (lf 3227925) (lf 97318121824421)) (node (lf 11879686289) (lf 12839366271999406669900) (lf 3293533) (lf 11879686289)))) (node (node (node (lf 9798992004) (lf 101716973625493) (lf 53332690001999) (lf 3252619)) (node (lf 7674638256168252833928) (lf 1581121) (lf 68726792429645) (lf 7674638256168252833928)) (node (lf 29140078370853) (lf 7315497029) (lf 136905708437688) (lf 29140078370853)) (node (lf 7315267629) (lf 9003002018649834406036) (lf 3178801) (lf 7315267629))) (node (node (lf 13221798021) (lf 136902151184565) (lf 53332622934048) (lf 138549740404776)) (node (lf 14295408787) (lf 1459221259950268420) (lf 131407076245678) (lf 14295408787)) (node (lf 125906229502117) (lf 6375989263) (lf 139104127525053) (lf 125906229502117)) (node (lf 7449468967) (lf 14564384981) (lf 3326271) (lf 7449468967))) (node (node (lf 1122313) (lf 35738222026805) (lf 55531981545509) (lf 123159530176596)) (node (lf 2214780949) (lf 14430101703) (lf 2023669) (lf 2214780949)) (node (lf 127004935774343) (lf 123709085573265) (lf 3178761) (lf 127004935774343)) (node (lf 11215908654132681343016) (lf 8255168603) (lf 3293515) (lf 11215908654132681343016))) (node (node (lf 11610988677) (lf 16980091067) (lf 1892455) (lf 1884262)) (node (lf 1318945) (lf 972891882010476680) (lf 16980582645) (lf 1318945)) (node (lf 97318121808009) (lf 5839151123) (lf 3277083) (lf 97318121808009)) (node (lf 12953460881) (lf 15101305051) (lf 3244383) (lf 12953460881)))) (node (node (node (lf 1409392645) (lf 9002857885867424759956) (lf 15101321435) (lf 105562780467216)) (node (lf 3025491222364862709779) (lf 35738289045536) (lf 16980484325) (lf 3025491222364862709779)) (node (lf 55528088969221) (lf 14832738501) (lf 8389615707) (lf 55528088969221)) (node (lf 11879686309) (lf 1761367) (lf 3309873) (lf 11879686309))) (node (node (lf 2617319431) (lf 136352328261812) (lf 8302034753247350751392) (lf 125356405981236)) (node (lf 14295670933) (lf 15369674949) (lf 15973843120) (lf 14295670933)) (node (lf 1026915284316102788) (lf 14966972615) (lf 1139548160517701820) (lf 1026915284316102788)) (node (lf 16040468655) (lf 16711885015) (lf 3227973) (lf 16040468655))) (node (node (lf 2751602697) (lf 68723839311925) (lf 486445941139456068) (lf 1736788)) (node (lf 1476558856) (lf 14430036103) (lf 2007219) (lf 1476558856)) (node (lf 22542605918217) (lf 15101206733) (lf 3195149) (lf 22542605918217)) (node (lf 11879702697) (lf 1810525) (lf 3260753) (lf 11879702697))) (node (node (lf 9731956871) (lf 139101174472877) (lf 495453140528414758) (lf 9731956871)) (node (lf 53330676293649) (lf 118761216049288) (lf 16980549861) (lf 53330676293649)) (node (lf 828755251310133384) (lf 14295916691) (lf 3227941) (lf 828755251310133384)) (node (lf 3557187603) (lf 123709890928845) (lf 3342691) (lf 3557187603)))) (node (node (node (lf 4630814725) (lf 4228276247) (lf 14967070935) (lf 138548129792016)) (node (lf 3556941843) (lf 869299194305118368) (lf 139104127590605) (lf 3556941843)) (node (lf 10773348923201055662084) (lf 14832738445) (lf 16980598971) (lf 10773348923201055662084)) (node (lf 11611185293) (lf 51682885550102) (lf 3244349) (lf 11611185293))) (node (node (lf 4764917767) (lf 4094124083) (lf 1013430876934635680) (lf 116561118134336)) (node (lf 5838659603) (lf 125908377182341) (lf 15839396016) (lf 5838659603)) (node (lf 2751782919) (lf 8781650092566125265038) (lf 3187075) (lf 2751782919)) (node (lf 1450033) (lf 16711950553) (lf 3211591) (lf 1450033))) (node (node (lf 9731907717) (lf 11658900736126696767532) (lf 486445941139210276) (lf 1753174)) (node (lf 155037179789339) (lf 127008023044231) (lf 2023603) (lf 155037179789339)) (node (lf 468400752277372964) (lf 15101206673) (lf 3162383) (lf 468400752277372964)) (node (lf 106114751766697) (lf 53332555767885) (lf 3195219) (lf 106114751766697))) (node (node (lf 13892706439) (lf 16980091061) (lf 1071983720075411622) (lf 13892706439)) (node (lf 1843361) (lf 181425459019852) (lf 16443547829) (lf 1843361)) (node (lf 483373) (lf 46734814781461) (lf 3227943) (lf 483373)) (node (lf 12148170899) (lf 15101305037) (lf 3260781) (lf 12148170899))))) (node (node (node (node (lf 141838207991812) (lf 29140413874196) (lf 16980353229) (lf 3244399)) (node (lf 7674566190327676371080) (lf 1432179870104240174) (lf 66527500754985) (lf 7674566190327676371080)) (node (lf 15100813457) (lf 6241787981) (lf 2039929) (lf 15100813457)) (node (lf 12483674284) (lf 50583239688212) (lf 3260715) (lf 12483674284))) (node (node (lf 11074117765) (lf 3355754518) (lf 53332689952801) (lf 123156577386536)) (node (lf 46732801122309) (lf 55531042086981) (lf 16040911055) (lf 46732801122309)) (node (lf 125906229469349) (lf 7449747535) (lf 68727664902204) (lf 125906229469349)) (node (lf 3288719375) (lf 9076798002144061472918) (lf 3244351) (lf 3288719375))) (node (node (lf 11208351879) (lf 12819341499) (lf 1876069) (lf 136352327729216)) (node (lf 5838659591) (lf 1468220762757849094) (lf 811059) (lf 5838659591)) (node (lf 10847144907794660253702) (lf 1712335) (lf 3293443) (lf 10847144907794660253702)) (node (lf 26941055115281) (lf 8255152219) (lf 3195211) (lf 26941055115281))) (node (node (lf 9731940485) (lf 139101174472891) (lf 1099004218327990436) (lf 138553766936676)) (node (lf 846764701211852940) (lf 14027366537) (lf 1859763) (lf 846764701211852940)) (node (lf 92919941079177) (lf 6107603027) (lf 3277077) (lf 92919941079177)) (node (lf 106114751733905) (lf 12839492372788973043788) (lf 3342685) (lf 106114751733905)))) (node (node (node (lf 1409359877) (lf 103915996881045) (lf 1576312652513886286) (lf 3187075)) (node (lf 1543675923) (lf 35738356260897) (lf 68726792429613) (lf 1543675923)) (node (lf 55528357437477) (lf 7315628109) (lf 1121531563521802424) (lf 55528357437477)) (node (lf 4094009381) (lf 9002984002601856041108) (lf 3211569) (lf 4094009381))) (node (node (lf 7231862348606289805445) (lf 136901614280873) (lf 53332622835744) (lf 1376296)) (node (lf 117110136283283) (lf 14295867589) (lf 16040960209) (lf 117110136283283)) (node (lf 125906229436549) (lf 4058707078566841466894) (lf 1139548161054703836) (lf 125906229436549)) (node (lf 7449600047) (lf 136903762043093) (lf 3350935) (lf 7449600047))) (node (node (lf 1140924423) (lf 68723839311931) (lf 59930430971973) (lf 126458065109076)) (node (lf 2214780937) (lf 15503843527) (lf 2056437) (lf 2214780937)) (node (lf 95668787273862) (lf 14027448465) (lf 3227913) (lf 95668787273862)) (node (lf 11215841098488869093392) (lf 6376087579) (lf 3342667) (lf 11215841098488869093392))) (node (node (lf 918828891648401540) (lf 12953559221) (lf 57731273252903) (lf 2031736)) (node (lf 4362346513) (lf 114362498449544) (lf 16712114405) (lf 4362346513)) (node (lf 101716168319113) (lf 12470404365078758055954) (lf 3326235) (lf 101716168319113)) (node (lf 1466419) (lf 139103053766869) (lf 3293535) (lf 1466419)))) (node (node (node (lf 4630618117) (lf 9002839869819446395028) (lf 123710025162959) (lf 116557896908816)) (node (lf 10134659219) (lf 35738154827808) (lf 15906676941) (lf 10134659219)) (node (lf 55528894341157) (lf 15906480325) (lf 8389615675) (lf 55528894341157)) (node (lf 12685025453) (lf 52232641372183) (lf 3326257) (lf 12685025453))) (node (node (lf 4764803079) (lf 136351858458792) (lf 1013431976714764448) (lf 126455917625396)) (node (lf 117110136283269) (lf 14295801989) (lf 130857723101360) (lf 117110136283269)) (node (lf 1026919682362613892) (lf 16040714439) (lf 9335178535360133824700) (lf 1026919682362613892)) (node (lf 12819226791) (lf 15101272277) (lf 3260741) (lf 12819226791))) (node (node (lf 9740061023700435124228) (lf 68723839311917) (lf 486445941139456036) (lf 123159664394326)) (node (lf 2147663880) (lf 15503777927) (lf 2056439) (lf 2147663880)) (node (lf 57727112241189) (lf 123709085556881) (lf 3244301) (lf 57727112241189)) (node (lf 106114751783057) (lf 53332555817045) (lf 3293521) (lf 106114751783057))) (node (node (lf 96216999387271) (lf 16980123837) (lf 468430992672604198) (lf 96216999387271)) (node (lf 1297089473536073744) (lf 647245) (lf 16980549845) (lf 1297089473536073744)) (node (lf 828759099802173576) (lf 14698602707) (lf 3309861) (lf 828759099802173576)) (node (lf 483379) (lf 139103322218709) (lf 3178861) (lf 483379)))) (node (node (node (lf 2508919334607006007301) (lf 3422871575) (lf 14967038159) (lf 1179664)) (node (lf 5704425491) (lf 869299194305052832) (lf 139104127590573) (lf 5704425491)) (node (lf 10773348927599370608644) (lf 8707854109071898083468) (lf 2072701) (lf 10773348927599370608644)) (node (lf 15906218149) (lf 9076798002144061571270) (lf 3277117) (lf 15906218149))) (node (node (lf 4765048839) (lf 8254890043) (lf 1859683) (lf 117660629778496)) (node (lf 188423) (lf 1026937276964839556) (lf 1007715) (lf 188423)) (node (lf 6912548903) (lf 1712209) (lf 3195139) (lf 6912548903)) (node (lf 35737416622121) (lf 1117015867454570708) (lf 3227975) (lf 35737416622121))) (node (node (lf 11342520453) (lf 11658900734477227950124) (lf 130307497435301) (lf 125359358771296)) (node (lf 1269907) (lf 1035945575865442438) (lf 2056419) (lf 1269907)) (node (lf 468396903785332744) (lf 1712273) (lf 3244303) (lf 468396903785332744)) (node (lf 11879686313) (lf 68725987057749) (lf 3342675) (lf 11879686313))) (node (node (lf 1771031555610981269512) (lf 16980091053) (lf 1108012517094375590) (lf 1771031555610981269512)) (node (lf 12953329809) (lf 1794255) (lf 16443416757) (lf 12953329809)) (node (lf 483375) (lf 51132995510293) (lf 3309863) (lf 483375)) (node (lf 12550824083) (lf 16980386013) (lf 3309933) (lf 12550824083))))) (node (node (node (node (lf 1106053) (lf 32988905898004) (lf 1826911) (lf 3285391)) (node (lf 7674638256168252850316) (lf 12953575611) (lf 66527500738601) (lf 7674638256168252850316)) (node (lf 15101075617) (lf 7315529805) (lf 136905775325369) (lf 15101075617)) (node (lf 3288703013) (lf 9003002018649834406084) (lf 3309867) (lf 3288703013))) (node (node (lf 11074183301) (lf 4161060886) (lf 53332555735073) (lf 125355600674856)) (node (lf 10182981059645083369476) (lf 55531042021381) (lf 16040911023) (lf 10182981059645083369476)) (node (lf 125905424130181) (lf 6375989319) (lf 68727664771132) (lf 125905424130181)) (node (lf 7449485359) (lf 9076798001593970114710) (lf 3277119) (lf 7449485359))) (node (node (lf 11208417415) (lf 9224227824150620029082) (lf 59930162520133) (lf 138551351017536)) (node (lf 14429642899) (lf 1468229558850871302) (lf 679987) (lf 14429642899)) (node (lf 96218610196615) (lf 14027448465) (lf 3326211) (lf 96218610196615)) (node (lf 35737416605713) (lf 6241869851) (lf 3244363) (lf 35737416605713))) (node (node (lf 11611021453) (lf 12685107381) (lf 9003074083391570215076) (lf 1867876)) (node (lf 990895282853200020) (lf 14564335753) (lf 1728691) (lf 990895282853200020)) (node (lf 101716705222823) (lf 5704933395) (lf 3293461) (lf 101716705222823)) (node (lf 12953460905) (lf 123709890978005) (lf 3162463) (lf 12953460905)))) (node (node (node (lf 2483101701) (lf 6936804533563976614036) (lf 1576312102422495310) (lf 3219847)) (node (lf 3422724115) (lf 35738356162593) (lf 1639370194458083372) (lf 3422724115)) (node (lf 29139809902597) (lf 14027432133) (lf 136905708208312) (lf 29139809902597)) (node (lf 7315234853) (lf 9003002017000365523092) (lf 3244337) (lf 7315234853))) (node (node (lf 1105927) (lf 136902151184553) (lf 53332488618016) (lf 105565196386356)) (node (lf 12147925125) (lf 15369609413) (lf 15906513073) (lf 12147925125)) (node (lf 810742502202318980) (lf 14966989007) (lf 1139548161054703804) (lf 810742502202318980)) (node (lf 11879702695) (lf 15101272279) (lf 3178821) (lf 11879702695))) (node (node (lf 2751537159) (lf 68723570860085) (lf 57731139018789) (lf 136353669906516)) (node (lf 2214764553) (lf 13893165191) (lf 2007267) (lf 2214764553)) (node (lf 1384489) (lf 1712333) (lf 3260681) (lf 1384489)) (node (lf 11215908654132681342992) (lf 14967087323) (lf 3211601) (lf 11215908654132681342992))) (node (node (lf 1215997189231337478) (lf 139101174472885) (lf 56631493189671) (lf 2064508)) (node (lf 6509830161) (lf 118760544960648) (lf 16712114389) (lf 6509830161)) (node (lf 828759099802173604) (lf 14430150867) (lf 3326241) (lf 828759099802173604)) (node (lf 434227) (lf 14832853205) (lf 3318163) (lf 434227)))) (node (node (node (lf 2483200005) (lf 9002857884217955877012) (lf 15101321431) (lf 117657408552976)) (node (lf 7748434236364146507923) (lf 7121298999747529801888) (lf 16980484301) (lf 7748434236364146507923)) (node (lf 55528894275589) (lf 13758931085) (lf 1702428837122097210) (lf 55528894275589)) (node (lf 15906250925) (lf 51682885648406) (lf 3178813) (lf 15906250925))) (node (node (lf 2617368583) (lf 136352328261800) (lf 1013431976714698912) (lf 138550545711156)) (node (lf 1237015) (lf 15369543813) (lf 130857723101360) (lf 1237015)) (node (lf 1368103) (lf 13893165199) (lf 1139544861982818492) (lf 1368103)) (node (lf 16040452263) (lf 136904298930389) (lf 3293509) (lf 16040452263))) (node (node (lf 9731907719) (lf 68723570810925) (lf 468429893160960036) (lf 125358687682646)) (node (lf 2147647496) (lf 127008023109831) (lf 2023651) (lf 2147647496)) (node (lf 26940786663433) (lf 14027432081) (lf 3260685) (lf 26940786663433)) (node (lf 12953460911) (lf 68725987057755) (lf 3342673) (lf 12953460911))) (node (node (lf 11745239183) (lf 12685058221) (lf 1108016365720846534) (lf 11745239183)) (node (lf 1319057) (lf 745549) (lf 16980549813) (lf 1319057)) (node (lf 828759099802157192) (lf 14430134419) (lf 3326245) (lf 828759099802157192)) (node (lf 417811) (lf 15101305045) (lf 3195245) (lf 417811)))) (node (node (node (lf 10000343173) (lf 4228177943) (lf 1843297) (lf 98967321215016)) (node (lf 3556941829) (lf 869299194036617376) (lf 1135037413527748780) (lf 3556941829)) (node (lf 99517413531813) (lf 1695823) (lf 68727732019293) (lf 99517413531813)) (node (lf 15906349229) (lf 8191327264458147414166) (lf 3309885) (lf 15906349229))) (node (node (lf 10134560903) (lf 4228341811) (lf 6913040483) (lf 123158187999296)) (node (lf 5838659591) (lf 1630279) (lf 1007699) (lf 5838659591)) (node (lf 56627600613383) (lf 53331750395921) (lf 3227907) (lf 56627600613383)) (node (lf 26941189333009) (lf 1794139) (lf 3293511) (lf 26941189333009))) (node (node (lf 11342585993) (lf 11658900736126696718380) (lf 1099008066820260036) (lf 136354475212896)) (node (lf 1532059) (lf 14027382981) (lf 2056403) (lf 1532059)) (node (lf 468400752277372936) (lf 15101206673) (lf 3178773) (lf 468400752277372936)) (node (lf 106114751766673) (lf 68725987057741) (lf 3178845) (lf 106114751766673))) (node (node (lf 2951623176328392572936) (lf 1564735) (lf 1108016365720617126) (lf 2951623176328392572936)) (node (lf 15100813457) (lf 14631420108) (lf 16712130791) (lf 15100813457)) (node (lf 163831125229612) (lf 50583239802948) (lf 3162411) (lf 163831125229612)) (node (lf 1482805) (lf 139103053717709) (lf 3342701) (lf 1482805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x862338c0a301a1 0x48c107c20f09a6 0xd8c1cb4219815e 0x148c25f837e89a7) (w 0x14dc26685328ce7 0x14de05182028a67 0x133c234467583de 0x304068446388c6)) (q (w 0x19de260822288d3 0xe2233cc4c7072d 0xe2a1c4c39109a2 0x7bc111439189be) (w 0x19f61b183808cf7 0x5b610b816d0425 0x19fe06e80a901c9 0xe7e1cf84d90749))) (q (q (w 0x2d41d2c2b50719 0x18dc2498632816b 0x1a0e116850c8d03 0xa1e14382890309) (w 0x143a144c43f08e1 0x1712287c5110996 0x181c2fd45118c1e 0xd6421845fb8bc2)) (q (w 0x1a1e27785088d0b 0x122344c4ff0a11 0xb4423e468b85a6 0x1a3e16883a28d1b) (w 0xe7a348c2ad070d 0x183c2b4469385a6 0x1a5626d82128ad3 0xe220edc1db0309)))) (q (q (q (w 0x79c1504697855a 0x1a6e0f782048d33 0x14ca34ec5010cb5 0x17bc2e5469f8926) (w 0x1a860bf82fb0b0e 0x1a8e05681fb0425 0x1622352c11f041d 0x115a2c4c17f0a92)) (q (w 0x13dc29846a7898a 0x13d41c546a984f6 0xc3c17846ab8806 0x125c29946ad85de) (w 0xb4c1d146af880a 0x85c273838e8d63 0x1ace27e81250566 0x5da35ac22d0a15))) (q (q (w 0xd8c1c146b783ce 0x1aee1fc84308d73 0x5fa35ec4c70705 0xff435445878b0e) (w 0x1b0619a84aa8d7f 0x80a361c1e702e9 0x100434b46c583de 0x1b2615984648d8f)) (q (w 0x14fa365c4c10a4d 0x142c186cd8c16 0x9a413c81848d9f 0x1436685c68da3) (w 0x7bc10046cd85f6 0x1b5630585c68da7 0xf4236bc4bd08a9 0x117a36cc0e107e2))))) (q (q (q (q (w 0x146c27446db8936 0x7bc11041fd83fa 0x9ac13e818489d3 0x151e2a4854684d7) (w 0x114a2a4c0990709 0x117a36ec37f0986 0x149a36fc37f0546 0x3c421546e184a6)) (q (w 0x125624a845e8dc7 0xa72372c0a30701 0x65c25846e78492 0xeb428441978972) (w 0x65c24f46e989de 0x106c1d041978962 0xa7c13882868dd7 0x18e2376c0f90542))) (q (q (w 0xcf421746ef89e2 0x1bce11686388de3 0x19d235ac4f10d69 0x3e414d46f584a6) (w 0x150429f80048def 0x150626383808a7f 0x81237cc4ed08bd 0x14c06a45418a82)) (q (w 0x1bf618585228df7 0x1a6a37fc1490309 0x1b3c0bf47018146 0x28c26082028d9f) (w 0x5fa370c6e104a6 0x12fc29145838b06 0x130429147038702 0x1c1e25e84528e0b)))) (q (q (q (w 0x6122e3c5c705f5 0x149a13bc27704ce 0xf42384c37f097e 0x124c230470b81c2) (w 0x1c3e35e82048e1b 0x812388c1990425 0x7b410b47138146 0x1c5e24e84608e2b)) (q (w 0x1238cc3d50d99 0xe6229cc53b0a72 0x9dc109453b8182 0x1c7615f853a8e37) (w 0x1c7e1ee80a30cf9 0xdfa390c3630a75 0x2f406a47238546 0x1c9e04c80d08e4b))) (q (q (w 0x892394c3630731 0x12c06a472b83de 0x1cbe1dc850c8e5b 0x1cc61cc84c70449) (w 0x80a399c09f01ad 0x30439847358d96 0xaee15d83888e6f 0x13bc39cc3b90a11)) (q (w 0xa5239ec4ff0e77 0x14442f4473f8392 0x81a288c40f05f6 0xeec28447418212) (w 0x1d1620b84328e87 0x11523a3c2a30711 0x13bc3974749898a 0x13bc1d6850c8e5f)))))) (q (q (q (q (q (w 0x1de03b80888e97 0x1d361ba84110739 0x98e13182710309 0x16c2138c2a308cd) (w 0x1d3e2e785b18c1e 0x143a3a8c35905e5 0x78414347538776 0x10ea14dc29b0542)) (q (w 0x37c123475587f6 0x1d5e249852e848f 0x1d6626784e50421 0x11f22a3c5470009) (w 0x1d76221875b8a06 0x11ca3afc0730111 0x1c4410a4761887e 0x1d8e21f84748e23))) (q (q (w 0xbc219dc0790675 0x114041476586b2 0xfd41c540458082 0x9cc13281848107) (w 0xbec36a85b284cb 0x137423346d58556 0x66c09944678a5a 0x14043744025804a)) (q (w 0x1ba6280874a8337 0x1c5a364c4f90d91 0x13cc233471789e6 0x15162a2800488cf) (w 0x1229ec53d0009 0x15fc0bf40058a86 0x15fe2c0817e8a87 0xbea0bfc58502fd)))) (q (q (q (w 0x171417d45818b86 0x170e2e482fa8b0b 0xbea2e2c5cb05f5 0x17741b642fb8b9a) (w 0x172e2ed836c8b93 0x11021b6c5d906d9 0x184428b44418be6 0x156e306855a8a2f)) (q (w 0x18022e6c60d0bcd 0x18342a145d98c1a 0x160630685808a87 0x154a1b6c60d06d9) (w 0x183c2b045538c1e 0x166630785988ac3 0x14f22edc60f0bed 0x183c2bf453d8c1e))) (q (q (w 0x161630785848aff 0x15322e5c60f0b95 0x182c2b1454d8c16 0x15ce30585728ac7) (w 0x16ca2bdc60b0af5 0x182c2de45b38c16 0x153e303854e8b7b 0x155a2dac6070b69)) (q (w 0x181c2c845578c0e 0x174e30385d28b23 0x5fa002c6070009 0x181c2e1417f8c0e) (w 0x159e2f785668b87 0x16fa2dbc5ef0b6d 0x17bc2ea45bf8bde 0x17762f785e28bab))))) (q (q (q (q (w 0x15122f1c5ef0bd9 0x17bc2e245458bde 0x16ae2d685aa8b8b 0x15b22bbc5ad0aed) (w 0x16b42a8456d8b5a 0x16862d685a08aa3 0x15ba2acc5ad0ab1 0x16b42ca456f8b5a)) (q (w 0x16b6088845a8b2b 0x179e08886a70401 0x43c0f981f10d9d 0x10c22f6c2070406) (w 0x9c10845ef8692 0x17de01280e88be7 0x180622a84bd0a45 0x181e1b383650d99))) (q (q (w 0x612305c7490445 0x22a0efc1df03aa 0x42401281610096 0x2e429f460d829e) (w 0x57c10f80d28c1f 0x34c0ab82268c23 0x1d2609e87608d4f 0x91e28d81f9048d)) (q (w 0x57a0efc29d03be 0x1b323a5c0d5043e 0x7d436747678172 0x4ec04e86ce8ed3) (w 0x57c308810d0226 0xdd436c461182c2 0x25a36cc5190836 0x3740fd8377018e)))) (q (q (q (w 0x32c11140978152 0xc2c1c240dd8702 0x27405e85468ed7 0x1db606b80d50142) (w 0x1dbe05c809d01a1 0x1db4028804f0a8d 0x7dc111476d8ede 0x14c23b9c0b90ee3)) (q (w 0x5fc2ce47758a36 0x1de6064800a8eef 0x114c22a81130551 0x1df61d5838a8ef7) (w 0x13dc201877f8166 0x2cc1c5478186de 0x1e161ff86908f07 0x10743c3c41b05fd))) (q (q (w 0x1e2e066815c8f13 0x1da23c6c13b0449 0x89c11180a10276 0x22a353c7730d4e) (w 0x1d7a032c06500b6 0xf4c1c0478f80ae 0x15c039868a8f23 0x1e561a3808a8f27)) (q (w 0x14405082a70039 0x115433347978226 0x183e05e860e8f33 0x29c069479b844a) (w 0x44c3cd821b03ee 0x1a4a10dc56302ba 0xf7421745638192 0x150c2cb82588d27))))))) (q (q (q (q (q (q (w 0x14fa11ec23d0f37 0x160c09d80a1013a 0x12fc28a82250702 0x8e43cd479d8982) (w 0x1a9e353879d0a4e 0x8823cdc0730015 0x5640a885830436 0x130425e851508aa)) (q (w 0xa140bf85a68f3b 0x148a3d0c2390f3f 0x1dfa11ec529047a 0x14423d1c36f09fa) (w 0x1ac23d2c5270a26 0x14415446b18192 0x13223d3c16108b6 0x10741cf47a983ea))) (q (q (w 0x2c06482d305fe 0x1eb628a85268f57 0x2d23d7c78f0015 0x31c3bc40b589fa) (w 0x1a2c03380448ef3 0xa1c02b80730192 0xd7403281df0016 0x11604b827b0c3a)) (q (w 0x77e07780eb0376 0xd7403280970f5d 0x77c3d7c6130d17 0x3bc07880eb0376) (w 0x57401c853883bf 0x28404e845101aa 0xd041c0837f00a6 0x17f42c085d506ca)))) (q (q (q (w 0xc1c19184910bea 0x186a3d8c42f0856 0x3bc0ef87b38d16 0x6ec0c587b101d6) (w 0x130425f80dc83bf 0x3bc075804481bb 0x3bc07880eb0f5e 0xd043b685d68f5f)) (q (w 0x1db63b682fa8f63 0x132410f844b02b9 0x161c12f81f50486 0x15141e683cb0b3a) (w 0x7fc05e8511000a 0x35404e837b0516 0x14c0e281bf01ae 0xc8c15382a50f62))) (q (q (w 0x112e11b820e86f7 0x13c06a803902b9 0x161c10f82428f6b 0x6fc06a815d04be) (w 0xd0402981c9038a 0x151c2a2859d0bae 0x115426287b5000a 0x26404e844b0212)) (q (w 0xd941e683cb0702 0x7fc13d837b0eda 0x1b7415382a5029e 0x10bc215832303be) (w 0x1eca0e2c1bb0f5e 0x19ba0efc0eb01de 0x176c2c641c5838a 0x12421bdc1cf0922))))) (q (q (q (q (w 0x5721e6c5810bea 0xaa40d085d780a2 0x17f42ca85b7039e 0x114418584910bfe) (w 0xa1c14e45958316 0x1ece13784990edb 0x162a3dbc18b0799 0x116a3dcc1cf0a86)) (q (w 0x54411047bb8032 0x1ef6229845b098a 0x1efe28182d10739 0x16e23e0c18b0921) (w 0x643e1c2a90a8e 0x1f1e3c086528f8b 0x1f2629c855f014d 0x1f2e1b783ab0741))) (q (q (w 0x1f3606a81570449 0x116c3e7c01901ad 0x2f429e811300a2 0x1dec26287cd0172) (w 0x173c2d885db0f82 0x17a420747d18682 0x7143e347d38a7a 0x1c560848714838b)) (q (w 0x19ba3e3c1b70da1 0x68411341c5838a 0x1a9e35387d58346 0x5742c681a1039d) (w 0xe1415384510a7a 0x33406580b9017a 0x8f2353c18b0d4e 0x148c0c480dd0346)))) (q (q (q (w 0x3c40ff86a70a52 0x7429f40dd81de 0x112406680cb017a 0x13241118061088e) (w 0x16342c7823b0aa6 0x1e840e787b90ee6 0x44c0ae401d8316 0x167406680bd000a)) (q (w 0x68412c8773044e 0xf2400e817d0346 0x122c28887a50a26 0x68c11040618316) (w 0x13043ce81510aa7 0x14a429186010312 0x1e843b9836c8d4f 0x162c28a8527003a))) (q (q (w 0x122c0c581cf0f72 0x96429f859a803b 0x13040ae85270226 0x89c11080cd017a) (w 0x5f40d181a10ee6 0x18417c801d0f3b 0x3bc06e86a70316 0xd02030c1ff01e2)) (q (w 0x14542ea85230916 0x1a9e0e787b90b26 0x62429447d78646 0xd023edc48d0fb3) (w 0x1e9412c859d0ba6 0x1f7e21783230fbb 0x1f8624582a50db9 0x1f6c3eb817d0fbd)))))) (q (q (q (q (q (w 0xd023ebc7e1085e 0x9343efc5870baa 0x1eb23f1c3230f4a 0x1f8c21747e5849a) (w 0x1f843ed87d7037a 0x57410e84c88faf 0xd941bf8451088e 0x354288823d0a26)) (q (w 0x1f5c02981c9037e 0x10bc19187db0fc2 0xc8c3ed86a68faf 0x7fc3ee46a7885e) (w 0x148a3eec42f0646 0x1f8624583030e0e 0x1f6c353817d0fb9 0x1a9e030842f0fc2))) (q (q (w 0x10bc3f083230fbd 0x1d3c1a047dd8fca 0x1a9c0de87dc8e9f 0x1322353c0610fb6) (w 0x140c3e544498892 0x14423e5c6530cd6 0x1f2c21f84c90792 0x101c28a85270476)) (q (w 0x9643d247cb816e 0x7fc3e585430b2e 0x14c0e481bf01aa 0xc8c3eb87e10d4e) (w 0x1f6c0ff8061085e 0xbe400e4061838a 0x8f42c985d50682 0x1e7200ec7db039e)))) (q (q (q (w 0x3bc078801d0fb6 0x10ac21480dd0fc2 0x760ff81c500c2 0x1d8201dc03b08e9) (w 0x1f32030c1a70342 0x16340fa853d017a 0x11206ec1cf0f72 0x116337861d01fa)) (q (w 0x6fe02880a101ad 0x181a0e2c43f08a9 0x164e1c08385054a 0xca6193832908e1) (w 0x1dea2eac7c10f79 0x151c2dc85ff0f82 0x165422b46a78226 0x2f426286a708aa))) (q (q (w 0x6843b982270442 0x17fc2ea45958346 0x44c06b85470f8a 0x1f3a2eac77302b2) (w 0x2342a346a780a2 0x56408980d701aa 0xee01c803a8ec3 0x1dee32987810cdd)) (q (w 0x62c0c382850c15 0x16942c781cf02f6 0x1f0422a460b8faa 0x1e7618182a88f03) (w 0x1db630e80fd0ed9 0x1d6e33582d10eb5 0x175a3d2c1130f75 0x17d42ff85390ec2))))) (q (q (q (q (w 0xbe417b83408baf 0xc24186845a8beb 0x1eee04e83e48ec3 0x171c2e1853f0bc2) (w 0xdee0c5837a8b87 0x14f23bec36f0ef9 0x1f3e05e87cb8172 0x131435387670f99)) (q (w 0x1d843db845508b6 0x16d415447678f6a 0xa1a3ebc3e50bc2 0x138429847db8932) (w 0x13dc13787dd842e 0x1f8618687b68fbf 0x1f8e3e085890bfd 0x1fa3f3c3d5014d))) (q (q (w 0x17fc195855900c6 0xc343e087b706f6 0x155403145598782 0x2f406e853f00fe) (w 0x61c06a80d7011a 0x144419581590226 0x1ede21183c10842 0x29c2af85cd081d)) (q (w 0x2341e082f507b6 0x35406b87b70fd3 0x7fc089842302b2 0xdf426284528f6f) (w 0x175c3e085d50442 0x35c0468151017a 0x1edc0d1815901aa 0x44c06a80d70fd2)))) (q (q (q (w 0x175621181ff02b2 0x1fa3dbc3c10a21 0x4e2ac837b0026 0x4a03fc37d0f89) (w 0xcac03f845b0316 0x35406b808d0f6e 0x1f2c2c640138ec2 0xa14110432b839e)) (q (w 0x5ec05c853f0b4a 0x115426287cd0656 0x144029815706f6 0x108c3da84210026) (w 0x1e02009c5d50ec2 0x8843b984c50bae 0x1d8400981a30342 0x4e21185d50f6a))) (q (q (w 0xf140fa821b0485 0x161412f83d5078e 0x73c2c6858f0b32 0x61c07781ff0f72) (w 0x165210dc15102b2 0x1f543b980bd0e32 0x44c077821b0346 0x16343e782248437)) (q (w 0xcae3dc81cf03ea 0x86c164c2c90659 0x170403081a5034e 0x2f40d187730a8e) (w 0x61c0a8832b0faa 0x86e089842701de 0x86c184830d0f79 0x544089832b0346)))))))) (q (q (q (q (q (q (q (w 0xaa210dc0ef030e 0x16cc06987a506fa 0xcb6112860b02ae 0x171c2dc83d50551) (w 0x1dea210c53f0a8e 0x2f421080150f2e 0x1d84077832d0172 0x1f8422a84c508b6)) (q (w 0x34a00ac77b07aa 0xb22196c22502ae 0x1704037c06f0942 0x14fc2a3855d0c0a) (w 0x131419680b9017a 0x11540e282a706fa 0xcb63b0837b08b6 0xcb40d0878b0fa9))) (q (q (w 0x109c10d877b002a 0x4e00e801301de 0x1f2200ac7a30c75 0x15943f382fb07b6) (w 0x2e405e8547000a 0x1f7210dc0d501ae 0x1f7c337432d89ee 0x56406b80990c92)) (q (w 0x19421bdc3d30212 0xdf43eb442189fa 0x7dc03f84568943 0x1ed43e680d1098a) (w 0x168412f407f8ec2 0x1f043f185ff0486 0x1e941e383c50316 0x35c3b0821b0ece)))) (q (q (q (w 0x57410e821f0342 0xdf43e1421b80fe 0x14fc2fc87c108b6 0x1fc05c87610f6a) (w 0x17ec1f243c781ae 0xf1c0df87a50f82 0x7fc06b821b05f2 0x5ec06e421b8ec2)) (q (w 0x131411081a3050a 0x175c2d387c108aa 0x1440298157000a 0x1d8403f80b90436) (w 0x74009837b0f6a 0x37616884768027 0x161210dc43f0075 0xd042e785610fce))) (q (q (w 0xf1e3b087b686f7 0x176c15487c108b5 0xd0404e85cf0b62 0x1d841e3842d06f6) (w 0xdee06a805101a2 0x17f42eb85dd0f75 0xbe4250845b0f82 0x344028815706f6)) (q (w 0xdee3b087b501aa 0x92414882810b05 0x2f404c853f041e 0x44c06a80d70172) (w 0x70c0de810902b2 0x1f0c1be80d6878f 0x161c140822102ae 0x1f0422d8455098a))))) (q (q (q (q (w 0x6f42a385450bfe 0x10b22acc7610386 0xf9417c83c10fa2 0x116c3e085fd0bba) (w 0x2e42ac81bf0d4e 0xf1c3da876106f6 0x740a781ff046e 0x4c0e480f10516)) (q (w 0xaa4246845a8027 0xbe62c585af039e 0xdee24681890a49 0x35c04680bd0f91) (w 0xdbc3bf43c781aa 0x170416482fa8ab3 0x1843b980bd0a8e 0x68c0d381a50faa))) (q (q (w 0x3bc21384230656 0x5440c383d707be 0x147c22441518226 0x69e3838524834b) (w 0xf740ff8151078d 0x6920a8c11302b2 0x93414881a7047e 0xf741ef82a90a86)) (q (w 0x157c2b2836d0b6a 0x35406b808d014e 0x44c0a880f1037a 0xf5c0ff818702b2) (w 0x2343e4415187ba 0x1314140822082b3 0x35c22b858702ae 0x6f40ac87c30a8a)))) (q (q (q (w 0xa420d2c0b90386 0x57422d821f0a42 0x1fc0d280510d4e 0xf7c0ff80f10f6a) (w 0x74009815107ba 0x13142a982f8834b 0x14e406b845702ae 0x55e05c81590f86)) (q (w 0x90c2c6856901b1 0x62c29087b9039e 0x68410e821f097a 0x1a9c0ae845708b6) (w 0x55e05c815700a2 0x115c0d3c43d0eb5 0x4dc09e81590d4e 0x55c029815d01ae))) (q (q (w 0xf7c0ff87b500fe 0xdea03fc3dd07ae 0x13220abc48d0dae 0x14542c685cb034e) (w 0x4f410e87b9039e 0x2e40ae81370342 0x4f403741a1819a 0x16142ad85d90276)) (q (w 0x7d42c6858b044a 0x182c3dc81cf0b7a 0x108c0ab81a10faa 0x69403f80ef084e) (w 0xf741ef83d702a2 0x4ca009c01d0026 0x13c392401d8932 0x4e009866680df)))))) (q (q (q (q (q (w 0x1fe04e80910701 0x5820a8c18b0fb1 0x10b2089c11300a2 0x10b20abc3c10bea) (w 0xf9417a8305081e 0x17342e985dd02ae 0x9742cb859d0b3e 0xdbc1d5868e8343)) (q (w 0x69e0a98224834b 0x15143d381f70172 0x44c2a185870b5e 0x73e1ef852104aa) (w 0x3442e781570941 0x1d843d3821f0b62 0x4340c8815b08b6 0x14c0e781a10226))) (q (q (w 0x7fc037874b0506 0x55e14a82930472 0x116c10f837d01a1 0x974086819102b6) (w 0x1dbc03780050b3a 0x8e4089815707ba 0x4c0ff82950526 0x35c01c815882af)) (q (w 0x194a0acc15f01aa 0x13dc21041a18f46 0xbb418b82bc839f 0x7ac16880e900ca) (w 0x1854326810306ba 0x7dc112813d0efa 0x7fc06880990f92 0xbfa10fc26d00de)))) (q (q (q (w 0x38403485c7063e 0x1df407380e90c2a 0x1d7a11fc0f904da 0x1854005835d03d6) (w 0x25c11f80b3015e 0x87c05c853f01f2 0x54029804b00de 0xf4c0ff811302b2)) (q (w 0x19404b879a843f 0x8fe1ae81eb0112 0x13f430a825d8206 0x12c0298015043e) (w 0x7fc1ef83d702b2 0x14ca10fc11307a6 0x185432881eb0f66 0x9b40e780f90ab2))) (q (q (w 0x7fc0ac8053002a 0xf4c009821f0226 0x1d400541cf82ae 0x1d60fc81fb030a) (w 0x1d410b80a90f35 0x1834044808b00ce 0x40c1ae81eb00ca 0x14c025826d0c36)) (q (w 0x87e0eb818480eb 0x1aa424c851b008a 0x14c022c26d0a66 0x97430d407580ea) (w 0x12c029807509ee 0x12f4121858280eb 0x36412f849108a6 0xdf40868139043a))))) (q (q (q (q (w 0x35406b816102be 0x16742fc80750e96 0x1924002853f0ad6 0xf5403781bf0ede) (w 0x55c0e783dd07b6 0x161e9801303fe 0x185203ac0f10029 0x55e2ac80d9847e)) (q (w 0x3660ab84fd01b1 0x16c00541578096 0x25c30a81cf80ae 0x1a34326421d8ab2) (w 0x87426584cf09fa 0x36609b80d9027a 0x57a10ec0b3071d 0x1d406cc15701b2))) (q (q (w 0x1407780eb07a6 0x17dc22540758026 0x1a415e82ec82af 0x15c169835d010a) (w 0x55c057800b00e6 0x184c323809704f6 0x21607780f101d6 0x3bc30d81eb03bd)) (q (w 0x116077804502af 0x1d41bc83dd010a 0x160a783d3000a 0x1b7203ac10908b5) (w 0x1ec20efc303060e 0x10ac0ef832300a6 0x1c403e423f885e 0x174409c80630682)))) (q (q (q (w 0xe429f85550aba 0x5840af807f021a 0xc8c11f81bf01aa 0x4c217842b03be) (w 0x1f60d08071800a 0x3c407780d90029 0x56009807d01d6 0x34c00580b70f25)) (q (w 0x1fe04b8099015e 0x96406cc2390445 0x149c29f81910b36 0x131c25f83670a46) (w 0x13c06780cd0702 0x33e08980cd83fe 0x92438484510a51 0x42409b807f0896))) (q (q (w 0x214067816102be 0x3c43098379029e 0x3c4066407f81de 0x8e430840858226) (w 0x1c2426380cb0446 0x8f4228837f070a 0x584086815f0272 0x3c40ff8085810a)) (q (w 0x3360f5861c8197 0x5403f80cb0089 0x56002801300fa 0x1163ce83030e9d) (w 0x1d6a03ec1ff02b1 0x89421e843f026e 0xf2c068808f0992 0x14f42c287cb0792))))))) (q (q (q (q (q (q (w 0x1fe19183410b9e 0x54c11280b90fa5 0xc1c229845b098a 0x114027807f05ee) (w 0x116089832300a6 0x10ac022811300f9 0x1c40028013085e 0x1c603282bc808b)) (q (w 0x1f602280f10c91 0x1fe03c834d010d 0x1eaa043c6b10015 0x100404b83ab016a) (w 0x1a2a065c36f07de 0x1852067c0eb03d6 0x3bc07881ff010a 0xa1c1234085819e))) (q (q (w 0x1ebc0f081d7030a 0x9b4065808502ae 0x1400a804500fa 0x19ca002c6670026) (w 0x1b3a009c303060e 0x121c333401584aa 0x1f6c25d4005800a 0x144c2934045853a)) (q (w 0x6f40e1858680fb 0x16002865a810b 0x57a065c48b0a51 0xa0414840cf80a6) (w 0x143364113849a 0x54e1b2837e800b 0x148a0abc43f08ad 0x3f40224159860e)))) (q (q (q (w 0x1efa022c1eb06ba 0xbc20b0c3ab06de 0xd3c17f41a185a2 0x146c297423d868a) (w 0x90e191842a847f 0xe2a123c4a708fd 0x10aa12ec36f075a 0x9ec357425f87ba)) (q (w 0xb2619f842e8553 0x11f20f0c1e1043d 0xbfa10fc3a709c6 0xdbc05a42f98596) (w 0xc1e15882f2816b 0x11f423b81b70299 0xbc401182e8862f 0xcae15e82e88047))) (q (q (w 0x84a19fc0ad0719 0xf4c35443418be6 0x14042788508869b 0x2a002c0050766) (w 0x2cc38d436586ee 0x16002865a86db 0x14bc1a0801d0421 0xa5200ec4d509b6)) (q (w 0x184149434184aa 0xca421640618506 0xaac2db85fc8653 0x64400c837b891e) (w 0x11340a943ad8702 0x122c1528672878f 0x90e121842e87cb 0x103e14181410441))))) (q (q (q (q (w 0x183c210c1430449 0x109e2c385830a8a 0xb1623881430589 0xca4192832108e1) (w 0xca60848214864b 0xe120e3c1c70529 0x1492224c2a70142 0xacc099444b84a6)) (q (w 0x11c61dc850e88a7 0xd0e20c83430871 0x124627984930a59 0xaaa229c2b508a5) (w 0x1182250c5390b5e 0x114c1c4451f8886 0x150e1b783868a5b 0x14b22aac3b30a19))) (q (q (w 0xd6425d452d876a 0xf5c204842a8ab3 0x9540a882948ab7 0x1dcc0a0876882a3) (w 0x10e22aec2270446 0xe022afc3af06b2 0x157a1e4c3c10792 0x1586083855f882e)) (q (w 0x13bc1c380290715 0x159609e82248053 0x10c22b4c0f101a1 0xe222b5c359075e) (w 0x11da2c5c0b1056a 0x140c06e4477859a 0x163e279875681bb 0x14ca2cac19d025d)))) (q (q (q (w 0x140c347459984ea 0x494114820e8b37 0x117622e838e8b3b 0xe322cfc2b708c9) (w 0x8c19545a58566 0xd641d784970657 0x110c36445a78ab2 0x16c627a80828b5f)) (q (w 0xbfa2d9c0a308d1 0xe7a2dac3530692 0x32606482d985b2 0x13ac2e5c3b30a11) (w 0x14042e545cd8a02 0xcbc1ba82fe8b97 0xbc435683a3073e 0x10402385010766))) (q (q (w 0x14041d885088b9f 0x173e2e7847c8ba3 0x1afa2e9c4070d09 0x88a2eac50909aa) (w 0x7a425c45d78182 0x176e04c82028bb3 0x1e122d2c4f90b49 0x17761b783ab09ea)) (q (w 0xe9a2f9c34505e5 0x9b42ce42d385a6 0x17d61ac84368b3b 0xe2a2fbc05301ad) (w 0x124c11f45f986e6 0x17ee20c8432847f 0x17f61fd80fb0865 0x16ca1e8c3eb07a1)))))) (q (q (q (q (q (w 0x94c100460b81e2 0x14042e783168c1b 0xf74370431785a2 0xd5c034808a8b9f) (w 0x13c4115850a86af 0x185613d869e8c23 0x19ce25d83310965 0x1a2e12980990d89)) (q (w 0x150a347c4a90965 0xdd437545438566 0x11942ca845e8d4f 0x142a2cac4d109c6) (w 0xf4c29a46ad89d6 0x1afe12982908d63 0xd9236ec6790449 0x140c1cf83a105b6))) (q (q (w 0x4940fc821085b7 0x76e0e881da86cb 0x5d60a481d302e9 0xbcc19a804305b9) (w 0xf0417d404385d2 0x140c0d246eb861a 0x1a1e1db8686834b 0xcea097c02b025d)) (q (w 0x19e4111433b868e 0x13e42a147078182 0x1a461f986908a87 0x95c100818f0a51) (w 0x89401e83988e13 0xee41c54719818a 0x2d61d580b48e37 0x1d72392c0ef0859)))) (q (q (q (w 0x1ac41bf474b85a2 0x1d5e06084d28e9f 0x169238bc12b0e2d 0x5723adc36f0756) (w 0x524123475d8096 0x13ec1308364848f 0xacc1c742618452 0x41c21d436589f2)) (q (w 0xd641da83f7020f 0x1d9e1ee83808ebf 0x10ea3a3c0990e8d 0xed421d432f865e) (w 0x3c414a476986b2 0x1dee1d9850e8edf 0xcc4255477f845e 0x812255c4b30976))) (q (q (w 0xd4c25d47818132 0x9d42c74785892e 0xd7e1af84388f17 0xdbc27a83a90105) (w 0x976277825c8107 0x1d8a21cc3ab0a85 0x120410d45438902 0x8fe279823e8437)) (q (w 0xf920e2c4810389 0x13f41b643e587c2 0x76265801c86db 0x55a3a4c4830e91) (w 0x135c23f47638906 0xc140ef447b88f6 0x4e1f0801283bf 0xbea23fc1110d35))))) (q (q (q (q (w 0x18523c9c3d507b6 0x137c22e479787fa 0x100c2988533065a 0xbfa22ec0b304f6) (w 0x5a417184b90952 0x61401583150266 0x6741c5838f0426 0x137c270851b0a32)) (q (w 0x9ec354832d0a66 0xc5627a84030166 0x8e4046803b0d9d 0x56c10282010346) (w 0x4f40f784e9044a 0x56c0c48200811b 0x23609e81ef011a 0x7bc046800d0409))) (q (q (w 0x10fc09e848302ba 0x1814251408d8222 0x45e08b82048313 0x138601280fb01d1) (w 0x1aa628c83f10d51 0x18f627585cb0c79 0x1b3e1b580bb0731 0x1e6e11c823b0441)) (q (w 0x14ca3cec0c101a5 0x10c213cc49904f2 0xe5a218c359076a 0x121c31647a38176) (w 0x17a62f4840c8f4b 0x7dc11247a78b0a 0x1bf41bf47af8186 0x6400a47b187c2)))) (q (q (q (w 0x561c0837f0a4e 0x1b7208ec1870239 0xcbc21a46dd8182 0x1ece12a8526865f) (w 0xb6a3dac0ed038d 0x260048417018e 0x1d3628182d10e99 0x14da2e0c5c1058d)) (q (w 0x138c1c7453783e2 0xc1421547b7899e 0x2ac0054305885a 0x15142be81448f73) (w 0x181629f86048f77 0x188e32b81110c45 0x195e0ce81930969 0x152e02a85390a95))) (q (q (w 0x1ef608d85450ae9 0x2123dfc4ff0cd5 0x1f0614882950502 0x1f0e11284c508e5) (w 0x11ea3e5c1110409 0x177c1f146ff8dfe 0x5c3de45818b02 0x80200bc2010406)) (q (w 0x10242e345df822a 0x7bc2eb47bd8816 0x171c2de82c68baf 0x88609e82208f9b) (w 0x8823e7c13d02bd 0xb8c37c422183de 0x1404276855485c7 0x1f4609e86dc8aab))))))))) (q (q (q (q (q (q (q (q (w 0x17023e9c24f0d89 0xdac3e445c18a8e 0x1184097845e8faf 0x1f6e1fb84368fb3) (w 0x89a3eec0f10525 0x11523efc543072a 0x160a3f0c18d0322 0xf6429147e38ae6)) (q (w 0x1f7c3e847e78a26 0x136c10847d1827a 0x162430447df8996 0xed43b246098946) (w 0x1fa608882008ecb 0xdfa3f5c2530da5 0x26c21347ed86c6 0x183c2c147ef813e))) (q (q (w 0x1fce12482028fe3 0x8023fac09b0d99 0xea421947f783e2 0x462219c3f7082e) (w 0xf640a947f98aea 0x4fc16185428ff7 0x150e27a877c827f 0x14fa3a2c3af0e89)) (q (w 0x148a3bec5830276 0x151a289c5130782 0x14923fec0bb017e 0x1afa3ffc515049e) (w 0xcc398480181e2 0x36a398c0c1006a 0x15fc2bc40db8482 0xd8c3d84241828a)))) (q (q (q (w 0xaee05882ba9007 0x1a82402c1870401 0xf7c16448078812 0x6a40d684728593) (w 0x13c05f80d29013 0xd401e815e9017 0x203e1618398901b 0x54a408c7fd0a8e)) (q (w 0x16e417d82ab0782 0x20561e284c89027 0xb7220cc41905fd 0xbb4044833700e6) (w 0x151c406839880e7 0xf6403e42dd8ffa 0x77e0ef842e80fb 0x1f3409e87af0d99))) (q (q (w 0xf2418482a70e62 0xc9c1c083830f3a 0x30426983630a76 0x14fc1418188866f) (w 0x62609f87d10e92 0x27405083270b81 0x89c147815e901b 0x2034037813b009e)) (q (w 0xcdc050809d0312 0x134c1b1853b064e 0xa0c2ae41898182 0x205e0c4862c851f) (w 0x20661f583fb05fd 0x102c06887fd0f25 0x206e1b183810846 0x13c1cc803d02b9))))) (q (q (q (q (w 0x168c142481d817e 0x89429e81ad03ea 0x4f409f87d10e92 0xcdc04e80a10182) (w 0x4340d1879e8e93 0x207411381f502be 0x203409d8719009e 0xd8c29d83370e92)) (q (w 0x205c086c0c109a6 0x7dc06d80928277 0xbec2b685470ee6 0xf2418482a70e62) (w 0xc9c1c083830f3a 0x30426983630a76 0x36e09d862c8127 0x198a05dc0bb0941))) (q (q (w 0x1b5209dc6670f2e 0xe64069832700a2 0xe0c1e483090182 0x1d5c06d83630702) (w 0x151c08e881c8adb 0x103216ec57705ba 0xb742f88399064e 0x15b4050809d0182)) (q (w 0xf041b181ff01b6 0x27416e87930eae 0x7fc06d856d0142 0xd8c0608399064e) (w 0xbdc40945778eae 0xe643a4c327081a 0x30416e85f10eae 0x36c2b680a1013a)))) (q (q (q (w 0xbba3e8c36303fe 0x4740ae480d8096 0x17042ba813d0f9e 0x7b4194411d8a8a) (w 0x8dc08e8719103a 0x26432084fb101a 0x3041cc8327057e 0x36c2b680a1013a)) (q (w 0x15dc1bf82a303fe 0x107c1de875706c6 0xde428283930fa2 0x10bc18182aa823b) (w 0x16e43e8811d01e2 0x15b4050809d05ba 0x15dc1bf81ff01b6 0x1c5440e411d86c6))) (q (q (w 0x6b414243298e32 0x89426281f508e6 0x17042d1813d044e 0x199c27d83290a7a) (w 0x264145839904da 0x3041cc8327023a 0x1d5c2b680a1013a 0x128208ec0db06c6)) (q (w 0x4436a43298612 0x15b61cc80d3064e 0x206c211801101ad 0x15de1b183830702) (w 0x1d5c1e480c10ad9 0xe041c1830901b6 0xf242b640db86c6 0xe041c1830909a6)))))) (q (q (q (q (q (w 0x17a22dcc0c106c6 0x18b22f4c3270a7a 0x1ddc12d411d823a 0x202c05d856c8e2b) (w 0xe041c183090792 0x2ee3ab833706c6 0x14ea086c1890219 0x43416e85f10e92)) (q (w 0x2ec04e80a30eae 0x1443ce40bb86c6 0x10ba05dc0bb0142 0x47431c410d81e2) (w 0xe0421185b28313 0x2ec3ab81890146 0x28c06d40bb86c6 0x36e08e80bb0c3e))) (q (q (w 0x12ea08ec35905d1 0x122403a41898926 0x4ec13d8533065a 0x4ee249846280eb) (w 0xe0a16ec24f0fed 0x18ca194c3810652 0x9bc2c743378f16 0x9243a084668793)) (q (w 0x17d2233c4930d3e 0x124c2cc456d81f6 0x1d0626e845e8beb 0xb1a3a4c0c30ee1) (w 0x110c22f4771827a 0x145628a87a88eef 0x161a3c5c26d0535 0xa4c12a87a98506)))) (q (q (q (w 0x9623e7c0850f82 0x130429242598fc2 0x2ee0a780ba8fa3 0x274152881105f5) (w 0xd8c224838106fe 0x4641e684548fef 0xa1412c81790a4e 0x168426084c503ea)) (q (w 0x1c6411385730b56 0x1f3401e85c705f6 0xdfc3fb853b054a 0x102406085770142) (w 0x7fc05d83630816 0x404114878a8233 0x36c08c86630c92 0x26413b820e8203))) (q (q (w 0x96637286388233 0x199a080c3630202 0x36c08080990b3a 0x962080c3630702) (w 0x406324810106c6 0x96614381db052d 0x84c08f81f901f2 0xf361148099041e)) (q (w 0x1f522b9c4cb0d29 0x1d24149853f018a 0x5442c3459d8506 0x14a22cec59d0fca) (w 0xa3433b45a184a6 0xe622d5c8030a52 0x1ff406a8547006a 0xbec1b180f1013a))))) (q (q (q (q (w 0xdfc00c84090816 0xc2c2d545c786c6 0x802185c36306fe 0xc0c08645ab8982) (w 0x19f41b1837f0b8e 0x17022e3c101021b 0x1f943988015051e 0x561b183990f66)) (q (w 0x35402585b505d9 0x14ec15f80c10546 0x16d402f82ec851f 0x186c29d82bf0546) (w 0xdfc330828f01da 0x1624220428f86c6 0x1324141844708de 0x23e04787490f5e))) (q (q (w 0xc2c2f585e30b39 0xbd400c80c1081a 0xc2e1b1837f05ee 0x11061b183270a75) (w 0x89c01e855d0b81 0x23c00a80d5051a 0x1f43d980c10732 0x11043d383cb0a26)) (q (w 0xd8c1bf80190b8e 0x5608087e50cfa 0x23e10b84e508c9 0x171c080830b0029) (w 0xefc14740158cfa 0xc9c2e381010f4e 0x5405d862b0a76 0xb0c2f4422786c6)))) (q (q (q (w 0x13ec23284430cd2 0xbdc1528665024a 0x18ac04e853b044e 0xdfc1518019002a) (w 0x171c05d83630cfa 0x92c12885868177 0x540518636844f 0x561b180bb0702)) (q (w 0x149a05dc0a30c61 0x3ec21b428f8b56 0x1e9c1df85b50617 0x198c29d83fd064e) (w 0xdfc1528015080e 0x10de080810d06c6 0x199c092827b011d 0xdfc04c82a309ee))) (q (q (w 0x541b184370702 0x101c2b6408f81b6 0xe0408680bb07fa 0x541b18101011e) (w 0x23e272847c802b 0x28406a87310b85 0xf741f087a68177 0x1c8419380150782)) (q (w 0xf6c05d857681b7 0xc9c06083c10846 0x13406a40bb8e42 0x74c0ee8184809b) (w 0x16e2086c1710203 0x37c0c240938126 0x9ac07480e700ce 0x28c03a863880cf))))))) (q (q (q (q (q (q (w 0x2ec049809906fa 0x36c337801507a6 0x9442ef40158eae 0x2ee0d4814480eb) (w 0x96206dc7af0e92 0x96607380df81be 0xa5c18d81e500d9 0x37c143825901ca)) (q (w 0x9840ed817680db 0x2842a340df824a 0x61c14a40e5813a 0x9660c7820083b7) (w 0x124424984f30e81 0xc6e0c6811a84c3 0x78414e437d8406 0x864352806c853b))) (q (q (w 0x129c23c406d84da 0x10de00a866c8433 0x14ac0e984a9096d 0x7b410844418da2) (w 0x11e624e8184888f 0x115a25bc03d0b81 0x39417d82a5854a 0x157627f850c8a57)) (q (w 0x1ab22b6c753086d 0x91a2cec27b0ae6 0x6120bac17505c2 0x84c10781f9023e) (w 0x142a170c277048f 0x14fa2dcc4f10f7e 0x171e24587bd101e 0xa922efc3dd0a51)))) (q (q (q (w 0x95410786a10212 0x171c2ef8249049a 0xf74215840b0ab6 0x14aa152c43f06c6) (w 0x5e440785450ff2 0x27404c843f054a 0x10ac205855b0142 0x304078836307ba)) (q (w 0x15b4331814f0b72 0x1e4a0bcc667086e 0x28404e83631022 0x11a40bc866e854b) (w 0x5e62b6866301e2 0x13c4324826d0799 0x15b433181790ece 0x5e63378363086e))) (q (q (w 0x11a21e6c0990b39 0x15cc35a452b81e2 0x3c4234809904f6 0xa1c14c459d8cc6) (w 0x142c3ef81e7023e 0x167414cc64904de 0x10dc278856d02f2 0x85426d86b482f3)) (q (w 0x111a2b6c12509e2 0x4dc0a3822504ee 0x2bc005805902e6 0x49427880c10152) (w 0x3bc30e40a98ada 0x5e4054843682e7 0x8b433640a98c72 0xb2054c0a9002a))))) (q (q (q (q (w 0x3ac234402d80d6 0xeec2e984d280d7 0x18e20bcc0c107fa 0xd2422040a98152) (w 0x8b427882988693 0xb8e17184ba8533 0x134c1128327096d 0x1e8221bc3630732)) (q (w 0x111e11284418352 0xafc17644b78bae 0xa342eb456d8096 0xa3606086750ce2) (w 0x1ef2220c2570881 0x9fc37b457b8af6 0x30433a82230492 0xb04366459d83de))) (q (q (w 0x1e404445b98586 0x46e3f1811a8b8f 0x1c322e9c2810f51 0x177e279849109ba) (w 0x1ca2f1c18d0e29 0x5e433145eb80be 0x3e434c41798c16 0x15de2bb87568c37)) (q (w 0x1674054462b8146 0x18c43a9863e8c63 0x10d2318c0a90c56 0x134c203879100d6) (w 0x18fc05183630776 0x18c411780c10c56 0x314407406b8152 0xd8c3c885308153)))) (q (q (q (w 0x762c7801c8c63 0x1bea2fbc0ef0bed 0x444380463781de 0x1184139812e8ccb) (w 0x72097c58f0df2 0x199a00ec22b04de 0x42c3d042738cca 0x88c33a87010272)) (q (w 0x199606081ef044a 0x19f603586778c5a 0x19f633e86110c71 0x18b4332801d0c71) (w 0x1ae035867d09aa 0x1922332c0c10e55 0x129423d406b80d6 0x142c11786768cfb))) (q (q (w 0x1924308863909d6 0x19940aa87008a17 0x124c0f382e282ab 0x19de3df850a85c7) (w 0x1bb234ac22f0c59 0x120c34a862d03ce 0x4ba33bc06b0cee 0x14740aa86330d02)) (q (w 0x8ac26b84d509d6 0x4be117862d045e 0x135400e84d5066d 0x143a00ec155029e) (w 0x4bc2ce415585c6 0xb8e035850b0cee 0x135431383c90c3d 0x55414c8632866f)))))) (q (q (q (q (q (w 0x7417184d7066e 0x142c0358677025e 0x129425c401d8c92 0x4be0d7847a80d7) (w 0x55615b812d08c9 0x784157867305fd 0x1c320f0c45f0a32 0x13740f0429989e6)) (q (w 0x124c279858f047e 0xb8e3d2866683c3 0x137436f433783c2 0x124c34f858f07a6) (w 0x4f433243c989e6 0x142e00e866c88cb 0xca20c4c3590311 0xa1c14e432983e6))) (q (q (w 0x1676240866a853b 0xc6e380831b0ce9 0x5434d844f0d71 0x18e40518092889f) (w 0xcdc114861a8c4f 0xcde2858627002a 0x1ae4151879104c1 0x9d419b426186c6)) (q (w 0x142e051844e866f 0x18ba30dc2cd0cf9 0xcdc00e86450a16 0x142c13086408a17) (w 0x98619b862f0146 0x462285c2af0db5 0x12e40b3814902c6 0xbfc1a284a50c36)))) (q (q (q (w 0x1aa08cc6a90d5e 0x125c25d406b868a 0x40403582ff069e 0x18c2080c5190a36) (w 0x190c08084f70232 0x98424386210902 0xcdc00e8645002a 0x12c2080c26104f6)) (q (w 0x61417f84a7068a 0x124c2c7823f0a32 0x12cc16f812e8233 0x46436884a70962) (w 0x110c38b845f055e 0x124c27b84850c86 0x1f1c172810c8233 0x9a40e984b30976))) (q (q (w 0x118426e858f0da2 0x46431081250276 0x5408086410926 0x13dc00e83370c8a) (w 0x129417f401d84c2 0x1de0ec80768203 0x12ca086c4a508ed 0xeec3314119835e)) (q (w 0x59e25484b0825f 0x18e208cc1b70231 0x64c25d41b784e6 0x137411e87d908c2) (w 0x13cc299852f07e2 0x59c17f42618926 0x124420283f1047a 0x9f413587d909ba))))) (q (q (q (q (w 0x6dc24984f304c2 0x14641f8853482cf 0x187c305801c836f 0xa2c118875284c3) (w 0x9843124231803a 0x59e0b386290462 0x14c118c0ed01ad 0x9f628d847884c3)) (q (w 0x14ca027c04f01a9 0xff4135853104fa 0xd44034831c84fb 0x1a624d82af080a) (w 0x1d3216fc10b0401 0x13ec22e431d875e 0xd4607d8432866f 0x5521f8c4ed0e85))) (q (q (w 0x140c10f415589f6 0x37e11480de843f 0x1b213ec4f304f9 0x6242d3406d8452) (w 0xe00180da8867 0x1b206dc3370629 0x13ac2ea406d81f2 0x742958663025e)) (q (w 0x6cc0c2412f82ce 0xd1438b84bb0962 0x7240af431589ba 0x5e60bc863882bf) (w 0xcde31c860b0cc5 0xe020bcc1790039 0xd8c35a84d5069a 0x4be336812f02f2)))) (q (q (q (w 0x5321a6c10f0409 0x1ae30d806b035e 0xbb20a6c00705fe 0xb3430d806b0082) (w 0x1ae1a2814d057a 0x1c8c0a6c72d05d9 0x19ac152853b057e 0xc7c1a2806b0182)) (q (w 0xde415486a905fe 0x1ae00e80f106c6 0x163c249823f0629 0xaa4354806b05fe) (w 0x4bc0b3866304f6 0x9ec270832c80d7 0x1e5c03541af87fa 0x2640d7423f82ce))) (q (q (w 0x8fc0b3806b025e 0x59e051863880d7 0x5e4097822d0799 0x19aa035c66d00d6) (w 0xbfa097c62d090a 0x664086850b036e 0x124c28f84430fb2 0x13cc3a7410d89e6)) (q (w 0xb8c00a41798926 0x43608681af80d6 0x4340cc84d502f1 0xa8c28f83630fb2) (w 0x124c279844308be 0x135410c410d835e 0x1b441e981190922 0x117c15183c906fe)))))))) (q (q (q (q (q (q (q (w 0x43424984f30886 0x5409781af06c6 0x9ec0bc410d80d6 0xcdc00e41198546) (w 0x18e40b3844e82f3 0x199a0b3c06b0cce 0x74c13e41af8b3a 0x4340b381790312)) (q (w 0x102c39885c082cf 0x30429d80d502f3 0x27405080f10eae 0x74331818986c6) (w 0x128200ec09308d6 0xd40c483030902 0x30429d80d5085e 0x6400a809d01e2))) (q (q (w 0x24e1b1838106fe 0x1ac00a801d035d 0x4ec26e8118803b 0xd8c00e81250532) (w 0x61200ec167021a 0x46627b86d10eea 0x60c253871d0dfd 0xd8c1fe82790232)) (q (w 0x6bc0b3801d021a 0xbfa035c06b002a 0xfe426e858f0692 0x4942ef829907d2) (w 0x4340b3801d00d6 0x5ec1258016803b 0x2ac1b986aa802f 0x436201859880d7)))) (q (q (q (w 0x7ac13284a70971 0x9c1c44167808a 0x18741ae81668313 0x6c60d8818482cf) (w 0x1f720dbc1990309 0x7c410142198382 0x63411c824083e3 0x1e7436281a90e62)) (q (w 0x7bc34d85d7044a 0x1a6c0d3823f8182 0x1e7431c80c103de 0x76c10341a788d6) (w 0x13fc39c41db84a2 0x89401e839a84cb 0x3ec3b4427d818a 0xbfa154c3f5054b))) (q (q (w 0xd841cb42b98572 0x13e05f804e857b 0x100c28c83710e15 0xa5c0ea8066859b) (w 0x19e07e82750806 0x1f020eac4eb04c9 0xaa43314315844e 0x1eea154c01d0ca6)) (q (w 0x5e41cc432d8e62 0xc842e14179872e 0x3bc0b386488643 0x30439880d501e2) (w 0x1924078831482cf 0x18dc11a861d00ce 0x59c2a287bb029e 0x175c112827f0352))))) (q (q (q (q (w 0x26423580c103de 0xaa40d3809b013e 0x194c0ea801d0ca6 0xe5a033c639003a) (w 0xdac3d1416786d2 0xc3c19882fe834f 0x316062878c83ab 0x4442f38747040d)) (q (w 0x146c24c829c846b 0x9c213fc5310a66 0x13cc28f42718912 0xaa60f787e8853b) (w 0x7ce10381f30f89 0x9fa187c1ef0ac9 0x9d427a840301f2 0xc56060863684ff))) (q (q (w 0x12241c782a30b59 0xcc6298853309be 0x13d41c7809908cd 0xd260758726866f) (w 0xfd41da87690b62 0x27c3988544871f 0xa0c14085870136 0x175c03a80d101aa)) (q (w 0x1cda1e4c1ef0182 0x9242ed43cd827a 0x46613c8118889f 0x26412484030661) (w 0x18b4171847f0fd2 0x192213cc1ef09ea 0x36c31c427f84fe 0xcc621f832481b7)))) (q (q (q (w 0x36e333827901b5 0x124426f82b3066d 0x9e430a863884f3 0x36e06d82798806) (w 0x179a0ecc1d90309 0x7ce08887e903e6 0x1cca19bc0510ff9 0xe540a6445d80a2)) (q (w 0x26c2a3414d857e 0xd1c2e34395813e 0xc141b48320868f 0xe6c1cb842d0856) (w 0x18e4059806c860b 0x16fc2be406d8c92 0xa52233c2c70643 0x1eec2138227100a))) (q (q (w 0x89400b82830a8a 0x7bc1e485d70136 0x1ed200bc0c101e2 0x153c0bf80550fc2) (w 0x1acc33384c90a2e 0x5fe1b5814f08de 0x11ec2c283010201 0x5fc33580030af2)) (q (w 0x4dc0d48281057e 0x1ebc0fb87730a76 0x18e43e4827b06d6 0x102c20482cd002e) (w 0x341828403080e 0x15a406a80990e62 0x147413f80f10182 0x5e06d814f003a)))))) (q (q (q (q (q (w 0x1f5a0bfc2b305d9 0xe5c1cd800d006a 0x6ba113c0d501a2 0x5c13c82cd88d6) (w 0x89419680d484f3 0x19ec04f809b0506 0x18d406081ef047e 0x53c13f806704f2)) (q (w 0xacc09d427981b6 0x5c06d82cd024a 0x119c29d413b84f2 0x102c3e4836b0006) (w 0x354113800d0e62 0x53c00e80c101a2 0x9e409d81ff01b6 0x5e0d780168277))) (q (q (w 0x184c0f4835d0bd5 0x124c07782b3021a 0x3ac06d8393002e 0x7fc03640178276) (w 0x3c406d801700ce 0xaf41c740178276 0x3041fa8431080e 0x36c00b866281b7)) (q (w 0x36e0c18118802f 0xe72033c1ff00cd 0x4e43be410d89a2 0x4ee1f486848233) (w 0xe720c1c4cb0741 0x10542f742278596 0x10541d7822684f3 0x4ee208813a844f)))) (q (q (q (w 0x342086c4cb0219 0x1cda006c0d5001a 0xd0213fc1430586 0xb2417d41c38386) (w 0x7042c487070816 0xa441498255049a 0x1f942c141c18ab6 0xc42c942bd82a2)) (q (w 0xb0e22480d101ae 0xbea166c25705bd 0x4430342df87ae 0x35c1c283810062) (w 0xd423a430181a2 0xd610d80d50066 0x1cfa10dc7d50525 0x5c325429381da))) (q (q (w 0x124c14e4305803a 0xcb61868580853b 0xe021a0c3d30a51 0xb14239436786ce) (w 0xe3e1f38434858b 0x15121adc35b0e89 0xe1a1e4c09d0142 0xf4c10e443189fa)) (q (w 0x12fc1cc421d89fa 0x119e04d853c886b 0xbfa23bc6cb0fd1 0x69a1a5c34b06aa) (w 0x19ba23cc0030af6 0x124600e848587ba 0x1b224bc22d0a1d 0xee424b406d81e2))))) (q (q (q (q (w 0x125e33686390ca6 0x13bc1c684d90a19 0x664104820d08a6 0x19aa104c66d0772) (w 0xd1432b420d8ec6 0x12aa080c2ff0202 0x114c0c08193033a 0x1cec26c84ff071a)) (q (w 0x18e41dc820b09de 0x15cc286419d8ca6 0x30439384ef0933 0x126e31c866d0ca6) (w 0xee424d86e90cb5 0x18e424b8209033a 0x12620cec6530cda 0x3c4324822b0166))) (q (q (w 0x8241dc84ef033a 0x194c3368639092e 0xae41a585fa833b 0x3a4073802501c2) (w 0x18741fb80b30712 0x199a073c0eb01da 0xe342d282a30ec6 0x18b427784d90f7e)) (q (w 0x1d4c084820b0d0e 0x125c0ce86630772 0x3a6329866d0c72 0x894060869d0e71) (w 0x99433581ef027a 0x19b40cec62d09de 0x62601581888413 0x1e52105c2930c39)))) (q (q (q (w 0x8f417941038206 0x1aac306866e84cb 0x1e0426c81ef0212 0x11c411785070c92) (w 0x13bc39c810903de 0x194c074866d0412 0x82604c869a81d3 0x824149c0b30c71)) (q (w 0x194c3ad82098212 0xcd419c839e8573 0x10041f782fe866b 0xfcc1f382fe8673) (w 0x132c113434b8312 0xac013834b071a 0x89e1b783a90ef2 0xbfc31b81030c39))) (q (q (w 0x94c324840107de 0x40e1e980b7051e 0x64c08184030cdd 0x18b408486390262) (w 0x841138663004a 0x4c61c980048207 0x4c408183ab0311 0x40e11386630c5a)) (q (w 0x40c098c0050269 0x18b41c982270cc6 0x18b41c981308207 0x100417f41318572) (w 0xe8c1d083cf0666 0xdbc0c4838d0996 0x4c41d580270056 0x4c632982b90206))))))) (q (q (q (q (q (q (w 0xd2c1c684150305 0x9e1d4836f004e 0xbfc005841505b1 0xe341f983e7015a) (w 0x9c09a84fd0862 0x832013c3a906de 0x199c084841705b6 0xac15183a90c5a)) (q (w 0x40c0988663004e 0x55a013c6530572 0x166c081c66b035e 0xa8c333836f0212) (w 0xae1d5802b0ef2 0xaa081c1030ccd 0xae32980e90572 0x1a341e780950f6d))) (q (q (w 0xfc0b282ff0016 0xbbc1a2834f0042 0x694168816105d2 0x2560d783ab0a06) (w 0x194a098c4fd067d 0x6ac30441358412 0x19ac21f84750512 0x55e18f82bf05ae)) (q (w 0xbfc0ab841d0219 0xa3c127840107de 0x13f43008639091a 0x4d41c4838d07a6) (w 0xac04a836f0212 0x3a415c8667004e 0x100c1c340278ca6 0xdbc013866f09ea)))) (q (q (q (w 0x194c1d586530056 0x6440c58294804f 0xa5c1a482468057 0x2561148163028e) (w 0xa5c05981d1048d 0x8a427e80d101d6 0x35402586c2821b 0x91c0e8829701d6)) (q (w 0x30404a810d0132 0x1a8c00580270cb6 0x48c329822909fa 0x256136811f050e) (w 0x1b4a086c3730261 0xa2c2eb82250882 0x5c33781ef0182 0x194c04a86390212))) (q (q (w 0x25607480270cb6 0x26c04f824f0231 0x89434d86d3059a 0x42431c811983de) (w 0x18b406080170cde 0xb5402b82ec826b 0x3f414386e680af 0x2c1b9821d0a52)) (q (w 0x1874066835d00ae 0x12243af86630c6e 0x4b422182b308be 0x19bc09782e30256) (w 0x13f431680c1002e 0x9243b64157826a 0x3343bb84890a52 0x1cc09e875c82c7))))) (q (q (q (q (w 0xd7407e81630cd6 0x198c31b861d019a 0xd9409883d3076a 0x5c3378373015a) (w 0xacc27e865b0182 0x14430284a282c7 0x56c0ae87c30faa 0xf3409e82c10f5e)) (q (w 0xd7402b41658182 0x1d7c31b866280af 0x59433580570c3a 0xacc0b1800b005e) (w 0x304084812b025a 0xed408e412b8cb6 0x15c30e86370cc6 0xc9c3e6405785aa))) (q (q (w 0x60e1cb839902c7 0x404261848b077e 0xa8c156845708b6 0x1c017813300ae) (w 0x11ac333862d0212 0xefc0628182800f 0x40426284c30916 0x114c156845708b6)) (q (w 0xbe23581090546 0x18dc30e80fd0cfd 0xdcc09883b50cc6 0x31609481990016) (w 0x3341ae80fd0115 0xed43a8408b8c3a 0x8404586370cc6 0x1c01780c50266)))) (q (q (q (w 0x199c06080170cde 0x4d40ab812b004a 0x592003c62d0cb6 0x199c003866b027e) (w 0x4d431681090256 0x199a003c65b02ae 0xe342d282a308ae 0x1a012c3610986)) (q (w 0x3a40138653012a 0xafc2b9808e800f 0xe6409b827706da 0x3dc1b587af00ee) (w 0x19bc06081190f92 0x196c09a8109002e 0x53c11b8653004e 0x26400380e90a0a))) (q (q (w 0x12c0b2835d0cd6 0x187406a806f001a 0x1c324863701e2 0x424013865b0182) (w 0xacc017866680ef 0x4240b2866b023a 0x53c06080170cde 0xe6440e82bf076a)) (q (w 0x1dc33183b5004a 0x13f408480c10132 0x9c32d814f026a 0x39a012c65301d2) (w 0xfdc1da852d0332 0x15a406886630166 0x3040038649004a 0x9c32d814f026a)))))) (q (q (q (q (w 0xd02012c65301d2 0x2b435183650492 0x15c244800b06e6 0xb8c09682b30eee) (w 0x5c3378025025e 0x1c28282370182 0x196c0a7813509fa 0x9632980e9004e)) (q (w 0x18e425e81250f31 0xbe08486d30a4a 0x10d41cb871902c5 0x149418484bf078a) (w 0x116202bc44d0a52 0x29a03bc525097a 0x4398879d0006 0x15fc2b385790176))) (q (q (w 0xa0c14082250ba6 0x1da000c0c10446 0x412a848d00ae 0xe24087eb0182) (w 0x174c02bc06d0435 0x9542e285810d42 0x149422c85130612 0x18e409286670e0a)) (q (w 0x9431681090fd6 0xc9c0fa84c50982 0x30433c84c70732 0x196c32980170cde) (w 0x3a40038649004e 0x12ec03686f080ef 0x84c0b487650cc6 0x92429080b302da)))) (q (q (q (w 0x122431c84fd0cde 0x1e9c14180568117 0x149c37583c10b12 0x1dc246848b0116) (w 0x19e41cc82bf064e 0x7b426084c703ea 0x49433380c10006 0x1c32487eb0c72)) (q (w 0x196c32980170cde 0x18b408480e9004e 0x122c3e24003804a 0x13140fb807708ae) (w 0x15a431c81250cce 0x18b403680d50e62 0x30408487eb004a 0x194c00b866f0006))) (w 0x1c32480270cb6 0x5781d2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,252566065250139961213613080616),(1,11073822804),(2,1026920227353051177),(3,12953362516),(4,1040455223477985427),(6,2147663877),(9,68725181653069),(10,66527433515093),(11,139102516093015),(14,16979255381),(17,118761216065669),(18,11073650729),(19,14429757524),(20,9187469459386929922181),(21,59927746158624),(22,7231902889799566033029),(23,6235742659579069923388),(26,36573843430036157654892551),(29,468430992672219143),(33,8818579613909079687364),(34,139101174464657),(38,17593662578695),(39,47831507533831),(43,90716219539507),(48,3837386693622905561120),(50,936845490254913669),(51,139103723774005),(52,139103590523025),(53,139102718173331),(54,959359635872448545),(55,2751725575),(56,564564738657337358001124933777),(57,569517103277352646072343863432),(58,454899300049502253),(62,68725584339004),(63,932341890627543180),(65,1139534415213011092),(66,1819489987478298665),(67,9076770979996205465732),(70,56631627259945),(73,4464548965584940474433),(75,14429888659),(84,56630687973383),(90,118211795656837),(93,10847144917140509089798),(100,999917878962151559),(101,563005484933161020),(103,468400752277372945),(108,33539064479766),(109,139102986395829),(110,130857387704535),(111,1031430429688012936),(114,224855832305670),(116,11073945684),(129,1035953266741510180),(131,1013430876934635713),(134,972894630655205523),(137,68723839295520),(139,454892702778163205),(140,562979093231206422),(141,30225285519868054475153412),(142,123709555261636),(151,126455112474729),(157,1139534415481471191),(166,7674728292422779461664),(168,563000535318634528),(169,50583642480708),(170,125909249466501),(172,563017029805285453),(175,3837215523849904463880),(176,127008492937429),(179,51683154124822),(185,9664471073),(186,9076838535088383058089),(188,252569087675446006927650267140),(191,1031441426616467592),(193,30830929205964564332724230),(203,1135037963283595468),(205,16711868629),(206,136903493222453),(208,1040450275608494216),(210,127008023158934),(211,6308945939),(215,126459139006569),(216,105015844151468),(219,103916332499109),(223,46731995906053),(224,37782510923156367232729105),(225,562985690569449504),(226,544994935452770340),(227,292766964148076561),(231,9799082121),(234,131406270963909),(236,102266461061265),(237,292763115857379348),(239,31435797989182994966487072),(240,139103590424764),(248,32989308690452),(249,257522056647699677509469937670),(254,76473634987712128386293907),(261,79169199767593),(263,846777897163456660),(268,436884902143975441),(269,292768063793922070),(271,8523395679381877997718),(272,56629010014249),(280,35735470219272),(282,544758907138607916221928480809),(286,1786065),(287,459414994304696340),(288,30829748429675369062522886),(289,53332488609824),(300,490925348289396781),(302,1121517267924459668),(303,563003286044188704),(304,35736879530001),(305,12953559214),(306,119861264547976),(309,16980091054),(312,9003042556540749717573),(313,125350030254121),(316,1013430876934693071),(318,51682885386247),(319,6912925703),(326,47834460594229),(329,14295408692),(332,139103590695076),(333,106115490054304),(334,139103724937380),(338,15101296853),(340,55529364168745),(349,1031445275444158597),(350,14610384306913283522592),(353,3726656680789526446100),(354,98531513050719486512644174),(356,563003284902903825),(361,9076798001593969721479),(366,68723436593188),(367,15053106167432971141196),(368,9002839869819178000532),(380,119861197504711),(381,224306412503116),(384,3394583758416938008596),(386,1139533859148005463),(387,972891882479747205),(389,123709958095056),(391,56628405936150),(394,53332152754193),(395,1121523315976626344),(397,10773348945741916471300),(398,127008694296791),(400,2679079),(402,3837386691975785865248),(404,247613700556247612757293187076),(405,8412688191693260423366),(406,4021822604766240997454),(407,1013430876934627488),(408,3837386693625053306912),(410,1076479072627450006),(411,1842020079101992969),(412,14832804046),(413,1071978770998018193),(417,123709555335328),(419,932341890627543176),(422,238718270792957957),(424,123709488275664),(427,923334691372802184),(429,1013430876867133585),(431,1013431976445870225),(434,1031445275242807444),(435,50583239294995),(438,959367887847833774),(445,4021840609817492029444),(446,722987208043732520057752944644),(452,990910679573102740),(455,8302034752697594978464),(456,9261364524272049627284),(458,224853684822022),(463,999917878962077846),(466,9002984002601855647877),(470,269901155104287026273338302525),(483,4021863141561068118101),(484,222656809050118),(486,56630687875113),(488,9224385468831423414426),(498,68726255427661),(504,136905708314849),(519,56629211316271),(524,123710025187532),(528,56628204453895),(531,31131979902594524645572612),(537,9335065929424920166576),(538,67625804152854),(539,30830818516475327010717700),(540,125908847091925),(547,2361467001749807398934),(548,55531511914501),(549,563017030878896181),(551,103913848479794),(558,29139809861637),(561,129757741613220),(562,56630687735849),(563,1769943792024076292),(564,5838733332),(571,4612140932571314167849),(572,3763572688034459877395),(573,130857387475110),(575,55528894308372),(578,138544975421525),(584,53332555784277),(586,1099004218328064196),(603,26296498034608337056006166),(617,51682885672982),(628,4161183782),(645,1139544861513105613),(647,16711876792),(648,427891448395448396),(650,68726054076475),(667,46733271195701),(668,213856219611140),(669,5839142982),(670,216055242866692),(671,218254266122244),(672,414377898519330836),(673,1139531666433941652),(674,222652312633348),(676,81919790981188),(677,1475820599486753849348),(678,3252489),(680,3350793),(681,27491079413798),(682,136904567349432),(683,3285261),(684,15839535280),(685,563003285842878496),(686,1121530463137759416),(687,15101255840),(688,15101255873),(689,122060287959175),(692,53330676203540),(693,123709958095063),(694,114362363207689),(695,3350817),(697,1112492474403037332),(699,53332153114644),(703,216057927548972),(705,217707194990636),(706,216060075294796),(707,222105241501740),(708,224854020571180),(709,120960776315013),(712,3285297),(714,8449559153044570308740),(719,1099004218327728261),(720,563009333223759925),(722,1031443076219551892),(725,67623992074276),(727,127008962683044),(729,47834460495904),(730,15101280465),(731,3318085),(732,31133160660864922755940356),(734,3252551),(738,222657145061452),(740,15052948535398095282194),(741,16712106199),(742,16980582615),(743,563003285440045109),(744,136905574064343),(747,5838979125),(748,130855843733649),(750,139102651064525),(753,4575080794195117850661),(756,29017724957488105341894660),(758,18135842856281025699545094),(761,118761148940424),(762,139103590645953),(763,53329065574417),(764,9003002018649833898131),(766,1013431976446263501),(768,4612172464368527310884),(775,26642407428),(776,136905708019893),(785,8412679160296561352741),(789,53332153114677),(798,1139547607808000064),(824,46732801212438),(826,5704745013),(829,4161183766),(833,9187586568370605433001),(835,136905708282069),(836,136905574113496),(837,81922005409845),(839,129756265054383),(840,9003024536647971258573),(841,563003285440167968),(843,990910679573176468),(845,3557064724),(846,16712130646),(847,139103590645948),(848,3320765255823988736044),(851,1108005919353659542),(853,1139529467276443796),(854,139104933036216),(856,9335178535360133562461),(859,869295894495002760),(861,9335065933273479381197),(862,46733808001044),(863,562985691710398496),(864,131407076188334),(865,869295894495019144),(866,4026966036),(867,118761551667348),(868,125909249728676),(870,3320765255821304053764),(871,5839044627),(873,4026966052),(874,3689754181594427990020),(875,554002134774620196),(876,16980336855),(878,6308945958),(880,563000536660975669),(881,53332622934081),(886,12953518256),(887,16712114228),(889,136901614182452),(890,68725181521973),(894,563017029805252677),(896,5704687652),(897,563009333223923732),(898,68726725247027),(900,563000534513369133),(901,1126021967399051474),(903,382843355278901268),(904,9002839869819446468756),(905,46732801359908),(908,47834259144711),(909,9187577547977010069652),(911,563003285574426677),(912,5839167558),(914,53332622835729),(916,47834460635158),(917,3557081110),(919,136905708183736),(920,5838544903),(921,29139205685253),(922,563000534983155732),(925,16712122581),(926,16711999701),(930,1013430876867526816),(932,5838979091),(933,127008962699430),(936,123709555245192),(937,16711950520),(938,1013428677374484640),(939,6308946005),(940,1022420481855627428),(941,125908511531156),(944,468429892825489444),(947,563003285440184340),(949,490942942623146004),(951,53330676514864),(952,12027628455864977121286),(956,14429642884),(957,16711868600),(959,136903627645097),(961,9003002018649834406069),(962,139103322087600),(963,122609976590540),(964,14967038156),(965,106115221594272),(967,936845490254913671),(973,4094124070),(974,5838635016),(975,288265014660677676),(976,288265014862004268),(979,432397797070323788),(981,8043753311868067922052),(982,68725651243067),(983,5838782483),(984,563017029335531597),(987,1022438075987951764),(988,117107988676740),(989,30829305680793252013326340),(991,16712130662),(992,1819489987612450848),(995,1139542110049312935),(996,3099287203109908037636),(997,454892702778335252),(999,14905532197248759570464),(1000,68726724984883),(1001,68723436593172),(1005,1013431976244936864),(1007,1112492474403037348),(1011,68726725238869),(1013,68723839246372),(1014,50583374045252),(1015,31131979916107522685370389),(1016,261234070107906052),(1017,103907406004244),(1018,27203708975707365268570116),(1021,68725584339012),(1023,68726724976693),(1024,563003284097843253),(1025,563017029469773901),(1027,240189082819664412155060797484),(1028,468430992672546863),(1034,441403896880578610),(1036,15101305038),(1038,3837314625581896466439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753601,get4 s2753601 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753601 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x7143b084790f75 0xcc435040778c02 0x1dc246848b0002 0x88c11282810506) (w 0x354006873100ae 0x199c060806d0ab6 0x19243f58639024a 0x194c00b866f000e)) (q (w 0x42407480270cb6 0x15e00180250c5a 0x1d44021816b0969 0xd6423581030546) (w 0x199c244848d0002 0x19243f58639024a 0x196c00b866f000e 0x18b408480e9004e))) (q (q (w 0x15c33183b5004a 0x95400040438ca6 0x199c021802f038a 0x19243f58639024a) (w 0x194c00b866f000e 0x42407480270cb6 0x600180250c5a 0xe6415182bf0239)) (q (w 0x426284c708ae 0xc02b8663076a 0x1fac31c81250cce 0x42406080250c5a) (w 0x196c32980170cde 0x3a40038649004e 0x2fc02681cc8003 0x161c2bf85450b1a)))) (q (q (q (w 0xe14a82910346 0xe2a003c4470445 0x2b41c5402587de 0x10ba013c4fd06e6) (w 0x612009c3dd0026 0x8bc287402f8372 0x13615784948087 0x12ec25c819f005d)) (q (w 0x13b4284402f848a 0xa6c0eb826280af 0xe22036c6ed01f2 0x3c40e0407785ca) (w 0x23e07886928117 0x1b5201dc03b0841 0xd742ec40958032 0x164167817e814f))) (q (q (w 0x2fe1f7870a8167 0x6c2062c09f08cd 0x1a6a066c245032a 0x39e399809f001e) (w 0x2ee16383210175 0x1a42074c4f30a15 0x8bc35b4101876a 0x3fe07f835a8207)) (q (w 0xba05fc371017d 0xf405d402f819a 0x336141821a8177 0xe0201ac4810069) (w 0xc2a04ac37f012a 0x54a08ec3eb0826 0xf6403e87e7075a 0x39203ec36305ee))))) (q (q (q (q (w 0x17c41c084c10e32 0x1e9c20683e10f62 0x107c3ab8729064e 0x30400e866f06c6) (w 0x4ae00e866e8253 0xf643f383c700f9 0x19bc094807d802a 0x154c0ad4129803a)) (q (w 0x36611d80d88263 0x60a099c0ab0bf1 0x11b421b41358182 0x54e116855c827f) (w 0x13c23483c90f9d 0x14405080d282af 0x7400b864c80a3 0x58e209838e82b7))) (q (q (w 0x59617483130655 0xf420b4c22b0f15 0xd7417440e181c2 0x1ca423680ba82d7) (w 0x5406187af0e92 0x35404e81788177 0x3041b180510ad2 0xfbc1b2405181e2)) (q (w 0x5b611e82ea8187 0x35a0bcc3df0a45 0x7620c1c0d1066e 0x3ec3aa418983c6) (w 0x64e1a182fe8317 0x138c2ca80210d91 0x6561ee87ec8043 0x1f9a0ccc6cf0f91)))) (q (q (q (w 0x67e2ff82fb091e 0x5661ef81590851 0x5fe1ae805f02fd 0x68e0f5835d0f1d) (w 0x18e2098c1390261 0xc2437e413984de 0x6e605c84268363 0x18e20e0c4ef0e35)) (q (w 0x2c41d2416982d2 0x40c0da81b6838b 0x91401782e70d86 0x79c287829f0542) (w 0x1c7c32d402f845e 0x78431187008207 0x19bc0f787f3003a 0x194c01780a30206))) (q (q (w 0x6d6232862c8207 0x40c39e865b0cd6 0x194a081c169005e 0x15c0cd81b784e6) (w 0x40c31685010766 0x1a72081c169005e 0x6d61f887bf036a 0x198c0da81b70c59)) (q (w 0xbc0ce41b5805e 0x3e40b48103036a 0x38620980e0805f 0xa12081c0e70c1d) (w 0x16e42d4809f0fa6 0xda416081590b8a 0xe5c0d3839b097e 0x30411281410bae)))))) (q (q (q (q (q (w 0x93c3d6415983de 0x466088811882d3 0x88c06c81a90bc5 0x11441bd40d9844a) (w 0x1a6c38183850036 0x69e1f98696833b 0xb0a0dac2cf05d1 0x6c41bd41b78486)) (q (w 0x15041c287cb021e 0x131c25f87090a46 0x127a087c76707ba 0x4a432941b18632) (w 0x10442b541cd8cb6 0x69e1da81a683a3 0x43a0c7c18f040d 0xbe41d3410f8146))) (q (q (w 0x56e0ad865883af 0x1fd20ecc3050ca9 0x92c29b41e3813e 0x7de1aa843a83eb) (w 0x11da103c2550b11 0xe9a104c23507a6 0x18e2106c2d7083a 0x94c1044005800a)) (q (w 0x2640ba82e08437 0x12441b184ff0702 0x18ac31c83bb0cc6 0x13c411683bb0cc6) (w 0xeec331862b0c72 0xa3432441758cb6 0x18ac33140438086 0x196c0218638843b)))) (q (q (q (w 0x13c4341404382ea 0x10e27f81750086 0x1a22028c0510cc5 0xeec028417589e2) (w 0x196c021862d08d6 0x13fc308405182ea 0x1872028c0510c92 0x34c075805306be)) (q (w 0x198c20385b30776 0x304051862b0eae 0x18b402886390cb6 0x13c40a940438086) (w 0x13ac2e7866e80a3 0x18e43bf86890c92 0x14602183b300a2 0xbc402c80090015))) (q (q (w 0x198c18e85b50046 0x10c16883b300a2 0xc5c26786888013 0x2602183b30012) (w 0x26004873d0ca5 0x8e0fd80ad042d 0x59a021c2530d89 0x75417840518812)) (q (w 0x920a9c2ef08f6 0x1b5c225402586e2 0xfc023815282cf 0x11e08281f6807f) (w 0x19ea082c02f0c75 0x96429241538c1e 0x127c2ac417584ae 0x65c36081b30302))))) (q (q (q (q (w 0xe820c0c3590656 0x11a063c377018e 0x9b431c404787f6 0x15142ba831a832f) (w 0x148c22680948367 0x89204ac3631006 0x6404a84c1027e 0x6542bb80bb0e52)) (q (w 0x2a04ac3dd002a 0x11441c240bb8ac6 0x7561a986ba827f 0x18e20fbc2530e69) (w 0x61c2d541fb83f6 0x94401582950896 0x47e08f86388057 0x18e2108c2110c71))) (q (q (w 0x84c31c4215842a 0x85e10b86388427 0x18e2107c20f0c71 0x2b431c40af815e) (w 0x88e27b8638815b 0x18e2113c4fd0c71 0x8a431c422b89f6 0x48e09186388453)) (q (w 0x18e20fcc1f90c71 0x9a431c422d84ce 0x4960928638845f 0x8ca096c12d0c71) (w 0x9ec31c423383fe 0x8ee3888638846b 0x18e2121c7590c71 0x1f1c31c4097812e)))) (q (q (q (w 0x91e1b68638848b 0x18e212cc1ff0b29 0x1f7c31c40b5816a 0x37e06f863884c7) (w 0x18e2133c5730c71 0x36c31c415582aa 0x9e013863881b7 0x82086c10d0c71)) (q (w 0x8c31c402183fe 0x7fe3c186388047 0x9a615386bd022d 0x46008800f0e1d) (w 0x9b632780090c99 0xd32137c4430b3d 0x7432c4273813e 0xebc0d0426d84da))) (q (q (w 0x7e411682168343 0x81e126820684ef 0x8140a0800f0235 0x1ee208dc1ef044a) (w 0xd641a8424d8b16 0xfa41fc82f884f7 0x4e609c81e0850f 0x78626584db0429)) (q (w 0x676381876b0339 0x118a144c30d091d 0xdec3f3428f824a 0x6b4274429785ee) (w 0x44414441ab8356 0x5ee0bd82dd0ffe 0x12e430b833d0e49 0x842d240a7814e))))))) (q (q (q (q (q (q (w 0x7e159805d003e 0x13402c85f305fd 0x138c1b882590016 0x13e41c382bb0266) (w 0xd1405940218566 0xdcc17f82590016 0xd140da40b38566 0x1ee42d2413385fe)) (q (w 0x10041f781330166 0x992059c2b30042 0x841f780b3003e 0x554005401f8566) (w 0x169401284e30266 0x43427c82930d8e 0x10ba00fc2b3003e 0x17dc30e402182e6))) (q (q (w 0xdc41b280990c5a 0xcf41ae802107a6 0x2ce1a2834f05fe 0x29a086c3790001) (w 0x2fa053c4230dba 0x29c21640bf880e 0x5c409b8021017e 0x137417f84af095a)) (q (w 0xcf408686c908c6 0xb9c1a2834f06ba 0x7c1d582b30166 0x2ce1b882fe814f) (w 0x46a05fc0990185 0x1a6c3ce818d049e 0x2fc060823f0d8a 0x19840a782ff088a)))) (q (q (q (w 0x2cc053865503b2 0xed41d5834f068a 0x17a40cc40c3803e 0x11a406a800d0e62) (w 0x4dc3d786dd0182 0x18fc25780ed02e2 0x30c09280df051e 0x186417382b306f2)) (q (w 0xbfc1df865506ba 0xd3c1a280a70756 0x1e72061c01f076a 0xbfc3128053017e) (w 0xeac32a835d0c32 0xd3c1a280b3014e 0x14e061801f076a 0x29e00f83b50cc5))) (q (q (w 0x4f40ae856d08e9 0x18b402982b30cd6 0x5e433440bf825e 0x894028846f026a) (w 0x12f426280c10a76 0x1c6422f84890986 0x2fc26284c3087a 0x5c05382b309f2)) (q (w 0x14ec211814c817f 0x1b7411284c70e0a 0x4f433540c38182 0x19bc24480c30c5a) (w 0xacc05f810908c6 0x2fe00b80a700a6 0xde405f80010b5d 0x2fe00f83ab0cb6))))) (q (q (q (q (w 0x30e00f83ab0cb5 0x534212817f0041 0x12fc21a8397057e 0x30405380530a46) (w 0xde400084630912 0x30c00b866f0566 0x95c08d4021817e 0xa4c06986c50ffe)) (q (w 0x841e987b70132 0x19ac23180c10912 0x111422180010cde 0x2fc0a782b306f2) (w 0x1b22010c0c3002e 0x19b2010c021021a 0x7e010801f0772 0x860c1804f0729))) (q (q (w 0x71a029c3590fb5 0x92c0f840a7840e 0x30e20b856a817f 0x19ea06fc2710709) (w 0x12201cc4e90072 0xc0c180404980f6 0x152410b407b870a 0x180c25182c481db)) (q (w 0x294134410d8b76 0x134c2058094814b 0x19b204ac12b0182 0x743298017005e) (w 0x1c0a08dc5610cb6 0x2f429c412f87ba 0x7432d41338172 0x5dc31641358ca6)))) (q (q (q (w 0x5760f3862c829b 0x4aa092c1250c59 0xa043f84173832a 0x4440b341778506) (w 0x5e615187fa82cf 0x322011c2270045 0x56c13640c9883a 0x60e07e81a282ff)) (q (w 0x10ca0cac22703fd 0x1f4095419984f6 0x46050801080fb 0x18b201ac43f0069) (w 0x47c31641a383ba 0x6b60f2862c823f 0x18b20dac2290c59 0x74c31641c783d2))) (q (q (w 0x17e02f862c83a7 0x18b202cc0590c59 0x51c31641238246 0x5260a4862c828f) (w 0x18b20a5c14b0c59 0x49c31641218242 0x17602e862c824f 0x18b20ecc6f30c59)) (q (w 0x5c4316416f82de 0x53e0a7823682e3 0x6ae0d5814108e5 0x20720eec3f70549) (w 0x79610081f3098e 0x14fc042817b0579 0x17fc2f6809b0a8a 0x94c010804f08ba)))))) (q (q (q (q (q (w 0x3c408981568043 0x21629f82bc809f 0x27c069800f0409 0x34e2638328801f) (w 0x55e1c183090555 0x5ee1e483670a89 0x79e017863d0c8d 0x68e0d181d30309)) (q (w 0x1caa0f4c3b104f1 0x130c060853b08de 0x19c00b817e83e3 0x2c43dc417f8726) (w 0x7ce19c858a8163 0x1a6a0ffc4870435 0xe5a00dc01b0032 0x1152100c399064e))) (q (q (w 0xc1a103c48d022a 0x47c0a6421b847a 0x1060a38041030a 0x4dc27488090f41) (w 0x3bc06b804b02e2 0x19240ae80450c3a 0x45434d81090d8a 0x10fc324869b04ea)) (q (w 0xfa417f40458146 0x1040b7411587f2 0x47e0b184188083 0x13cc24e812108c1) (w 0x51e0ed81b88243 0xbfa0aec3c31029 0x6c1c2407980f2 0x7bc384819c82c7)))) (q (q (q (w 0x40e08180d082df 0x16820cec3590e89 0x2120dcc3df0916 0x18401a8449013a) (w 0x1fec00c8296810b 0x544191851100f6 0x66047825f0026 0x118415184e501d9)) (q (w 0x3fa076c22b08c6 0x1f404a422987a6 0x1ebc09b817080fb 0x2c093826e812b) (w 0xbfc0c2837503fa 0x110c07484f30242 0x4863a581490296 0x842081c1030b05))) (q (q (w 0x110c074417183f2 0xf7406f812e81d3 0x5be051816e81bf 0x4be1ee813f025d) (w 0x4fe29381910a45 0x15141e480b90ad1 0x70c0de80208323 0x792010c0f10ede)) (q (w 0x51c2b441bd8222 0x51e07881ef081e 0x51a0f2c3ed05fd 0x3c407386c50496) (w 0x174093814c828f 0x7f6307872a824f 0xfc188824d00ed 0xb440d282ef05d2))))) (q (q (q (q (w 0x22201fc2ad0756 0x1de07b835700f2 0x80c102810b04b5 0x2262e6866c80f3) (w 0xf4c329868b04b9 0x21a085c66d07ba 0xdbc1d985010156 0xa61b7825d0052)) (q (w 0x21e044810b0cdd 0x74417f83530315 0x192c044c3b103d2 0x2ae04383d30336) (w 0x19ba02bc3b300ad 0x2ae05585cd0dea 0x21c32f83d30185 0x9e417f40878156))) (q (q (w 0x79a055c1d50276 0x30e1c980870a3a 0x21c08283d30051 0x18fc1ee86468053) (w 0x21c0618029005e 0x140402b40298766 0x30e242865280af 0x41a014c0290cd9)) (q (w 0x19141e983af06b2 0xa40448029010e 0x95c2c1402987a6 0x5b2043c60f049e) (w 0x17415a82fd0596 0xbe40cc408983e6 0x4161d7813b0f0a 0x2a083c28702c9)))) (q (q (q (w 0x1744331410b8192 0xbc324413b89de 0x12c10d41658cda 0xe7c06b800b05f2) (w 0x101c3538563018e 0x28c068842b016e 0x3c41d985010ca2 0x173c32940c78b9a)) (q (w 0x194a063c19b018e 0x31c337813b0dc2 0x19b401481650b9a 0x3040f784b68053) (w 0x4ee2668390818f 0x2a024c2cf0091 0x1a8202cc05d00b2 0x194a03ac1ef00ea))) (q (q (w 0xa432d416d843a 0x1aac22785308053 0x1cec26a84d90806 0x13bc0f7866f0772) (w 0x1d20c5c6530cda 0xe2c19c81b9063e 0x26433384d90506 0x1cec35f81130ab6)) (q (w 0x3c42b483b9003e 0xa406081650cc6 0x62c329866d09de 0x2641fb81c080eb) (w 0x3ac08f80528317 0x1364080818b08d2 0xa427783b70d0e 0x14e03a86530cda)))))))) (q (q (q (q (q (q (q (w 0x14c014828d02c9 0x14e00f86668053 0x15e40be81450f35 0x2e42cb853d04b6) (w 0x1d60c680d90266 0x3662c1824103f9 0x54a080c15b0cd1 0x5a438485830f3e)) (q (w 0x20c329411f83de 0x80a041c0990146 0xcb40b441458fa2 0xfd405541538ffe) (w 0x7bc3f740ab8752 0x95c0c7814482b7 0x1b140c6869a828b 0x5a61ff81e482cb))) (q (q (w 0x194c0bec4030a85 0x46c331418b8cb6 0xddc02c418d8cde 0xd6420b839d05e2) (w 0x63e1688503075e 0x152a05fc0bf0205 0x1eaa081c2830432 0x17741d5808900d6)) (q (w 0xfc17f406b8db2 0xfe0b0841d0836 0x3a41b0841d03ad 0x6c33383830242) (w 0x2dc05e8075014a 0x19d438080070db2 0x7bc01f86530146 0x6e33585030cde)))) (q (q (q (w 0x2e406c810301ad 0x39c05181f5017a 0x19ac01f86530ce2 0x187200dc01b01e2) (w 0x684025805f0462 0x46c041864906b2 0x19ac337801b0cc6 0x5fc337401b8cb6)) (q (w 0x193200dc0290036 0x59404c80a302fa 0x28c0c540758cd2 0x6c1c981650132) (w 0x28c01f86508107 0x6c03a808302ca 0x404033865a8037 0x19bc014801b00cf))) (q (q (w 0x13d40e287788037 0x1d61b781a50756 0x11fc084829d0ccd 0x1d432980a30e02) (w 0x19c337801b0cd6 0xbfa00dc66f0052 0x6b402f8069068e 0x6cc07380ef0c3a)) (q (w 0x112033c0f90cce 0x2e436c80670902 0x19d40b28007017a 0x7bc32486530146) (w 0x196c014801b00d6 0xe4c00b8134808b 0x1872022c029008a 0xbe420e83350676))))) (q (q (q (q (w 0x2641f681690bee 0xeac2ee875b0872 0x23405b865b0cce 0x1140148017061e) (w 0x8e403c40678036 0x4cc05186750b2e 0x88418782730ca6 0x6c022806703de)) (q (w 0x944125815a808b 0x56a033c1ef081e 0xa4436981870502 0x3c40a38067052a) (w 0x6c033c1ef081e 0xdf43894045808a 0x55a034c0a301a6 0x14e42db817b0122))) (q (q (w 0x28c03485710aea 0x1ae0c6864880d3 0x35c008803100d1 0x194a008c0a301a2) (w 0x196a018c66304f6 0xa40188135002e 0xff4075819c80eb 0x120403080be80f3)) (q (w 0x198c03c801103b6 0x28c0148379026a 0x1872008c06b00ea 0x98433183fd01fe) (w 0xde40518011026a 0x6c022806b00ea 0x6e032800a8023 0x6a008c0110cdd)))) (q (q (q (w 0x6e07e81eb0306 0x30c097816300d1 0x4428e803f0ca6 0x1c32d80bd0d36) (w 0x7bc33586c502ca 0x19601f8652808b 0xe63cf803901b1 0x11405180650cb5)) (q (w 0x5dc06a40458cd6 0x534025880101ce 0x1dbc08481bb030e 0xa428287eb0466) (w 0x3c400882530516 0x108c08f4045808a 0x1eec398827d01aa 0x27c04d872b0352))) (q (q (w 0x7bc11f85d70182 0xa032c011008a 0x8fc07382810136 0x3c4015880104a6) (w 0xe008804500ca 0x109a00dc35d0035 0x120421f81170356 0x1f4c00380b900a6)) (q (w 0xa40f786c502ca 0x14541eb85c8800f 0xec0ad811f072a 0x6bc21f82070356) (w 0x26c32d875b00a6 0x11ac0038099013e 0x1e1bc802903de 0x1c32980c302dd)))))) (q (q (q (q (q (w 0x19c00180110a3a 0x78c23440078006 0x47c205842307be 0x7bc007805102b2) (w 0x30439581410286 0xee1ef82de8057 0x44001802b000d 0xbfa001c00300ce)) (q (w 0xcbc09d80b301c2 0x1e1fb83b5034e 0x196c32485610cc5 0x3ec003402b8006) (w 0x72c04080f4800f 0x155c2c8856f00c6 0xc8c1f185e10bca 0xe42928153061a))) (q (q (w 0x12fc1cd8175018e 0x1c6401e80d50786 0x1eec0198037023e 0x175c060872b0352) (w 0x28c04f809b03de 0xac0018011047e 0x51406386c48067 0xf8c17a8152806f)) (q (w 0xe542d185e5050a 0x57401b80a3018a 0x1cac0a18141023e 0x175c06081f1001e) (w 0x44015803303de 0x264003400f8006 0xa4094802b8ca6 0x3c00186630086)))) (q (q (q (w 0xc432d40338022 0xe05180330006 0xc0088043001d 0x46404382a88007) (w 0x196a007c1ef04e6 0x8a40fb403184f6 0x98401881cd0c3a 0x28c01540338052)) (q (w 0x19242b0865a8057 0xc008802b0066 0x7bc098800e8057 0x7c3338111090e) (w 0x43c329400f8052 0x440158663001e 0x95c063400f8006 0x121c0ff82090057))) (q (q (w 0xa40948653076a 0xa4094865300a6 0x11dc18681bc8067 0xcc007403782ce) (w 0xda019c0110006 0xde1298029090e 0x7c12980210cb9 0x3c0018011006e)) (q (w 0x6f2010c3790066 0x121c08884770ec2 0xc008802b0052 0x199c0108379001e) (w 0x3c019816d003e 0x3e281820c8007 0x1ebc36782010ee1 0x3042de853f06d6))))) (q (q (q (q (w 0x25c08583388023 0x86001836f032a 0xc11586b101d9 0xae0a5800a8053) (w 0xa2019c01f0ca5 0x124c14c823509ba 0x62014c003024a 0xcc014866f0186)) (q (w 0x66078801f088a 0x194c00e80c30125 0xf4c34f80c2803b 0xb4c0054029803e) (w 0x84c09684e70ef2 0x1ec04c820f04ce 0x10ac21784070646 0x1f0412480970052))) (q (q (w 0x1bc0df81910cb6 0x53c078822b0066 0xa2c00f801d0032 0x25c00d40198006) (w 0xf4c2fa80c2803b 0x26406f4029803e 0x4940da820f0486 0x4fa01bc0030456)) (q (w 0x39417d819f0796 0x1bc009832300f6 0x72009c25f085e 0xa8c0b5401d8006) (w 0x196c3908173057e 0x3bc30e801d077a 0x111433780370026 0x7c0148197083e)))) (q (q (q (w 0xcc32481390006 0x4e33680030032 0x2c2b180c90f0d 0xc115804d02aa) (w 0x194402b81348033 0x1734337401d803e 0x4c00e812b0cb6 0xc1168170803b)) (q (w 0x1040fd800a8053 0x2640d18215024e 0x196c1b183810052 0x8ac09281d90aaa) (w 0xa6001803307ba 0xbcc124805b0415 0x4b405782b7042e 0x25c00c800b09ca))) (q (q (w 0xecc00185630456 0x97c32d833d080e 0xa4078804f011e 0x4c01786490066) (w 0x4ac32d4013803a 0x7600182168033 0x2b2014c0030525 0xc37740338006)) (q (w 0xe60018222806f 0x8aa01ec003044d 0xc0fc40438006 0x146001822e808b) (w 0x8ea029c0030469 0xc04b40578006 0x18e001819680b7 0x912032c0030f91))))))) (q (q (q (q (q (q (w 0xc00240678006 0x1a60018246800b 0x98a035c0030169 0xc06d40758006) (w 0x9e001802680f3 0x652011c0030045 0xc057407b8006 0x20e00182768103)) (q (w 0x762043c00303c1 0xc0da40898006 0x23e0018122811b 0x198a001c0030081) (w 0x3ec2af40138026 0x732048c0130083 0x7e0488013003e 0x13407d811d0325))) (q (q (w 0x19b41dd83f109ae 0x4c00f804306b2 0x7e046806c8027 0x5240c280450039) (w 0x4a4331404380ce 0x1ac1d580ba808b 0x1ac1d58020809b 0xcc3c4804c8043)) (q (w 0x77a019c17d0bba 0x2243bd404d87b6 0x1cc1ab807080cf 0x1ae07b81c706ba) (w 0x1a3a036c1c9019d 0x15c0e983390362 0x4c014806900f6 0xee439784d909b6)))) (q (q (q (w 0x15e28e8089006e 0x304037800d0021 0xd64083856a8023 0x1a600980ab075e) (w 0x68c20a811500f1 0x2062034c10500d2 0x17f40ce832b0596 0x4c1ac83af01f6)) (q (w 0x4c333406f882e 0x19bc019865a80e3 0xcc00b866e8067 0x112404e853c8067) (w 0x4342c283d5036e 0x1340308035064a 0x120421f866301e2 0x4ac00c806900e2))) (q (q (w 0x19b4019866f0ca6 0x86010865a8067 0x12041ee8085036d 0x84329403581e2) (w 0x860388033006a 0x198c018806f0cb5 0x1a82010c66d0042 0xc61eb803b014e)) (q (w 0xc42158151100d 0x44c03083250592 0xc60798481087e 0x15442a6803b0579) (w 0x354006803100aa 0x10fc078832500c2 0xc6240827f0182 0x1e01480070cc5))))) (q (q (q (q (w 0x120400a86530062 0x8601080710066 0x1a82018c3630151 0xa0c07882550592) (w 0xc406586cc8067 0x44c2ad808b0066 0x3c43b3809d0142 0xd8c1ee86e30816)) (q (w 0x86010866c8063 0x137417f84050a61 0x1640a5847d0092 0x14c36c805b0016) (w 0x1de401c850305a2 0x2e010866b0cb6 0xac405b800f05fd 0x10c09b802d044a))) (q (q (w 0x139427380dd08fa 0x1b64040801d03da 0x140c02e82d100a6 0x19ac005808f0072) (w 0x19aa005c65b0042 0x3e32d8021007e 0x101c02d802b043d 0xb4433180f104be)) (q (w 0x843358779031e 0x7600786530cb6 0xc8c17681790a21 0x3c412f8693067a) (w 0x1740c782d10cc6 0x7432d80210cd6 0x19bc007865307ca 0x2e00986670016)))) (q (q (q (w 0x192007c07d0089 0x12c39881a3012a 0x3c42b480d5001a 0xa40ee80830cc6) (w 0x30401e800f0002 0x19b4005800f0ca6 0x1440e980028017 0x21c03a80b104d6)) (q (w 0x2c33780890d5a 0x2c329800100ae 0x224356866e8007 0x2c00180190a02) (w 0x187402f806a801b 0xde4033865b0062 0x19ac333800d0006 0xe009800b0012))) (q (q (w 0xc04487530cc5 0x7c32440038016 0x38c01140038006 0xbfc0e7807f004e) (w 0xd7401286c700ee 0xa4041818901ee 0x70c2c1400b807a 0x3c408980cd0022)) (q (w 0x4c00180050182 0x18c011801a801b 0xc5430e800d0c92 0xc00280170cde) (w 0x57c30e400d8026 0xd14178800b0096 0x4f41e682ff057e 0x192401286c70906)))))) (q (q (q (w 0x2401783b90cd6 0xf4014800d0cda 0xc00280010cce 0x1b400140018026) (w 0x194c00080068017 0x4c00286628003 0xde400040058006 0x121c00a8004800f)) (q (w 0xc000866d0cce 0x5432d80410026 0x43368667090e 0x172a006c0130006) (w 0x62007c00d006e 0xc007865b009e 0x4632486630002 0x60400580470c39))) (q (q (w 0x6428e80090776 0x1c4241813d001e 0x1c0008011001a 0x2433580030026) (w 0x12003c649001a 0x121c00a865b0ac2 0x1c01780710cda 0x30002)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h27 h28 h44 h58 h59 h63 h64 h76 h78 h79 h91 h100 h116 h120 h127 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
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
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753601 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u78 Z2373 78),Z3818⟩,⟨(R Z376 u136 136),(R u27 Z1554 27),Z2649,(R Z376 u136 136)⟩,⟨(R u79 Z813 79),Z1905,(R u121 Z3028 121),(R u79 Z813 79)⟩,⟨(R u85 Z1060 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3519,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2437,Z4019⟩,⟨(R u12 Z474 12),(R Z1658 u128 128),(R (R (R Z2828 u53 53) u56 56) u63 63),(R u12 Z474 12)⟩,⟨Z922,(R u37 Z1959 37),Z3178,Z922⟩,⟨(R u21 Z1130 21),Z2219,Z3604,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1461 21),(R (R (R Z2511 u17 17) u33 33) u53 53),Z4071⟩,⟨(R u27 (R u12 Z522 12) 27),Z1782,(R u57 Z2925 57),(R u27 (R u12 Z522 12) 27)⟩,⟨(R u27 Z954 27),(R (R Z2034 u36 36) u56 56),Z3322,(R u27 Z954 27)⟩,⟨Z1190,(R u37 Z2278 37),Z3651,Z1190⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z1527,(R Z2589 u116 116),Z4139⟩,⟨(R u79 (R u78 Z648 78) 79),(R u100 Z1853 100),(R u121 Z2941 121),(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2064,Z3413,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u120 Z1223 120),Z2346,Z3746,(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1325,Z2383,Z3825⟩,⟨Z404,(R u79 Z1587 79),Z2753,Z404⟩,⟨Z883,(R u37 Z1910 37),(R (R Z3099 u116 116) u128 128),Z883⟩,⟨(R u21 Z1078 21),Z2165,Z3525,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1431,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4031⟩,⟨(R u78 Z491 78),(R (R Z1734 u33 33) u36 36),(R u120 Z2842 120),(R u78 Z491 78)⟩,⟨Z926,(R u37 Z1972 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z926⟩,⟨(R u21 Z1140 21),Z2250,Z3611,(R u21 Z1140 21)⟩⟩,⟨⟨Z139,Z1500,Z2548,(R (R Z4078 u63 63) u127 127)⟩,⟨(R u79 Z556 79),(R (R Z1789 u33 33) u36 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u79 Z556 79)⟩,⟨Z969,(R u120 Z2045 120),Z3328,Z969⟩,⟨Z1199,(R u37 Z2287 37),Z3666,Z1199⟩⟩,⟨⟨(R u78 Z288 78),Z1533,(R Z2593 u116 116),Z4152⟩,⟨(R u78 Z723 78),(R (R u100 Z1865 100) u116 116),(R u121 Z2945 121),(R u78 Z723 78)⟩,⟨Z1026,(R u57 Z2076 57),Z3443,Z1026⟩,⟨(R u120 Z1227 120),Z2358,Z3752,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1336,Z2409,Z3870⟩,⟨(R u1 Z421 1),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2777 u53 53) u56 56),(R u1 Z421 1)⟩,⟨Z898,(R u101 Z1933 101),(R (R Z3104 u116 116) u128 128),Z898⟩,⟨(R u21 Z1085 21),Z2169,Z3548,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1441 u76 76) u91 91),(R Z2482 u128 128),Z4041⟩,⟨(R u78 Z503 78),(R u100 Z1751 100),(R (R u120 (R Z2906 u116 116) 120) u128 128),(R u78 Z503 78)⟩,⟨(R Z931 u81 81),(R u101 Z1987 101),(R Z3207 u128 128),(R Z931 u81 81)⟩,⟨(R u85 Z1157 85),Z2255,Z3633,(R u85 Z1157 85)⟩⟩,⟨⟨(R u12 Z155 12),Z1511,Z2560,Z4122⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u100 Z1799 100),(R u121 Z2933 121),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨Z990,(R u100 Z2050 100),Z3359,Z990⟩,⟨Z1213,Z2325,Z3691,Z1213⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u78 Z1540 78),(R (R Z2615 u59 59) u179 179),(R (R Z326 u5 5) u15 15)⟩,⟨(R u12 Z796 12),(R (R u100 Z1869 100) u116 116),(R u121 Z2976 121),(R u12 Z796 12)⟩,⟨(R Z1038 u116 116),(R u121 Z2096 121),Z3488,(R Z1038 u116 116)⟩,⟨(R u57 Z1242 57),(R u78 Z2365 78),Z3757,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1340,(R u79 Z2417 79),Z3909⟩,⟨Z459,(R Z1654 u128 128),(R u120 Z2794 120),Z459⟩,⟨(R Z904 u17 17),(R u101 Z1939 101),(R u121 Z3137 121),(R Z904 u17 17)⟩,⟨(R u85 Z1107 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3599,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1449 21),(R Z2486 u128 128),(R (R Z4049 u63 63) u127 127)⟩,⟨(R u27 (R u12 Z515 12) 27),Z1755,(R (R u120 (R Z2910 u116 116) 120) u128 128),(R u27 (R u12 Z515 12) 27)⟩,⟨(R u27 Z941 27),(R u101 Z1998 101),Z3317,(R u27 Z941 27)⟩,⟨(R u85 Z1170 85),(R u100 Z2263 100),Z3641,(R u85 Z1170 85)⟩⟩,⟨⟨(R u100 Z177 100),(R Z1521 u14 14),(R (R Z2566 u58 58) u178 178),Z4126⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1809,(R u121 Z2937 121),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z1001,(R u120 (R u100 Z2054 100) 120),Z3380,Z1001⟩,⟨(R u120 Z1218 120),Z2335,Z3697,(R u120 Z1218 120)⟩⟩,⟨⟨(R u79 Z335 79),Z1544,(R Z2642 u116 116),(R u79 Z335 79)⟩,⟨(R u79 (R u78 Z806 78) 79),(R u37 Z1879 37),(R u121 Z2980 121),(R u79 (R u78 Z806 78) 79)⟩,⟨(R u21 Z1044 21),Z2117,Z3500,(R u21 Z1044 21)⟩,⟨(R u121 Z1268 121),Z2369,Z3813,(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u78 Z2374 78),Z3820⟩,⟨Z400,(R u27 Z1558 27),Z2651,Z400⟩,⟨(R u78 Z817 78),(R u37 Z1906 37),(R u121 Z3039 121),(R u78 Z817 78)⟩,⟨(R u85 Z1066 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3521,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2439,Z4024⟩,⟨(R u12 Z475 12),Z1712,(R (R (R Z2830 u53 53) u56 56) u63 63),(R u12 Z475 12)⟩,⟨Z923,(R u37 Z1960 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z923⟩,⟨(R u21 Z1131 21),Z2220,Z3608,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1470 u157 157),(R u121 Z2516 121),Z4072⟩,⟨(R u27 Z528 27),Z1785,(R u57 Z2926 57),(R u27 Z528 27)⟩,⟨(R u27 Z956 27),(R u100 Z2042 100),Z3323,(R u27 Z956 27)⟩,⟨Z1193,(R u37 Z2281 37),Z3661,Z1193⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u78 Z1529 78),(R Z2590 u116 116),(R (R Z4140 u63 63) u127 127)⟩,⟨(R u78 Z717 78),(R u100 Z1855 100),(R u121 Z2942 121),(R u78 Z717 78)⟩,⟨Z1016,(R u57 Z2067 57),Z3415,Z1016⟩,⟨(R u120 Z1224 120),(R Z2351 u14 14),Z3747,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1328,Z2387,Z3854⟩,⟨Z405,Z1606,Z2770,Z405⟩,⟨Z894,(R u37 Z1911 37),(R (R Z3100 u116 116) u128 128),Z894⟩,⟨(R u21 Z1080 21),Z2166,Z3545,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1433,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4032⟩,⟨(R u78 Z492 78),(R (R Z1735 u33 33) u36 36),(R (R Z2858 u117 117) u127 127),(R u78 Z492 78)⟩,⟨Z927,(R u37 Z1973 37),Z3204,Z927⟩,⟨(R u21 Z1142 21),(R u100 Z2251 100),Z3612,(R u21 Z1142 21)⟩⟩,⟨⟨Z141,Z1501,Z2551,Z4115⟩,⟨(R u12 Z566 12),(R u100 Z1796 100),(R u121 Z2930 121),(R u12 Z566 12)⟩,⟨Z972,Z2046,Z3351,Z972⟩,⟨(R Z1204 u56 56),(R u37 Z2290 37),Z3668,(R Z1204 u56 56)⟩⟩,⟨⟨(R u78 Z290 78),(R u78 Z1536 78),Z2594,(R (R Z4153 u63 63) u127 127)⟩,⟨Z777,(R u100 Z1866 100),(R u121 Z2973 121),Z777⟩,⟨Z1027,(R u57 Z2080 57),Z3446,Z1027⟩,⟨(R u120 Z1228 120),(R u78 Z2359 78),Z3753,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1337,(R u79 Z2412 79),Z3903⟩,⟨(R Z429 u137 137),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2790 120),(R Z429 u137 137)⟩,⟨Z899,(R u101 Z1936 101),(R u57 Z3111 57),Z899⟩,⟨(R u85 Z1103 85),Z2170,Z3550,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1443 u76 76) u91 91),Z2483,Z4042⟩,⟨(R u78 Z504 78),(R u100 Z1752 100),(R (R u120 (R Z2907 u116 116) 120) u128 128),(R u78 Z504 78)⟩,⟨(R Z932 u81 81),(R u101 Z1995 101),(R Z3208 u128 128),(R Z932 u81 81)⟩,⟨(R u85 Z1159 85),(R u100 Z2257 100),Z3635,(R u85 Z1159 85)⟩⟩,⟨⟨(R u12 Z158 12),Z1513,(R (R Z2562 u58 58) u178 178),(R (R Z4123 u63 63) u127 127)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u100 Z1800 100),(R u121 Z2934 121),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z992,(R u120 Z2051 120),Z3373,Z992⟩,⟨(R u120 Z1215 120),Z2329,Z3692,(R u120 Z1215 120)⟩⟩,⟨⟨(R u79 Z331 79),Z1541,(R (R Z2616 u59 59) u179 179),(R u79 Z331 79)⟩,⟨Z797,(R (R u100 Z1870 100) u116 116),(R u121 Z2977 121),Z797⟩,⟨(R Z1039 u116 116),(R u121 Z2100 121),Z3491,(R Z1039 u116 116)⟩,⟨(R u57 Z1245 57),Z2366,Z3774,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u27 Z1353 27),(R u79 Z2421 79),Z3916⟩,⟨(R u12 Z462 12),(R Z1655 u128 128),Z2796,(R u12 Z462 12)⟩,⟨(R Z906 u17 17),(R u101 Z1940 101),(R u121 Z3138 121),(R Z906 u17 17)⟩,⟨(R u85 Z1108 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3601,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1452 21),(R Z2487 u128 128),Z4068⟩,⟨(R u12 Z516 12),Z1758,(R (R u120 (R Z2911 u116 116) 120) u128 128),(R u12 Z516 12)⟩,⟨(R u27 Z944 27),Z2009,Z3318,(R u27 Z944 27)⟩,⟨Z1182,(R u100 Z2266 100),Z3644,Z1182⟩⟩,⟨⟨(R u100 Z180 100),(R Z1524 u14 14),(R (R Z2567 u58 58) u178 178),(R (R Z4132 u63 63) u127 127)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1811,(R u121 Z2938 121),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z2055 100),Z3382,(R (R Z1011 u28 28) u148 148)⟩,⟨Z1219,Z2340,Z3699,Z1219⟩⟩,⟨⟨(R u79 Z344 79),(R u78 Z1545 78),(R Z2643 u116 116),(R u79 Z344 79)⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2981 121),(R u79 (R u78 Z807 78) 79)⟩,⟨(R u21 Z1046 21),Z2126,Z3501,(R u21 Z1046 21)⟩,⟨(R u121 Z1271 121),(R u78 Z2370 78),Z3814,(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u78 Z2375 78),Z3821⟩,⟨Z401,(R (R Z1577 u15 15) u63 63),Z2656,Z401⟩,⟨(R u78 Z818 78),(R u37 Z1907 37),Z3052,(R u78 Z818 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3522,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2444,Z4025⟩,⟨Z479,Z1729,(R u120 Z2838 120),Z479⟩,⟨Z924,(R u37 Z1961 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z924⟩,⟨(R u21 Z1132 21),Z2221,Z3609,(R u21 Z1132 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1475 85),Z2541,Z4076⟩,⟨(R u27 Z532 27),(R (R Z1787 u33 33) u36 36),(R u57 Z2927 57),(R u27 Z532 27)⟩,⟨(R Z959 u17 17),(R u120 (R u100 Z2043 100) 120),Z3325,(R Z959 u17 17)⟩,⟨Z1194,(R u37 Z2284 37),Z3663,Z1194⟩⟩,⟨⟨(R u78 Z284 78),Z1530,(R Z2591 u116 116),Z4146⟩,⟨(R u78 Z718 78),(R u100 Z1857 100),(R u121 Z2943 121),(R u78 Z718 78)⟩,⟨Z1018,(R u57 Z2070 57),Z3417,Z1018⟩,⟨Z1225,(R Z2354 u14 14),Z3749,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1331,(R (R Z2406 u15 15) u63 63),Z3866⟩,⟨(R u1 Z408 1),Z1609,Z2771,(R u1 Z408 1)⟩,⟨Z896,(R u37 Z1913 37),(R Z3102 u116 116),Z896⟩,⟨(R u21 Z1081 21),Z2167,Z3546,(R u21 Z1081 21)⟩⟩,⟨⟨Z87,Z1435,(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z4033 u63 63) u127 127)⟩,⟨Z495,(R u100 Z1749 100),(R u120 Z2888 120),Z495⟩,⟨Z929,(R Z1983 u167 167),(R Z3205 u128 128),Z929⟩,⟨(R u21 Z1144 21),Z2252,Z3613,(R u21 Z1144 21)⟩⟩,⟨⟨(R u12 Z146 12),Z1504,Z2553,Z4117⟩,⟨(R u12 Z570 12),(R u100 Z1797 100),(R u121 Z2931 121),(R u12 Z570 12)⟩,⟨(R (R Z983 u81 81) u91 91),(R u120 Z2047 120),Z3353,(R (R Z983 u81 81) u91 91)⟩,⟨(R Z1205 u56 56),(R u37 Z2291 37),Z3670,(R Z1205 u56 56)⟩⟩,⟨⟨(R Z296 u69 69),(R u78 Z1538 78),Z2604,(R (R Z4166 u63 63) u127 127)⟩,⟨(R u12 Z794 12),(R (R u100 Z1867 100) u116 116),(R u121 Z2974 121),(R u12 Z794 12)⟩,⟨Z1029,(R Z2086 u33 33),Z3449,Z1029⟩,⟨Z1235,Z2361,Z3755,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1338,Z2413,Z3907⟩,⟨(R u65 Z434 65),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2791 120),(R u65 Z434 65)⟩,⟨Z901,(R u101 Z1937 101),(R u57 Z3112 57),Z901⟩,⟨(R u85 Z1104 85),Z2188,Z3551,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1444 u76 76) u91 91),(R Z2484 u128 128),Z4043⟩,⟨Z505,(R u100 Z1753 100),(R u120 (R Z2908 u116 116) 120),Z505⟩,⟨(R Z933 u81 81),(R u101 Z1996 101),Z3209,(R Z933 u81 81)⟩,⟨(R u85 Z1166 85),(R u100 Z2260 100),Z3637,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z164 u36 36),Z1515,(R (R Z2563 u58 58) u178 178),Z4124⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u100 Z1801 100),(R u121 Z2935 121),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨Z993,Z2052,Z3375,Z993⟩,⟨Z1216,Z2330,Z3694,Z1216⟩⟩,⟨⟨Z332,(R u78 Z1542 78),(R (R Z2618 u59 59) u179 179),Z332⟩,⟨(R (R Z801 u14 14) u15 15),(R u37 Z1873 37),(R u121 Z2978 121),(R (R Z801 u14 14) u15 15)⟩,⟨(R Z1040 u116 116),(R u121 Z2102 121),Z3495,(R Z1040 u116 116)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2367,Z3810,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u27 Z1355 27),(R u79 Z2426 79),(R (R Z3917 u63 63) u127 127)⟩,⟨(R u12 Z463 12),(R Z1656 u128 128),Z2797,(R u12 Z463 12)⟩,⟨(R Z908 u17 17),Z1957,Z3158,(R Z908 u17 17)⟩,⟨(R u85 Z1109 85),Z2217,Z3602,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1456 21),Z2488,Z4069⟩,⟨(R u27 (R u12 Z520 12) 27),(R Z1763 u97 97),(R u57 Z2923 57),(R u27 (R u12 Z520 12) 27)⟩,⟨(R u27 Z945 27),Z2011,Z3319,(R u27 Z945 27)⟩,⟨Z1187,(R Z2272 u76 76),Z3645,Z1187⟩⟩,⟨⟨(R u100 Z183 100),(R Z1525 u14 14),Z2586,Z4133⟩,⟨(R u79 (R u78 Z645 78) 79),(R Z1817 u97 97),(R u121 Z2939 121),(R u79 (R u78 Z645 78) 79)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u120 (R u100 Z2056 100) 120),Z3385,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u120 Z1221 120),Z2341,Z3706,(R u120 Z1221 120)⟩⟩,⟨⟨(R Z374 u136 136),(R u78 Z1546 78),(R Z2644 u116 116),(R Z374 u136 136)⟩,⟨(R u79 Z811 79),(R u101 Z1895 101),(R u121 Z2982 121),(R u79 Z811 79)⟩,⟨(R u21 Z1050 21),Z2135,Z3505,(R u21 Z1050 21)⟩,⟨(R u121 Z1280 121),(R u78 Z2371 78),Z3816,(R u121 Z1280 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2382,Z3823⟩,⟨Z403,(R u79 Z1582 79),Z2662,Z403⟩,⟨(R u78 Z819 78),(R u37 Z1908 37),Z3088,(R u78 Z819 78)⟩,⟨(R u21 Z1077 21),Z2164,Z3524,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2450,Z4026⟩,⟨(R Z484 u14 14),Z1732,(R u120 Z2839 120),(R Z484 u14 14)⟩,⟨Z925,(R u37 Z1969 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z925⟩,⟨(R u21 Z1133 21),Z2222,Z3610,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1496,Z2547,Z4077⟩,⟨(R u79 Z551 79),(R (R Z1788 u33 33) u36 36),(R u57 Z2928 57),(R u79 Z551 79)⟩,⟨Z968,(R u100 Z2044 100),Z3327,Z968⟩,⟨Z1196,(R u37 Z2285 37),Z3665,Z1196⟩⟩,⟨⟨(R u78 Z287 78),(R u78 Z1532 78),Z2592,(R (R Z4147 u63 63) u127 127)⟩,⟨(R u78 Z720 78),(R u100 Z1862 100),(R u121 Z2944 121),(R u78 Z720 78)⟩,⟨Z1020,(R u57 Z2074 57),Z3418,Z1020⟩,⟨(R u120 Z1226 120),Z2356,Z3750,(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1335,(R (R Z2408 u15 15) u63 63),Z3868⟩,⟨(R u1 Z414 1),Z1614,(R (R Z2776 u53 53) u56 56),(R u1 Z414 1)⟩,⟨Z897,(R u101 Z1932 101),(R (R Z3103 u116 116) u128 128),Z897⟩,⟨(R u21 Z1083 21),Z2168,Z3547,(R u21 Z1083 21)⟩⟩,⟨⟨Z88,Z1438,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4035⟩,⟨(R u78 Z502 78),(R u100 Z1750 100),(R u120 Z2901 120),(R u78 Z502 78)⟩,⟨(R Z930 u81 81),(R u101 Z1986 101),(R Z3206 u128 128),(R Z930 u81 81)⟩,⟨(R u85 Z1156 85),(R u100 Z2254 100),Z3632,(R u85 Z1156 85)⟩⟩,⟨⟨(R u12 Z149 12),Z1507,Z2557,Z4121⟩,⟨(R u12 Z576 12),(R u100 Z1798 100),(R u121 Z2932 121),(R u12 Z576 12)⟩,⟨Z989,(R u120 (R u100 Z2049 100) 120),Z3355,Z989⟩,⟨(R Z1206 u56 56),(R u101 Z2304 101),Z3690,(R Z1206 u56 56)⟩⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z1539,Z2610,(R (R Z4167 u63 63) u127 127)⟩,⟨(R u12 Z795 12),(R (R u100 Z1868 100) u116 116),(R u121 Z2975 121),(R u12 Z795 12)⟩,⟨(R Z1037 u116 116),(R u121 Z2093 121),Z3475,(R Z1037 u116 116)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u78 Z2362 78),Z3756,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1339,(R u79 Z2415 79),Z3908⟩,⟨Z455,Z1653,(R u120 Z2793 120),Z455⟩,⟨Z903,(R u101 Z1938 101),(R (R Z3129 u53 53) u63 63),Z903⟩,⟨(R u85 Z1106 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3598,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z100 1),(R (R Z1445 u76 76) u91 91),(R Z2485 u128 128),Z4048⟩,⟨Z512,(R u100 Z1754 100),(R (R u120 Z2909 120) u128 128),Z512⟩,⟨Z936,(R u101 Z1997 101),(R Z3210 u128 128),Z936⟩,⟨(R u85 Z1168 85),Z2261,Z3639,(R u85 Z1168 85)⟩⟩,⟨⟨(R u100 Z174 100),Z1518,(R (R Z2565 u58 58) u178 178),Z4125⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1808,(R u121 Z2936 121),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z995,(R u120 Z2053 120),Z3376,Z995⟩,⟨(R u120 Z1217 120),Z2332,Z3696,(R u120 Z1217 120)⟩⟩,⟨⟨(R u79 Z334 79),(R u78 Z1543 78),(R Z2641 u116 116),(R u79 Z334 79)⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 Z1875 37),(R u121 Z2979 121),(R u79 (R u78 Z805 78) 79)⟩,⟨(R Z1041 u116 116),(R u121 Z2106 121),Z3496,(R Z1041 u116 116)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u78 Z2368 78),Z3811,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u27 Z1358 27),Z2435,Z4017⟩,⟨(R u12 Z473 12),(R Z1657 u128 128),(R Z2804 u117 117),(R u12 Z473 12)⟩,⟨Z920,Z1958,Z3166,Z920⟩,⟨(R u85 Z1111 85),Z2218,Z3603,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1458 21),(R u57 Z2490 57),Z4070⟩,⟨(R u12 Z521 12),Z1765,(R u57 Z2924 57),(R u12 Z521 12)⟩,⟨Z946,Z2026,Z3321,Z946⟩,⟨Z1188,Z2276,Z3649,Z1188⟩⟩,⟨⟨(R u100 Z186 100),(R Z1526 u14 14),(R Z2588 u116 116),Z4138⟩,⟨(R u79 (R u78 Z647 78) 79),(R u100 Z1845 100),(R u121 Z2940 121),(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u120 Z2057 120),Z3412,(R (R Z1014 u28 28) u148 148)⟩,⟨Z1222,Z2343,Z3742,Z1222⟩⟩,⟨⟨(R Z375 u136 136),Z1553,(R Z2645 u116 116),(R Z375 u136 136)⟩,⟨(R u79 Z812 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3027 121),(R u79 Z812 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3517,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1288,Z2372,Z3817,Z1288⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
