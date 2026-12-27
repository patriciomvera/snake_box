import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s2752305 : Store4 := (node (node (node (node (node (lf 286727) (lf 16040468655) (lf 130307766132901) (lf 16912449571)) (node (lf 86321394720901) (lf 483381) (lf 901228) (lf 15772467302)) (node (lf 47830836371475) (lf 12175328519692063703106) (lf 1153061709118423230) (lf 47830836371475)) (node (lf 125905692565637) (lf 5839044630) (lf 10939990040) (lf 125905692565637))) (node (node (lf 2483200005) (lf 97318390276241) (lf 127008828350631) (lf 12080144436)) (node (lf 14161191059) (lf 17114325179) (lf 1859763) (lf 14161191059)) (node (lf 1677885448) (lf 14832738501) (lf 3293449) (lf 1677885448)) (node (lf 127004935774343) (lf 119311441764505) (lf 92369446043676) (lf 127004935774343))) (node (node (lf 2617434119) (lf 101167217918116) (lf 1007723) (lf 15436636262)) (node (lf 46732801155093) (lf 6778626117) (lf 16980599003) (lf 46732801155093)) (node (lf 88521223348365) (lf 14966972559) (lf 3293511) (lf 88521223348365)) (node (lf 8560118009301034123428) (lf 6241820749) (lf 12080021534) (lf 8560118009301034123428))) (node (node (lf 22541666164741) (lf 104465551376534) (lf 1067481769849749676) (lf 138552693194836)) (node (lf 117108525703317) (lf 5839052807) (lf 2089087) (lf 117108525703317)) (node (lf 1368227) (lf 51132995510293) (lf 3252619) (lf 1368227)) (node (lf 401453) (lf 140202699612375) (lf 1335363) (lf 401453)))) (node (node (node (lf 1204357) (lf 16040583343) (lf 1062977070778040484) (lf 98967321215016)) (node (lf 1171471) (lf 434205) (lf 884784) (lf 2031723)) (node (lf 118207768879251) (lf 1925325) (lf 17249059068) (lf 118207768879251)) (node (lf 8412490009117514285188) (lf 122610110881991) (lf 116558433779736) (lf 8412490009117514285188))) (node (node (lf 13221568645) (lf 3557187603) (lf 1044962122311188646) (lf 125356405981236)) (node (lf 7748434236364146507923) (lf 507952) (lf 141303956185273) (lf 7748434236364146507923)) (node (lf 88520954912905) (lf 15906480269) (lf 3211543) (lf 88520954912905)) (node (lf 8486285992611741450374) (lf 119311374647448) (lf 116558702215196) (lf 8486285992611741450374))) (node (node (lf 11208302727) (lf 101167217803412) (lf 2056427) (lf 2031683)) (node (lf 46732801122309) (lf 55531042086981) (lf 9372081034554964132026) (lf 46732801122309)) (node (lf 990879889489035404) (lf 5839167571) (lf 3293515) (lf 990879889489035404)) (node (lf 8560118009301034107016) (lf 8389369885) (lf 15301640222) (lf 8560118009301034107016))) (node (node (lf 2751602697) (lf 12416524441) (lf 7449927759) (lf 14362173526)) (node (lf 99516339626117) (lf 127007486173319) (lf 8523825214) (lf 99516339626117)) (node (lf 55528894308389) (lf 50583239688212) (lf 9663963152) (lf 55528894308389)) (node (lf 11879686309) (lf 1859683) (lf 14362001443) (lf 11879686309)))) (node (node (node (lf 1335431) (lf 3288719377) (lf 1892455) (lf 117659019165736)) (node (lf 1187857) (lf 1024029) (lf 811091) (lf 17046683755)) (node (lf 14429642899) (lf 1794243) (lf 3187075) (lf 14429642899)) (node (lf 56628003282983) (lf 118211661586583) (lf 10201423896) (lf 56628003282983))) (node (node (lf 13221666949) (lf 1532083) (lf 128108608659625) (lf 16644472884)) (node (lf 46730922074131) (lf 680003) (lf 140754200232120) (lf 46730922074131)) (node (lf 7969714099905612644488) (lf 7449731087) (lf 3227943) (lf 7969714099905612644488)) (node (lf 22542538801160) (lf 549489738181656602) (lf 10469859356) (lf 22542538801160))) (node (node (lf 13355901063) (lf 12819308711) (lf 7315693613) (lf 17046683715)) (node (lf 86321931657363) (lf 125908377182341) (lf 141304224768237) (lf 86321931657363)) (node (lf 10805805200) (lf 5839151123) (lf 3342685) (lf 10805805200)) (node (lf 1925293) (lf 121510733455517) (lf 16912449566) (lf 1925293))) (node (node (lf 92918464454791) (lf 136901614280873) (lf 69826438291535) (lf 139652339056726)) (node (lf 6641530511650192507012) (lf 4765294601) (lf 141304358985919) (lf 6641530511650192507012)) (node (lf 88255274414894044026257412) (lf 990910679573217428) (lf 117657408552976) (lf 88255274414894044026257412)) (node (lf 15906218125) (lf 1876069) (lf 15435874339) (lf 15906218125)))) (node (node (node (lf 873787397950718084) (lf 3288670225) (lf 60480052314150) (lf 15771959336)) (node (lf 7674638256168252833928) (lf 8523341883) (lf 2056419) (lf 139654889193596)) (node (lf 13745439023113) (lf 6241755205) (lf 3260675) (lf 13745439023113)) (node (lf 11745435815) (lf 972895731106496662) (lf 139648178307096) (lf 11745435815))) (node (node (lf 1543577607) (lf 3557072917) (lf 128108541542568) (lf 14228676692)) (node (lf 29139004497941) (lf 1728707) (lf 8389615707) (lf 29139004497941)) (node (lf 7969822190145161560200) (lf 14027448463) (lf 3244331) (lf 7969822190145161560200)) (node (lf 128104447402149) (lf 1810525) (lf 139648446742556) (lf 128104447402149))) (node (node (lf 22541666164743) (lf 104465954128038) (lf 139104127590605) (lf 126458065109076)) (node (lf 117108525670547) (lf 1630279) (lf 140754468946156) (lf 117108525670547)) (node (lf 319523) (lf 14698602707) (lf 3342701) (lf 319523)) (node (lf 1532067) (lf 139103053717661) (lf 12080021539) (lf 1532067))) (node (node (lf 92919001325701) (lf 16845889723) (lf 140203773452463) (lf 16644866148)) (node (lf 47830433718291) (lf 573448) (lf 140204578824415) (lf 47830433718291)) (node (lf 99517145063557) (lf 1761367) (lf 139647641436176) (lf 99517145063557)) (node (lf 7449468967) (lf 55531914428452) (lf 1335403) (lf 7449468967))))) (node (node (node (node (lf 286739) (lf 12819226791) (lf 128108474179749) (lf 16912769148)) (node (lf 95118293082253) (lf 483357) (lf 7382859824) (lf 16644882534)) (node (lf 47830836371463) (lf 1695949) (lf 1153061708313116862) (lf 47830836371463)) (node (lf 125906229436549) (lf 122610110882003) (lf 92369177608216) (lf 125906229436549))) (node (node (lf 4630683653) (lf 97318457409704) (lf 131407143297191) (lf 13087703092)) (node (lf 12013723795) (lf 17114325167) (lf 1728691) (lf 12013723795)) (node (lf 119307280507029) (lf 15906480325) (lf 3293455) (lf 119307280507029)) (node (lf 11745419399) (lf 136903762043033) (lf 98966515908636) (lf 11745419399))) (node (node (lf 4764917767) (lf 101167217918100) (lf 1941739) (lf 1925187)) (node (lf 29139004465157) (lf 6778691653) (lf 16980598971) (lf 29139004465157)) (node (lf 121506840682637) (lf 16040714383) (lf 3195211) (lf 121506840682637)) (node (lf 8560081976655523119240) (lf 8389369941) (lf 1597470) (lf 8560081976655523119240))) (node (node (lf 1677795333) (lf 12416622761) (lf 1135037413930401964) (lf 139652204838996)) (node (lf 99516071190661) (lf 6912794631) (lf 69827243663423) (lf 99516071190661)) (node (lf 1466531) (lf 50583239802948) (lf 3187075) (lf 1466531)) (node (lf 7315267629) (lf 140202699579599) (lf 1597603) (lf 7315267629)))) (node (node (node (lf 1335429) (lf 16040452239) (lf 1044961022799544484) (lf 11274838056)) (node (lf 9961593105863934074886) (lf 1024053) (lf 1007715) (lf 2031851)) (node (lf 10268893319) (lf 1695939) (lf 17249059064) (lf 10268893319)) (node (lf 8412526037914533249156) (lf 122610110881943) (lf 117657945423896) (lf 8412526037914533249156))) (node (node (lf 11074117765) (lf 1482931) (lf 1071984270166769830) (lf 126455917625396)) (node (lf 1220629) (lf 1597507) (lf 141303956054201) (lf 1220629)) (node (lf 119307817394313) (lf 1695823) (lf 3227941) (lf 119307817394313)) (node (lf 1384489) (lf 136354006220952) (lf 117658213859356) (lf 1384489))) (node (node (lf 13355786375) (lf 12819308723) (lf 1941613) (lf 2031811)) (node (lf 83417800140907063963435012) (lf 125908377247941) (lf 2072701) (lf 83417800140907063963435012)) (node (lf 34086941048854) (lf 6107603027) (lf 3342667) (lf 34086941048854)) (node (lf 10994736881380318609442) (lf 68725718556701) (lf 15435874334) (lf 10994736881380318609442))) (node (node (lf 2751668233) (lf 16711622825) (lf 7449927727) (lf 15772336214)) (node (lf 117108525670533) (lf 127008023044231) (lf 8523726910) (lf 117108525670533)) (node (lf 55528088969221) (lf 117112149942421) (lf 92368640737296) (lf 55528088969221)) (node (lf 15906250925) (lf 6913040483) (lf 14362632278) (lf 15906250925)))) (node (node (node (lf 1597575) (lf 401455) (lf 60480052543558) (lf 125355600674856)) (node (lf 6493974569610265067656) (lf 8389042205) (lf 811059) (lf 17047576702)) (node (lf 14429642887) (lf 1925339) (lf 3195139) (lf 14429642887)) (node (lf 56627600613383) (lf 122609976533143) (lf 15771828248) (lf 56627600613383))) (node (node (lf 13221798021) (lf 1466515) (lf 136904835915945) (lf 138550545711156)) (node (lf 29139004465171) (lf 811075) (lf 136904768684216) (lf 29139004465171)) (node (lf 7969822190145161576596) (lf 60478441701390) (lf 3309863) (lf 7969822190145161576596)) (node (lf 26391030841352) (lf 14967087323) (lf 15771861020) (lf 26391030841352))) (node (node (lf 13356032135) (lf 12819308695) (lf 8389501005) (lf 17047249022)) (node (lf 99516071190675) (lf 1026937276964839618) (lf 141304224768221) (lf 99516071190675)) (node (lf 10805772432) (lf 14430150867) (lf 3318163) (lf 10805772432)) (node (lf 1433763) (lf 139103053766813) (lf 17046683678) (lf 1433763))) (node (node (lf 92919001325703) (lf 136901614280857) (lf 69826438291503) (lf 126459138850916)) (node (lf 7822122132367603810436) (lf 573508) (lf 141304358887647) (lf 7822122132367603810436)) (node (lf 99517413531813) (lf 972894631594852500) (lf 15771762704) (lf 99517413531813)) (node (lf 3288719399) (lf 59930162274341) (lf 15436374118) (lf 3288719399)))) (node (node (node (lf 1089541) (lf 401449) (lf 128108608643271) (lf 16644374568)) (node (lf 1543675923) (lf 4228243487) (lf 2056403) (lf 1543675923)) (node (lf 13745371906056) (lf 7315497029) (lf 3293443) (lf 13745371906056)) (node (lf 127005338443943) (lf 999917878962077846) (lf 10469228572) (lf 127005338443943))) (node (node (lf 2617319431) (lf 29140413874196) (lf 1925227) (lf 14362894422)) (node (lf 46731190542357) (lf 1859779) (lf 8523833435) (lf 46731190542357)) (node (lf 50029725442067) (lf 14966972615) (lf 3309867) (lf 50029725442067)) (node (lf 128104447402121) (lf 6241869909) (lf 286750) (lf 128104447402121))) (node (node (lf 1677795335) (lf 104465954128022) (lf 139104127590573) (lf 14227955796)) (node (lf 117110136283283) (lf 5839118407) (lf 140754468946140) (lf 117110136283283)) (node (lf 417827) (lf 14430134419) (lf 3285391) (lf 417827)) (node (lf 1925307) (lf 139103053652125) (lf 12080930868) (lf 1925307))) (node (node (lf 92919001391241) (lf 12550824091) (lf 131407143362735) (lf 138553766936676)) (node (lf 17044108140551) (lf 557064) (lf 140204578824383) (lf 17044108140551)) (node (lf 125906229469349) (lf 5839142982) (lf 85772107743256) (lf 125906229469349)) (node (lf 7449600047) (lf 486444291670442020) (lf 1925283) (lf 7449600047))))) (node (node (node (node (lf 9518817198302440767492) (lf 11745419407) (lf 130307497435301) (lf 17046683683)) (node (lf 112710479126669) (lf 1024059) (lf 7382859824) (lf 138553901154406)) (node (lf 10256524826167014998022) (lf 1679555) (lf 1148555359906676926) (lf 10256524826167014998022)) (node (lf 6641602578041397330052) (lf 119311441748167) (lf 98966247473176) (lf 6641602578041397330052))) (node (node (lf 10000343173) (lf 97318457409680) (lf 1071984270166999238) (lf 116560312827956)) (node (lf 14161207443) (lf 139650796044462) (lf 137454121795762) (lf 14161207443)) (node (lf 88520954929289) (lf 13758931085) (lf 3178773) (lf 88520954929289)) (node (lf 15503581351) (lf 136903762026649) (lf 10469531676) (lf 15503581351))) (node (node (lf 4765048839) (lf 828761849185206420) (lf 1958123) (lf 1597547)) (node (lf 46731190509573) (lf 5704818693) (lf 17114816731) (lf 46731190509573)) (node (lf 990879889489084556) (lf 14027440332) (lf 3244363) (lf 990879889489084556)) (node (lf 8560118005452542083208) (lf 6241820701) (lf 14227767326) (lf 8560118005452542083208))) (node (node (lf 2751537157) (lf 12416622745) (lf 1957999) (lf 125358687682646)) (node (lf 117108257235077) (lf 98531217821735768159698950) (lf 8523825262) (lf 117108257235077)) (node (lf 1859747) (lf 50583239802900) (lf 3219847) (lf 1859747)) (node (lf 368677) (lf 122610177982670) (lf 14227767331) (lf 368677)))) (node (node (node (lf 1597573) (lf 1450033) (lf 1062975421309026468) (lf 13087604776)) (node (lf 113809185431687) (lf 368669) (lf 1007699) (lf 16912449643)) (node (lf 118207768879239) (lf 1794255) (lf 17249042680) (lf 118207768879239)) (node (lf 8412526040113556504708) (lf 119311441649815) (lf 125354526933016) (lf 8412526040113556504708))) (node (node (lf 13221601413) (lf 12550840499) (lf 1071983720075411622) (lf 12080472116)) (node (lf 15944596496403) (lf 565315) (lf 140754200363224) (lf 15944596496403)) (node (lf 119309428072601) (lf 7449731143) (lf 3309861) (lf 119309428072601)) (node (lf 216195324652584968) (lf 1794139) (lf 125354795368476) (lf 216195324652584968))) (node (node (lf 13355835527) (lf 12416606375) (lf 8389501029) (lf 16912449603)) (node (lf 83418980732527781374738436) (lf 117111747289221) (lf 8389501021) (lf 83418980732527781374738436)) (node (lf 34086941048846) (lf 5704933395) (lf 3277149) (lf 34086941048846)) (node (lf 1433773) (lf 105181121517887267174711324) (lf 1925150) (lf 1433773))) (node (node (lf 79790579942186610048679940) (lf 16711622809) (lf 8523735119) (lf 16644751446)) (node (lf 117110136348821) (lf 963883583311200390) (lf 141304358985967) (lf 117110136348821)) (node (lf 88253503491431971867082756) (lf 121510599237781) (lf 98965710602256) (lf 88253503491431971867082756)) (node (lf 11611185293) (lf 15504023779) (lf 15301640227) (lf 11611185293)))) (node (node (node (lf 1335443) (lf 3288703017) (lf 60480052543526) (lf 126455112319016)) (node (lf 7674638247921714299016) (lf 1564735) (lf 679987) (lf 16913465468)) (node (lf 963853893275631750) (lf 1053962173398220994) (lf 3227907) (lf 963853893275631750)) (node (lf 10846892702916925472774) (lf 999917878962176198) (lf 16644243480) (lf 10846892702916925472774))) (node (node (lf 7231862348606289805445) (lf 12550824083) (lf 136904835899561) (lf 139650057355316)) (node (lf 46732801122323) (lf 1614019) (lf 2056315) (lf 46732801122323)) (node (lf 7969822186296669536392) (lf 14966989007) (lf 3162411) (lf 7969822186296669536392)) (node (lf 26391030824968) (lf 14967070931) (lf 16644276252) (lf 26391030824968))) (node (node (lf 7305658333200028598407) (lf 12416508055) (lf 68726792429645) (lf 117661971955796)) (node (lf 117108257235091) (lf 954875284410613892) (lf 141304224653533) (lf 117108257235091)) (node (lf 1335331) (lf 14698586323) (lf 3178861) (lf 1335331)) (node (lf 1532079) (lf 139103053717709) (lf 11274616867) (lf 1532079))) (node (node (lf 84122371432581) (lf 136901614182553) (lf 110621361574202983892762670) (lf 15301697636)) (node (lf 1237015) (lf 4698177544) (lf 141304358887615) (lf 1237015)) (node (lf 95119098552453) (lf 990909030104334484) (lf 16644177936) (lf 95119098552453)) (node (lf 4228259887) (lf 59380406698052) (lf 876579) (lf 4228259887)))) (node (node (node (lf 1409359877) (lf 401425) (lf 128108608643239) (lf 138549740404776)) (node (lf 1812111379) (lf 8523341871) (lf 2056371) (lf 1812111379)) (node (lf 1677901844) (lf 7315628109) (lf 3326211) (lf 1677901844)) (node (lf 11342766215) (lf 999917328870719638) (lf 10469269532) (lf 11342766215))) (node (node (lf 4764803079) (lf 99517816152213) (lf 893035) (lf 15302418532)) (node (lf 29138736029701) (lf 1613893) (lf 8523833403) (lf 29138736029701)) (node (lf 119859250946194) (lf 16040714439) (lf 3326251) (lf 119859250946194)) (node (lf 128104447385737) (lf 8389369947) (lf 1335326) (lf 128104447385737))) (node (node (lf 2751537159) (lf 101167016493206) (lf 130307497500845) (lf 15772319828)) (node (lf 86321931657349) (lf 6912860231) (lf 139105000063196) (lf 86321931657349)) (node (lf 811043) (lf 8043744303020015894674) (lf 3309935) (lf 811043)) (node (lf 1053944579064430754) (lf 995415378645057692) (lf 548899) (lf 1053944579064430754))) (node (node (lf 684626317392527492) (lf 16845856923) (lf 1076488969238724782) (lf 139653278580836)) (node (lf 47830836387863) (lf 647245) (lf 1153061709118554334) (lf 47830836387863)) (node (lf 125905424130181) (lf 5839142934) (lf 10200793112) (lf 125905424130181)) (node (lf 11879702695) (lf 59380406452260) (lf 2031651) (lf 11879702695))))) (node (node (node (node (lf 1106053) (lf 16040452263) (lf 1062977070778040516) (lf 17046986878)) (node (lf 918828892453707908) (lf 434221) (lf 901168) (lf 139653412798566)) (node (lf 10268893331) (lf 1794253) (lf 141304359002361) (lf 10268893331)) (node (lf 8412526040113757855906) (lf 119311441748119) (lf 13087473688) (lf 8412526040113757855906))) (node (node (lf 11074084997) (lf 1466419) (lf 1071984270166999206) (lf 117659824472116)) (node (lf 14161240211) (lf 516145) (lf 141303956185305) (lf 14161240211)) (node (lf 119307280507017) (lf 15906611405) (lf 3277077) (lf 119307280507017)) (node (lf 15503515783) (lf 136354006221012) (lf 13087506460) (lf 15503515783))) (node (node (lf 10134560903) (lf 99517749035156) (lf 1925347) (lf 1925315)) (node (lf 46732801187861) (lf 6778560517) (lf 17114816699) (lf 46732801187861)) (node (lf 990878240020267148) (lf 1728595) (lf 3260747) (lf 990878240020267148)) (node (lf 8560118009301034123400) (lf 8389369933) (lf 14362001438) (lf 8560118009301034123400))) (node (node (lf 1677860873) (lf 16711622837) (lf 8523735143) (lf 126458199326806)) (node (lf 117110136316053) (lf 127008023109831) (lf 69827176546366) (lf 117110136316053)) (node (lf 1351717) (lf 46734747664404) (lf 9663922192) (lf 1351717)) (node (lf 892973) (lf 139652943790286) (lf 14228414548) (lf 892973)))) (node (node (node (lf 1204359) (lf 3288719401) (lf 1062977070777794724) (lf 116559507521576)) (node (lf 113261375774854) (lf 1024045) (lf 1007667) (lf 16913358972)) (node (lf 14429659287) (lf 1925327) (lf 3162371) (lf 14429659287)) (node (lf 1368103) (lf 122609976631495) (lf 126454038577176) (lf 1368103))) (node (node (lf 11074183301) (lf 12148170899) (lf 136904835916005) (lf 15772057652)) (node (lf 29138736029715) (lf 581699) (lf 140754200363192) (lf 29138736029715)) (node (lf 6789122479188201341064) (lf 5302181903) (lf 3211559) (lf 6789122479188201341064)) (node (lf 26391030841380) (lf 6241869851) (lf 126454307012636) (lf 26391030841380))) (node (node (lf 11208417415) (lf 12416606359) (lf 7315693645) (lf 16913031292)) (node (lf 83418980840616371454885892) (lf 125907840311429) (lf 68727664902236) (lf 83418980840616371454885892)) (node (lf 88521223381137) (lf 6107619411) (lf 3293533) (lf 88521223381137)) (node (lf 1532077) (lf 139103053766869) (lf 2031646) (lf 1532077))) (node (node (lf 84122371432583) (lf 101716973658265) (lf 8523735087) (lf 138552827412566)) (node (lf 117110136283269) (lf 1035941177349128326) (lf 141304358985951) (lf 117110136283269)) (node (lf 88255274378863047984037892) (lf 990910679573217476) (lf 116557896908816) (lf 88255274378863047984037892)) (node (lf 15906218149) (lf 8634112179769926238370) (lf 15302156388) (lf 15906218149)))) (node (node (node (lf 1597587) (lf 401453) (lf 56631426072614) (lf 11275165736)) (node (lf 7674638256168252850312) (lf 4228341791) (lf 67076786634802) (lf 17047683198)) (node (lf 1253401) (lf 1679437) (lf 3252619) (lf 1253401)) (node (lf 10847144907794593103878) (lf 999917878962176150) (lf 138548666662936) (lf 10847144907794593103878))) (node (node (lf 1105927) (lf 1482805) (lf 136355080093924) (lf 14227767363)) (node (lf 15944596496389) (lf 1630403) (lf 8523849851) (lf 15944596496389)) (node (lf 7969822190145161576584) (lf 16040730831) (lf 3195179) (lf 7969822190145161576584)) (node (lf 101716168335525) (lf 14698569883) (lf 138548935098396) (lf 101716168335525))) (node (node (lf 1122313) (lf 12013854871) (lf 110016824868412175078228012) (lf 125358553464916)) (node (lf 99516339626131) (lf 1026932878448541828) (lf 1153060609606910172) (lf 99516339626131)) (node (lf 303139) (lf 14295916691) (lf 3309933) (lf 303139)) (node (lf 1925295) (lf 121510330736797) (lf 11275624488) (lf 1925295))) (node (node (lf 92918464454789) (lf 12819325083) (lf 140203773452495) (lf 15772450916)) (node (lf 17044108140563) (lf 4698177544) (lf 141304358756543) (lf 17044108140563)) (node (lf 125905692598437) (lf 990910679573102740) (lf 138548129792016) (lf 125905692598437)) (node (lf 4228243495) (lf 59380406698020) (lf 1925155) (lf 4228243495)))) (node (node (node (lf 4630585349) (lf 97318524493969) (lf 128108608413863) (lf 139649252048936)) (node (lf 10134659219) (lf 8523341855) (lf 1859795) (lf 10134659219)) (node (lf 1677901832) (lf 14027432133) (lf 3350935) (lf 1677901832)) (node (lf 15503532199) (lf 136903762043093) (lf 10940022812) (lf 15503532199))) (node (node (lf 1543626759) (lf 101716973625493) (lf 909419) (lf 15435874371)) (node (lf 46730922074117) (lf 5704884293) (lf 17114833147) (lf 46730922074117)) (node (lf 1286173) (lf 16040845519) (lf 3211591) (lf 1286173)) (node (lf 6789194545579406164104) (lf 6241869853) (lf 11274616862) (lf 6789194545579406164104))) (node (node (lf 1140924421) (lf 104465954029718) (lf 139104127393965) (lf 16644735060)) (node (lf 99516339658901) (lf 6912925767) (lf 140754468831452) (lf 99516339658901)) (node (lf 1351843) (lf 1744981) (lf 3342703) (lf 1351843)) (node (lf 1417261) (lf 1135028616763637916) (lf 1597475) (lf 1417261))) (node (node (lf 756688309476966532) (lf 1126004372998078618) (lf 1144045712696787118) (lf 15435915366)) (node (lf 47830433718279) (lf 745551) (lf 1153061709118554302) (lf 47830433718279)) (node (lf 125906229502117) (lf 47834259308566) (lf 10200834072) (lf 125906229502117)) (node (lf 12819243183) (lf 130307766132933) (lf 2031779) (lf 12819243183))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16d234dc2df06f5 0x1a7614484dd07b2 0x92234fc22b04b5 0xd241be46a182f2) (w 0x1a9616183fc8d47 0x123427446a7889a 0x1aae1f183948d53 0x139a356c4a1084d)) (q (w 0x23404a46af88ce 0x13f2043c315010e 0x36400c408d8936 0x1ac61b783710062) (w 0xd92359c4bf09ad 0x38c00c46b58692 0x3f41c046b781a6 0x1ace28386b28d73))) (q (q (w 0x186a35dc4bf09b5 0x12b235ec26f04e6 0x12441fc46bf8a0e 0x1b0e24684e48d83) (w 0x9d431846c586f6 0x136235ec6bd0c12 0x19dc0ee46c7897e 0x1b260af817302f6)) (q (w 0x16a2365c5290209 0x198a366c5a301ce 0x1522367c63501ce 0x72c180853b0aa6) (w 0x1b4e0ce825c8da3 0x36c36ac22f0485 0x1b6606d80188daf 0xcbe19783310d89)))) (q (q (q (w 0xcc60e5851f0a79 0xaa229ec23304b5 0x38431246c5852a 0xdc2366c6cd01be) (w 0xf5c18a46db87b2 0x192c00c46dd87a2 0x67c215464b8bfe 0x1b860cc825e8dbf)) (q (w 0x12ba150c2a103b9 0x9c425746e38a0e 0x57c0b081c48dcb 0x1ba622584de8dcf) (w 0x972375c4bb09d1 0xf4c18a46ed8946 0x14ee29d81ca8ddf 0xc52378c0ed0485))) (q (q (w 0x4e2379c3b30642 0x170c00c46f581be 0x58c12e45c38b7a 0x8ac12146f782c2) (w 0x42c08380188df3 0x1b7435846fb8ca6 0x1b6607786d88dbb 0x1bce1b986f306e1)) (q (w 0x1bf613682670b09 0x112c22684090b19 0x1c060cf85828dff 0x4e2381c0ab0269) (w 0xc8c231470581ba 0x1c2613384b28e0f 0x161237fc1670dfd 0x1bfc244470b8512))))) (q (q (q (q (w 0x165a37fc21b035e 0x1ac41ec870d8516 0x14c0b082b70936 0x1c3e385857b0b0a) (w 0xadc17683530db9 0xbca36ec05302c2 0xd1c1bd4711857a 0x108416c824d094a)) (q (w 0x162c387841f0966 0x1c2c2bd86dd05ce 0x8dc37e470b8b26 0x1c2e20f84b30e16) (w 0x15f4387c29f0551 0x9ac2c187138436 0x166412885028e2b 0x12fc27e47158e2a))) (q (q (w 0x1c5625587148e2f 0x14e438cc5610a29 0x7bc231471b800a 0x72238ec4070816) (w 0x1c7e23181eb03de 0x612390c169035d 0x101c205845b005e 0x1b642c287210b1a)) (q (w 0x1222391c583056e 0xdd2392c4070896 0x9242c247278772 0x6bc2c6816702d2) (w 0x63c0b087230e4a 0x1424210841f00a6 0x1c442c1821b09c2 0xcec38a84af033e)))) (q (q (q (w 0x14c21182b705da 0x1c2c1cf841f05b2 0x1438c85448e47 0x9e426447198602) (w 0x1c9611984a504b6 0x8cc25284f104b5 0xb64388871c89e3 0x1ca62c98421083e)) (q (w 0x1222395c22b0489 0x67c2c1872d8436 0x165c394858d089a 0x12bc39185990a0e) (w 0xbb4181833b0e2a 0x14c15b870b073e 0xd8a385c423083e 0x1c4c38047158586))) (q (q (w 0x1022380c5070b32 0x130c252472388b2 0xf6c3774235846a 0x1ca614f84e88ddf) (w 0x2a228ec51f0a39 0x7ac383451f845e 0x5ec20481c90816 0x12441fa470784e2)) (q (w 0x8c4252472f86c6 0x63c37f85968e63 0x67c2c18421083e 0xd241bd46ff8e02) (w 0x1cce06b86d48e03 0x1be239ac23103b9 0x31c1b2473781d2 0x117c0ee4739878a)))))) (q (q (q (q (q (w 0x136c26084c3062a 0x12b239dc6ef09be 0xde437f841f0752 0x1bf4257470b8e16) (w 0x15ea39ec6ff083e 0xa2c14485970e76 0xb9c39e81a50b26 0x162c37f82b702c2)) (q (w 0xe2425646ff8e16 0xe7c256470b89fa 0x1cfe10d82a88e7b 0xbe23a0c4c703b9) (w 0x1d16308874380d6 0x1ac3a3c0fd023d 0x1d2e30485c10e93 0x1ac3a6c2d905f1))) (q (q (w 0x67c3a8c60f0e9f 0x1d5605d85a28ea7 0x145c3abc5150009 0x1d6e22684ce8eb3) (w 0x1d6a3aec06b0241 0x11341fa475f896e 0x1bfa3b0c3630922 0x99c31a47638e9e)) (q (w 0x1d9e16186288ecb 0x90a3b4c0f50239 0x1cd412d476b8156 0x1c923b6c161034a) (w 0x6416a83070612 0x1c9620384090066 0x12923b7c22b0481 0x1db4118877184f2)))) (q (q (q (w 0x1dce0d2816103ba 0x7723bac22f0031 0xe1439247778336 0x1c9615b84b3071a) (w 0x1dba38dc71b0395 0x99c392477982fe 0x1caa392c05302c2 0x19c17a472b84ce)) (q (w 0x7f404a87430ad6 0x1c9426381dd040a 0xc2418f8325094a 0xb5403f835b045e) (w 0xcc0bd817f0032 0xadc2038409057a 0x1fe029816105b2 0x8bc25284b5099d))) (q (q (w 0xadc0c1801906b6 0x7f6225805302c2 0xc8c16a80310e55 0xadc03f81fd0816) (w 0xa2c304407f8996 0x1fc0cf874303fb 0x1bfc210841f05b2 0xda203fc3c306be)) (q (w 0x14e40e542058586 0xc962a2830085eb 0x92412181790ee9 0x1c9616182f2898f) (w 0x1dee3a187758c26 0x1bfc03f82d9033e 0x19ec283867c80ff 0x12fc385477d8e4a))))) (q (q (q (q (w 0x1c2c392867a8e17 0x1c9433e477f85b2 0x1df616c877d0efe 0x1dfe26d849d048d) (w 0x1e063a1819f0c39 0x9c4263478385b2 0x2ac0608635098f 0x108c20f877c8f0b)) (q (w 0x7741ad82348efb 0x8d60be81770032 0x16e43c3c3c506d1 0x129413d81470f13) (w 0xb541ac8031005a 0xaf43c281dd062a 0x1354268845b08b2 0x66c11a84090816))) (q (q (w 0x141c34987430c3e 0x14c0b082d9056e 0x1e0c1738421083e 0x1e1a0a3c35f0efa) (w 0x102c2dc80c1057a 0x1b940db873b0c6a 0x1a4c25781610336 0x66c3a7861e8337)) (q (w 0x1df43c181470e16 0x1084211841f056e 0xc8426f414785ce 0x1164203803305aa) (w 0x8d610e84888337 0x66c372c2d90ef5 0x12942608449062a 0x6dc1af82b7049a)))) (q (q (q (w 0x107c2568385095e 0x66e37f82e70842 0xe5a385c21b0e41 0x51c270825507ce) (w 0x130417386ff00fe 0x9342558421094a 0x101c37244c18336 0x13041ad80190066)) (q (w 0x107c0298161056e 0x130637f81b70842 0xc5422c8267030d 0x13440f784a506b2) (w 0x6dc12684c10886 0xb9c2108161056e 0xa9412d419b8336 0x13060178242836f))) (q (q (w 0xadc00c8233036d 0x6043bd41b7839e 0x18640d28773036e 0x13840b082d90e86) (w 0x66c259838d070a 0x108437f807f028e 0x51e0cf8053083e 0x1d520c0c0c10475)) (q (w 0xaf41b4419b8182 0x1b960408148836f 0x2ec3ba81b70815 0x1d563a185a1078a) (w 0x1dea3bac2670edd 0x1bbc16c84dd08b6 0x1dea377c2b70c32 0x1bbc3bec4d10812))))))) (q (q (q (q (q (q (w 0x12cc1c683850ee6 0x69415b82e70e76 0x186420f84210eaa 0x1bbe16c874302c2) (w 0xd6418a87230ef5 0x1c8e30c82b705b2 0x934391877d0949 0xadc0d286ef0e76)) (q (w 0x10843aa82e702c2 0xb643a18619083e 0x51e0cf81470dfe 0x1022377c2670d3d) (w 0xf041b1472388b6 0x144428780048e77 0x144603581b08a1f 0xb6403f81470f01))) (q (q (w 0x3d41c0407f8dfe 0x1d5635c85c0828f 0x64050809f09e1 0x99c3ba8243005e) (w 0xa5437744f18456 0x11243a0477381ea 0x13c60b084f08e83 0x6023bdc2d90e01)) (q (w 0x16aa3bec15702b6 0x1d0c30f47818522 0x1e163a786108f07 0x17023c5c77b033e) (w 0x2ac08e478d853e 0x1bfc03f878a8f1f 0x1e2e25f84fe80ff 0x1d123c8c2b705d9)))) (q (q (q (w 0x4823c9c2d905ce 0x143cac0bd00c6 0x72c29c85170a2a 0x77c3a185d50c12) (w 0x1124261843f03ba 0x12942728299053a 0x12341a886a901fe 0xdec1c082b1068e)) (q (w 0x934133842105b2 0x1bfc20f84af02c2 0x1e2c37f82d90f06 0x107c25781a504a2) (w 0x1e4228ac19f0846 0x67c3a8839f0f26 0x1fc37f80530a2a 0x1d4a28ac41f095a))) (q (q (w 0x1aa228bc6ff00fe 0x14e61bd83810ee6 0x1e143a8c353072d 0x67c20f84b304aa) (w 0x1d0c35c85be8ea7 0x1cc23b9c19f05b2 0x1d123c2c1dd09a2 0x145c16c839f0ee6)) (q (w 0x1ac23b9c19f0dfe 0xa241a385a107b2 0xb643a7860906f6 0x1c441b746b1856e) (w 0xe3c25284d30f27 0xb6435887530e8a 0x145c210805302c2 0x9340cf86ff0a2a))))) (q (q (q (q (w 0x134e20f87730966 0xb643c18161098d 0x58402986d90a0e 0xf3c18a44c7856e) (w 0xd4c1b983710642 0x1ac615b82ed073e 0x1ac417385390e89 0x14c36c82d90c32)) (q (w 0x1d8c0cf82b702c2 0x145428b84d3098e 0xb4420544c78dfe 0x145613386f889a7) (w 0x14c0b082b70db2 0x1d8c0cf860e8a73 0x1e4203fc07f0a72 0xe7c36e453980a6))) (q (q (w 0xb441bb45398a72 0x1ac3a385d08d63 0x67c30e86ff0db3 0x16da36ec4c70cde) (w 0x1b7417385390512 0xa2c28b84c70d1e 0xd5c11984a4898f 0x131c3a586268a73)) (q (w 0x67c173807f0dfe 0x1d1605581208dbb 0x18241cb806b0de6 0xe7c1a9826b04aa) (w 0x18bc02982b705da 0xbb41cf84b3098e 0x1b7403f86ff056e 0x1fe029841f0a2e)))) (q (q (q (w 0xe94263c6fd0965 0x145e03f8117083e 0x24c04b80850689 0x9b403f46dd829e) (w 0x189438086268de7 0x12cc1d1851705b2 0x145e03f841f0de6 0x1bcc28b86b70df1)) (q (w 0x1fc02982b702c2 0x1bce1e286b48d6f 0xf142db46ff818e 0x1d8e1d184b28ea7) (w 0x1dce03f826d083e 0xbe42b0805d0ead 0x2d406483010a8a 0xd8c1b383bb0782))) (q (q (w 0x1a3432686010692 0x151415e871c8a8b 0x108416c87250cf6 0x1874337841f0d6e) (w 0xbb41958303033e 0x15163b98053056e 0x1024391835d0f09 0xb4c16a80330012)) (q (w 0x241ae84a485a7 0x116c0ee81850462 0x1d5e203840b09a2 0x1e0e16c87250cc9) (w 0x1e0a3c2c05705f1 0x151416987570ef6 0xc0c0d2823702c2 0x14c15b82ed061a)))))) (q (q (q (q (q (w 0x1adc0cf84210ee6 0x1c8432b4545883e 0x183c16987570436 0xc0c18685450cc2) (w 0x5840c7877305da 0x69411b8053056e 0x107c21086b7033e 0x1fc136841f095e)) (q (w 0x15161d284b285a7 0xb4c187876305d9 0x14c15b826d0a8a 0x15da169c07f083e) (w 0x9d42a242ed8432 0x9f413d84a4861f 0x9f614582d284f7 0x12ca35bc26d0a89))) (q (q (w 0x1dce1d1875784da 0x18a23bdc2730965 0x9f428b47838e4a 0x14c15b84f084fb) (w 0xb4c26585090842 0x9b4257427d84fa 0x1fe13e807f083e 0x12ba13ec3a50959)) (q (w 0xa2c34c42d384ce 0x102c19184088843 0x8ec24983f689e3 0x1e5e1cf84b28a2f) (w 0x4523ccc06b0365 0x13923cdc0150022 0x73c152479d88ce 0xfb4214479f839a)))) (q (q (q (w 0x4523d1c42f0f43 0x1dd23d2c009000e 0xe62260c22b0982 0x192a3d3c11106b6) (w 0x3f42e247a98222 0x8b40c482408f57 0x14c12e47ad839e 0xcf423f47af80a2)) (q (w 0x1ece24884168f63 0x6a23dac3ed084d 0x128c376825b0406 0x1ee602481368f6f) (w 0x13923ddc48b0825 0x1d9c1b347bd896e 0x43c37b47bf8692 0x119416c842c8f83))) (q (q (w 0xe6420f825c8f87 0x63c07a825c883f 0x4dc01281328f8b 0x1f2621784b28f8f) (w 0x19623e5c49d0485 0x39c1b947cd88ce 0x1ef623387bc8f9f 0x97228ec51d0009)) (q (w 0xa8c15047d1834e 0x1f4e0c182448543 0xa8c27f820704b1 0x80c12e47d5897e) (w 0x7743ebc22b0d3e 0xa5412f47d98986 0xa8434f47db831e 0xb7c1f584168fbb))))) (q (q (q (q (w 0x1f8625b87288fbf 0x10623f1c1e90445 0x12923f2c46705be 0x1c07947e78142) (w 0x13c12c47e9801e 0x1fb6161867a8fd7 0x11f2264c4490991 0xadc177447d888a)) (q (w 0xfbe15d83ee85df 0xb521aec2b906b9 0xad416b42d5856a 0x6a60b081a885af) (w 0x118223fc44508fd 0x110c23144618886 0x6260af818888c7 0x62a0c2c15f0309))) (q (q (w 0x57c0c6418b82be 0x61e0af8186831b 0x115a3d8c4450f61 0x5640ca4457887a) (w 0x65e0ac8196832b 0x5b2172c2af05c9 0x10fc23a416d82ae 0x5be0ab816e88eb)) (q (w 0x1bea0b8c15702e1 0x99c26046fb8c0e 0x1c7e221871e8983 0x21a3d6c1d90f59) (w 0x146c00240878026 0x144e28980048a37 0x72a002c5190009 0x14dc0e545198a6a)))) (q (q (q (w 0x14d62a183008397 0xc0229bc5470601 0x152c18045438a92 0x14662b185188603) (w 0x72a289c5650a25 0x159429a41cb8aca 0x14ae2b0852a8a6b 0x12298c5610a61)) (q (w 0x156c29b40058ab6 0x14862a985208a6f 0x1502291c5530a45 0x154c2a745418aa6) (w 0x146e2a9851a8a8f 0x622a1c5530a85 0xc2c00c45498c8e 0xae615c80188617))) (q (q (w 0x6215ac2b50031 0x191400c454b8bbe 0xaae15580188a9f 0x6215bc2b70031) (w 0xc1400c42bb8576 0xc461888018860b 0x622a9c60d0031 0x18e400c455b8c7a)) (q (w 0x158e32780188ac3 0x622b2c6530031 0x190400c45df8c76 0x161e2c380188c1b) (w 0x62311c6230031 0x5c18a40198b4e 0x169e2f18314802f 0xc52006c00d0629)))))))) (q (q (q (q (q (q (q (w 0x17ec2d340138026 0x15262fd8548862b 0x152a1f7c16507dd 0x17e42a7454b82aa) (w 0xaae2f082aa8a9f 0x154a15dc1650575 0x17bc2ad45538bae 0x15862f385608ab7)) (q (w 0x15922b1c6030ac5 0x17ac2ef45658c0e 0x177e2f9860c8b4f 0x188a2c3c5810b0d) (w 0x167c00c45e18bb6 0x167e3b6825e8033 0x21a2f1c4350e0d 0x5a428b4087800e))) (q (q (w 0xff60b483fc8a2f 0x17be144828b0b6d 0x3400980170c95 0x41c32545fb8d16) (w 0x67c214460d8216 0x18e624d84da8c47 0x7fc112463b86e2 0x5ec1178244844b)) (q (w 0x1906150825a8c7b 0x1d62322c2df0c55 0xdf41c0835105c2 0x193e233862a8c8f) (w 0xae2329c2c30cf9 0x1a72383c6ed033a 0x3d41cc476d8896 0x1fc601782408fdf)))) (q (q (q (w 0x133a3d6c7ad045a 0x1c623f9c3f70916 0xda238cc34d0696 0xfe23fac3c50176) (w 0x2ac248824902ce 0x11823fbc36906c6 0xe7c25847f983de 0x6440c9871a8ff7)) (q (w 0x64e25f85008323 0x90c01781ef0311 0x137c26d849d0482 0x8b43d682428e37) (w 0x1ffe24e84dc8ffb 0x126c1cc480188c2 0x201605b81209007 0x201e21e843f0905))) (q (q (w 0x20260ac8157035d 0x155e2a1855708ad 0x202e05880f70239 0x17ea406c6a906c9) (w 0x59c123480f87c2 0xa7c2e748118156 0x48440881b49027 0x1600285269023)) (q (w 0xdc2293c03305ad 0x136a40ac3d901da 0x1ac4084327864e 0x2b428d48118456) (w 0x20662338412902f 0x6d41f9c3f30911 0xb0c17d481b85f6 0x112c240481d80d6))))) (q (q (q (q (w 0x47a410c6c7103f 0x1202411c05901f6 0x47a412c43d087e 0x86c408482780d6) (w 0x20a622084ce9023 0x12223d4c1130f51 0x1ac17d482b889a 0x20be1158246905b)) (q (w 0x6c2414c43d1051 0x33a0d8c15902ae 0x10c20b4005800a 0x18405f8120819f) (w 0x10602080ce9063 0x1392067c3eb07e9 0xdd2220c441087e 0x112c26b483386a6))) (q (q (w 0x26c0024835897e 0x20e601982b4906f 0x3400b80130ab5 0xd4c07683749077) (w 0x20e60af8838907b 0x139a41fc29b0551 0x85429d44e7897a 0x4c2d34215841e)) (q (w 0x21063358017001a 0x20ca421c3530739 0x211617d82bd0e8a 0x211e1ed83d30bf5) (w 0x212607a82d90735 0xdc41b9832105ad 0x1eb63d682a49097 0x213637787d70df2)))) (q (q (q (w 0x99c3b784c10311 0x21461ad839c909f 0x208c40588310eb1 0xc8400682d69047) (w 0x2032418c37106e6 0xdc2429c3c50176 0x1fba42ac353073e 0x119427547ef85b2)) (q (w 0x216628386c690af 0x8ac12c818f0365 0x216e10d82670d8a 0x216a42ec29f0e7d) (w 0xee4397485b80d6 0x12fc42c84db0896 0x58c0af824090bf 0x218e16c839c90c3))) (q (q (w 0x623b0c3c30ec1 0x219606d80ed01de 0x12921f7c44707dd 0x1e9c1ca82bb09de) (w 0xe4437b87b689df 0x1fc63f882428723 0x2162433c20908f9 0x119c2e54327864e)) (q (w 0x21ae1ad82b890d3 0x1dd2436c5090961 0x12fc42784d903de 0x1c3c2e3486f8a0e) (w 0x20fa439c21b10e3 0x11541fa42118422 0xc8c16b44558582 0xabc15682f290eb)))))) (q (q (q (q (q (w 0x21e61f0839490ef 0x21ee212807f084d 0x14419d83930f21 0x21fe1d184b090fb) (w 0xbe2440c4670901 0x12409a488385be 0x43c1cb488584ba 0x81c21181a8910f)) (q (w 0xf14406442380a6 0x43c37683989113 0x223619d82ee9117 0xd6c1cc888f872e) (w 0x11a416e84129123 0x225623384ea9127 0x11c09c4897853e 0x12f436848998266))) (q (q (w 0x13ac274832d08de 0x1ecc34d432d86f6 0x10bc1f684068f67 0x22761a983989137) (w 0x227e07780db0aa5 0x1bba450c1a70f45 0x136a3f5c22b0fd6 0xdf2451c4bf0a0e)) (q (w 0x6a2452c729091a 0x83424148a7809e 0x10bc1f6887a9153 0x22b621784ae9157) (w 0x1472457c46d09c9 0xc0432380f901fe 0xcbc19948b1864a 0xfe2197c46d05b6)))) (q (q (q (w 0x22d61f588b38586 0xfda45bc1131139 0xfb425248b987d6 0xdbc01883709177) (w 0x1c1603c8704917b 0x92245fc4651155 0xdd2460c26f02f6 0xf6426e48c3880a)) (q (w 0xe5c19d8398918b 0x23261cf8396918f 0x64a465c2730485 0xc841b948cd8a0e) (w 0xb9c355432186e2 0x23461f188c8919f 0xe5a469c42f0959 0x118246ac39500a2))) (q (q (w 0xe7c46a48d78646 0xb5420548d986a6 0x2376027839891b7 0x140246fc45d0309) (w 0x90a433c4fd10ce 0x238e3e788e18946 0xe84472c0e10db5 0x112c46248e786a6)) (q (w 0x8bc1ad80a891d3 0x121a054c10901a6 0xd6446a422f843a 0x23b621984b291d7) (w 0xdea477c21b090d 0x2062478c2b1055e 0x972159c2b3055e 0x67c0e248198466))))) (q (q (q (q (w 0x2216085888491e7 0x6d247ac2950e7d 0x141c25848f78472 0x23ee1d284b091f3) (w 0x18fa47ec05305dd 0x37c37c42b38566 0x24060cf825c91ff 0x1be2481c0e70489)) (q (w 0xc409a490581ce 0x12c44549078052 0xc1c1f340498092 0x241613289049213) (w 0x1372485c4f707cd 0x14c40cb490d8772 0x7b60f68184921f 0x4c00680170ac1))) (q (q (w 0x38c2b049118cba 0xbac435491381a6 0x133a435c39b072e 0x61248ac3c3096e) (w 0x7e40ca49178066 0x188a48cc413082e 0x3b4122491b87da 0x147248ec22b04ce)) (q (w 0x161a48fc0b50192 0x164c0068013002e 0x248e150878a9243 0x960178025037d) (w 0x90a43cc35910f1 0xe9c099492581c6 0x246e218891a924f 0x24a6105834308f9)))) (q (q (q (w 0x125a495c44d07ed 0xe942f485e50692 0x12dc0ae815b0746 0x24be14585d8925b) (w 0x125a498c26d0df2 0x125e1a4815d02b6 0xbc448d81b10ba9 0xb6438a83630bda)) (q (w 0xa7c42b88aa8363 0x14a41fd81050bda 0xd8426e85350896 0x17c40d883b90782) (w 0xcbc380869b0d46 0x5740ab80030002 0x12d41a485f50bba 0x17a42f284970976))) (q (q (w 0x180408b83a3074a 0xaa2000c0ab1262 0x41614f8003843a 0x6c60a785bb0ad2) (w 0xa2414a86ef0bb1 0x4cc0d8859d0552 0x1ec2ea41b184da 0xbc610e821b0ad2)) (q (w 0x2ac13681350362 0x1e4448854a8363 0x6c21b0c43300e6 0x220c2f840018002) (w 0x5640d685d50866 0x6c6178805702ae 0x17521fdc77b125d 0x17a41b08497835a))))))) (q (q (q (q (q (q (w 0x55c0ac83fb0362 0x6c617880570c02 0x152a1b0c273125d 0x125c03980790c7a) (w 0x1a9c2f6828b0bb2 0xd840d883a50bca 0x55c0ac805705e2 0x181428386010156)) (q (w 0x20242ea41b18002 0x17b414585d91182 0x55c1d285e50d4e 0xbc41b0813485e3) (w 0x17640bd85ec85e3 0x17942ce80c70d4e 0x129c1d2814f0392 0x175413a8135025e))) (q (q (w 0x83410e821b0ad2 0x141c30081b105e2 0x2ac0ab80010c0a 0x10cc3f285f08003) (w 0x1cfc2ea41b182b2 0x181414f81b10393 0x18020d8c5070966 0x43c2f481b10516)) (q (w 0x18120d8c5bb04da 0xa2c3008507114a 0x3d40d883a30bd2 0x8ac46541b18b76) (w 0x40d885d905e3 0x2ac37c40018156 0xd860cf82588363 0xdf424687290b75)))) (q (q (q (w 0x9601286a087f7 0x10cc2f687df0be1 0x44c0e385e9086a 0x17a224bc159008e) (w 0x125c2a5811107f6 0x72407a8267004a 0x80c0ff82a30c0a 0x9614a82670fae)) (q (w 0x44c2f480f507f5 0x8ac121809f0a96 0x21ba0ffc4c104ce 0x17dc12082a102e6) (w 0xfee133822b02aa 0xfbc24bc2790fcd 0x6740cf81dd0a96 0x8ac2fb815502e6))) (q (q (w 0x7fc12e87ad0a53 0x90c26082410c0a 0xfec133822b004a 0x940bd81c8804b) (w 0x99c11582950482 0x27c260854a804b 0x99c01286ef0fd6 0x96133822b0486)) (q (w 0x1da20e4c2c306cd 0x8ac13382430156 0xfee0bd852883ff 0x25e04b81410129) (w 0x9741fd88f50ba9 0x8ac12184c10482 0x7fc37782670fae 0x10bc34d85f08283))))) (q (q (q (q (w 0x17a41a486a70bda 0xb4c47d887f0bca 0x94300826702ae 0xd920ffc1410afe) (w 0xf0c1a483fb8ed6 0xe941d185e50bd2 0x9430082670456 0x105a294c1410afe)) (q (w 0x105e0ae815905be 0x17c4217892b0bd9 0x14d60ae8157082e 0x34c3d787070721) (w 0x24941cd839710d6 0x43c37784f70486 0x15fc133822b02aa 0x55629481ff0282))) (q (q (w 0x12cc0aa85350bd1 0x9430082670a52 0x7fe1d287ce82ab 0x554302892d10d9) (w 0x9430081410afe 0x43c1cc402584ce 0x55623384148283 0x14460ab81590a21)) (q (w 0x902294c1130da5 0x942fe453582f6 0x98c1158534804b 0x98c07186a08a6b) (w 0x15a6131876e8a97 0xdf22ddc1a50f69 0x5640aa45dd8d86 0x128c12245f582ba)))) (q (q (q (w 0x18f60bf87228bef 0x17c2350c32305a9 0x1b0e272879d117e 0x1e4235ac3c30d69) (w 0x24ba380c427067a 0x14442ea47ad804a 0x1f7e13584b28f6b 0x7c619481f108c1)) (q (w 0xca621984170be1 0x17623f3c26b095e 0x15fc42bc0250efa 0x86c404486b84da) (w 0x17f43f388098baa 0x8ec000857e8fcf 0x17640ab815b0efa 0x17f43f38001804a))) (q (q (w 0x15fc13587b48efb 0x1df42f284af04fa 0x231424d837484fb 0xa24055859d07b2) (w 0xfdc11d82bd0896 0x5740ab815b07f2 0xdea0abc0250bb2 0x1b0c48d848d05b2)) (q (w 0x105c2f881570bda 0x141c302877d0bca 0x1ed43d6860104fa 0x55c35b857e82af) (w 0x17c20abc77d0bca 0x20240ab84330bea 0xe9413688f90c0a 0x1eb4300877d0bca)))))) (q (q (q (q (q (w 0x56c288857e82b7 0x55e194815682b7 0x55e0ab815b0ba9 0x17f20adc3d909b5) (w 0xe7c3ef415782ae 0x14442ea81570bd2 0xca63d6860084fb 0x9ac3fd43f78a0e)) (q (w 0x55c2f483f7082f 0x18121fbc5110baa 0x10cc2f883f702aa 0x56428885d504fa) (w 0xa242ec415582ba 0xd4c472859d004a 0x15fc0ab85e9073e 0x12ba012c32902aa))) (q (q (w 0x42f2415584d6 0x21ac2f24001804a 0x215c2f24159804a 0x56443f4025804a) (w 0x15fc00081570bd2 0xcc16a4001804a 0x600085fc804b 0x23220abc2670fd5)) (q (w 0x39c489415986a6 0x9f61a988d082bb 0xc9a194c00f1121 0x10f42ab4327897e) (w 0x1446133884c87ef 0xc9a2abc50710bd 0xf0418043278a0e 0x2dc40b457f8776)))) (q (q (q (w 0x126c461459d8002 0xf6426d84df0efe 0x235c1ba45d581da 0x1dfc26f849b03de) (w 0x17661ec80ed09b6 0x136a0f8c1f10291 0xfbc25245e587a6 0x17b613384b08bd3)) (q (w 0xdb638d836d0485 0x1c541b3891f0afd 0x3e41bf45f18002 0xb5a1bfc2df06a2) (w 0x104a2fac0330806 0x19dc41d441385be 0x180625f84a48bfb 0xdf2302c03b0329))) (q (q (w 0x6740e246c381f2 0x11343f9471b80e6 0xb0422783f48efb 0x149406542c18922) (w 0x1292065c0010a1e 0x141c38b44ed89da 0xda416287188eff 0x4266845306ca)) (q (w 0x7cc0fc848688a7 0x7e624688ae83e7 0x120424381e307ed 0x13c029839a83c7) (w 0x646000819087ef 0x144a266c0010a1d 0x438c450f8002 0x1476000851c8a27))))) (q (q (q (q (w 0x146a38cc0010eb1 0x429d451b8002 0xcc600083308a77 0x146217ac00105e9) (w 0x40e545198002 0x191e00086468397 0x852368c0010da1 0x441142158002)) (q (w 0x1600080048eb3 0xcb23d6c001106d 0x4458432d8002 0x6000891e8f6b) (w 0x19b23f3c4350fbd 0x162a3f5c5950742 0x1fae3f5839f074a 0x2026039819d038d))) (q (q (w 0x162240bc79f0319 0x192a411c6550746 0x153241bc0d101ba 0xfc0a645378a6e) (w 0x2740a5403f8296 0x1fac411409d8136 0x153621987de8297 0x109a411c6ad04b9)) (q (w 0x20ee1f6819f0862 0x213633281690c21 0x130c12e819903b9 0x1ec09b4857893a) (w 0x14c40ca485f829e 0xeec1b2419585ea 0x192c03981368a63 0xc02435c7050c1a)))) (q (q (q (w 0xb6c179486d8a3a 0xd6c08883969123 0x22c60b4823a915f 0x23060e380270381) (w 0x304461c0b90b51 0x1dde0b087769193 0x1d42468c2650fad 0x143c3654751821e)) (q (w 0x23d607e811c8d97 0x1cd2065c09b0195 0x1cd612f86410332 0x244e07182650fa5) (w 0x21b248fc2a10a09 0x5a4353486d857e 0x110c22484d88d4f 0x101c012840889b3))) (q (q (w 0x9622384430612 0x1e42492c18f0859 0x2842a4492b8096 0x11243f88243094a) (w 0x13643474549888e 0x24be25b86ae925b 0x96a498c7970049 0xbca453c259114e)) (q (w 0xb640a3493385be 0x23142d9493584c2 0x245c20349378d1e 0x110c0e889178812) (w 0x13c3dc4939888e 0x173614f85cc809f 0x24b23dcc3470949 0x1b24204492d8516))))))))) (q (q (q (q (q (q (q (q (w 0x110c0ed81d70cee 0x1bb41cb41d7888e 0xa24145893683b7 0x1a4a364c4430892) (w 0x1c9c3be49378b9a 0x1a6a393c1670946 0x1b24317493b8692 0x1ece16f87b28d93)) (q (w 0x141c33b844d0d1d 0xa2c317493d886a 0x250603581b4927f 0x23724a1c191035d) (w 0xcc42af48dd80a6 0x251e23586d0928b 0xb4c496c92d0c5d 0x1a0449d865c9293))) (q (q (w 0x19ac223844510f6 0x1d8e13686b70ec6 0x119c3ce848b0825 0x111443d86810827) (w 0x25242838693088e 0x13741dc87f69297 0x253616184430892 0x18bc060890d06d1)) (q (w 0x24c433b82c3129a 0x252c33587970cba 0x1d8c2c984430892 0x9c44088618921b) (w 0x1b2448687630b26 0x139424781808d93 0x186449c867702d2 0x1974133826b0c5e)))) (q (q (q (w 0x1d8c2c9890d0d92 0x1a4c43d868108ce 0x252422384450a0e 0x51e16f81468d93) (w 0xb5c12187270491 0x1b24347830901da 0xb0c3b0430987e2 0x35c294835c8e4f)) (q (w 0x129412185490612 0xfc411584c1109e 0x111c189844903a2 0x1b2434782910b66) (w 0xc2616f874283a3 0x1d8c2c987970cd6 0x19dc0eb8619004a 0x111443d868103a2))) (q (q (w 0x1b24347893f088e 0x74628d8532804b 0x99c01241d79232 0x96364868f127e) (w 0x19ac34d834f0f69 0xb1c234865d0ff6 0x11541fa84810586 0x1a041f586430876)) (q (w 0x19dc26c868f089a 0xc4e0128433086a 0x23ec32e82c307e9 0x1a3c22683130b26) (w 0x10cc34083eb09b2 0xc4e01284350cee 0xa2c0b3876f0c5d 0x18143d944d98efa))))) (q (q (q (q (w 0xf1c2a1853305f2 0x190c21d84d9077a 0x1204235846905be 0x12e436844d98cee) (w 0xdbc1dc84cf050a 0xaf4234846b042e 0x11541fa84810912 0xfac321843b06a6)) (q (w 0x1c9c32e443b8d02 0x1a3c26c866b0876 0x10cc34088f9127a 0xc4c25384350cee) (w 0x13aa189c0250c32 0xc4c34984670b9a 0x9430c84330d02 0x10ee1f288668627))) (q (q (w 0x115628386c50f15 0x103425cc1670369 0x111c22182fb057a 0x5a4408862e89b3) (w 0x14ce10d806b036a 0x19dc20682bd05f5 0x1ac0da81670a66 0xc4c10d84470886)) (q (w 0x1154415868e888f 0x1156189821b088a 0x1bd2221c44310b1 0x18bc2d984a7029e) (w 0xa2c14884ff0ae6 0x136414a805700d2 0x9422284490552 0x111c2c983130436)))) (q (q (q (w 0x110c34784550cee 0xc4c10d82a9126e 0x114422786d08627 0x12a4133892c8887) (w 0x1eb2012c0250626 0xa6427343138046 0x111e48082ee888b 0x14ea012c0250d15)) (q (w 0x1052224c29d0532 0x119c3ce84158916 0x13660f3848888ab 0x23fa273c2c30d81) (w 0x32438c453384de 0x15ce1a481c88a93 0x164e07f8059023d 0x1be22d9c28505e9))) (q (q (w 0x181606f85cd84ca 0x225230cc26504b9 0x1f62317c4550fb6 0x69c2144643804a) (w 0x7401081b48cbb 0x19de13285968cd7 0x250a340c31d08ad 0xbd2345c2870502)) (q (w 0x1222347c2970536 0xac0f6431b8636 0x7b618d83008057 0xc6e0b1816104b1) (w 0xbde170805d05ed 0x19de31986770df1 0x772349c45b0309 0x9404341dd804a)))))) (q (q (q (q (q (w 0x167e012859e810f 0x1c722f1c0250bc5 0x9415046c1804a 0x1b2601287dc8543) (w 0x32320c0250c81 0x94009400d804a 0x5e01280168027 0x248a37ac0251061)) (q (w 0x9448f471d804a 0x1d8e01287768ec3 0x215a39ac0250e69 0x26c3654025804a) (w 0x342f0409b90ee 0x21dc08180ca8d97 0x1dde23388ee8197 0x1b2e00b80130d95))) (q (q (w 0x1f660b1815f0489 0x1f6e00680170aa5 0xd2020c0411231 0xa1c29d47dd8102) (w 0xa442d048318502 0x243605585cc90af 0x246631480c10b19 0x159e2cd814f0acd)) (q (w 0x247e0b0879b04b9 0x19da30cc19d0c31 0x246c3224677822e 0x246c343492385b2) (w 0x24c614485b8925b 0xf9249bc0c90135 0xf960c9878b067e 0x182239ac2a10e69)))) (q (q (q (w 0x6249cc5a10c0a 0x24f600680170026 0x161a49fc0fd0b35 0x250e2bd80d701d2) (w 0x240230cc22b0c31 0x4c3ed49498466 0x252e1e285b88fb7 0x194a4a6c46b090d)) (q (w 0x24b616c82df125a 0x24024a7c0fd0ba5 0x9fc0ee49518456 0x21b6162886c92a7) (w 0x25560d084310389 0x772491c9230ecd 0x1cac2ff495783de 0x10a24acc15f0bb6))) (q (q (w 0x256e21987018e02 0x257621487b1084d 0x2ee2da80bb0b29 0xbea2a5c54b0c19) (w 0x32c4afc01d0046 0x4fc08b85c1114a 0x12cc219862a92c3 0x258e1bc83a90826)) (q (w 0x258a4b2c2090f61 0x6c4318835f12c2 0xdec491836292c3 0x6c44b085a3078a) (w 0x248c1c049618692 0x248e1a483c306c6 0x55421986450701 0x3d449186330a0e))))) (q (q (q (q (w 0x32c011836292c7 0x32e1a483c31246 0x10cc21a86450f05 0x18cc28381550f07) (w 0x18d408b85c10196 0x12ca065c13f0c62 0xde41af83a90f06 0x25840d886310196)) (q (w 0x1e4449589548197 0x22ac48d817708ee 0xd8c34d87670c56 0x168c1e289630e6a) (w 0x6c431886350196 0x25641a4837912c2 0x1f842e740cb8156 0x248e07e86a28f07))) (q (q (w 0xd92495c5950b9e 0x59c45a4955878a 0x1a0c29a85690cf2 0x152e495854b12a2) (w 0x172a495c7a501e5 0x12ca4b0c5c9116a 0x22944b084330752 0x3d43ba853502ce)) (q (w 0x152c299837906be 0x1c1c15d877092c3 0x1be406b80e9054a 0x1f5c12e8161033a) (w 0x8ac27089610dde 0x194c1fc47078a96 0x1a1c219842907d2 0x1ebc150867d116a)))) (q (q (q (w 0x5cc08a8157033a 0xde43ba853502ce 0xde43cd80d70456 0x1dd40b986c887d3) (w 0x9740b0819d0aca 0x1be406b80e907d2 0x152c11585330e0e 0x14ce379801887d3)) (q (w 0x24ac04f810b01c6 0xde41af86f9013e 0xc6a329c3e90196 0x34c29946f3854a) (w 0x24bc2d7453381c6 0x21b41b347078522 0x1c1c3f286848ee3 0x28432184a48e0f))) (q (q (w 0x14d4079817307de 0x14cc38384c10eea 0x63c0b0819d0df2 0x2544377825d052a) (w 0x8ac065835f0ca6 0x3ca1f4c3e90a96 0x3ce04f80070216 0x1cd40ee84970ac9)) (q (w 0x1dd429a817307de 0x5840ce82430982 0x254437787d704ba 0x8ac2a583e90ca6) (w 0x125e07a86a287d3 0x10cc35689650c45 0x14ce12e84a104be 0x14cc2a5c93b0c55))))))) (q (q (q (q (q (q (w 0x125c1f4863109c2 0x1c1e34d862a8ca7 0x10cc35684f502a9 0x97c32986350a96) (w 0x125c1f4863104ba 0x63c32284188a97 0x152c0cf864f0c56 0xf0c1b2441987d2)) (q (w 0x10d40aa85070c66 0x18d431883490f7e 0x32e1f480cb0832 0x18aa1f4c433095d) (w 0x10663ce84e5117e 0x98e13582630c61 0x19c2ba40cb8196 0x194e23387ba8a97))) (q (q (w 0x118a3cdc3c50e29 0x1eee20584090646 0x1a823dfc4130b31 0x1a8620584090062) (w 0x924116817303b9 0x119440f422d8486 0x22d616a86c08fcb 0x1a5445fc28b0195)) (q (w 0x24be232842a9257 0x1e424a8c19f0a65 0x1a524b0c05108ee 0x67c4ad49638516) (w 0x1ab24b3c3ed12cb 0x67c480825f09ea 0x25ae3d782b692d3 0x1c924b6c43312d1)))) (q (q (q (w 0x25b44b7c68505be 0x22fc33d8509092e 0x17424b8c50d04ea 0x32c4b9c0c111ea) (w 0x25c645f89710b2e 0xad419180790e3d 0x1284119840b0812 0x63c3d949758e36)) (q (w 0x1cd40bb897504ba 0x9ac30184350a12 0x1a144b4895092eb 0x25c421a849712ea) (w 0x125e286826b117e 0x32c24b89730b2d 0x11b43684497917e 0x25ce21a84b292e3))) (q (q (w 0x5524bac7190d1d 0x9ac1f44977886a 0x25e44b7867a92f3 0x125e24b892b12ee) (w 0xb6449748bf917e 0x24be270850a9257 0x224439282e10be1 0x192406583490be3)) (q (w 0x25844b4496f8586 0x1a0c218883b1236 0xde449786970d36 0x9a44b786790692) (w 0x87c0ee483b8b2a 0x23d42e7421f8442 0x32c4b7c0c112c3 0xa242da483b9076))))) (q (q (q (q (w 0xe9e1d3886a92f7 0x14ea000c0010afd 0xa1c140851b0422 0x53c2ba85cf0206) (w 0x2d437f85b50c92 0x9a449342118192 0xde41af80ab0422 0xa92108c0cb01ea)) (q (w 0x130c012825b039a 0x20341dc84db093a 0x84413485cf053e 0x20ec2ff88bf0d2e) (w 0x3441d3402581ea 0x9a449387390b6a 0x32c1a4837906be 0xee441a43a781ea))) (q (q (w 0x15d410e83650912 0xe9c39c85b5029e 0x32c1a480250422 0x1654351883b117e) (w 0xf4c15083e4804b 0x12fc36384db08b6 0x32c4b780248423 0xe9e1dc8364804b)) (q (w 0xf9634d89510b95 0x146c29d82130e1d 0x1ce608182870502 0x25421f2c34907c9) (w 0x10c1bd483584d6 0x21dc1a48739126e 0x1a8c06580c9016a 0xa1c1e0832c8087)))) (q (q (q (w 0xd2414f8531101a 0x141c1f2432d8196 0xcb4012826b117e 0x1a8c07a804310ee) (w 0xb6c0008362865b 0xd241c0892d05c2 0x9445f85070196 0xe04496836687cb)) (q (w 0xcb443b83e50692 0xf9601288bf0a0e 0x20d441dc69b0d0d 0xd2419683e501ea) (w 0xcb601288bf0a0e 0x14c419788770ee1 0x3e407f83e58692 0xcb40608531823a))) (q (q (w 0x253c08e47718196 0x9445f85070ee2 0xcb6065832d0182 0xea42c784330959) (w 0x10a3b8c3790d36 0x19ca021c0cb0182 0x9d41f489770392 0xcb4012835f0ee2)) (q (w 0x14c41a4869b0086 0x9ac25840438086 0x1a1c161855687d3 0x24ec4bb89790ce6) (w 0x1dc61d483e88a63 0xcb445f85310049 0x31c2dc40438086 0xff622583fc90d7)))))) (q (q (q (q (q (w 0x12fc27f833f0325 0xb640c787a28327 0x21b6156886c8f47 0x145a45fc20704bd) (w 0x72433a46e98dd2 0x101c349840a924f 0x24b623c84268d27 0x24b24a7c46109b9)) (q (w 0xea23b1c1dd0ec6 0x24b625784ad04da 0x136c4a8c3b90e29 0x25f647a85be92df) (w 0x1a8a4bfc26d0961 0x11f43c546a3926e 0x25c62378970926f 0x260622c83db09ad))) (q (q (w 0xd942aa86810909 0x132c1a4829d0a32 0xd92340c281050e 0x1a04198846d0afe) (w 0xa6443b8349050e 0x22ac3144681853a 0x112c42c498388ca 0x19f44c3c489130b)) (q (w 0x262610d83490392 0x26244c5c42f1259 0x1a1a4c4c37906be 0x1224225893b10b2) (w 0x65a4c4c21b1312 0x6d40f9805d03a2 0x32433e81690e16 0x74610d8877016a)))) (q (q (q (w 0x262c208821b130e 0x24b20f9c37906be 0x7cc1bc835f0872 0x17cc1bc8210930f) (w 0x261c49d86870b5e 0x7ce4c480c703e6 0x8461a482c30be1 0x260423b85e50fb5)) (q (w 0x185c10886131156 0x1bfc2d084bf0c16 0x17c634d86148bcb 0x7cc30f83490bca) (w 0xde41af892c83e7 0x116c15045e5885e 0x64c49b46ff90b2 0x24de225872c925b))) (q (q (w 0x72410d870f0b91 0x17962f289818692 0x86c34d870f0b95 0x7cc2f289878692) (w 0x262616a86928bcb 0x166a4c6c2890b59 0xa242bd498f8512 0x264e22d84de9323)) (q (w 0xdec170870f0d45 0x1a8e10d80c10692 0x184a0f9c1f30bca 0xde41af82111316) (w 0x17c40f9860b0c2e 0x23ba0f9c1f30692 0x1a1a108c8ab08ca 0x19f410885e59276))))) (q (q (q (q (w 0x17c628383490392 0x7424cac05d05f1 0x11942f284111156 0x141c10d85f1090e) (w 0x1194455898083a3 0x1a6c38785cb11de 0x1a8c0e883490436 0x20c20e8c1f303a2)) (q (w 0x40c1f245e58426 0x185c2df88a50202 0x7440f985070c3e 0x16fc39c88a487cb) (w 0x187c1f280c9016a 0x141c0e886170c16 0xde44c541d183e6 0x25bc31441f38a0e))) (q (q (w 0x141c25f835f03e6 0x7441a487070c6a 0x86c38785c083e7 0x7cc0e8860907cb) (w 0x7ce23c85ba83a3 0x17c614d890f0d1d 0x17c2351c469128d 0x8e434545f18076)) (q (w 0x1b9606e86e48d17 0xe9c25f893709b9 0x74434b861b0692 0x1a0634082a8874f) (w 0x29e05383b706b9 0xd240e48681074d 0x1a24318861b0436 0x29c13f43a783a2)))) (q (q (q (w 0x6d213fc2310e62 0x86c15481af0be2 0xa1c11c86890b9e 0xe9c318861b0822) (w 0x1a2c341423983a2 0x86c32486890472 0xe9c05a80c90c36 0x1d4211cc1d10c62)) (q (w 0x8ac48943b78742 0x1a06134871a8be3 0x144a345c2691011 0x58c48f42b18562) (w 0x1c6e135896c8a27 0x110a116c7d90459 0x10fc3514443887a 0x7b615681ec8d47))) (q (q (w 0xdd420281ef11ad 0x90c24e84dd0946 0x1016076824907b2 0xdf22eac5d50bb1) (w 0x201c0f645d981fa 0x114e21e845283db 0x15940e682a502ad 0x1cdc3fe886f109e)) (q (w 0x228239cc2670e66 0x10bc37185650f5e 0x99c39b87330e72 0x1e6c2dc47398456) (w 0x1ce639c886f0cfa 0x22ac3a8c465090d 0x1ce610887388fb3 0x187c371842f10dd)))))))) (q (q (q (q (q (q (q (w 0x7441a482670e72 0x1bdc09185128e73 0x1bfc437451392b2 0x23e43ea88a70a26) (w 0x8ac13382370a0e 0x7441a483791076 0x53c09c45138e72 0x1be4091825a8def)) (q (w 0x1f2411582a9052a 0xd7c3e483a90436 0x1bf44c3898106f2 0x184a39cc75d046e) (w 0xd7c1d487c90392 0x24e2403c34906f2 0x8dc1a4880712aa 0x1852403c73904ce))) (q (q (w 0x144c39c88071276 0x1a44196451383a2 0x1a44021432d8a0e 0x10a39cc26b11f2) (w 0xea439c4807924e 0x1ce608b837906be 0x202641a810b12cd 0x144a41dc6750085)) (q (w 0x9d437148a78086 0x1ce445385910d22 0x10d441d47398a26 0x1ce628985730e72) (w 0x1f7a41dc0670241 0xde41af88a78752 0x10d440348d7822e 0x19fa403c8d70692)))) (q (q (q (w 0x72433a88090d36 0xd241bc80430b22 0x144c39c880709c2 0x1a2401283a68a27) (w 0x23d42ca43a78a26 0xd941e285b50c0a 0x144c2e783a70692 0x1b1c3fe8956874f)) (q (w 0x90613287d50482 0x902289c94508e9 0x2ac28a42418456 0xe9a0e8c3a703a2) (w 0x86c4a046c7921a 0x20bc0b3861b0b2a 0x7441d380ab0472 0x744363823883a3))) (q (q (w 0x10bc23b887a83a3 0x1054357423987da 0x1056118821e874f 0x14c2357c259038e) (w 0x10a196c1d1065a 0x10e19681d10882 0xcc2196c0030ae9 0x742298c2170426)) (q (w 0x960218689004a 0x13aa021c0c10239 0x119413081d1852a 0x3d4214842b0942) (w 0x1b1e1bd837d05b2 0x1d8a39cc9430df1 0xa8412c84a10462 0x8a411d4763833e))))) (q (q (q (q (w 0x112622482a88453 0x1f561408287042a 0x16403088f10a35 0x8a422081210faa) (w 0x3e408e422982d2 0x179414384488fab 0x201e3ae897c8ffb 0x6d40cbc03b032d)) (q (w 0xa740e5852f0e16 0x5a414082870552 0x1662404c21b0e17 0x15ec1ec88091146) (w 0x942c485910512 0x16142c1858d0822 0x1e62403c8070b2a 0x1e6610d87430f46))) (q (q (w 0x20c23d1c3550e61 0x3fc031829d0a36 0x1f5408e812109d6 0x235e30b860b0c3e) (w 0x23c61e783d50fb5 0x11640ee87a30fb5 0x141c47884d71326 0x235c25f81f30472)) (q (w 0x183c217887b08ca 0x943ae861b0bae 0x18222ebc80707da 0x201c2eb86310f32) (w 0x165410885828baf 0x1b6a2ebc8070bae 0xdda3ccc0d906ae 0xb4426987a3805e)))) (q (q (q (w 0x1ba63748678900f 0xaa246bc15b0af5 0x10cc45345e58bca 0x229e01283790cbe) (w 0x14ca478c97912f5 0x24360cf826b0e36 0x3d407e88f10b9e 0x173a478c11d07b2)) (q (w 0x3d407e890104d6 0x243e26d811d093a 0x10cc4b280510c45 0x23040f7818c9227) (w 0x83415441ef8382 0x137412c829503de 0x244c24c84a107da 0xde4219826b121a))) (q (q (w 0x23c44878961033e 0x17ea0f7c5d7114e 0x14ca453c3cf07aa 0x10cc13586e30ed2) (w 0x175c0cf81ef0c62 0xf3c1ea893c83df 0x1ab449a453387b2 0x139414a84650856)) (q (w 0x1396363848d0d52 0x1b1e15d82b70c45 0x1e42478c17511e5 0xa3429d490f80a2) (w 0xb04192491f8506 0xcbc1be8647069e 0x191e28d87fc864b 0xa5421684a104b1)))))) (q (q (q (q (q (w 0x177435482d908ca 0x15f2493c37d0702 0x24342cc80f5114a 0x10cc13589790dc6) (w 0x7be2eb81ef0b2a 0x235a2ebc0d90bc1 0x18e436d48d78512 0x18e61bc83ab07b2)) (q (w 0xc5400980170569 0x16d249ac2d10596 0x67c27246398c72 0x2e4055863889cb) (w 0x18e6012865f03de 0x2bc05e80ff0c8d 0x47c02d851a9273 0x18e649786389287))) (q (q (w 0x251607f805b023d 0x191a31cc6390c61 0x10cc272464785c2 0x10cc486815489cb) (w 0x2f41578646921b 0xabe1c08441015e 0x46417d82ad1271 0x4660f782af0882)) (q (w 0xb841a8895f0009 0x16310838106fa 0x1eb430480231059 0x1407a80ff121a) (w 0x1772002c0250c42 0x188431683251306 0x86c14684488047 0x3fc486859d0c12)))) (q (q (q (w 0x1884316802301ea 0x7bc31c8005016e 0x12fc0ad40058232 0x2de05c85b48047) (w 0x1b6c1a385d90b9d 0x2dc05583790756 0x2de012865f03de 0x3fe035821b11ed)) (q (w 0x23cc11087a50319 0x24340cf891b038e 0x187c2bc843304d6 0x47c02b806b00ce) (w 0x3f41bc838105b2 0x46600280b70ba6 0x8c2cd87490b41 0x46428389790172))) (q (q (w 0x183a08cc0b703de 0x3f42838979104e 0x2dc00286630b8a 0x1b2a05bc119004a) (w 0x2dc318411987aa 0x4661e7811882b7 0x25e4157c8270c11 0x170407e86350a0e)) (q (w 0x1605b815b000a 0x21dc26685250199 0x56e0028594819b 0xdf2170c2e11329) (w 0xa24066809b06a2 0x86c335870f05c2 0x13942c180250137 0x7bc0ad85990b0a))))) (q (q (q (q (w 0x12fc46b41ef800a 0x7bc2c28507064b 0x14012858902b6 0x7be3e1837a82b7) (w 0xeae10d821d0ad5 0x133613481071291 0xba4216834300a9 0x1aa40f784ea89cb)) (q (w 0x8963cf822483df 0x16a2292c27511d9 0xd541b7459d8512 0x1ecc3e2838086ab) (w 0x18e613a88fa8bbb 0x135c45e887506dd 0x5ac16383f88c8f 0x1aa604f80f082d7))) (q (q (w 0xaa23e1c3a512fd 0x1f1614e820f841e 0x13fa43ac8610bb5 0x14dc1e648d78d8a) (w 0x19416382fa8a6f 0xf640f888c49273 0x2016030880483e3 0xb7c24880410701)) (q (w 0xa2431a49478d36 0x247e28d891e9293 0x1b0a4aac0ef0b0d 0xdfc0eb46c386a2) (w 0x1fe412341d785be 0x9a43b1437f89ba 0x255e209861e8ec7 0x126c34e49598c2a)))) (q (q (q (w 0x16d41ec80e106ea 0x22e415e844b0512 0x18c41f5816907f2 0x1adc33c861b0d06) (w 0x18c0eb495f8872 0xb7c17c81d780b6 0x160c4b2c3eb12c3 0xc924b3c6130c16)) (q (w 0xc9616f89670e86 0x163c4b3c0ff0eb9 0xc964af83250c2a 0x25b616f87430f7d) (w 0x1a1c2c780ff0451 0xc944ac896d0ce6 0x141c3df422992be 0x1d0c30d43258b2a))) (q (q (w 0x141c3a189588f7f 0x257c16f83250f7e 0x202434347bf8452 0x19fc33986150a0e) (w 0x8a611487bf0d06 0x257c114874b0b09 0x104c12086968453 0x1d0c2ca42418bfe)) (q (w 0xb4c16f861b0482 0x173a120c2290872 0x24143a5c5950e92 0x1dea3dfc2290c36) (w 0xc241924809874a 0x1efc28389591012 0x90611482410872 0x10e4404885b0b1d))))))) (q (q (q (q (q (q (w 0x8a412086830c2a 0x6c60d881208453 0xd4409d83bf0761 0x1cb438c84e30886) (w 0xbd415482e11272 0x121c237828d0506 0x1ba209dc21b065e 0x18c41ec80250136)) (q (w 0x19e409d85b50baa 0x26e08b86490d12 0x12fc243846511ad 0x16d42ea815a8483) (w 0x90434b813b0136 0x19e434486490436 0x11d204dc61b0452 0x13742af88a70656))) (q (q (w 0xa0c22581fb0662 0xaa439688ef051a 0x1a5c25f821b0d12 0x24dc46241fb8822) (w 0x7ec2da42e1897e 0x24bc30d869705c2 0x33204dc09b0452 0x123c24588b102d6)) (q (w 0x229439481030202 0x5ae10d881a8207 0x56a0fdc13b0b45 0xb86114809b0f86) (w 0x99c258822b06d9 0x149a170c09b05c2 0x232c25187cf0642 0xc9607383a50492)))) (q (q (q (w 0x36c44f88270b0d 0x55c07a86f90982 0x56c133822b04b6 0x2314191837e86db) (w 0x20541bb849b0946 0xf6407684050956 0x8a414a836c86ff 0x1b0c109891e86db)) (q (w 0x6c402d80630552 0x185c30585a10b06 0xdfc1b682670e7e 0xbea0d8c22902b6) (w 0xdf407a813500ae 0x12a43a8887a86db 0xaf424f834706da 0x3841ec837711ca))) (q (q (w 0xc921b6c21b074a 0x25242dc432584e6 0x4ec081859a86ff 0x263408b88770882) (w 0x18a431681fa8207 0x941b6837f0206 0x15aa081c8770a0e 0x16840a785bf020a)) (q (w 0x239424d81f10277 0x187c14485a101c2 0x141c11481030c12 0xb840d88325074a) (w 0xcf423e409b8136 0x10cc38d81548207 0x7ee0b488b28363 0x1f4a114c8fd04bd))))) (q (q (q (q (w 0x10043fc436d81de 0xb4c3ba8859064e 0xec61d188f886ff 0x24521dfc29f09d5) (w 0x6ec3ef4401889a 0x1584119810704ba 0x1016135807900e6 0x11060b181650949)) (q (w 0x110e31280250c4d 0x33a20dc41b07dd 0x942f3446f8586 0x94488448b8bd6) (w 0x1f04245448f9082 0xe641da83e68917 0xcdc1a243b58736 0x48400f836889c7))) (q (q (w 0x44415a4527817e 0xa3c2d9455f8226 0x137425f850a8ad7 0x10bc21244df89be) (w 0x128c19045b387da 0xe400f82b08dd3 0x474090836906ca 0xadc15c83948e37)) (q (w 0x158441e80188e5b 0x661dc83c30792 0x1566198855908ad 0x8dc14886cd0485) (w 0xcd411180868f7f 0xf9c3cf81510606 0x67402784f706b2 0x5741fb88dd0092)))) (q (q (q (w 0x1f5c377887f01be 0x9b4115810f04ba 0x45c32a814b0df2 0xa44330404f84da) (w 0x196420986630a0e 0x574079825d034e 0x17b417886cd01be 0x13c115823704da)) (q (w 0x3ce16f85dc810f 0x8ac12e81230485 0x54645586568247 0x8ac0d3815d0485) (w 0x196411580f282bb 0x13c136812302ba 0xa2c330404f810e 0x1894079c8f9010f))) (q (q (w 0x102a091c26d009e 0x1b8c043415d885e 0x198c136804f0c4a 0x1894079866285e3) (w 0x1582079c26d009e 0x1d8c085812711e2 0x179c219890d099a 0x49e079866304da)) (q (w 0xcd6027828b0c49 0xa2c10d82410cc1 0x49c17884a70c1e 0x13c312866301e6) (w 0x195407a88a501e7 0x208a093c5c5021e 0x7340d2859f0412 0x1194385815085e3)))))) (q (q (q (q (q (w 0x20d4307821b090e 0x104402786250cb6 0x3ce09380f309c2 0x15ba093c54d0c1d) (w 0xaa42d4821d029e 0x23e4331829f0512 0x13c31283350cc2 0x13e1368405026e)) (q (w 0x183c091885d0cc5 0x251a027c5c5009e 0x147429781ed0436 0xd3c00f88930a1e) (w 0x40434d89330922 0x1ecc17c83810076 0x52c16f86370b8a 0x13c08b80f30cb2))) (q (q (w 0x13e16f83808077 0x195407981470cb1 0x45201dc03b021e 0x1ac0b540f3813e) (w 0x49c01d85890203 0xec1bc83a90cb2 0x162431b8960822b 0x1d1c2e241238076)) (q (w 0x4541f5812300d6 0x45632b803b0b12 0x48e135843311e5 0x71434080790d8d) (w 0x49e2668269033e 0x12ac12183810c4d 0x1bc439f8608828f 0x5464bc80a304a6)))) (q (q (q (w 0x96413382af0df9 0xb841ef8151038b 0x1fc051830d01ea 0xcf445582d706ea) (w 0x1443c883030012 0x2964bc80a5013e 0x162c31388110c21 0x29414a81c482a3)) (q (w 0xb640a3897902a2 0x27c03f80a301ea 0x12440e440a3874a 0x59421440a583f6) (w 0xf84365414782c2 0x9b4379415187c6 0x21820e2c1d903a6 0x13840e241d984e6))) (q (q (w 0x141c49641c58bfe 0x141c47d848a83db 0x86c2a941fb84da 0xb861458602855f) (w 0x17840e2856503f6 0x2c00885ff03b2 0x11020e2c581002a 0x1cfc2a941d986a6)) (q (w 0x584008870083f7 0xc64179433582ca 0x76625f81d8869f 0x240a202c29f0b79) (w 0xb2c231448b84ca 0xedc44683988597 0x15be1d08353021e 0xc561f083e30629))))) (q (q (q (q (w 0xd922a4c0b50a91 0xbbc1ce4581869a 0x177614588748b7b 0x13c60b2815f09e1) (w 0x140c28684bf0a09 0x54005864a8a07 0xabc243450d8022 0xb643a18552855f)) (q (w 0x54213842d0866 0x5940b080110016 0x10cc1574681838a 0xabe008800b002a) (w 0x12fc35f83850881 0x13ac19a81470c0e 0xabe3408465055e 0x103426b89510ab5))) (q (q (w 0x1204181844b05aa 0x5940af846508fa 0x44005801503a6 0xc9c18a43858bce) (w 0x169c0ec83850efe 0x141c22083470d36 0x177c44a8607097e 0x440058015055e)) (q (w 0x9c40fd42af8bfe 0x1774008800b002a 0x180c2ff828b0bb6 0x13b439e41fb855e) (w 0xd4c0b2816310f6 0xa2c40885da82c7 0x2c00a84330aa6 0x1ec2157c1c50022)))) (q (q (q (w 0x59443d814702c6 0x1c2c303416383a6 0x86c40881d90bc2 0xabc2a9855b0c06) (w 0x540b18433085e 0x7142fc80110016 0x3043ae41638be6 0x99c13585e10aa6)) (q (w 0x4400580150636 0x58c2f38295038a 0x156a0b1c1fb0a1a 0x256c21785530202) (w 0x542f98163066a 0x5940b080110016 0xc6a008c50d038a 0xb820b1c5db04ce))) (q (q (w 0x1434202860703da 0x4420881fb052a 0xa54286816303a6 0x304052401183f6) (w 0x59614585e082c7 0x25dc2ef846f0ab5 0x2164283844b12f2 0xc44182830b0bf6)) (q (w 0xaa410d85530022 0x17ec2838416838b 0x86c2a981c50ac2 0xc44182830b0552) (w 0x141c39e41c58022 0x766145856283a7 0x7ee2f6822b09dd 0x86c36084350aa5)))))))))) (q (w 0x158439382a90bfa 0xc1418582bb073e 0x158c00882b50622 0x71415c82b703f6) (w 0xc14188830b0bf6 0x7142b181650022 0x38b 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,262471398990104467995925585926),(1,507921),(2,9335092931777203462169),(6,119860593524869),(8,163),(9,119860593524871),(11,119860593524883),(12,532373460936253588940776251485),(17,1153061709319676061),(18,16979255381),(21,98967322140813),(29,136903425990740),(31,34086941048839),(32,10847149439983603220503),(33,46732801155094),(36,7969961814927749488775),(39,6912925718),(63,136904701436071),(67,138552692867125),(70,1153061708313116883),(75,62870636581021727692275848),(77,1139536064345866327),(78,34086941007891),(81,5050891985199537661183181553033268),(82,454910295165706260),(83,117661972979867),(84,968373436022988947),(91,76473081297118850762317849),(93,1116978479696093205),(101,92914571714612),(102,25388475337673277540712452),(103,59380540940356),(121,963853893275656326),(127,29139809804309),(128,6778331161),(129,131407076188334),(130,8523079697),(138,1121521665768611924),(140,9335047913926496256052),(145,1121523312151003272),(147,8560329674634894262425),(157,6198831172427578671132),(160,972895731106496665),(163,127558852591779),(165,1121515609998917656),(168,9408843898519966613556),(170,140754200363177),(171,136901949825159),(172,1121518367436087446),(173,1139537711398584407),(174,9187519006130528878756),(177,454910295165706265),(178,810728206269186173),(181,6778331144),(182,10773132750418941878276),(183,10773348923201055662084),(184,10773348927599370608644),(192,382835108740366361),(194,810742502202318980),(195,1026919682631073957),(196,1026915284316102788),(197,1026919682362613892),(198,1026919682631049348),(200,2150190453584585897409895756611588),(201,1153061709319626942),(202,32038674249289998237229062),(203,1324114368627269641),(205,810733700538114069),(212,1035923583082487942),(216,1148554809680666774),(219,108308070047764),(226,9408807831785098477630),(228,55531042127892),(229,1769972931565568044),(232,12818833518),(233,9408979025202364735701),(235,31133455808764602470309897),(236,1134987379439861813),(237,8191327264456402321558),(238,102266259734690),(241,37480759142159166512660546),(246,9408979025202230313134),(247,8523413666837587222590),(248,76473782489599973843509396),(249,1148545463832322223),(252,8523505743),(253,5172631008360667382489904929882244),(254,98967321813032),(255,9187437930889862357145),(258,55531511914516),(263,4161134633),(264,136904701681705),(266,1819512527466668073),(271,837766848812695697),(274,139650795970704),(276,8486430124843791220886),(278,828761848916811924),(279,901137),(282,884753),(284,1148554809681158351),(288,140754603188272),(305,12416524340),(317,124258908332187),(318,9408960992110882447510),(319,9224389968032534347963),(336,140200551743650),(341,80273342496835),(344,32039670540121858879045636),(345,15436079171),(346,887298196832829572),(347,896305396087570564),(348,950348591616016516),(349,124804368744580),(352,6778675277),(357,9298226492169678004396),(361,140754200363189),(362,116561924366468),(363,125358017388676),(370,12027736550504854511622),(374,1134986279256465449),(375,126457663250566),(376,1044962119492427926),(378,1783483730447679532),(379,47833319546887),(384,15053020595190753755202),(386,923326993851793540),(388,56630687637529),(389,932334193106534532),(391,1121523864859648153),(392,986377388634980484),(393,207994783005536658841307095046),(400,972894631594926228),(402,1121521665836490905),(403,140204713124045),(404,1035946675980648595),(406,16644177982),(407,8523538511),(408,1842030525603495980),(423,6241755206),(426,990912329042010308),(430,981902380739747986),(432,1040435979876712617),(438,8449568153646822473861),(447,1153061709319970997),(456,69521167678161807784345734),(467,572017632728301606),(469,11275468849),(472,9408979025201223631001),(474,9371918885175290282134),(475,122060220833945),(479,8523726879),(498,98964569751593),(500,140754200232105),(503,15436906723),(505,55529968107557),(507,999917878961823879),(509,6789217068520378638418),(510,1067408641587847209),(512,69827377799253),(521,8523669591),(522,806241651421102225),(524,9187509971986594873396),(525,128108407316679),(527,576949881743031782161312530582),(528,139654889193525),(529,131404995559591),(541,77380661420840224363823310),(545,1139528367697461300),(546,8523726907),(547,62267022343054938212581510),(548,1819524075559977004),(553,37782953636014084101144582),(554,8523669542),(555,13429788191944442740780),(560,130307430383788),(561,138554371571884),(570,13503584176538181550126),(574,131407076245678),(575,139654017433774),(581,959366238378950809),(583,9335034403677772824780),(587,1135000023152123989),(604,90712930852872),(608,16711590021),(611,1121523865060016152),(612,1144052860663316666),(614,127004935659667),(617,8560320698775009263749),(620,393261),(623,139104865845468),(625,16040730828),(626,69823804943402543954854023),(627,55531042136100),(632,127558718431395),(641,1148554260395049150),(647,1769950938648330244),(648,9372067511108141121686),(649,311994441502579288907440308268),(650,16711590036),(651,486444288650321940),(652,1751958533056086060),(653,1823994134176776196),(654,1842008532686258180),(655,7748447747163028619411),(656,3318025),(657,3318031),(658,1121523315305160857),(659,50583239335941),(660,968375086901174407),(661,3252517),(664,224857241894961),(665,1139532216055480348),(666,15369412777),(667,2515281262251981731506388558430236),(668,137454121820307),(669,1819512527466643500),(670,104465953898643),(672,3318087),(673,14942340130748496445506),(674,1121523864859771033),(675,3318109),(676,14647097636781151133702),(677,136349105725449),(678,136904701575337),(679,80273342496875),(681,756685010740740136),(683,9408979025193572409412),(684,307042076882518952194490089516),(685,1026900988382969956),(687,968382232652865668),(688,954843394345042004),(689,1134987379439861884),(690,1143994578694602878),(691,725163654659670032),(692,12148088996),(693,217711691776046),(695,1035946126090641542),(697,55531176370196),(703,15053020596840490975298),(704,50583239294995),(707,684627416702812184),(713,47831507476487),(718,116558702215221),(719,1040435979876663446),(723,963850593599782998),(729,1121527164602982598),(733,1071984270167023791),(734,69521425950599287017750662),(737,80273342496798),(742,12147957908),(746,1153060607123431581),(747,64381941429492603098791988),(748,47834258989081),(751,1035908187637710950),(752,810728206269186100),(753,76171514145718916993065096),(754,222108462858293),(756,1126026365982359730),(758,140754200232117),(759,16912711733),(760,125906229338245),(762,128106796458149),(763,950360688592978068),(765,136354073264332),(766,1026940575633997924),(768,1148557008368713906),(770,12147990681),(774,136349710737540),(780,815244451555491975),(785,1044962122311188649),(791,101165137125479),(796,1153058408100077721),(797,9445872497405791477908),(798,9335097462319832539309),(800,9408668237791386419350),(801,76473819184912146277613718),(802,1035926876180766772),(803,633901773896604304574244364498),(805,136349240836228),(807,1035926878865449012),(809,69827243597894),(814,1044962122311188615),(821,26391030702085),(827,1134991228670017588),(837,1044931881915850887),(839,1783483730783207455),(841,626467786025566774630070681732),(845,6912925778),(846,9335178537559157022773),(847,104465954152598),(848,8560320698774942154901),(849,33551491928950896100589612),(850,59380406591524),(851,563005484463202345),(852,6641530511650326749316),(853,9408812373322977894598),(854,1071984270166614182),(855,574461608994011161171470721160),(856,8449599696438547349637),(857,1148557009912430812),(858,68725315903508),(859,136904768659609),(860,47833453682713),(861,140754603188444),(862,101715093651496),(863,1148557009912398040),(864,9298203974172413624516),(865,5838675987),(866,1564720),(867,70126220694607953212260484),(868,9408668239440653861014),(869,981897982156111924),(870,689132662241525788),(871,9371635122109512581172),(872,262470492037476332793191841836),(873,828760199313670279),(874,101167217672339),(875,117110337872019),(876,1134975281657094169),(877,9335025395928627650708),(878,62266173671216612128178312),(879,1071984270166769833),(880,855785096015585430),(881,1148557009912398008),(882,8117288054694513614981),(883,1044936279962443912),(884,972894631259168916),(885,8523571262),(886,116010826121366),(887,136901949825174),(888,959367887847833757),(890,68916815471344631917691028),(891,65288783368158364619120776),(892,12349513876),(893,1143998428126150782),(894,136901613223960),(895,9408979025202163212450),(897,7969822186296669437973),(898,65288783422205409042309253),(899,1035926876180856884),(900,136904768684213),(902,138548666081304),(903,8523218975),(904,1613894),(905,83571406872600),(906,55531511914578),(907,1153061709319880926),(908,1787965337157812228),(909,32039928803546090067664916),(910,9445881522748464136354),(911,76171071437359852419358856),(912,454892702644117542),(913,9335097462319832473764),(914,6778691654),(915,8389435477),(916,8523825183),(917,136901345706132),(918,67103352950414751847989380),(919,486444291267928132),(920,137454121795771),(921,101167217746067),(922,9408668234492650209430),(923,101167217746053),(924,6789217054229545582616),(925,46734747738180),(926,1153058409375523029),(928,1148555905367113890),(930,9999425544),(932,47831507525657),(933,136349643104297),(934,1630216),(935,13354999833),(936,1957936),(937,1134992876326592597),(938,810695766380544025),(939,136904768684185),(940,14647097636780345909273),(941,68727664844892),(942,2751668244),(943,69827377799260),(944,9408965508355497230498),(946,1144051206965936180),(947,1026919676791791668),(948,10133643284),(949,101167217917973),(950,9335178537557612666933),(951,12349513892),(952,9445854479708478316696),(953,136904768675993),(954,16711590052),(955,8523669545),(956,125906430894253),(957,1121523865061073049),(958,68726255484964),(959,1148557009912447198),(960,117658214178902),(961,16644038781),(962,1122374),(963,46733807820820),(964,9371648620261259378708),(965,1153061709319880894),(966,98964569841716),(967,9999425558),(968,117661570228358),(969,990910679573217350),(970,3556974597),(971,1121523864994226360),(972,1139529467276009619),(973,55531042127901),(974,8523825255),(975,17047216301),(976,1044962122512515238),(977,8117540287062857785477),(978,117657945956485),(979,118761685827731),(980,136353871487108),(981,954810955395702807),(982,207993875794555024665588318212),(983,109413756452999),(984,139654017376430),(986,262470492369526738817313349636),(987,69521019982594984262156422),(988,137454121533523),(989,9298203974172413362340),(990,8523849831),(991,6789217068524472606804),(993,140754200207513),(994,8523210793),(995,7969822190145161576581),(996,1121523316177961144),(997,138001058799764),(998,1035944471051493460),(1000,1040432680938946695),(1002,47830433693715),(1003,101167217893526),(1004,136904701681712),(1005,981897982156013608),(1006,59243416400319521383055493),(1007,136904768684201),(1008,8523849759),(1009,97318457376933),(1010,1958125),(1011,136904567357609),(1012,954848893111279751),(1013,119311306506264),(1014,1135032458745126981),(1015,972895731105456151),(1016,101167217918085),(1017,563009333827960868),(1018,46733807820825),(1019,6789217026189180969028),(1021,1153058408234655928),(1022,222109872504885),(1023,139104060407987),(1024,9335079442972044320940),(1025,1130522268155822230),(1026,22541934731269),(1027,70126147164368727669645445),(1028,1121523864859746457),(1029,46731324760083),(1030,572007735915692052),(1031,9408956492909435797708),(1032,12147040281),(1033,16644038719),(1035,9371972915174934093956),(1036,101166211055763),(1038,55531041792025),(1039,1941614),(1040,140754603188334),(1041,8781695141205238923414),(1042,107),(1043,2751668246),(1044,8389484636),(1045,8389435440),(1046,4563738649),(1047,12148048020),(1048,222108462784558),(1049,990910129817288852),(1051,1116979029519540358),(1052,108312969494662),(1053,1677885457),(1055,3221610527),(1056,981902380337037398),(1057,999917329072046230),(1058,990910129815887880),(1059,1139547059999326365),(1060,999917878961037335),(1061,8412688192243149996164),(1062,8412679160296561352741),(1063,1121521663688933544),(1064,999917328065020051),(1065,572003886081220633),(1066,1121517267924459668),(1067,92369446740008),(1068,140204713124076),(1070,8523161631),(1071,65288783422203759506407569),(1073,999917328870326343),(1074,959366236432547868),(1075,9445881521098660233422),(1076,126452360929310),(1077,9371648620261259255829),(1078,32039855016569794759639046),(1079,9408979025202096021672),(1080,117656267702320),(1081,117656267702313),(1083,67),(1084,1148538315999994054),(1085,1121527164670107874),(1086,14966907031),(1087,1153058408234418329),(1088,8523710567),(1089,6912925704),(1090,7969822200040766210183),(1091,999917878962176153),(1092,572003886081220628),(1093,7969961822626411495577),(1095,69521204589670402033369222),(1096,5839118404),(1097,6913015887),(1098,8523669566),(1099,8523669535),(1100,7969822190145161560199),(1101,1121526065091354820),(1102,972895731307823254),(1104,1121523316177813639),(1105,140204713124060),(1106,69824827088918),(1108,11879170156),(1110,1153058409308528824),(1111,122060287959187),(1112,454892702778335252),(1114,76170886956420412948971652),(1115,972895731307823239),(1116,59380540940324),(1117,1126026915805282482),(1118,990910679573217413),(1119,1076464776895651990),(1120,8560118009301034123397),(1121,7822122094977765023765),(1122,1139548160517644445),(1123,972895731106570390),(1124,954848886466486293),(1126,1148557009912316094),(1127,9408879927867479834831),(1128,99517547618454),(1129,1153058409308528856),(1130,999917878962176135),(1132,1121518367436087431),(1133,70126147164364328817426564),(1134,972895731106242695),(1135,71637304344289428509073540),(1136,116010826244244),(1137,65289853454972069885452436),(1138,9335025395928627650713),(1139,1139528917520195737),(1140,1139548158973681773),(1141,999919528296767623),(1142,1121523315305283753),(1143,901161),(1146,47830836387860),(1147,238717171281338376),(1148,1148557009912266936),(1149,1153058408100200601),(1150,126457663250599),(1151,101167217746073),(1152,1040432680939102358),(1154,14295670937),(1155,7969880750134456926341),(1156,139652943691981),(1157,1157547714412134591),(1158,136904701190294),(1159,117661570228375),(1160,981901280825409620),(1161,9187519004480455909527),(1162,69827377856597),(1163,71335183677961894102401192),(1164,8412526029114077519893),(1165,127008962560169),(1166,1121513417351659677),(1168,981897982155882520),(1169,47834460315673),(1170,1071983720075411495),(1171,8523224515653237661718),(1172,16040902799),(1173,1044962118283944007),(1176,139648446742581),(1177,6912925764),(1178,1031444175731146949),(1179,1941545),(1181,6912925781),(1182,981897982155915292),(1183,702609372504858647),(1184,26391030824985),(1185,14942159951025515151364),(1186,5838675975),(1187,161635122208808),(1189,1144000075715551317),(1190,6912606255),(1191,9335178526562966929580),(1193,75564874290398735776366746),(1194,64381978300462753186365464),(1195,1144006671241764904),(1198,9371990951566763212966),(1200,3800470679780835262489),(1201,16913465397),(1202,3800484190579717373977),(1203,3557105689),(1204,77682892794679635838574742),(1205,7342632901535245418628),(1208,314470321581096005162735452204),(1209,1121522215793655977),(1210,262463237929012188374643032068),(1212,140754200354985),(1213,16644276277),(1215,140754200232089),(1218,140204713123949),(1220,5132024103121443089840328007811204),(1222,125354795368501),(1223,10469416990),(1224,85772107948056),(1226,4697956359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752305,get4 s2752305 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752305 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x250a157c22b0c01 0xa5c14d853b1016 0x161c2e18527051e 0x1bbc1d1856101ea) (w 0xaac2a7864b073e 0x158c00c81c5052a 0xad415d82b9055e 0x7ec32540198022)) (q (w 0x4415c82b70032 0x192a0fdc1650033 0xa540fd8563119a 0x23e432542e1838a) (w 0xb841c584a5049e 0x12fc00882b90576 0x7b2127c1fb0ac6 0x154c13581b10dc2))) (q (q (w 0xe7c2b080c10eba 0xadc12783990bf6 0xc44182830b0572 0x17840e282950022) (w 0x660fd85630032 0x141c0e2c3a312fd 0x7ec2b1864b049f 0x7ec00c858683f7)) (q (w 0x156c40e85528033 0x119443d85b30866 0x158444b84eb0bbe 0xaec1f3872d073e) (w 0x4418582b70622 0x642b285c3053e 0x7ee21986c68033 0x192a00cc0190c95)))) (q (q (q (w 0xc1400c89210746 0xb8600883110616 0x50615c82b70281 0xc2c18280191242) (w 0x6617080110622 0xb8605880bf0a35 0x10a4212820708fd 0xc561cf8372840f)) (q (w 0xee41e4886506e9 0x1fcc0b385688637 0x440fd4335889a 0x101621a86c0870b) (w 0x15c19a85e30bf9 0x18042b1831b05f2 0xb7c15d84130aca 0x32c2b083850bbe))) (q (q (w 0x210415a82b9046e 0xc44182830b0032 0x24f218dc22b0022 0xcd611582670de2) (w 0x132c1ef874506e9 0x10bc1034385827e 0x158a157c09b055e 0xaec19a82af070a)) (q (w 0xc6c2a9806b056e 0xad415c81ff0b0e 0xc1418580191082 0x177a157c0110622) (w 0x161c03582af1106 0x210415c82b503fe 0xc44182830b0032 0x7fe18d85530022))))) (q (q (q (q (w 0xc2c00c893b1081 0x177c0088311060a 0x17f2157c1ff0ac2 0xc6e225844d1136) (w 0xabc18d83c3099d 0xaec11584a5096a 0x158c2b082b9056a 0xc4400c81ff091e)) (q (w 0x7fe008830b060a 0x942b1816582ca 0xc1418580191082 0xc3a157c0110622) (w 0x177a18dc15b0866 0xabc2b0831b0d36 0xc2c00c884103fe 0x158c0088311060a))) (q (q (w 0xee4267433582ca 0x158415c82b506de 0x1134008848d055e 0x12444b042b98ac6) (w 0xae41d283858b0e 0x6442081ab0556 0xcd415d84050ab6 0xc2c15a82af0ac2)) (q (w 0xae60088311060a 0x4415c81fb0bbd 0x141c31c838483f7 0x6ac15584130aca) (w 0x7ec18d85df066a 0x21040ff82af0ac2 0xc44182830b0032 0x26c0ec41fb8022)))) (q (q (q (w 0x104c2ef8207085e 0x178415b82bb0aca 0x7ec157856103fe 0xc1418580191082) (w 0x10ea0ecc0110622 0x12fc2838693085e 0x7640b285630136 0x7fc157856103f6)) (q (w 0x6442082b50576 0x4418883050616 0xc4c09041658c96 0x38c2d341d9823e) (w 0x42c30c41fb81a6 0x41c08585a683ff 0xc842fa83728557 0xae62738362855f))) (q (q (w 0xe8c3bd81bd0269 0x100c192426f84de 0xe94139880911c6 0xaee31a86630d9e) (w 0xc1613888e11095 0x3d4188c04f0ce1 0x12cc0dc825d0a52 0x8f42b288ed0d0e)) (q (w 0x5e4138830501b6 0x1ae42e9423d82f6 0xe7c338859905be 0x1dac08d43058cc6) (w 0x243407a82710456 0x24ac243411b8c6a 0x15c0e3820d0702 0x24340cf80f50236)))))) (q (q (q (q (q (w 0x9c4219839f0ce2 0x8f418286870c6a 0xaec2cc86350cc6 0x1d7430f411b8d2e) (w 0x166411582430156 0x18d415d811b0eca 0x259c30f411b8d2e 0xcc3d1423d8b32)) (q (w 0x26419c809284e3 0x14241ec89308127 0x9c61d2827111f6 0xabc25188850f6d) (w 0x1f2430386fb0d6e 0xe9411b82710316 0x62c07089308317 0x62e34b823d04da))) (q (q (w 0x8f607a810f0621 0x4d412f80e5102d 0x1adc21a81b9047a 0xe944768687046e) (w 0x6e60c5869704ea 0x62c0dc81bd0d6d 0xd4c18a418b8d2e 0xcc01783148373)) (q (w 0x13c343402f86a6 0x166411b80fd02b6 0x4743f782f28067 0xdbc15e88550156) (w 0xcc338839f06a6 0x62c34b859907b2 0x46c49884210ba6 0xcfc1ca40338cc6)))) (q (q (q (w 0xfb40ae411b884a 0x62e07085b882bb 0x6f613683a50265 0x1d6417a868f041d) (w 0x83e2e08285051e 0xe6211ec62d0c42 0x82c04742718212 0x1b2c1ea836e8417)) (q (w 0x23340c983e1126a 0xd4c1cf86330a0e 0x94c3a783988577 0xaec13686090b0a) (w 0x1cf41a9839f086a 0xaee31985070ff6 0x94c252841b0731 0x1fec39e84bf0496))) (q (q (w 0xd4c1cf86330a0e 0xf5432342538576 0x23340c983e10d96 0xe7c1a982bb04a6) (w 0x94e3198507097e 0x141c0c981190d75 0x19143aa42bb8c66 0x189c1d2858502b6)) (q (w 0x1762182c63304a6 0x141f78601068e 0x18cc37e826d0496 0xaec12986270b82) (w 0x16319830511f2 0x64a129c45b10b1 0x141c2ed81190dfe 0x18cc28380050d76))))) (q (q (q (q (w 0x46642c8632800b 0x5443bf84650901 0x14221844b08b2 0x18a208cc1190c66) (w 0x46431287670aae 0x18aa002c0050c66 0x151208cc31b0826 0x104c315815b085e)) (q (w 0xde422180050c6a 0x46404d41938c66 0x110c00286350326 0x18d208cc63306f2) (w 0x56a0c9c0050826 0x18cc0c9862b04da 0x13ac31a41198232 0x1431a864f000a))) (q (q (w 0x1431a878d0822 0x64c4bc862a8327 0xbc43d888228577 0x7441b042f1871a) (w 0x188c21584a108ca 0x12ac31a819f05e2 0x64c31580050866 0x153415d81190c4e)) (q (w 0xbe208cc1930c56 0xd4c03588270fde 0x3c20e8c39f0327 0xf9431a40f1800e) (w 0x1608c8609000a 0x1c9c08cc4190c51 0x46215dc005096e 0x46600284b70eb6)))) (q (q (q (w 0x18a4163806305f5 0x188419784190f6a 0xef41e384b70c5a 0x189208cc0050232) (w 0xa4436642bb8576 0xc160a88396858f 0xbbe43c88eb05dd 0x1c62105c3430415)) (q (w 0xe52188c06300b6 0x32c304431386a6 0xc4e1cf8312862b 0x1ac2c981d91059) (w 0x128c12b839c83b3 0xc6e3ac85c084af 0xd9a192c3031211 0x860b882c50042))) (q (q (w 0xb92197c2bf0e75 0xcd617982fb007a 0x97219cc2eb0731 0xc821a1c2330222) (w 0xd7c31a8305058e 0x141a983a1021e 0x14243e142c78c62 0x1416384e10996)) (q (w 0x1ef400242c78c62 0x18240808628860b 0xc14315843311a6 0xc1616385850e7a) (w 0x1426584e10a11 0xc9416b4305860a 0xd9e07585d686c7 0x23640ac809f056d))))))) (q (q (q (q (q (q (w 0xc1431843858626 0x3c600780f0860b 0xc16182839f0c61 0x20ca1cac4c510cd) (w 0x9ac39a42d185a2 0x1ac04b86090442 0x176c41d81210ada 0x13dc12f40978156)) (q (w 0x1340258096877b 0xd9c2af831f116e 0xe7c45e885506de 0x16141dc81510bb6) (w 0xf242d18353058e 0x12e31883050c6a 0x12c026c0050c61 0x22f41c288548097))) (q (q (w 0x18c404bc353073e 0x12e2ed83b90096 0x47405587110371 0xb6407a82c70b0a) (w 0xc4e318831302b2 0x11fa18fc7eb06e1 0x9d42cb43678412 0x119449243718c3a)) (q (w 0xf1e10d88ef0366 0xe041bd84910081 0xdee11b86768083 0x3ec4ba43df81ce) (w 0x3ec38c43e581ee 0xd9c213440381ee 0x9fc12182510542 0x95428f440d8456)))) (q (q (q (w 0x98220bc22b0486 0x10660d285bb0412 0xfb4214833d0819 0xd5c24d81cf002a) (w 0x90a206c0a106b6 0x9fa128c22b04a2 0xd6c1ab849b07da 0x944206842684ff)) (q (w 0x9461f680a104fe 0x944252874112b9 0x75400a83ed0456 0x8fc3dd41d5839e) (w 0x75420b809f0d3e 0x129413d84c304f2 0x8ac1f681cf04a2 0x8fe14885a883ab))) (q (q (w 0x5fc12380db0d41 0x8ac1f681a503ba 0xd9a128c1d5002a 0x28413084a509f6) (w 0x10a419e822b013e 0x2861f68251084e 0x1e4213cc17f048d 0x9e40ee84190222)) (q (w 0x10a4213833d0142 0x3c00a81d504a2 0x11fa00ac22b07da 0x109c02882e90832) (w 0xfb411581a70852 0x158401285a68143 0x91a050c0150142 0x2840eac1830d42))))) (q (q (q (q (w 0xada050c22b07da 0x5840d381d583aa 0x8ac1f68427084a 0x29c4a94161802a) (w 0x180425f84790542 0x8ac1f6863d0142 0x60c16a40a182c2 0xc1c23186c10812)) (q (w 0xfb43a084a506ba 0x29e05080150456 0xfb40bf86a104f1 0x1ec421442518456) (w 0x9ee0b083ed034e 0x9ec15b830b040d 0x944053801507da 0x10241678462814f))) (q (q (w 0xfb405381830816 0x10a2050c2510142 0x69423d8419121e 0x58411583ed0142) (w 0x134c15a40a18022 0xadc0c180a78816 0xfb42138425034e 0x5860508011002a)) (q (w 0x29e053818302c9 0x5fc13c836b0815 0x1ec427d82a1094a 0x10a4028841904c2) (w 0x8ac1f680a7034e 0x5840508011002a 0xfb400a80a68143 0xbac32e40a78022)))) (q (q (q (w 0xc441c824682c3 0x60c00c4031856a 0x8ac0a380310816 0xfb40508161002a) (w 0x5411581d48063 0xc41f68161014e 0x13c446d40158142 0x29c00a800b02be)) (q (w 0x2e1f680a102c2 0x6200ac85d0b9d 0xc3423f40318686 0x5434b40a18992) (w 0x51e08587d0814f 0x8ac2f8826502ca 0x3a40b2415f81a6 0x57c37c40d781ae))) (q (q (w 0x12e441740e984ca 0x3a42ca806b0436 0x2c21784310c36 0x3a42ca806b0e8a) (w 0x2c218842f0c36 0x3a6055875c8017 0x57e2c480250b15 0x5fe30780250c21)) (q (w 0x75625284fb04c1 0x16aa128c935080d 0x19b213cc66f0526 0x187213dc65f004a) (w 0x237c0ae427f8516 0x10bc1f6893504a2 0xad606d895484a3 0xb5640285930e31)))))) (q (q (q (q (q (w 0x14a408884470f4d 0x15ac109894c85d3 0xaae08782aa8617 0x1b9215ac0e70569) (w 0xd6c138435d829e 0xd9e283837e84e3 0x46a1b5c43d0ab1 0xb6c1c0411b85ce)) (q (w 0xae616182b885b7 0x75a1bfc6e70d5d 0x20a42b541d780d6 0x165c06086328703) (w 0x102e00882a0880f 0x16f2006c00d02c9 0x96a206c00f0222 0x34c2b1441789ee))) (q (q (w 0x7fe0ff841b81c6 0x638a80010149 0x99c1e288ff0b6d 0xee41ae44258d2a) (w 0xbdc44880008857 0x193434680018586 0xbde30e867b0692 0x10bc21dc69b0d09)) (q (w 0x10f634a834905ee 0x2ac06f875306c9 0xd2407e86f90b2e 0x3f634a800504ce) (w 0x157404e829b08e9 0x1942a1851d0392 0xeec1e0857f00ba 0x1c5417d848705b6)))) (q (q (q (w 0xd24326868d01fa 0x2c33d861d0436 0x174434a80050d0a 0x24ec342800b0fda) (w 0x19634a843d000a 0x19ec1d484250e29 0xd241af83790016 0x138428480050bda)) (q (w 0x1a1204ec69500ca 0x19404e80fd8826 0xbdc21780fc813b 0x19634a8065013a) (w 0x101a04ec75d0c39 0x165c1d4809d0e12 0x19434a835f06f2 0xd24000406586f6))) (q (q (w 0x2763ec867a8003 0x86c326868d0002 0x19431986950c3a 0x61a4843b0156) (w 0x187410d85730139 0x24ec34280010d2a 0x16602c81b28003 0x158a000c4970001)) (q (w 0x158a032c07500de 0x25aa037c10d0212 0x27611580e301a6 0x1a52037c17900dd) (w 0x1bc13740fd8e56 0xf7c33080010cde 0xda2037c0fd0d2a 0x7fc03740fd8fda))))) (q (q (q (q (w 0xd2c1a6886c80df 0x9720ffc36906ca 0x12420d426f8456 0xe8c1398133026e) (w 0x1984000866f0d2a 0x4337810f07be 0x12e216dc3df0cc2 0xb641cc85f705da)) (q (w 0x15c037861d05f2 0xe8c16d81250252 0x1984000866f04e6 0x1b54032412587be) (w 0x9cc16d8129024a 0xafc1b540658d2a 0x11ac14683690506 0x1a1410d8489090e))) (q (q (w 0xe8c07e83f10f92 0x16dc1e280010cde 0x187409a80ab01be 0x19bc1d1827300de) (w 0x43c1ef86610002 0x4337869500ca 0xc82032c3df0cc2 0xe7c0a8806f81d2)) (q (w 0xc1431a863102b2 0x3f607a862506a6 0x1ac38a80210359 0x14ec10a82a903ee) (w 0xa3c2c982e10a5a 0xd241b286210c5a 0x110c3128001050a 0x20ac02640218c4e)))) (q (q (q (w 0xf0c010404d8436 0x12c312402186be 0x134314404b8786 0x12e0258004824b) (w 0xe02094c7290b81 0xa3c0b682130a56 0x18a4226877d0912 0x6ac02580050fce)) (q (w 0xcec174416d8036 0x14a42f087a7115e 0x23741de88d4835b 0xfa40b285090226) (w 0x9ac0d684a30466 0x5b60b680050996 0x14265850912fd 0x1f1418d82f4835b))) (q (q (w 0x161448a81e7050a 0x1824310862d035a 0x18d4182862502da 0x8f400241ad800a) (w 0xd4c3c7832083cf 0x16140f3862501fa 0x6b40a8816d0c12 0x128c20b897e81fb)) (q (w 0x3f4087826d0732 0x1fc47e40fd835a 0x9b44bf84f704be 0x6b607e83930676) (w 0x16140f3806f0c49 0x5b43048151035a 0x4a2037c0fd071e 0x1bc07ec635096e)))))))) (q (q (q (q (q (q (q (w 0x212417c406f800a 0x1d341cd4129904e 0x1614087806f00ae 0x182403780570252) (w 0x12a409a415182da 0x18d40ff808d0156 0x1194234864f00ba 0x12c316848705f2)) (q (w 0xe5c163862502a2 0x18ac087839b05b2 0x86c0268629085e 0x236037816d0c12) (w 0x2342c2806b0251 0x236037816d0c12 0x4a6189820f0c49 0x1bc094808d098d))) (q (q (w 0x1884316816d0c12 0xa440ec406f800a 0x8431380050c42 0x18a2010c00500de) (w 0x15343f3862b12ca 0x189c31080210c12 0x32c313402180de 0x1f24383408d80de)) (q (w 0x234304804d0c52 0x189c1a480210dfa 0x3d41be408d80de 0x1b341b98135068e) (w 0xfac1fa82bd0522 0xc3c21a8629089a 0x182435e85250c56 0x15c0108585000a)))) (q (q (q (w 0x234312806f0c4e 0x168c36686f68197 0x23402b80050522 0x161406580690ada) (w 0x23601086fd0042 0xbe2065c0210df9 0x13430485250c8a 0x189c04680210b0a)) (q (w 0xbe2010c62900de 0x843e48645011a 0x8603786270196 0x86c31487d90e0d) (w 0xe943128349009a 0x1be01083a30c4e 0x23631a89130361 0x189c312806f0629))) (q (q (w 0x1be01083a3074a 0x23430482110249 0x46431a408d89c2 0x2362c28627011a) (w 0x32e010839f0575 0x18d2092c2110c11 0x246a065c08d0196 0x494094c1b1071a)) (q (w 0x189406587270c52 0x84002808d073e 0xe7c3938624811b 0x1782065c021000a) (w 0x1b7c3d287af0146 0x25e4135836109ea 0xea408c86350362 0x182421980cb0c4e))))) (q (q (q (q (w 0x12842c28021009a 0x1bc04683ed0c52 0x23616e82f2809b 0xbe2051c0cb0c51) (w 0x191431083eb03ae 0x1bc2c280a30c4e 0x28e026862b0c52 0x102065c20f0c11)) (q (w 0x1ac031850f0a5e 0x13c17c894501f2 0x1bc32285850c42 0x12020c04d0c56) (w 0x44400c40f981fa 0x5dc0be87350033 0x1c7c250840f0a52 0x3f61358435080a))) (q (q (w 0x66423e87410a09 0x1cd4150838b06fe 0x5dc22e840e8233 0xaf407e83030232) (w 0x15c033856d05e6 0x10d407c826b05f2 0x8400284cb0bb6 0x28c026806f0b0a)) (q (w 0x18b406580410c4e 0x189403785850c42 0x840208627073e 0x1c641854067800a) (w 0xb740ff80bf0162 0x12c312806705c6 0x18ac0208627073e 0x18b40378585009a)))) (q (q (q (w 0x18c401080050c42 0x7743a08730800b 0x10616c88508043 0x1c52025c30d0729) (w 0xf14330404d8562 0x1be040809480cf 0x592040c3e3101d 0x194c3ce40a38672)) (q (w 0x3e608683388197 0x122a07ec7cb0009 0x34c0b241198456 0x433041258486) (w 0xf8402541518cde 0x3ac06c81648097 0x66089801882db 0x5de002819b1185))) (q (q (w 0x16a2032c0650b2d 0x10220cdc3c30792 0x10bc1f6815d0596 0xe8c0a84185830a) (w 0x120d6c7570d6e 0xec2c441b18516 0x766108861083af 0x22820f3c00b0361)) (q (w 0x1872107c61d0e9e 0x1f9c0f382158422 0x6b60d68596847b 0x6b2139c9131219) (w 0x5a0d6c42f03ce 0x284262823904a2 0x73c0e683ed0a72 0x83a050c00b030a)))))) (q (q (q (q (q (w 0xea405081650516 0x1413981ad022e 0x10bc1f6887b0016 0x1fc1ce40a1847a) (w 0xc0c23f81d509f2 0xd6c20c84a5116a 0x58400c81650466 0xfb443d80a1073e)) (q (w 0x1402050c23d085e 0xe1c1c1825b0956 0x843a082a10946 0x8621783ed03e6) (w 0x5f40c2c28b0429 0xb3c005800502ba 0x82c43d41ad8142 0x254003842f07da))) (q (q (w 0x10bc1f6887b09c6 0xa4091818483ab 0xfb40d686c11072 0x2840038009085e) (w 0x19c2050c00b000a 0x4a4178418590e6 0x67c3f3891b04e6 0x4a621783ed04d6)) (q (w 0x167a0d6c42305e1 0x7541c383ab0d8a 0x134411181e79176 0xa401684090e46) (w 0xea40b088ad1072 0x2c4c480090f92 0xfb421780a10252 0x9c3f181e68013)))) (q (q (q (w 0x57422d84d10056 0x262412b80091136 0x81c0d28303067e 0x22b41d481ad0852) (w 0x10bc1f6887b0f92 0x2600581290142 0x6b60ea83ab0909 0x112c01580270fc6)) (q (w 0x21ec232889b02ba 0x284094800b1312 0x6b2013c3ed085e 0x1024391844b0446) (w 0x9c41c8029005a 0xcfc1ce898906b6 0x81c0d282550606 0x28443d84650852))) (q (q (w 0x584004800b0252 0x16fa004c42f07da 0x121410d861f077e 0x1ec40e689170896) (w 0xfb443d84650012 0x260058129085e 0x82013c21102fd 0x9c00486bf04a6)) (q (w 0x284008842f0252 0x5fc01281848013 0xe8c01d86e30252 0x10bc004826d0eae) (w 0x4a40ec40098142 0x14e440381648043 0x73448b84d109aa 0x5841a9811b08fe))))) (q (q (q (q (w 0x2c094839f0e7a 0x82013c3ed085e 0x8600580a102b6 0x1adc01081d3004d) (w 0x10bc1f6887b0012 0x14f40b240098142 0x188c1c682728043 0x13d412c80278942)) (q (w 0x1f7c0cf826b12d2 0x97a015c43302aa 0x67c1358259004e 0x1712013c4330fbe) (w 0x834243402d8e1e 0x8b40c640a188ca 0x11c363809f0f3e 0x28446081c1038e))) (q (q (w 0x1284480819f0022 0x9c10487b10c46 0x9ac21980090056 0x83436280268057) (w 0x1e7c121818c808f 0x23040e082b7013e 0x67c1358011008e 0x9e0288433004e)) (q (w 0x48c0e0822100f9 0x11e0cf826b0866 0x11c0f48785038d 0x9ac00882b7099a) (w 0x11e16c8433033e 0x11c3d28175024d 0xe3424c80270ec2 0x208c356887d00a2)))) (q (q (q (w 0x1f7c01586df084e 0x44004826b033e 0xd3428d40278866 0x16c03187fd0392) (w 0x12015c2c305f6 0x3540a040478512 0x6e2028c3531096 0xce4028890701ca)) (q (w 0x1461a983a50012 0x59203ec6f90009 0x38c06982ab0fa2 0xa442d6409f8456) (w 0x55c3cf884e8143 0x46e07786f881ab 0x142051c0190145 0x28a028c011021e))) (q (q (w 0x48e1ec8799117a 0x640518233083d 0xa2c080867a824f 0x56c42689408253) (w 0x4a6002821b0252 0x24133826d004e 0xa2c0ad85968283 0x1413681410b16)) (q (w 0x2dc13f414184ce 0x9c0a085830c22 0x2de133800504da 0x75c0a0c3d910a9) (w 0x2cc05a81558af6 0x3240aa40b38156 0x33205ac0ab0186 0x11242cc40c38512))))))) (q (q (q (q (q (q (w 0xa1c352844b10b2 0x5a443b851b0186 0x165c05a80b30436 0x1740da40b38516) (w 0x2cc2c6821b02d2 0x99c00280b7104a 0x9b42c180090b1a 0x2940eb40b5804e)) (q (w 0xd4c09140c38b1a 0x30c066c3790fd6 0xa2c2cb80b51322 0x9b401380090b06) (w 0x2d605b8267000a 0x11dc27e40c38eba 0x182c015415587c6 0xf4c0aa87da82b7))) (q (q (w 0x141c25f832709b6 0x554015861e82ab 0x30c30586130c1e 0x99c00280270012) (w 0xae05a80b7104a 0xac06080ff0c1d 0x2d41338005004e 0x26344c285168057)) (q (w 0x57614485a08187 0x1401380090186 0x99c05a802b02ee 0x183c0ad861e8187) (w 0x58c2d6415b8c26 0x30c0ad859d0512 0x9c004802b02ee 0x2d44128267000a)))) (q (q (q (w 0x231c07a88268057 0xfe415e836f0a66 0x16b40b488b10926 0x99c0028009008e) (w 0x2dc0158353073e 0x99c00280ff016a 0xe7c09140c3816a 0x30c0ae40ff86a6)) (q (w 0x3fc1338005004e 0x9fa015c0b70056 0x2dc05a802b03a2 0x2de0138267000a) (w 0x21c14581630cf5 0x9c004827f016e 0xac05a8267000a 0x2d611586f08057))) (q (q (w 0x168405a87270c1d 0x184c13f80050522 0x1dbc02340b58c3a 0x1e5c2d08127005e) (w 0x2de1cf835301fe 0x14fc172846d077d 0x16c40587250a1e 0x30e16182fb00c6)) (q (w 0x187c0aa87f50b41 0x182c1bc84110186 0x2dc30785bf0586 0x4da05ac613016a) (w 0x1414480570276 0xec430f851105f6 0x75c16187270c3a 0x160c1d1810f00a2))))) (q (q (q (q (w 0x9c0048613016a 0x1fc1a140b58056 0x69c37640b784e2 0xf1a061c0a302ca) (w 0x50c06e803500ae 0x61c23084dd07ba 0x1e7c2888509064a 0xd6443f825b09ee)) (q (w 0x200c1cd841d0946 0x241c03f87730732 0xd605b80c30f8e 0xf9c3cf83b3129d) (w 0x21fc27b8509064a 0x97c0ed849d05ce 0x14401a825d1116 0x2d4004802b004e))) (q (q (w 0x23e442e8598806b 0x1462c687270b2e 0x22f412f83b31215 0xe64463812700fe) (w 0xd4c3fd879702b2 0x1fc02881d680ff 0xac05a8009006a 0x14602e80b2806b)) (q (w 0x144400282fb014a 0x52c1618825004e 0x2d4004858d06f2 0xb0c2ab80350746) (w 0x242c683790296 0x165a02ec0350746 0x52c2c6805d0e4e 0xde400480350746)))) (q (q (q (w 0x176393858c806b 0x6c403fc2b50e55 0x2ce02e81d7005e 0x33403f80470af5) (w 0x1440da4047805e 0x75c412821b014a 0x640598597008e 0x43c2c681690226)) (q (w 0x14605a8009006a 0xf1438a848d0e51 0x1443787390b32 0x165c02381d700a2) (w 0x44c00c858d0166 0x9c0048035021e 0x27c37c40358056 0x159a023c3790afa))) (q (q (w 0x5a40da828900d2 0x30c3e385c90436 0x2d41d1810f016e 0xac01a8047000a) (w 0xd601a857d0012 0x12023c7270d31 0x64c32b40519022 0x24643ae407f8202)) (q (w 0x207408b80b39022 0x2d4004803500fe 0x2d440e803480ff 0x45c05a80090166) (w 0x40432b40b3806a 0x2403f839f0166 0x4a201ac035016a 0x8dc01a8027022e)))))) (q (q (q (q (q (w 0xaf41fe407f8012 0xf6424d8377118a 0xa242d588e501c2 0x75c04d858b0296) (w 0x4e40a785768167 0x3840b5805700d2 0xa2c2cb85ef074a 0x9c01580350166)) (q (w 0x2ce03f81d70012 0x2264083807502c9 0xe940a781bd0272 0xa2c33d407581c2) (w 0x2cc332809b016b 0x9c01a807f03ae 0x9405a40b38012 0x10ac15c40b78cca))) (q (q (w 0x16ac0a7812f0556 0x2942b880ab018e 0x86c0da805700d2 0x1a9c0a8802502be) (w 0x2cc1af80b702d2 0x24015803500fe 0x184404d817e80ff 0x2403f803504fe)) (q (w 0x1304092407f804e 0x1682052c22b028e 0x1874059c2910de2 0x187205bc6110136) (w 0x2dc0bf860f0802 0x16fa05bc6130c3e 0x183a061c5831246 0x21bc30e80c30166)))) (q (q (q (w 0x294308822b016e 0x36c06a81648167 0x2de08d822b0486 0x20442c5809f0485) (w 0x452061c22b013f 0xea42f68509004a 0x2cc05b80c3014a 0x2ac1b240a5800a)) (q (w 0xd2411583fa816f 0x15ea061c0010786 0x241440880cd8522 0x30c11581150de2) (w 0x192061c0b310de 0x21bc05980c30db2 0x8ac05980a5013e 0xac01a807f000a))) (q (q (w 0x2442004c0270012 0x2013c3d307b6 0x1082015c0250d6a 0xdba01ac1ab0136) (w 0x13203fc353073e 0x113c236805f007a 0x1c94244848705f6 0x25c201ec21d0586)) (q (w 0xf0c3fb404d850e 0x26e1ec85aa80bf 0x3204fc8570c39 0x13aa006c0170026) (w 0xb0c02f401388da 0x17e16082b0802f 0x2961e783d50019 0x12059c311023d))))) (q (q (q (q (w 0x24d403f40c38a2a 0xcf438b40d5814a 0xcca07fc3e30d56 0x1fc4002410185ba) (w 0xa6c14b8330822b 0x30438d411b850e 0x3b607680048247 0x496265809f0516)) (q (w 0x2ca093c7290b7d 0xc2c2df84031016 0xe8c2c180b38a4e 0x2430a86170c16) (w 0x2ca094c60f0786 0x2430a86170c16 0x183c059c61d0786 0x187425b81268273))) (q (q (w 0xe6c0298390824f 0x14e087888703b6 0x14c27b869f0361 0x1874004826d021e) (w 0x49c30f897f0b06 0x4e42c1861d0252 0x4a6121800480a7 0xe7c1a981250641)) (q (w 0x145209cc61d00a6 0xa2c30e8005024a 0x14540fe413b8c3a 0xac30841438c3a) (w 0x55606f8004828f 0x183c0a180ab028d 0x27a09cc1390276 0x1874145800501be)))) (q (q (q (w 0x37e092860e813f 0x37c04f80b30b05 0x1bbc002409f8c3a 0xc341f082ee8167) (w 0x1aac16c82f281bf 0x37c3ed8353024b 0x14c1cf81b9057a 0x14e0048139013e)) (q (w 0x14e02981270c3d 0x2212093c22b0009 0xa2c061413984da 0x1204fc61d013e) (w 0x91400240c382e6 0x50e34f80048277 0x120a3c2670009 0x91c00240e781ce))) (q (q (w 0x576124800482b7 0x12069c0d30009 0x38c00240db81b6 0x3be077800481c7) (w 0x120b0c1790009 0x5ec002416384ca 0x5ce0c1800482d7 0x120bac2370319)) (q (w 0x1dd400241778ede 0x5ee39b800482f3 0x120bfc72b0009 0x1b24002418385a6) (w 0x61e3eb8004830b 0x120abc1570009 0x2a4002418d8ef2 0x69648e80048153))))))))) (q (q (q (q (q (q (q (q (w 0x120d3c5d50009 0x17c400241ad91a2 0x6e632180048363 0x120dec6050009) (w 0x1ccc00241c18a6a 0x7262e68004838f 0x120e8c7bf0009 0x8dc35441d586ce)) (q (w 0x76e36b800483b3 0x3c206bc0d70009 0xdb400240f1846e 0x2e005800483cf) (w 0x120f4c26f0009 0x464002409d813a 0x7ce38480048233 0x12032c0650009))) (q (q (w 0x5c00241fb83f6 0x9a4155812e800b 0x197c0048658802f 0xf441eb800c83fb) (w 0x7f40128666840f 0x82e0b181428413 0x1f52072c0e50d61 0x192416a40ad815a)) (q (w 0x9400040ad815a 0xa2404d866e8003 0x21c4338409b8516 0x19c4233822e841f) (w 0x9d447c80090cce 0x846336828b0cde 0x15c403a82890b55 0x84633682750422)))) (q (q (q (w 0x217c0a787050555 0x8541178570842b 0x1e1a111c3c50b56 0x15c410a85ab018e) (w 0x19541618223007a 0x23e433884670422 0x1f9c332828b0cde 0x9d400486670cd2)) (q (w 0x10540df403d8cda 0x3442d3819d04ba 0x1ec2f582ab002e 0x6dc3ee40c7829e) (w 0x31e03d80c701ba 0x5f60be82050cc9 0x1a2c21a82b90cc9 0x67412e8231043e))) (q (q (w 0xaac00b80d10b4e 0x17ac063816702fa 0x1ec14485ab029e 0x9d401e81170296) (w 0xb8c02f40c78cda 0xb0c3928715011a 0x1b8c21a866500bf 0x3242e388970ce2)) (q (w 0x45c0a58669018e 0x243338275007a 0x31e145866f0cda 0x87c34584a709b5) (w 0x67412e849d0462 0xaac00b80d10b4e 0x19bc06383b906ba 0xa242d5814f0516))))) (q (q (q (q (w 0xf413a85eb00f6 0x216433840178cda 0x8d4243844b08ce 0x19bc0048667043a) (w 0x5c2b8866d0516 0x7ec15586d2802f 0x5c03e812701c6 0x184200bc66d04ea)) (q (w 0x1c7201ec01710ba 0x31e3a8850704a6 0x17ac13686e30872 0x86c33680090ce2) (w 0x19bc01e80170c22 0x1e0201ec28b002f 0xf4093812902aa 0x171c336826d002e))) (q (q (w 0xf615084fe802f 0x1a0a0bec0db02c9 0xa240ea41b78016 0x7ec44b861e83f7) (w 0x16fc30d80090c2a 0x2444b861483f7 0x352108c5bf0c36 0x74c21c821581fe)) (q (w 0x84430f850701be 0x186c1cf83530012 0x27a029c61b00a6 0x255a0e9c61b03f6) (w 0x74c2d083d91146 0x186c0048615013e 0x186a029c0530c22 0x225c2df41d3813e)))) (q (q (q (w 0x116022819483f7 0x187c30d88a3013d 0x2430d409f83f6 0xbca04fc09f0c2a) (w 0xdc0ff4195857e 0xd6c088839c806f 0x74e26581d283f7 0x186c42c87e50efd)) (q (w 0xf4c1ed87db07c6 0x4308861d013e 0x87e029860f03a6 0x24025832707b9) (w 0x187404f850700a6 0x183c0e980010c22 0x12e30d821f00a6 0x12e02582110c3d))) (q (q (w 0x1e72029c54903fd 0x72204fc365091a 0x119c1d341d381ce 0x7060e0804a8423) (w 0x19e0cd80670b6d 0x66e181830d07b9 0x21cc33884390dc5 0x31a10fc04b0012)) (q (w 0x12c10d80c78bd6 0x12c10d820f043e 0x119c477804a841f 0x1aca10fc0090cce) (w 0x213404d88b90896 0x31c00486670cca 0x19c4025821b0caa 0x31e1078147043e)))))) (q (q (q (q (q (w 0xfbc1dc87b906c9 0x1e2c22d84db0496 0x112c2418465007a 0x141c06380c110b2) (w 0x51c10f8671097e 0x86c00485eb041e 0xf602580170b16 0x136c00b809b0ee1)) (q (w 0x75428384bf007a 0x55c07980b2807b 0x19c41df85c68137 0x24333867108ce) (w 0x127c272403d807a 0x3ce0b5804a818f 0x192a0b5c10f0359 0x12a086c109021a))) (q (q (w 0x1cc02541ad92e6 0x24084832880e7 0x58c0c241098746 0x243334185821e) (w 0x98c0938114841f 0x1d74055807c843f 0x50c14a88948447 0x88c025821f0032)) (q (w 0x240ea85cb0ba6 0x51c2e741438b9e 0x174a0a1c5d10286 0x240ea85cb0826) (w 0x17440a185c70b9e 0x9e1ec80268287 0x2ac05c853306e9 0x7b600481ec843f)))) (q (q (q (w 0x272115c35b0819 0x9b403a409d82c6 0x8b621f851280eb 0x140a0e8c28b03a1) (w 0x9d4025422f8012 0x886110804a846f 0x12a061c0c30095 0x10c40254239886a)) (q (w 0x90e135804a847b 0x12a03dc07b0095 0x1dc025407980f2 0x1c6038804a80ef) (w 0x12a0b0c1610095 0x98c025424584d2 0x6ee0dd804a848f 0x12a0ccc1990095))) (q (q (w 0x67c02541a18342 0x6760ce804a833f 0x12a0dfc1bf0095 0x6ac0d4404b8386) (w 0x6260d581888353 0xc420d5c1ab0871 0x8dc25941c381ee 0x1e401842498746)) (q (w 0x160428d4031848a 0x24dc26f424b85c2 0x6ec40c816484a3 0x6ee122807900e6) (w 0xd4c16680eb06e9 0x94e18188470cbe 0x97414a84a103dd 0x67c49380f504be))))) (q (q (q (q (w 0x956068816483df 0x98e0ce811304bd 0xd4c44e88c70451 0x4cc02482548453) (w 0x1f1c024c10f026e 0x42c08381648267 0x97c27b84b0820f 0x221c136839911fa)) (q (w 0x231c085c009021e 0x13dc1fb81a884ab 0x97412d82390546 0x43c136897f0ee6) (w 0x8e412442658012 0x99e07583848493 0x8a2134c2430965 0x4e40b24229821e))) (q (q (w 0x85209cc4a306ae 0x58408c421586a6 0x9be447889c84d7 0x3e417580c70769) (w 0x3e619d88fc818f 0x9c6071816102b9 0x39c08c8139055d 0x22dc0b2427383e6)) (q (w 0xbc0bf427592d6 0xd4c137402f81de 0x9be0cf803082ff 0xd0c12d82030351) (w 0x9ca101c2330222 0x6640ee427f8362 0xa84118825f0557 0x3cc0ae42af8c82)))) (q (q (q (w 0x8f611e87a081e7 0x7460b1812703a1 0x30c0b282a102ad 0x3e445742a182c2) (w 0x4ac01881650f4e 0x592018c07300f2 0x4da03cc07300f2 0x5da07cc2450376)) (q (w 0x146c2f2412b8186 0x44c0f4413787ca 0x4aa0ddc247033a 0x14c4180412b848e) (w 0x4062348100856b 0x224a0f0c1e109b1 0x22fc3b042b78922 0x95a151c1cd0546))) (q (q (w 0x97c12d85050206 0xb8c4ca41038546 0xa8e24e810284af 0x65a105c10f0415) (w 0x5a439081b503ee 0x1c403b816482d3 0x64431834e80ef 0xd7c09f80eb0a6e)) (q (w 0x8a20cbc82506a6 0x1ba0fbc3a1048a 0x1dc00c844b1152 0xcf40fd839d118a) (w 0x7ee23284bf06a6 0x1dc04282010129 0x7ec115800d08fa 0x3dc09b40859252))))))) (q (q (q (q (q (q (w 0x44151825a812b 0x4de0ba81be81ef 0x59415e80d91065 0xe7416c82eb05e6) (w 0x59206cc3530032 0xe7413082eb0466 0x97a0dfc19f0032 0x6401041fb833e)) (q (w 0x8064a586628043 0x8a606880dd0ac9 0x8ae122810f025d 0xa8e08788a30b29) (w 0x137c081845f0101 0x12fc12f819f03da 0x40e00882af039a 0x34409e83070689))) (q (q (w 0x5240a280990126 0x15d40a7808300f6 0x20e0e7820d043a 0x674112879f026d) (w 0x53c06e822904c6 0x1dcc03c80f9026a 0xe8c1248109021e 0x952049c6970b32)) (q (w 0x3740b2819d0dda 0x4240878079026a 0x20c15440998746 0xa8c15788a30b2a) (w 0x9142ca40838022 0xa5404140d18486 0x20e06882a30206 0xbd409081c30239)))) (q (q (q (w 0xaa410b80f98426 0x228c06082810c92 0xa1c07c41378772 0x228c2e740f98552) (w 0x51612185ce827b 0x18c324828707c9 0x3d408181210486 0x4f409b82950086)) (q (w 0x20e1dc80830182 0x3e6060828101f1 0xaaa09bc6510ba6 0x96c12f81df0462) (w 0x174c02180f507ca 0xa5413180210036 0x19441218093026e 0x209400880830d2e))) (q (q (w 0xabc0ef83e48107 0x98c01080f50036 0x4407c82950086 0x6c04c85968037) (w 0x1a6432682430ba2 0x20941e180830d2a 0xad443484868037 0xacc010c2810026)) (q (w 0x1b4423684808107 0x77426e81df0896 0x97c24e82310332 0xa7414c829504b6) (w 0x3d402140998022 0x2415980830132 0x82021c8250b9e 0x15f2010c3c10776))))) (q (q (q (q (w 0x20940104083821e 0xee404c800910ee 0x21dc41283c10776 0xee402185cf0106) (w 0x8600d83c10776 0x121c15a82dd0195 0x82021c29908ce 0x21dc15a4021828a)) (q (w 0xa7c38780130502 0x20941e083bb0042 0x13427540218036 0x11c4275404d8502) (w 0xf041dd804c8133 0x152c422404d904a 0x173c08d85e481f3 0x132c1e685510a8e))) (q (q (w 0x46e0108689027e 0x20cc168855f1085 0xee41a7819705b2 0x1924265801105fa) (w 0x19e209bc3170102 0xcd209ec683019e 0xbf42f281458a82 0x23c03781528293)) (q (w 0x118401481eb000e 0x3ac462883303e2 0x6fc23b84e308f2 0x10440a482950a0a) (w 0xee41bc8137027a 0x20425f83530d12 0x46c18b8319063a 0x8432f88e70d2e)))) (q (q (q (w 0x93403b804a8053 0xabc0ba85390c02 0x116422f843707de 0x12fc154869d041a) (w 0x23a4067404b8022 0x8ec15383f280df 0x89c03782bd043e 0x12fc33c83ef0c02)) (q (w 0x116426f406f8d06 0x94c00c804b00de 0x239c2ca83530606 0xcdc042404b8cbe) (w 0x148c109808a80df 0x1794154803f029a 0x173c0378505052a 0x1a240258081001a))) (q (q (w 0x165407c8091097e 0x207a01fc65f11ce 0xa0434e8213045a 0x1a5c25f82a9050e) (w 0x10b41c480a28097 0x13cc13084a10466 0x1be0cf81bf0032 0x2040068477045d)) (q (w 0xa54011806f04a6 0xd4c01f84110096 0xeb41d7865f0d2e 0x841dc802905fe) (w 0x8e44a8682801b 0xa61e685470ff9 0x1ff2011c8130045 0x4c29b8319028a)))))) (q (q (q (q (q (w 0x1924344813f06f2 0x204c26580230822 0xf9a009c00d0042 0x1c406c80550682) (w 0x5b4075811305d6 0xcd40cf82bd1066 0x1e7434187fd0a82 0xbfc1d684bb01f2)) (q (w 0x1a241dc83790026 0x8432f88e70b2a 0x198a006c00d09c2 0x12ec3ce40139146) (w 0xc7424040238052 0x4fc265865b0046 0xee400987cd03fa 0x86010800d0012))) (q (q (w 0x8e19186b30649 0xb5c11c82430f2d 0x22f403f80230053 0x441cf8353012e) (w 0xa427083248047 0xb643b4889c8053 0x8c010403f85e6 0x7da006c3b9001a)) (q (w 0x344bd402189ee 0x119c1df859a8047 0x16bc021804c8097 0xf141e085a50b62) (w 0x228c10080090776 0x34011859d0772 0x764078817e8087 0x1341248362809b)))) (q (q (q (w 0xe7c42a88bd1146 0x10c1a9809700fe 0xee400680230012 0x1ebc45b400d8022) (w 0x1fac2ca80d10ade 0xc7a011c3790cbe 0xd4c1bc859501c2 0x13600689628087)) (q (w 0x90c00c83bd0ff5 0x1fec010850880ab 0xa2c01f83710b2e 0xe7c42a82bd0156) (w 0x241dc809700fe 0x8e425740218022 0x19c44b801a807f 0xa2c34280210cc2))) (q (q (w 0x1744006804d0012 0x163a006c00d0516 0x166200dc5af01c2 0xa6c41840218316) (w 0xa043518486809b 0x942033c21b050e 0xa2c00686950772 0x1c6451868680df)) (q (w 0xee42e5800910ba 0xe8c136813280ef 0x21642e85ca80ff 0xa2c34280770019) (w 0x4a03bc06f0012 0x2ac42a821b005a 0xee405588550cc2 0x22e037828b001a))))) (q (q (q (q (w 0x2154070875d0b2d 0x1d74010408f8cc2 0x4fc00988551146 0x1c3c3ae857c8123) (w 0x23c04888e70436 0x86c01640978772 0xee40478091012e 0x263a047c5ef005b)) (q (w 0x228c498821b0e1e 0x22c016808f0772 0xb6037828b001a 0x1fe0a7810f00fd) (w 0x1934033408b8af2 0x19a047c3c10776 0xee404788a30ca2 0x952033c3c10776))) (q (q (w 0xe8c08782650946 0xb43bb8066811f 0x1dc037828b001a 0xb611c8268801b) (w 0x3e004800f0405 0x1f1c08b80d10091 0x12608b80d1021e 0x7d422a80450195)) (q (w 0x121c27584bd08a2 0x116233879d0902 0x43403981a1018d 0x173a033c0dd106e) (w 0x48401c8063012a 0x1a24324811d050e 0x47c07d85ce80df 0x1342e7407780b6)))) (q (q (q (w 0x2bc03b851b0bca 0x1a24324806f017a 0x1be14f880c809b 0x173a026c04d0b29) (w 0x440ee406f80de 0x24600881b880ef 0x61204bc0110139 0x44133409d8022)) (q (w 0x2be00882748147 0xaba05ec0110541 0x3fc05240118022 0x225c2e740c78c8e) (w 0x20da065c6830d2e 0xde34480ab006e 0x15c03c804105f1 0xcac1f18037025e))) (q (q (w 0xe8432f897b001a 0x2240804041809a 0x3402086dd006e 0x4bc1d0865f12f6) (w 0xd92020c04d00f6 0xde0558037056e 0x3dc08183e3108d 0x53c110804080af)) (q (w 0x15a020c04d12f6 0x25ec34a8003052a 0xa2c026810f048a 0x91400880410aea) (w 0x32c341804d021e 0x1ba404083b68007 0x45c32f80e10046 0x4d2011c97b009a)))))))) (q (q (q (q (q (q (w 0x9140248031006e 0x340018023021e 0x32c341897b009a 0xa1c029868e8007) (w 0x121c23482a904ae 0x239c4b140238b9e 0x8c4bd804d0cbe 0x192400680030436)) (q (w 0x1b42001c6830d12 0x2642468473065e 0x1bac27582870502 0x7fa011c29f0e52) (w 0xbe417182dd11ee 0x19e2018c0690432 0x4142ba4037847a 0x9ba020c14f0b9e))) (q (q (w 0xc026804980e6 0x1a5c055806e80a7 0x10411583a10cbe 0x14c006804d12f6) (w 0x19c09840578d2e 0x1a5c02b804100a6 0x106001897b009a 0x6841b482c3006d)) (q (w 0x197c055883705d6 0x53c19640378742 0x7ea029c97b009a 0x1340968053052a) (w 0xdc11540538006 0x14c026897b0006 0x1340018049001a 0xd941a38338806f)))) (q (q (q (w 0x4d2029c0ab106e 0x3402982450092 0x126001897b009a 0xd4c46782070085) (w 0x25ec02681170cbe 0x10401b80490006 0x115a01bc04d021e 0x14bc2aa82fd02d2)) (q (w 0xa1c0e58519045a 0xaa414b829b0516 0x86c42e84870912 0x104434485cf0083) (w 0x195a001c0370006 0xde32d8659008a 0x10e1b281f90e35 0x163c233889303c5))) (q (q (w 0x2094248834b0086 0xacc1b482bf06ca 0x196444b85c48087 0x126001839f0012) (w 0x10e06082050085 0x163c011c0230af9 0x2415980430b22 0xc00680490996)) (q (w 0xd9415b81228093 0x198c0608369057e 0x1242cc86870d22 0xc1cf8009001a) (w 0x10e14580428093 0x3404380090e1a 0x10840248003073e 0x164401140498092))))) (q (q (q (q (w 0xa1c04a85c48047 0x474090805b00c6 0x602029c65b0c6e 0x78424a852d02de) (w 0xb1402d83650496 0xda409082ad0586 0x34029c05300af 0x18e001839f00b7)) (q (w 0xf8c38b84651041 0x13842838013004e 0x232406080870027 0x124001839f00c6) (w 0x1634068803e804f 0x141c1b482c3007f 0x18e3868003001a 0x17c0018507007d))) (q (q (w 0x242c78591001a 0x18c064870d0006 0xde4013814b007f 0x902013c0490006) (w 0x1c3202fc5070436 0x124013805f12ce 0x1d7c33940278006 0x12600486870d0a)) (q (w 0x28c075802906dd 0x16bc1a986db07b2 0x12b2014c0090512 0x142402480638472) (w 0x1a1c02186590052 0x2943c940298012 0x3d444e88c705b2 0x18ba024c353023a)))) (q (q (q (w 0x198c08e824301ea 0x16e2024c0030092 0x198a025c1410096 0x90c0d6804b006e) (w 0x2402480ab0172 0x3400180270052 0xa406080568053 0x90c3fd4029801a)) (q (w 0x242108043010e 0xc00680290a12 0xde44b857c8053 0xc004858f0b32) (w 0xd4c06340298052 0x3040094043897e 0x18c021805b1192 0xa401380030a0e))) (q (q (w 0xc013802c8027 0x23f400380548093 0x227413e815902fe 0x1e004811d01ea) (w 0xdcc37a82bd0249 0x37c1a980070156 0x30404340078012 0x34024800700a6)) (q (w 0x4c01480270006 0x10c01f8588800f 0x9c001850700c6 0x1c38680070052) (w 0x37c2838214800f 0x2401b858e8027 0xa400985988053 0x1ddc2cc40298012)))))) (q (q (q (q (q (w 0x163c01481ab0d7e 0x259c38689670012 0x163c43b80228053 0x259c01485890012) (w 0x8c02f85988047 0x1c4b3870d12ce 0x2202003c0270006 0xc944004023889a)) (q (w 0x231c3d780a50f3e 0x7dc2b783b7113a 0x9240048353021e 0xc00382370746) (w 0xb0c04f8672804f 0xec09a80ab06d2 0x9241d18009021e 0xa60848079046e))) (q (q (w 0xb0c049886b0f11 0x34014867d0cc6 0x1c11b8249022e 0x198a013c0270006) (w 0x924014867d008e 0x3401385090ff6 0x9e0018007046e 0xe8c087827d0215)) (q (w 0x1c0c1b4402986a6 0x2d401d82c3021e 0x23e408480790492 0x9c01482370746) (w 0x9e0038003001a 0x12741aa83ff09b9 0x14243d780d5014a 0x1f0c44e88c70356)))) (q (q (q (w 0x43c136856f0d6e 0xde00483a306a6 0x2401fc0410b95 0x22c2dc4041904a) (w 0xa2402080310eee 0x9c01b88250076 0xde0068003000e 0x16da01fc67f007d)) (q (w 0xa24145857700fe 0xfc01d88250062 0xa6004824f0052 0x2404781ab0ead) (w 0xa401b40318746 0x9c0018007001a 0x1e306812e8007 0x104c341824503dd))) (q (q (w 0x1a5c02680a70cda 0x1a4441400d8006 0x9ec3b68234804f 0x3600684bf0006) (w 0x53c03d835d000d 0x342ba4007848a 0x9ec1ec80e1000e 0xc02682890b6a)) (q (w 0xf64128400792c6 0xa242da800304f6 0x1a62003c963000e 0x2433786850826) (w 0x16bc20985b8801b 0xde209858e8053 0xc01e82890051 0x3201fc0070012))))) (q (q (q (q (w 0xfc13c80290526 0x3600380090006 0x16bc2bd893f009d 0x1c001803d0012) (w 0x1f0c01d403f8512 0x940068507007e 0x17bc0038003007a 0x9600b858a801b)) (q (w 0x146a01fc03d0cdd 0x25143fe86c30f2a 0x2433f863f00e2 0x3d445285ca8083) (w 0x23e403c8687026a 0x6c11b83a50f32 0x1a141ec80410b1e 0x143a021c13f0012))) (q (q (w 0x14bc4998351003e 0xbe401c89470d36 0x21dc00fc04f05be 0x1c006803f0086) (w 0xf6402040398006 0xc01f800d0612 0x1a12020c039000e 0x10e01f80090612)) (q (w 0xe402080070006 0x1a1c00480848083 0x6c1d2863b0a0e 0x4fc00380090b1e) (w 0x4e200dc00d07b2 0xd41d288e501ca 0x4fc00385990042 0x6c20988a307b2)))) (q (w 0x1c01f800d07b2 0x6e00180410072 0x1a1403a80270aed 0x10400d85970012) (w 0x1c01f800d0072 0xd8006 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8322211925),(1,1761333),(2,828731057691598900),(3,2031669),(4,2040039),(5,15504023604),(6,14295203893),(7,1121514517064474665),(8,1148519071593185320),(9,631425893781149068024084095189),(10,16644038697),(11,14362550358),(12,14429642884),(15,56630687842344),(17,69827377815653),(18,14362001432),(20,1144040759658995740),(21,5839167508),(22,136904567357480),(23,1121514519010517044),(24,1148554808606793769),(25,139649050722388),(27,1035911485702463512),(29,136903425990740),(30,139104932773974),(31,136903559970902),(33,9298280527112895275033),(34,572015433705365544),(39,6912925718),(40,3489996825),(44,216195324652494855),(46,1026904286313488408),(50,138546787024920),(59,12483674284),(62,12349243444),(65,118207633670168),(70,6912860228),(71,1148554809546825881),(72,9335183005970116821044),(75,109411675840564),(77,9187442423491420397620),(78,1148536114023440436),(80,125354795573348),(84,968358592548855860),(86,14647831735064479375385),(87,65289927318509558187573380),(89,136901949571124),(91,81919790981202),(93,1116978479696093205),(94,9408960964618594189352),(97,95118829191208),(102,85772108537880),(105,84122639949876),(107,86321663098932),(109,117107988783156),(113,84122639835188),(115,117108257234996),(116,9999556633),(118,117108525670452),(119,117107988668468),(121,1031425479670136872),(126,138001058529332),(131,10268893316),(138,101167016222772),(140,117108995465268),(147,1466420),(148,101167016345652),(149,11610259496),(157,828760198978109492),(161,68173210828825),(163,16711622708),(165,1121515609998917656),(168,138552828133500),(170,86321931657268),(171,136901949448244),(173,97867541938228),(174,101166076821556),(175,1139528367697231896),(176,90718635196456),(177,12416393268),(178,9798992004),(181,118209245290548),(184,10773348927599370608644),(185,125905155432500),(187,12349374516),(188,16711450676),(189,101165606936628),(190,959348643239854132),(193,140754200363060),(195,101166815035444),(196,1026915284114505769),(198,125906430828596),(200,2150190453584585897409895756611588),(201,972895731306536985),(202,5704884294),(205,121510263644316),(206,11208286248),(207,15503515688),(210,1121513416210751540),(211,1153060607123234868),(212,1035923583015108649),(213,128108541542441),(216,125904350126132),(219,136354810609716),(221,118206560108584),(222,10537345076),(224,15368355880),(226,140754200223897),(227,101165607051316),(228,10268868660),(232,84121028821044),(233,14295441460),(234,140204713123892),(235,136903425425432),(237,117110337593396),(243,8449568153646620778548),(244,101166211055668),(247,1040432677515878440),(249,136904768684084),(254,14227914836),(258,55531511914516),(260,1139537163924963430),(261,118210251923508),(263,136903559790678),(264,69825901084710),(273,101158559752217),(287,116558702551124),(289,16711622696),(291,12415565864),(299,6912548871),(309,959350842195345448),(312,828746453001601064),(313,9187451443335125827636),(317,139104865665236),(319,9187509991783575789620),(344,32039670540121858879045636),(378,1783483730447679532),(417,118209849376915),(437,37480722248663321169739820),(474,9371918885175290282134),(503,15436906723),(517,17114325164),(521,8523669591),(546,8523726907),(553,37782953636014084101144582),(656,3318025),(661,3252517),(668,137454121820307),(669,1819512527466643500),(756,1126026365982359730),(821,26391030702085),(839,1783483730783207455),(859,136904768659609),(866,1564720),(894,136901613223960),(905,83571406872600),(908,1787965337157812228),(914,6778691654),(915,8389435477),(916,8523825183),(919,486444291267928132),(932,47831507525657),(933,136349643104297),(942,2751668244),(953,136904768675993),(955,8523669545),(961,16644038781),(963,46733807820820),(967,9999425558),(973,55531042127901),(975,17047216301),(980,136353871487108),(981,954810955395702807),(982,207993875794555024665588318212),(990,8523849831),(994,8523210793),(1008,8523849759),(1012,954848893111279751),(1013,119311306506264),(1014,1135032458745126981),(1018,46733807820825),(1021,1153058408234655928),(1023,139104060407987),(1033,16644038719),(1042,107),(1043,2751668246),(1055,3221610527),(1065,572003886081220633),(1070,8523161631),(1083,67),(1092,572003886081220628),(1106,69824827088918),(1116,59380540940324),(1146,47830836387860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752305 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1984004804f0411 0xc003803f0002 0xfc000800d0f56 0x57a00dc003000e) (w 0x34330801b0076 0xc003803f0002 0x68c15240038516 0x137412e825b0986)) (q (w 0xc0e940078ffe 0xc1d2827e801b 0x8600181c08037 0x6ec07981e702f9) (w 0x9e0018127048e 0xb400681930b2d 0x2ba01ac695073e 0x240094039801e))) (q (q (w 0x4c38985988027 0xde400685950fd6 0x142009c027006a 0x4c01380358006) (w 0x7e324801e8027 0xc009866d036e 0x19b4006874a804f 0x10a013c0270026)) (q (w 0x9c00685970026 0x2401b403b8042 0x4c013800d007e 0xdc0ea8598806f) (w 0xc01d8027001a 0x104c3a485ca806f 0xdc01080418012 0x10e0138013007e)))) (q (q (q (w 0x843a481d50ba5 0xfc01d80370086 0x4e00180270026 0x9e00181d30b29) (w 0x209c00180fb0f59 0x1d7433582910b9e 0x1924009835f0436 0x172a01bc0270042)) (q (w 0xe4016403b8e52 0x79c1af814b004a 0xc01b8147024e 0xdc0a38222805b) (w 0xb6001802d0042 0x33401cc0ed00f9 0x4c01b801b028e 0x51c01c401b8006))) (q (q (w 0x1d24148859b0006 0xb401080130036 0x401f4013806e 0xb6001813a8037) (w 0x56a01bc0030251 0xc0ae40398006 0x11e00180ec8087 0x36a024c00301a5)) (q (w 0xc071404b8006 0x13e00180ee809b 0x5c2028c003024d 0xc0b940538006) (w 0x15e001817680ab 0x2ca02dc00302f1 0xc37e405f8006 0x19e001817a80c7))))) (q (q (q (q (w 0x61a034c0030305 0xc07e406f8006 0x1ce001815680e3 0x63203ac0030229) (w 0xc05440798006 0x1fe00181a480f7 0x6c2040c003034d 0xc04840858006)) (q (w 0x22600181bc810f 0x71a03ec00300f9 0xc0e4408b8006 0x24e00181d48123) (w 0x2a04ac00303b5 0xc0f4400b8006 0x25e00180968133 0x7ca04fc0030231))) (q (q (w 0xc03240a38006 0x296001816280cb 0x552053c003028d 0xc07340a98006) (w 0x2d600180d68167 0x26a002c0030009 0xc0a1409b8006 0x30600181608173)) (q (w 0x91a04ec0030139 0xc06140c78006 0x32600182728187 0x9c2065c00302d5) (w 0xc0e840cf8006 0x34e001812a81a3 0x6ea05ec0030179 0xc01740d58006)))) (q (q (q (w 0x35e001826a805f 0x9ea001c0030415 0x19b206cc1510036 0x4c32f40db841e) (w 0x75c074807c81bb 0x4c06e80df814e 0x5401040dd8042 0x29403c809c802b)) (q (w 0x1543c7803880f3 0x165402880f50032 0xe600a869700f2 0x794029852b0d1d) (w 0x63c0d981af00c2 0xaa414a803904c2 0x86c412805107e2 0x1a5c03c85950042))) (q (q (w 0x1a00ac5cf002a 0x5941da844b0336 0x2241d180970912 0x4c2cc8085020e) (w 0x8403e821b001e 0x1e00a8093014e 0x1ddc2c780890b5d 0x37444480210016)) (q (w 0x54053807d0156 0x163a003c007053e 0x14240e285990f7a 0x1c03280150016) (w 0x11a412b84528073 0x23c2c784870912 0x21dc00380650072 0x2c010821b01ba)))))) (q (q (q (q (q (w 0x54053807d0156 0x1f405580210eba 0x17a003c015014e 0x8410d80830d8a) (w 0x843ae8007002a 0x54053807d0156 0x560b3805a800f 0x165401580ab0121)) (q (w 0x1c01280130cbe 0xd9405580368073 0x41a483c300a7 0x4c01c80a703ae) (w 0x96003802500a2 0xbd40c880590e31 0x2c441f8285051e 0x1a0c34488f5017e))) (q (q (w 0x197c33680d90c92 0x1c00580130436 0x6d2005c021004a 0x86c012806b002a) (w 0x171a005c00b0042 0x173a003c00b000e 0xf0c05b400b8016 0xd2400580a700fa)) (q (w 0x1e06e80070002 0x2e025804f02c9 0x4e02780c10059 0x354009809502c9) (w 0x165200ac051018e 0x197c00a800d006a 0x30c03b400d8cda 0x12403d804304ee)))) (q (q (q (w 0x622010c0cf02ca 0x13402b80258f3e 0x1c052800300fa 0x29406a8020805b) (w 0x592010c0cb0006 0x31c01cc08b00ce 0x842ca404981aa 0x84270802c8043)) (q (w 0x204c429402d8b2a 0xb401a80490b6a 0x10a006c66d001a 0x2540b2804f0182) (w 0x126055807c805b 0x12e164844f0e5d 0x15612180d50071 0xa5403980b5006d))) (q (q (w 0xde02884b709d2 0x16600387e10b91 0x16414880050b51 0x19a402240598486) (w 0x1c02a80db0cca 0x1fb43fa85b680bf 0x18600380650cc2 0x17c12187fb00b2)) (q (w 0x36c011866480b3 0x13842848059007e 0xf2011c007001a 0x560068023002a) (w 0xda4171801d00d9 0x65429087f505f6 0x12041b5853b057e 0x8741098217088a))))) (q (q (q (q (w 0x1542d683c5090e 0x19d432b867308ce 0x7600384cb0012 0x11201fc05f0019) (w 0xf400a801d104a 0xea02cc00d0046 0x16bc32c879b091a 0x5400e800900b2)) (q (w 0xfc0068023007a 0x14401780ae802b 0x1fa40d4401d873e 0x20c04c807d00de) (w 0xbe054807c8047 0x26414a818f0421 0x19c01c801900e6 0x24031802f0b1e))) (q (q (w 0x6600a8035001a 0x5400481ab0ee5 0x8a017c007001a 0xbc007801d10ba) (w 0x5403180190012 0x3600a8035001a 0x3400b80350b15 0x674016400d802a)) (q (w 0x1c050400f818e 0x66024802a802b 0xa3414187c505e9 0x1f200ec689015a) (w 0xdc2d44023814e 0x3414880a70032 0xae00386788033 0x1a2402281ef0d05)))) (q (q (q (w 0xae006802b018e 0x1a54040801d0b69 0x1384285802b004e 0x34000865f001a) (w 0x7606885948003 0x322000c7830001 0x104c2c783a501ae 0x2cc011402b8012)) (q (w 0x96012805a805b 0xb4011804f0136 0x1c015837909c2 0x3d445280b88047) (w 0x90c028800f04ba 0x10400680010046 0x3e000800d0046 0xa44014804700f9))) (q (q (w 0x8e00484e10486 0x142401181ab00d1 0x34270800f0996 0x3e00380010012) (w 0x400d841303f9 0x64007800d06f2 0x17a2000c001001e 0x4441a18087033e)) (q (w 0x34c03a816506b6 0x1c02880c701aa 0xb8c02582b0801b 0x1e1c392808d018a) (w 0x3e16183c50f36 0x2c0b280710a71 0x102c06180568017 0x4c005819d04b2))))))) (q (q (q (q (w 0x42005c0c700a2 0x31c06180c10f52 0x10a008c0010d2e 0x81433c4013816a) (w 0xf2c01081170176 0x35400880130b6a 0x19b40068695018e 0xfbc34b800b0cbe)) (q (w 0x7c00380010822 0x1a5c069840a801b 0x144341819f04b2 0x31c02b4011818e) (w 0x400680108027 0x16c04580bc801b 0x14a008c00d0486 0xcc009401980a2))) (q (q (w 0x8fc33040138002 0x4c049800b0022 0x1c006800907de 0x16e402a801a8017) (w 0x1a1c33e800f0e4e 0x2c00680090d22 0x52007c0070002 0x24c0088061000a)) (q (w 0x90c005835f001e 0x27c2cc4005801a 0x2e00086630066 0x9a006c0350009) (w 0x34032800b0126 0x332007c01d0017 0x113445c816700fe 0x6ac35b858d0b1e)))) (q (q (q (w 0x14005800f0012 0x197a005c00d000e 0x2e002800b01be 0x2ac3c3400f86be) (w 0x294044807d0b6a 0x19e4161800d0b2a 0x92006c0070016 0x9b4001807d009a)) (q (w 0x1400680350b32 0x12000c001000e 0x17403240038062 0x140018093006a) (w 0x400680070016 0xd2413680188003 0x400d83c3002e 0x28a001c00b001a))) (q (w 0x6ac00080030752 0x3c002800d0012 0xe 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h16 h27 h28 h30 h32 h36 h44 h47 h48 h52 h56 h58 h59 h64 h79 h91 h112 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u176 := (R (R u48 (R (R (R (R Z2460 u16 16) u40 40) u44 44) u47 47) 48) u64 64)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u176 Z3758 176)
  have u208 := (R u176 Z3759 176)
  have u210 := (R u176 Z3760 176)
  have u213 := (R u176 Z3762 176)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3885 u214 214)
  have u5 := Z3893
  have u69 := Z3894
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3510 u209 209)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3618 u214 214)
  have u164 := (R Z3654 u209 209)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have good : Claims4 f s2752305 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R u85 Z1159 85),Z2580,Z4013⟩,⟨Z284,(R u32 (R u30 Z1501 30) 32),(R (R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64) u184 184),Z4149⟩,⟨Z525,(R u37 (R Z1888 u5 5) 37),(R Z3260 u123 123),Z525⟩,⟨Z928,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3921,Z928⟩⟩,⟨⟨(R u1 Z43 1),Z1220,Z2636,Z4036⟩,⟨(R u65 Z441 65),(R u91 Z1592 91),(R u121 Z2943 121),(R u65 Z441 65)⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R u101 Z1936 101),Z3357,(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z972,Z2253,Z3943,Z972⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1336 u94 94) u122 122),(R u37 (R u21 Z2720 21) 37),Z4090⟩,⟨Z475,(R u36 Z1724 36),(R u121 Z3137 121),Z475⟩,⟨Z708,(R u101 Z1999 101),Z3649,Z708⟩,⟨Z1037,(R u48 Z2340 48),(R Z3964 u79 79),Z1037⟩⟩,⟨⟨Z155,(R (R u91 Z1393 91) u123 123),(R Z2802 u120 120),Z4122⟩,⟨Z498,(R u36 Z1774 36),Z3211,Z498⟩,⟨(R u85 (R u65 Z868 65) 85),Z2135,Z3854,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u30 (R u21 Z1078 21) 30),Z2420,Z3991,(R u30 (R u21 Z1078 21) 30)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1170 85),(R Z2589 u122 122),Z4017⟩,⟨Z300,(R u32 (R u30 Z1512 30) 32),(R (R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64) u184 184),(R Z4156 u60 60)⟩,⟨Z542,(R u101 Z1892 101),(R (R (R Z3314 u96 96) u112 112) u120 120),Z542⟩,⟨Z932,Z2201,Z3929,Z932⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1245 57),(R Z2644 u123 123),Z4042⟩,⟨Z455,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z3096,Z455⟩,⟨Z602,(R u101 Z1941 101),Z3424,Z602⟩,⟨Z985,(R (R Z2271 u100 100) u112 112),Z3950,Z985⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1340 u94 94) u122 122),(R u101 (R u85 Z2746 85) 101),(R Z4097 u60 60)⟩,⟨Z479,Z1729,Z3155,Z479⟩,⟨(R Z723 u94 94),(R u57 Z2067 57),Z3668,(R Z723 u94 94)⟩,⟨Z1041,(R u48 Z2345 48),(R Z3973 u79 79),Z1041⟩⟩,⟨⟨(R u36 Z160 36),(R u91 Z1428 91),(R u56 Z2812 56),Z4127⟩,⟨Z502,Z1810,(R (R (R (R Z3234 u47 47) u59 59) u64 64) u191 191),Z502⟩,⟨Z898,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3898,Z898⟩,⟨(R u85 Z1103 85),Z2488,Z3997,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1190 32),Z2594,Z4024⟩,⟨Z353,(R u32 (R u30 Z1516 30) 32),(R u57 Z2926 57),Z4160⟩,⟨(R u91 Z554 91),(R u101 Z1898 101),Z3318,(R u91 Z554 91)⟩,⟨Z943,Z2211,Z3934,Z943⟩⟩,⟨⟨(R u65 Z70 65),(R u121 (R u91 Z1274 91) 121),Z2677,(R Z4047 u60 60)⟩,⟨Z463,(R u37 (R u1 Z1677 1) 37),(R (R Z3101 u122 122) u123 123),Z463⟩,⟨Z613,(R u37 Z1974 37),Z3501,Z613⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R Z2299 u47 47) u173 173),Z3955,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1372 91),(R u56 Z2766 56),Z4101⟩,⟨Z486,Z1758,Z3186,Z486⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u57 Z2080 57),Z3749,(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R u85 Z1064 85),Z2362,(R Z3979 u79 79),(R u85 Z1064 85)⟩⟩,⟨⟨Z173,Z1435,Z2823,Z4132⟩,⟨Z506,(R u36 Z1822 36),Z3241,Z506⟩,⟨Z908,(R Z2166 u122 122),Z3908,Z908⟩,⟨(R u85 Z1112 85),Z2541,Z4003,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1199 32),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4029⟩,⟨Z405,(R u32 Z1557 32),(R u121 Z2939 121),Z4167⟩,⟨Z567,(R u37 Z1910 37),Z3323,Z567⟩,⟨(R u91 Z967 91),(R Z2220 u123 123),Z3939,(R u91 Z967 91)⟩⟩,⟨⟨(R u1 Z90 1),(R u30 Z1305 30),(R (R Z2696 u100 100) u120 120),Z4082⟩,⟨Z471,(R u101 (R u65 Z1703 65) 101),(R u57 Z3111 57),Z471⟩,⟨Z617,(R u101 Z1988 101),Z3521,Z617⟩,⟨Z1019,Z2329,Z3960,Z1019⟩⟩,⟨⟨Z149,(R (R u91 Z1389 91) u123 123),Z2796,Z4117⟩,⟨Z492,Z1765,(R (R Z3206 u94 94) u122 122),Z492⟩,⟨(R u21 (R u1 Z842 1) 21),(R u121 Z2102 121),Z3817,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1069 85),Z2374,Z3983,(R u85 Z1069 85)⟩⟩,⟨⟨Z181,(R u85 Z1488 85),Z2850,(R Z4145 u60 60)⟩,⟨Z516,(R (R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52) u164 164),Z3251,Z516⟩,⟨Z923,Z2170,Z3917,Z923⟩,⟨(R u21 Z1142 21),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4007,(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u85 Z1166 85),Z2583,Z4014⟩,⟨Z287,(R u32 (R u30 Z1503 30) 32),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R Z4151 u60 60)⟩,⟨Z530,(R u101 Z1889 101),(R Z3262 u123 123),Z530⟩,⟨Z929,Z2197,Z3922,Z929⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1230 u96 96) u120 120),Z2639,Z4037⟩,⟨(R u65 Z446 65),(R u91 Z1597 91),(R u121 Z2944 121),(R u65 Z446 65)⟩,⟨Z595,(R u101 Z1937 101),Z3388,Z595⟩,⟨(R u91 Z979 91),Z2259,Z3944,(R u91 Z979 91)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1337 u94 94) u122 122),(R u101 (R u85 Z2736 85) 101),Z4092⟩,⟨Z476,(R u36 Z1726 36),(R u121 Z3138 121),Z476⟩,⟨Z712,(R u101 Z2000 101),Z3663,Z712⟩,⟨Z1038,(R u48 Z2341 48),(R Z3968 u79 79),Z1038⟩⟩,⟨⟨(R u36 Z156 36),(R u91 Z1422 91),(R Z2803 u120 120),Z4123⟩,⟨Z499,(R u36 Z1775 36),Z3226,Z499⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3866,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1080 21),Z2425,Z3992,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1171 85),(R Z2591 u122 122),Z4020⟩,⟨(R Z323 u5 5),(R u32 (R u30 Z1513 30) 32),(R u57 Z2923 57),(R Z4157 u60 60)⟩,⟨(R u91 Z546 91),(R u101 Z1894 101),(R (R (R Z3315 u96 96) u112 112) u120 120),(R u91 Z546 91)⟩,⟨Z933,Z2203,Z3930,Z933⟩⟩,⟨⟨(R u65 Z67 65),(R u121 (R u91 Z1265 91) 121),(R Z2645 u123 123),Z4043⟩,⟨Z459,Z1659,Z3097,Z459⟩,⟨Z609,Z1958,Z3491,Z609⟩,⟨Z989,(R (R Z2274 u100 100) u112 112),Z3951,Z989⟩⟩,⟨⟨(R u65 Z118 65),(R u91 Z1368 91),Z2753,(R Z4098 u60 60)⟩,⟨Z480,Z1755,Z3158,Z480⟩,⟨(R (R (R Z747 u16 16) u47 47) u143 143),(R u57 Z2070 57),Z3670,(R (R (R Z747 u16 16) u47 47) u143 143)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2348,(R Z3974 u79 79),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u36 Z161 36),(R u91 Z1429 91),(R u56 Z2813 56),Z4128⟩,⟨Z503,Z1811,(R (R (R (R Z3236 u47 47) u59 59) u64 64) u191 191),Z503⟩,⟨Z899,Z2152,Z3900,Z899⟩,⟨(R u85 Z1106 85),(R u57 Z2490 57),Z3998,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u56 (R u32 Z1191 32) 56),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4026⟩,⟨Z400,(R u30 Z1519 30),(R u57 Z2927 57),Z4161⟩,⟨(R u91 Z558 91),(R u101 Z1901 101),Z3319,(R u91 Z558 91)⟩,⟨Z946,Z2214,Z3935,Z946⟩⟩,⟨⟨(R u65 Z71 65),(R u121 (R u91 Z1277 91) 121),Z2682,Z4048⟩,⟨Z465,(R u37 (R u1 Z1678 1) 37),(R (R Z3102 u122 122) u123 123),Z465⟩,⟨Z614,(R (R (R Z1983 u40 40) u47 47) u167 167),Z3505,Z614⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z2304 101),Z3956,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1373 91),(R u56 Z2767 56),Z4102⟩,⟨Z488,(R Z1759 u100 100),Z3187,Z488⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R u121 Z2093 121),Z3756,(R (R (R Z828 u79 79) u96 96) u112 112)⟩,⟨(R u85 Z1065 85),Z2365,(R Z3980 u79 79),(R u85 Z1065 85)⟩⟩,⟨⟨Z175,Z1436,Z2824,Z4141⟩,⟨Z507,(R (R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52) u164 164),Z3245,Z507⟩,⟨Z920,(R Z2167 u122 122),Z3913,Z920⟩,⟨(R u21 Z1130 21),Z2560,Z4004,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨Z35,(R u56 (R u32 Z1200 32) 56),Z2623,(R Z4031 u60 60)⟩,⟨(R u1 Z408 1),(R u32 Z1561 32),(R u121 Z2940 121),(R u1 Z408 1)⟩,⟨(R (R (R Z587 u16 16) u44 44) u140 140),(R u37 Z1911 37),Z3325,(R (R (R Z587 u16 16) u44 44) u140 140)⟩,⟨Z969,(R Z2221 u123 123),(R Z3940 u79 79),Z969⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2700,Z4084⟩,⟨Z472,(R u101 (R u65 Z1704 65) 101),(R u57 Z3117 57),Z472⟩,⟨Z625,(R u101 Z1995 101),Z3524,Z625⟩,⟨Z1025,(R u48 Z2330 48),(R Z3961 u79 79),Z1025⟩⟩,⟨⟨(R u36 Z150 36),(R (R u91 Z1390 91) u123 123),Z2797,Z4118⟩,⟨Z495,(R u36 Z1770 36),(R (R Z3207 u94 94) u122 122),Z495⟩,⟨(R u21 (R u1 Z847 1) 21),(R u121 Z2106 121),Z3823,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1073 85),Z2375,Z3984,(R u85 Z1073 85)⟩⟩,⟨⟨Z184,(R u85 Z1490 85),Z2851,Z4146⟩,⟨Z517,(R (R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52) u164 164),Z3252,Z517⟩,⟨Z924,(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3918,Z924⟩,⟨(R u21 Z1144 21),(R (R Z2566 u58 58) u178 178),Z4008,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1167 85),Z2586,Z4015⟩,⟨Z288,(R u32 (R u30 Z1504 30) 32),(R (R (R u56 (R Z2883 u40 40) 56) u64 64) u184 184),Z4152⟩,⟨(R Z533 u27 27),(R u101 Z1890 101),(R Z3263 u123 123),(R Z533 u27 27)⟩,⟨Z930,Z2198,Z3923,Z930⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1232 u96 96) u120 120),(R Z2641 u123 123),Z4039⟩,⟨(R u65 Z447 65),(R (R Z1603 u79 79) u96 96),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u65 Z447 65)⟩,⟨Z596,(R u101 Z1938 101),Z3412,Z596⟩,⟨(R u91 Z980 91),Z2265,Z3947,(R u91 Z980 91)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1338 u122 122),(R u101 (R u85 Z2742 85) 101),Z4093⟩,⟨Z477,(R u36 Z1727 36),(R u121 Z3143 121),Z477⟩,⟨(R Z721 u94 94),(R (R (R Z2058 u100 100) u112 112) u120 120),Z3665,(R Z721 u94 94)⟩,⟨Z1039,(R u48 Z2342 48),(R Z3970 u79 79),Z1039⟩⟩,⟨⟨(R u36 Z157 36),(R u91 Z1423 91),Z2806,Z4125⟩,⟨Z500,Z1791,(R (R (R (R Z3232 u47 47) u59 59) u64 64) u191 191),Z500⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3868,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u30 (R u21 Z1081 21) 30),(R (R Z2430 u79 79) u112 112),Z3995,(R u30 (R u21 Z1081 21) 30)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1182,(R Z2592 u122 122),Z4021⟩,⟨Z333,(R u32 (R u30 Z1514 30) 32),(R u57 Z2924 57),Z4158⟩,⟨Z547,(R u101 Z1895 101),(R (R (R Z3316 u96 96) u112 112) u120 120),Z547⟩,⟨Z934,Z2205,Z3932,Z934⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1268 121),(R Z2646 u123 123),Z4044⟩,⟨Z460,(R u37 (R u1 Z1666 1) 37),(R (R Z3099 u122 122) u123 123),Z460⟩,⟨Z610,(R u37 Z1970 37),Z3495,Z610⟩,⟨(R (R Z1010 u28 28) u148 148),Z2276,Z3953,(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z127 65),(R u91 Z1369 91),(R u56 Z2764 56),Z4099⟩,⟨Z481,Z1756,(R u30 Z3178 30),Z481⟩,⟨(R (R (R Z748 u16 16) u47 47) u143 143),(R u57 Z2074 57),Z3746,(R (R (R Z748 u16 16) u47 47) u143 143)⟩,⟨(R u85 Z1060 85),Z2354,(R Z3976 u79 79),(R u85 Z1060 85)⟩⟩,⟨⟨Z162,(R u91 Z1430 91),(R u56 Z2814 56),(R Z4130 u60 60)⟩,⟨Z504,(R Z1813 u100 100),Z3239,Z504⟩,⟨Z904,Z2156,Z3901,Z904⟩,⟨(R u85 Z1108 85),(R u121 Z2516 121),Z4001,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1193 32),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4027⟩,⟨Z402,Z1553,(R u57 Z2928 57),(R Z4165 u60 60)⟩,⟨(R Z560 u79 79),(R u101 (R Z1904 u69 69) 101),Z3321,(R Z560 u79 79)⟩,⟨(R Z957 u27 27),(R Z2217 u123 123),(R Z3937 u60 60),(R Z957 u27 27)⟩⟩,⟨⟨Z87,(R u121 Z1280 121),Z2688,Z4049⟩,⟨Z469,(R u101 (R u65 Z1692 65) 101),Z3105,Z469⟩,⟨Z615,(R u101 Z1986 101),Z3517,Z615⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z2313 101),(R Z3958 u60 60),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z139,(R u91 Z1375 91),Z2770,Z4114⟩,⟨Z489,(R Z1760 u100 100),Z3198,Z489⟩,⟨Z830,(R u121 Z2096 121),Z3810,Z830⟩,⟨(R u85 Z1066 85),Z2372,Z3981,(R u85 Z1066 85)⟩⟩,⟨⟨Z178,Z1440,Z2832,Z4142⟩,⟨Z512,(R (R (R (R u36 Z1840 36) u40 40) u44 44) u164 164),Z3246,Z512⟩,⟨Z921,(R Z2168 u122 122),(R Z3915 u60 60),Z921⟩,⟨(R u21 Z1131 21),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4005,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u56 (R u32 Z1202 32) 56),Z2624,Z4032⟩,⟨(R u1 Z411 1),(R u32 Z1562 32),(R u121 Z2941 121),(R u1 Z411 1)⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R u37 Z1913 37),Z3327,(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u91 Z970 91),(R Z2222 u123 123),Z3941,(R u91 Z970 91)⟩⟩,⟨⟨(R u1 Z92 1),Z1322,(R u37 (R u21 Z2710 21) 37),Z4088⟩,⟨Z473,Z1712,(R u57 Z3118 57),Z473⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1996 101),Z3525,(R (R Z670 u69 69) u79 79)⟩,⟨Z1031,(R u48 Z2332 48),(R Z3962 u79 79),Z1031⟩⟩,⟨⟨(R u36 Z151 36),(R (R u91 Z1391 91) u123 123),Z2798,Z4119⟩,⟨Z496,(R u36 Z1771 36),(R (R Z3209 u94 94) u122 122),Z496⟩,⟨(R u21 (R u1 Z849 1) 21),Z2112,Z3824,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2377 u112 112),Z3989,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R Z189 u100 100),(R u85 Z1493 85),(R Z2855 u120 120),Z4147⟩,⟨Z519,(R u37 Z1873 37),(R Z3258 u123 123),Z519⟩,⟨Z925,(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),(R Z3919 u79 79),Z925⟩,⟨(R u85 Z1156 85),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z4011 u60 60),(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1168 85),(R Z2588 u122 122),Z4016⟩,⟨(R Z298 u69 69),(R u32 (R u30 Z1511 30) 32),(R (R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64) u184 184),Z4153⟩,⟨(R u91 Z541 91),(R u101 Z1891 101),Z3291,(R u91 Z541 91)⟩,⟨Z931,Z2200,Z3927,Z931⟩⟩,⟨⟨(R u65 Z64 65),Z1235,(R Z2642 u123 123),Z4040⟩,⟨(R u65 Z450 65),(R u32 (R u30 Z1608 30) 32),Z3095,(R u65 Z450 65)⟩,⟨Z600,(R u101 Z1939 101),Z3417,Z600⟩,⟨(R u91 Z982 91),(R (R Z2270 u100 100) u112 112),Z3948,(R u91 Z982 91)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1339 u94 94) u122 122),(R u101 (R u85 Z2745 85) 101),Z4094⟩,⟨Z478,(R u36 Z1728 36),(R u121 Z3144 121),Z478⟩,⟨(R Z722 u94 94),Z2064,Z3666,(R Z722 u94 94)⟩,⟨Z1040,(R u48 Z2343 48),(R Z3971 u79 79),Z1040⟩⟩,⟨⟨(R u36 Z159 36),(R u91 Z1424 91),(R u56 Z2811 56),Z4126⟩,⟨Z501,Z1808,(R (R (R Z3233 u59 59) u64 64) u191 191),Z501⟩,⟨Z883,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3897 u79 79),Z883⟩,⟨(R u30 (R u21 Z1085 21) 30),(R (R Z2432 u79 79) u112 112),Z3996,(R u30 (R u21 Z1085 21) 30)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1187 32),(R Z2593 u122 122),Z4023⟩,⟨(R (R Z352 u69 69) u79 79),(R u32 (R u30 Z1515 30) 32),(R u57 Z2925 57),Z4159⟩,⟨(R u91 Z548 91),(R u101 Z1896 101),Z3317,(R u91 Z548 91)⟩,⟨Z936,Z2207,Z3933,Z936⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1271 121),Z2675,Z4045⟩,⟨Z462,(R u37 (R u1 Z1672 1) 37),(R (R Z3100 u122 122) u123 123),Z462⟩,⟨Z612,(R u37 Z1971 37),Z3500,Z612⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z2285 37),Z3954,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z128 65),(R u91 Z1370 91),(R u56 Z2765 56),Z4100⟩,⟨Z484,Z1757,(R (R (R Z3179 u58 58) u64 64) u190 190),Z484⟩,⟨Z814,(R u57 Z2076 57),Z3747,Z814⟩,⟨(R u85 Z1062 85),Z2361,(R (R Z3978 u60 60) u79 79),(R u85 Z1062 85)⟩⟩,⟨⟨Z172,Z1434,(R u56 Z2815 56),Z4131⟩,⟨Z505,(R Z1814 u100 100),Z3240,Z505⟩,⟨Z906,(R Z2164 u122 122),Z3907,Z906⟩,⟨(R u85 Z1109 85),Z2537,Z4002,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u56 (R u32 Z1197 32) 56),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4028⟩,⟨Z404,(R u32 Z1556 32),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4166 u60 60)⟩,⟨Z565,Z1905,Z3322,Z565⟩,⟨(R Z962 u27 27),(R Z2219 u123 123),Z3938,(R Z962 u27 27)⟩⟩,⟨⟨Z88,Z1288,(R (R Z2694 u100 100) u120 120),Z4081⟩,⟨Z470,(R u101 (R u65 Z1698 65) 101),(R u57 Z3106 57),Z470⟩,⟨Z616,(R u101 Z1987 101),Z3519,Z616⟩,⟨Z1017,(R u101 Z2320 101),Z3959,Z1017⟩⟩,⟨⟨Z141,(R u91 Z1381 91),Z2778,Z4116⟩,⟨Z491,(R Z1761 u100 100),(R Z3205 u122 122),Z491⟩,⟨(R u21 (R u1 Z836 1) 21),(R u121 Z2100 121),Z3816,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1068 85),Z2373,Z3982,(R u85 Z1068 85)⟩⟩,⟨⟨Z179,(R u85 Z1487 85),Z2849,Z4143⟩,⟨Z513,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3247,Z513⟩,⟨Z922,(R Z2169 u122 122),Z3916,Z922⟩,⟨(R u21 Z1140 21),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4006,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1214,Z2630,Z4033⟩,⟨(R u65 Z434 65),(R u32 Z1563 32),(R u121 Z2942 121),(R u65 Z434 65)⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R u101 Z1932 101),Z3328,(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u91 Z971 91),Z2252,Z3942,(R u91 Z971 91)⟩⟩,⟨⟨(R u1 Z99 1),Z1328,(R u37 (R u21 Z2716 21) 37),Z4089⟩,⟨Z474,(R u36 Z1723 36),(R u121 Z3132 121),Z474⟩,⟨Z671,(R u101 Z1998 101),Z3644,Z671⟩,⟨Z1036,(R u48 Z2333 48),(R Z3963 u79 79),Z1036⟩⟩,⟨⟨(R u36 Z154 36),(R (R u91 Z1392 91) u123 123),Z2799,(R Z4121 u60 60)⟩,⟨Z497,(R u36 Z1773 36),(R (R Z3210 u94 94) u122 122),Z497⟩,⟨(R u85 (R u65 Z862 65) 85),Z2117,Z3825,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1076,(R Z2379 u112 112),Z3990,Z1076⟩⟩,⟨⟨(R Z191 u100 100),(R Z1496 u94 94),(R Z2856 u120 120),Z4148⟩,⟨Z521,(R u37 Z1879 37),(R Z3259 u123 123),Z521⟩,⟨Z927,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3920,Z927⟩,⟨(R u85 Z1157 85),Z2579,(R Z4012 u60 60),(R u85 Z1157 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
