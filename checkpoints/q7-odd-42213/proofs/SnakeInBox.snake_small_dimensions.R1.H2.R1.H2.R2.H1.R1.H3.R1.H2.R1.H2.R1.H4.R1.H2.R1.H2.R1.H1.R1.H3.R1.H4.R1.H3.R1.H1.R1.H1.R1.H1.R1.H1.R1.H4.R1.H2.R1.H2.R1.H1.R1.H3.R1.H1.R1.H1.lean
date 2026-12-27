import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2752573 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 15436636262) (lf 548869) (lf 548869)) (lf 7449485359) (lf 121510330785989) (lf 3227907)) (node (lf 9731956871) (lf 136901614280873) (lf 1576312652513886286) (lf 3326269)) (node (lf 88521223397517) (lf 581699) (lf 15638241449) (lf 3375473)) (node (lf 127005338443943) (lf 7315529805) (lf 137454121795762) (lf 136349911810076))) (node (node (node (lf 4630585349) (lf 15772319828) (lf 4630585349) (lf 4630585349)) (lf 1450033) (lf 6376087635) (lf 3293455)) (node (lf 6493974569610265067656) (lf 9224227824150620029082) (lf 1153045214430625952) (lf 3293511)) (node (lf 12751995034) (lf 15369674949) (lf 8389501005) (lf 3506553)) (node (lf 101716168335525) (lf 1695823) (lf 8389615675) (lf 15033720928))) (node (node (node (lf 7231862348606289805445) (lf 136354475212896) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318323159184) (lf 68725987057741) (lf 3309861)) (node (lf 3556941829) (lf 95509714816837451367415836) (lf 128108474179749) (lf 3293533)) (node (lf 1466531) (lf 118211393151111) (lf 8523735087) (lf 3506559)) (node (lf 876603) (lf 1712209) (lf 141304224768221) (lf 11274838056))) (node (node (node (lf 9731907717) (lf 16912449643) (lf 9731907717) (lf 9731907717)) (lf 101716973740197) (lf 123709890928797) (lf 3457327)) (node (lf 18790645768) (lf 1040447) (lf 131407143526599) (lf 3457381)) (node (lf 99517145063557) (lf 876623) (lf 1657385143260282928) (lf 136349106503696)) (node (lf 4094009381) (lf 6107603027) (lf 140754603163886) (lf 123157382692916)))) (node (node (node (node (lf 1335429) (lf 1925315) (lf 1335429) (lf 1335429)) (lf 4228243471) (lf 120960574963908) (lf 3326211)) (node (lf 113811198713999) (lf 1531963) (lf 53332690051153) (lf 3440961)) (node (lf 121506840682645) (lf 1630403) (lf 893035) (lf 3482023)) (node (lf 1035923583015338118) (lf 7315628109) (lf 3080313) (lf 11275624488))) (node (node (node (lf 4630683653) (lf 15034138720) (lf 4630683653) (lf 4630683653)) (lf 3288703017) (lf 14832853147) (lf 3375385)) (node (lf 7674638256168252850312) (lf 8389107771) (lf 6913040483) (lf 3244363)) (node (lf 10805813393) (lf 125907840311429) (lf 110016824868412175078228012) (lf 3375485)) (node (lf 101716168319113) (lf 6375989319) (lf 16980599003) (lf 15436374118))) (node (node (node (lf 11208351879) (lf 15301697636) (lf 11208351879) (lf 11208351879)) (lf 483379) (lf 51132995575837) (lf 3326247)) (node (lf 46732801122309) (lf 103915996946589) (lf 1044961022799544484) (lf 3318163)) (node (lf 55528357437477) (lf 15637995717) (lf 140203773452463) (lf 10939924496)) (node (lf 1532077) (lf 53331750395921) (lf 1153060609606910140) (lf 123156577386536))) (node (node (node (lf 1155085) (lf 138555109113976) (lf 1155085) (lf 1155085)) (lf 103916265447589) (lf 139103053717709) (lf 3473717)) (node (lf 14698127515) (lf 17114325179) (lf 1071984270166999206) (lf 3408231)) (node (lf 125906229502117) (lf 1695949) (lf 1007699) (lf 10940022812)) (node (lf 11879686285) (lf 14698602707) (lf 140204511707326) (lf 15772057652)))) (node (node (node (node (lf 1597575) (lf 16913031292) (lf 1597575) (lf 1597575)) (lf 11879702671) (lf 120960574849172) (lf 3514795)) (node (lf 44533509398537) (lf 4228341787) (lf 193520556802128) (lf 3547567)) (node (lf 8117288054694580748428) (lf 55531042086981) (lf 1941739) (lf 3391859)) (node (lf 26940786663433) (lf 14027432077) (lf 17181909224) (lf 1597475))) (node (node (node (lf 11074084997) (lf 1925334) (lf 11074084997) (lf 11074084997)) (lf 401449) (lf 53332555817045) (lf 3490073)) (node (lf 14161191059) (lf 4094074909) (lf 59930162520133) (lf 3178833)) (node (lf 123156108116112) (lf 179225630400578) (lf 1135037413930598604) (lf 3473789)) (node (lf 6789194545579406164104) (lf 100949364644900102929432590) (lf 16846119099) (lf 1925283))) (node (node (node (lf 1140924421) (lf 139653278580836) (lf 1140924421) (lf 1140924421)) (lf 837768498751226002) (lf 123709890978005) (lf 3457321)) (node (lf 117110136283283) (lf 851282596235411612) (lf 56631493189671) (lf 3440993)) (node (lf 55528894341157) (lf 114362498449544) (lf 1144045712696983726) (lf 13087408144)) (node (lf 1925295) (lf 15101206735) (lf 2089087) (lf 15771959336))) (node (node (lf 95118293082253) (lf 846777897163571348) (lf 9298167940976811344076) (lf 3408183)) (node (lf 981886983818403986) (lf 175926021685296) (lf 136904835916005) (lf 3539303)) (node (lf 8412526037914533249156) (lf 1695939) (lf 679987) (lf 13087506460)) (node (lf 15906218149) (lf 1744981) (lf 141304224751841) (lf 14227767363)))) (node (node (node (node (lf 1089541) (lf 123159530176596) (lf 1089541) (lf 1089541)) (lf 16040452263) (lf 1761478) (lf 3211529)) (node (lf 114908697059469) (lf 12819325083) (lf 141302345375905) (lf 3342661)) (node (lf 8117414157133615890572) (lf 11953940561512599404548) (lf 1941613) (lf 3408249)) (node (lf 1333088032240467976) (lf 15906611405) (lf 140754200363192) (lf 14228414548))) (node (node (node (lf 13221601413) (lf 125359358771296) (lf 13221601413) (lf 13221601413)) (lf 97318390276241) (lf 68725718605853) (lf 3490077)) (node (lf 1220629) (lf 8389107741) (lf 1603340847750594596) (lf 3424597)) (node (lf 417827) (lf 15503909063) (lf 8523735143) (lf 3383707)) (node (lf 8560118009301034107016) (lf 16040714439) (lf 1711436586065690684) (lf 16912769148))) (node (node (node (lf 92918464454791) (lf 138553901154406) (lf 92918464454791) (lf 92918464454791)) (lf 1387141674136125476) (lf 121510733455517) (lf 3244331)) (node (lf 117110136283269) (lf 1564735) (lf 1612349146650951718) (lf 3539297)) (node (lf 88255274414894044026257412) (lf 127557309071496) (lf 7449976881) (lf 125353990062096)) (node (lf 1417261) (lf 14027432081) (lf 1720444884831944766) (lf 12080144436))) (node (node (lf 918820095555379332) (lf 4228276263) (lf 9298154428528259072156) (lf 3522871)) (node (lf 10478164998020038606868) (lf 21475344432) (lf 136904835915945) (lf 3211631)) (node (lf 56628003282983) (lf 1053962173398220994) (lf 2056371) (lf 125354795368476)) (node (lf 8707709976289488437388) (lf 1531274456545771540) (lf 141304157634784) (lf 15033172035))))) (node (node (node (node (node (lf 141841429446660) (lf 876611) (lf 141841429446660) (lf 141841429446660)) (lf 4228243495) (lf 121510330785941) (lf 3252619)) (node (lf 113809185431687) (lf 12416614568) (lf 1576329145255452762) (lf 3350935)) (node (lf 103914386186381) (lf 680003) (lf 16712016041) (lf 3408241)) (node (lf 127004935774343) (lf 6241755205) (lf 2039929) (lf 138548935098396))) (node (node (node (lf 1409392645) (lf 136353669906516) (lf 1409392645) (lf 1409392645)) (lf 3288719401) (lf 8255168603) (lf 3457297)) (node (lf 7674566190327676371080) (lf 1548349) (lf 140752589553824) (lf 3342663)) (node (lf 104464343318670) (lf 14295801989) (lf 8389500973) (lf 3539321)) (node (lf 101716705222823) (lf 5436465223) (lf 8523833435) (lf 15301640227))) (node (node (node (lf 9597689991) (lf 138553498501216) (lf 9597689991) (lf 9597689991)) (lf 1466419) (lf 53332555702301) (lf 3211559)) (node (lf 5704425477) (lf 103916399665309) (lf 130307497435301) (lf 3211615)) (node (lf 1859747) (lf 127008023044231) (lf 69826438291503) (lf 3539327)) (node (lf 10994736881380318609442) (lf 6510223439) (lf 141304224768189) (lf 13087604776))) (node (node (node (lf 11342520453) (lf 16913358972) (lf 11342520453) (lf 11342520453)) (lf 101716973740181) (lf 139103322218701) (lf 3375413)) (node (lf 1269787) (lf 8523341871) (lf 127008828350631) (lf 3506533)) (node (lf 125906229469349) (lf 745539) (lf 202317522141232) (lf 138548129792016)) (node (lf 7315234853) (lf 14430150867) (lf 1153061709118554302) (lf 125356405981236)))) (node (node (node (node (lf 1597573) (lf 16643981379) (lf 1597573) (lf 1597573)) (lf 7449600047) (lf 120960574963860) (lf 3350935)) (node (lf 11745222791) (lf 4228358203) (lf 193520556818524) (lf 3473729)) (node (lf 121506572181645) (lf 1728707) (lf 909419) (lf 3506545)) (node (lf 1384489) (lf 14027432133) (lf 3080313) (lf 12080021539))) (node (node (node (lf 4630814725) (lf 15302574180) (lf 4630814725) (lf 4630814725)) (lf 3288702993) (lf 14698569883) (lf 3408153)) (node (lf 7674638256168252833928) (lf 68723570860085) (lf 15504023779) (lf 3293515)) (node (lf 15100813469) (lf 125908377182341) (lf 139104127590605) (lf 3391869)) (node (lf 128105521160357) (lf 7449731143) (lf 16980598971) (lf 876579))) (node (node (node (lf 13356032135) (lf 15772450916) (lf 13356032135) (lf 13356032135)) (lf 12550840499) (lf 68725718556701) (lf 3375401)) (node (lf 10182981059645553156100) (lf 139100905971885) (lf 1062975421309026468) (lf 3342687)) (node (lf 29139809902597) (lf 13356277897) (lf 131407143362735) (lf 92368640737296)) (node (lf 1925293) (lf 5436448785) (lf 1153060609606779068) (lf 125355600674856))) (node (node (node (lf 42333143965709) (lf 139654620758136) (lf 42333143965709) (lf 42333143965709)) (lf 103916265447573) (lf 121510330736797) (lf 3506485)) (node (lf 120407060603027) (lf 17114325167) (lf 1044962122311188646) (lf 3424615)) (node (lf 125906229436549) (lf 1679555) (lf 1007667) (lf 92369446043676)) (node (lf 15906250925) (lf 14430134419) (lf 141304359002361) (lf 136351522422836)))) (node (node (node (node (lf 1335443) (lf 17046683715) (lf 1335443) (lf 1335443)) (lf 16040468655) (lf 14430126278) (lf 3547567)) (node (lf 10035389073414974177288) (lf 12819341499) (lf 141302345474257) (lf 3178821)) (node (lf 8117414157133615939732) (lf 46734412128261) (lf 1958123) (lf 3473779)) (node (lf 26940786647049) (lf 14832738501) (lf 140754200363192) (lf 1335363))) (node (node (node (lf 13221568645) (lf 16644751480) (lf 13221568645) (lf 13221568645)) (lf 3288670225) (lf 68725987057755) (lf 3522841)) (node (lf 12013756563) (lf 8389107765) (lf 55531981545509) (lf 3293521)) (node (lf 1335331) (lf 14430101703) (lf 1067481769849749676) (lf 3506557)) (node (lf 8560118009301034123428) (lf 14027448519) (lf 2072701) (lf 16643981347))) (node (node (node (lf 2751537157) (lf 15435915366) (lf 2751537157) (lf 2751537157)) (lf 1482805) (lf 139103322218715) (lf 3522857)) (node (lf 99516339626117) (lf 1135011022429913244) (lf 1612349146651181126) (lf 3473761)) (node (lf 55528894275589) (lf 1044949476048404616) (lf 1076488969238724782) (lf 116557896908816)) (node (lf 1532067) (lf 14027448465) (lf 69826438225983) (lf 136350717116456))) (node (node (lf 112710479126669) (lf 828761849185206420) (lf 8265136760400524181660) (lf 3424567)) (node (lf 1286173) (lf 175926021685296) (lf 15638257893) (lf 3260781)) (node (lf 8412526040113556504708) (lf 1794255) (lf 1666398938913718322) (lf 116558702215196)) (node (lf 12684992653) (lf 46734814781461) (lf 141304291885304) (lf 14228676692)))) (node (node (node (node (lf 872488965) (lf 125358553464916) (lf 872488965) (lf 872488965)) (lf 16040583343) (lf 14430126278) (lf 3293449)) (node (lf 114908697043081) (lf 16845889723) (lf 140752589652176) (lf 3162439)) (node (lf 10805797007) (lf 14295867589) (lf 8389501029) (lf 3424633)) (node (lf 1333091880732508168) (lf 14832738445) (lf 2056315) (lf 1753123))) (node (node (node (lf 11074183301) (lf 126458870415456) (lf 11074183301) (lf 11074183301)) (lf 97318457409704) (lf 53332555767885) (lf 3522845)) (node (lf 1946329093) (lf 68723570810925) (lf 1603336999258325028) (lf 3473749)) (node (lf 811043) (lf 14430036103) (lf 7449927759) (lf 3408255)) (node (lf 385069) (lf 13893165199) (lf 1711436586065559612) (lf 17046683683))) (node (node (node (lf 9731907719) (lf 139653412798566) (lf 9731907719) (lf 9731907719)) (lf 1387141674136125460) (lf 139103053766813) (lf 3260715)) (node (lf 810733704834072708) (lf 516155) (lf 13208364209366475784230) (lf 3375461)) (node (lf 99517413531813) (lf 745549) (lf 7449747505) (lf 126453501706256)) (node (lf 3288703013) (lf 15101206673) (lf 1720444884026638398) (lf 13087703092))) (node (node (lf 918828891648401540) (lf 417831) (lf 9298167940976408625308) (lf 3178813)) (node (lf 10478164998020038606860) (lf 21475328048) (lf 15638257833) (lf 3285391)) (node (lf 6912548903) (lf 1679437) (lf 1859795) (lf 126454307012636)) (node (lf 1433647) (lf 1531270608053633044) (lf 3162371) (lf 15301640259))))) (node (node (node (node (node (lf 1106053) (lf 1925187) (lf 1106053) (lf 1106053)) (lf 3154436111) (lf 117112149942421) (lf 3260675)) (node (lf 11745239183) (lf 16644513972) (lf 1576329145188302926) (lf 3375425)) (node (lf 121506572230797) (lf 811075) (lf 1117020816129425576) (lf 3441009)) (node (lf 127005338427527) (lf 7315497029) (lf 3080313) (lf 139648446742556))) (node (node (node (lf 4630618117) (lf 138552693194836) (lf 4630618117) (lf 4630618117)) (lf 3288719377) (lf 6376087579) (lf 3522833)) (node (lf 7674638247921714299016) (lf 4094124085) (lf 1153045214430625952) (lf 3162443)) (node (lf 12751995022) (lf 15369543813) (lf 68726792429645) (lf 3187075)) (node (lf 101716168335497) (lf 6376005711) (lf 8523833403) (lf 15302156388))) (node (node (node (lf 11208302727) (lf 139653010145376) (lf 11208302727) (lf 11208302727)) (lf 434227) (lf 68725987057693) (lf 3227943)) (node (lf 5704687637) (lf 139100906021045) (lf 1062977070778040516) (lf 3244383)) (node (lf 1351717) (lf 8486466157489704943750) (lf 110621361574202983892762670) (lf 85771570872336)) (node (lf 1433773) (lf 5436465169) (lf 141304224653533) (lf 116559507521576))) (node (node (node (lf 11342585993) (lf 17046683755) (lf 11342585993) (lf 11342585993)) (lf 103915996995733) (lf 123709890863261) (lf 3391797)) (node (lf 10537361555) (lf 8523341883) (lf 131407143297191) (lf 3539301)) (node (lf 125905424130181) (lf 876635) (lf 202317387923504) (lf 139647641436176)) (node (lf 7315365933) (lf 14698586323) (lf 140754603163838) (lf 126455917625396)))) (node (node (node (node (lf 1204359) (lf 16644595832) (lf 1204359) (lf 1204359)) (lf 91277957943850287122137102) (lf 117112082825364) (lf 3416479)) (node (lf 13892706439) (lf 4094124083) (lf 1585320401457348688) (lf 3506497)) (node (lf 121508719730829) (lf 1859779) (lf 876643) (lf 3539313)) (node (lf 26940786663461) (lf 14832771277) (lf 3080313) (lf 12080930868))) (node (node (node (lf 9463472261) (lf 15436791910) (lf 9463472261) (lf 9463472261)) (lf 401453) (lf 1126020867820241050) (lf 3424537)) (node (lf 10403094675) (lf 68723570860061) (lf 8634112179769926238370) (lf 3342667)) (node (lf 15100813457) (lf 8412670172895966150788) (lf 139104127590573) (lf 3416479)) (node (lf 128105521225897) (lf 7449862223) (lf 17114816731) (lf 1925155))) (node (node (node (lf 891803995215036551) (lf 136354743648356) (lf 891803995215036551) (lf 891803995215036551)) (lf 12148170899) (lf 68725718491165) (lf 3408169)) (node (lf 99516339626131) (lf 139100905971869) (lf 1062977070777794724) (lf 3375457)) (node (lf 55528894308389) (lf 15638077639) (lf 140203773255855) (lf 98965710602256)) (node (lf 1433763) (lf 6510223377) (lf 1139548160517701820) (lf 126455112319016))) (node (node (node (lf 9887797121270329483268) (lf 139654889193596) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 101716973625493) (lf 139103053717661) (lf 3522869)) (node (lf 120409073885339) (lf 139650796044462) (lf 1071984270166769830) (lf 3457383)) (node (lf 6641602578041397330052) (lf 1794253) (lf 811091) (lf 98966515908636)) (node (lf 12684992677) (lf 14698569875) (lf 141304359002337) (lf 138550545711156)))) (node (node (node (node (lf 1597587) (lf 17047249022) (lf 1597587) (lf 1597587)) (lf 12819226791) (lf 1761490) (lf 3383707)) (node (lf 10035389090457605750792) (lf 12685107355) (lf 123709890896033) (lf 3227973)) (node (lf 8117414157133615939724) (lf 55531042021381) (lf 1925347) (lf 3252619)) (node (lf 10920688686960707141640) (lf 15906480325) (lf 17181909176) (lf 1597603))) (node (node (node (lf 10000375941) (lf 16913186940) (lf 10000375941) (lf 10000375941)) (lf 401425) (lf 53332555816989) (lf 3391773)) (node (lf 14161240211) (lf 4094009373) (lf 59930162274341) (lf 3375445)) (node (lf 303139) (lf 15503843527) (lf 1135037413930401964) (lf 3539325)) (node (lf 8560081976655523119240) (lf 16040730831) (lf 68726792364093) (lf 16644333688))) (node (node (node (lf 2751602697) (lf 15772467302) (lf 2751602697) (lf 2751602697)) (lf 33538661720085) (lf 123709890977949) (lf 3162411)) (node (lf 117108525670533) (lf 1135011022429847708) (lf 1612349146651181094) (lf 3490145)) (node (lf 88253503491431971867082756) (lf 127556637982856) (lf 1144045712696787118) (lf 14362476560)) (node (lf 1925307) (lf 123709085573265) (lf 1720444884832075870) (lf 138549740404776))) (node (node (lf 112711552868493) (lf 846776247694688404) (lf 9298167940976811344028) (lf 3473719)) (node (lf 10478020865789331144716) (lf 21475344444) (lf 128108608659625) (lf 3309933)) (node (lf 1368103) (lf 1794243) (lf 2056419) (lf 14362574876)) (node (lf 15906349229) (lf 51132995510293) (lf 141304291885280) (lf 1753155)))) (node (node (node (node (lf 1409359877) (lf 126458065109076) (lf 1409359877) (lf 1409359877)) (lf 16040452239) (lf 1794139) (lf 3326217)) (node (lf 114909770817677) (lf 12550824091) (lf 123709823778976) (lf 3211591)) (node (lf 12819062927) (lf 15369609413) (lf 7315693645) (lf 3449251)) (node (lf 1333091880732491784) (lf 15906480269) (lf 8523849851) (lf 1753251))) (node (node (node (lf 13221666949) (lf 15033262176) (lf 13221666949) (lf 13221666949)) (lf 97318457409680) (lf 68725987057749) (lf 3178789)) (node (lf 3557007381) (lf 68723570810909) (lf 1603340847750348836) (lf 3490133)) (node (lf 1351843) (lf 15503777927) (lf 7449927727) (lf 3441023)) (node (lf 876589) (lf 16040714383) (lf 1711436585126035516) (lf 17046986878))) (node (node (node (lf 11342520455) (lf 16643981419) (lf 11342520455) (lf 11342520455)) (lf 1387137825643986964) (lf 123709890928845) (lf 3309867)) (node (lf 954848892909928580) (lf 8523341883) (lf 131407277777095) (lf 3391845)) (node (lf 95119098552453) (lf 647235) (lf 202317522370640) (lf 9664552976)) (node (lf 4094042157) (lf 1008921229322190992) (lf 141304358985967) (lf 116560312827956))) (node (node (lf 918828892453707908) (lf 516135) (lf 69825498701915) (lf 3195197)) (node (lf 10478164998020038557708) (lf 1597507) (lf 16712016101) (lf 3309935)) (node (lf 6912598055) (lf 5436448837) (lf 1859763) (lf 10469859356)) (node (lf 3288719399) (lf 12544200348022960848916) (lf 3187075) (lf 15302418532))))) (node (node (node (node (node (lf 1204357) (lf 1597547) (lf 1204357) (lf 1204357)) (lf 7449468967) (lf 121510330671253) (lf 3293443)) (node (lf 13892722831) (lf 16644513960) (lf 1843297) (lf 3408193)) (node (lf 103914654638229) (lf 1614019) (lf 1925227) (lf 3457393)) (node (lf 783718705347707014) (lf 5167947789) (lf 3080313) (lf 11274616867))) (node (node (node (lf 2483200005) (lf 139652204838996) (lf 2483200005) (lf 2483200005)) (lf 401455) (lf 16846135515) (lf 3277077)) (node (lf 7674638256168252850316) (lf 4094124061) (lf 1859683) (lf 3195211)) (node (lf 12751945870) (lf 117111747289221) (lf 68726792429613) (lf 3219847)) (node (lf 101716705222821) (lf 7449747535) (lf 17114833147) (lf 15435874339))) (node (node (node (lf 13355786375) (lf 126459138850916) (lf 13355786375) (lf 13355786375)) (lf 3959857203) (lf 68725718556749) (lf 3309863)) (node (lf 46732801187861) (lf 139100906021021) (lf 1062977070778040484) (lf 3293535)) (node (lf 29140078370853) (lf 14027382981) (lf 140203773452495) (lf 9663963152)) (node (lf 1417379) (lf 6510223437) (lf 1153060609606910172) (lf 14362673192))) (node (node (node (lf 756683911430455428) (lf 17047576702) (lf 756683911430455428) (lf 756683911430455428)) (lf 99517816152213) (lf 139103322218653) (lf 3424565)) (node (lf 12550643867) (lf 8523341871) (lf 1071984270166999238) (lf 3359079)) (node (lf 99517413499013) (lf 12175328519692063703106) (lf 1007715) (lf 10469269532)) (node (lf 11879686309) (lf 14295916691) (lf 140754603065534) (lf 12080472116)))) (node (node (node (node (lf 1335431) (lf 16912449603) (lf 1335431) (lf 1335431)) (lf 12819243183) (lf 990909030104334484) (lf 3449251)) (node (lf 927837190414786694) (lf 8254890043) (lf 193520556818512) (lf 3522881)) (node (lf 6936696433977169445004) (lf 1613893) (lf 1007723) (lf 3359091)) (node (lf 22542605918217) (lf 15906513101) (lf 141303956185273) (lf 548899))) (node (node (node (lf 10000343173) (lf 1753195) (lf 10000343173) (lf 10000343173)) (lf 3288670225) (lf 1810525) (lf 3473689)) (node (lf 12013707411) (lf 4094074925) (lf 1876069) (lf 3440975)) (node (lf 123705863938193) (lf 1630279) (lf 139104127393965) (lf 3441021)) (node (lf 128105521160329) (lf 6375989263) (lf 17114816699) (lf 1335403))) (node (node (node (lf 1122313) (lf 138553766936676) (lf 1122313) (lf 1122313)) (lf 12550824083) (lf 105181121531399715726917660) (lf 3424553)) (node (lf 117108525670547) (lf 139100905906333) (lf 1892455) (lf 3408225)) (node (lf 55528088969221) (lf 127557309087940) (lf 1144045712696983758) (lf 9664225296)) (node (lf 1532079) (lf 12396644407632502292496) (lf 1153060608667254972) (lf 11275165736))) (node (node (lf 86321394720901) (lf 846777897163571364) (lf 139103053652125) (lf 3359031)) (node (lf 14698111123) (lf 4228358193) (lf 1071983720075411622) (lf 3506535)) (node (lf 8412490009117514285188) (lf 1925325) (lf 811059) (lf 10469531676)) (node (lf 11611185293) (lf 8043744303020015894674) (lf 141304358969569) (lf 139650057355316)))) (node (node (node (node (lf 873787397950718084) (lf 14363033684) (lf 873787397950718084) (lf 873787397950718084)) (lf 11745419407) (lf 14430126278) (lf 3178761)) (node (lf 10035389090457605734408) (lf 12819325107) (lf 141302345474209) (lf 3293509)) (node (lf 8117414155484147122316) (lf 11953868503918561476612) (lf 2056427) (lf 3375481)) (node (lf 1333091880732508196) (lf 13758931085) (lf 16712007864) (lf 14227767331))) (node (node (node (lf 11074117765) (lf 17047404670) (lf 11074117765) (lf 11074117765)) (lf 97318524493969) (lf 68725718605909) (lf 3440925)) (node (lf 945853788618653843) (lf 8389107757) (lf 1603340847750594628) (lf 3391829)) (node (lf 319523) (lf 13893165191) (lf 1957999) (lf 3359103)) (node (lf 8560118005452542083208) (lf 14027448463) (lf 1711436586065690716) (lf 16912449571))) (node (node (node (lf 1188972292932182020) (lf 136354877866086) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 11363464594523139899412) (lf 139103053766869) (lf 3195179)) (node (lf 117110136348821) (lf 1135011022027194524) (lf 1612345298024710182) (lf 3514795)) (node (lf 88255274378863047984037892) (lf 127557309087880) (lf 7449976913) (lf 123154966773776)) (node (lf 1053944579064430754) (lf 15101206733) (lf 1720444884832075838) (lf 139649252048936))) (node (node (lf 95118293049477) (lf 846777897163456660) (lf 9298167940976811278492) (lf 3506487)) (node (lf 10478164980977407000588) (lf 175926021685296) (lf 16712016103) (lf 3342701)) (node (lf 3154452519) (lf 1925339) (lf 2056403) (lf 123155772080156)) (node (lf 15906218125) (lf 1531274456545771588) (lf 141304291852512) (lf 1753283)))) (node (node (node (node (lf 2483101701) (lf 14227955796) (lf 2483101701) (lf 2483101701)) (lf 8781505959783715618958) (lf 6376104027) (lf 3293453)) (node (lf 114910844690577) (lf 16845856923) (lf 140752589652128) (lf 3227975)) (node (lf 10738679950) (lf 13758931077) (lf 7315693613) (lf 3473785)) (node (lf 97318121824421) (lf 8707854109071898083468) (lf 8389615707) (lf 15033172003))) (node (node (node (lf 13221798021) (lf 15772418144) (lf 13221798021) (lf 13221798021)) (lf 97318457376912) (lf 53332555767837) (lf 3227941)) (node (lf 5704491029) (lf 68723570745373) (lf 130307766132933) (lf 3539285)) (node (lf 1368227) (lf 127008023109831) (lf 8523735119) (lf 3473791)) (node (lf 876591) (lf 1071971074416623758) (lf 141304224768237) (lf 98967321215016))) (node (node (node (lf 92918464454789) (lf 16644923512) (lf 92918464454789) (lf 92918464454789)) (lf 1387141674136010772) (lf 139103322218709) (lf 3326251)) (node (lf 172041) (lf 516143) (lf 128108608413863) (lf 3424613)) (node (lf 125905692598437) (lf 745551) (lf 202317522370608) (lf 15771762704)) (node (lf 7315267629) (lf 1728595) (lf 141304358887615) (lf 14362771508))) (node (node (lf 148437156888591) (lf 170428463464486) (lf 69825498701903) (lf 3277117)) (node (lf 88521223397525) (lf 565315) (lf 136904835899561) (lf 3342703)) (node (lf 10847144907794660253730) (lf 6241787981) (lf 1728691) (lf 15771861020)) (node (lf 4228259887) (lf 1531274456545656852) (lf 3195139) (lf 15435874371))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18b4368c71d0da1 0x59c164827690df 0x58413b487181a6 0x16742ec487381a6) (w 0x7b40f7810e90eb 0x16dc2b483f683db 0x21e62b485d890ef 0x1b7243dc4fb06a5)) (q (w 0x21fe381887d8e5a 0x96a440c39700f5 0x22161228883818a 0x18a4443c7390cdd) (w 0x222e396872a9113 0x223624585b70d9e 0x23a447c0530005 0x14e42eb408f843a))) (q (q (w 0x224e2bb85e09123 0x102c01e80cf002d 0x15dc20548958812 0x1cda44cc5c7112f) (w 0x2276394889b8e72 0x103244fc3330831 0x228e06c88a18646 0x16dc452c88b0e05)) (q (w 0x2f412d48a78aba 0x165a455c2b11153 0x12a426948ad8502 0x18d63968634915f) (w 0x162439b87390e2d 0x166628185989163 0x22ce333871d0c6d 0x1a1a12bc25701fa)))) (q (q (q (w 0x1c9c35348b58e5a 0x1bce37d86f2916f 0x1b3245cc5a70b95 0x123c45dc7370e72) (w 0x18543878572917b 0x169c16585ca8e1f 0x17ac2c848bf8bda 0x230e38e86669183)) (q (w 0x1f74462c3e30829 0x132464c7df118f 0x1cb435b48cb8676 0x1622467c6cf119b) (w 0x13aa468c60f0e36 0x1b5c36a48d38672 0x123c46bc68d11ab 0x236e45a866491b3))) (q (q (w 0x1ae246ec339082d 0xff431b88df8e3a 0xc6c204463781fa 0x238e2d385c891c3) (w 0x75a472c33b0831 0x4f40ad81631096 0x23a617085d891cf 0x132475c2810b31)) (q (w 0x1ce434248ed8306 0x23c62f688b891df 0x9fc479c8870d09 0x81413f48f585f2) (w 0xc6c20842058412 0x23de337827e8413 0x173247cc24504b9 0x23f621788fb8a32))))) (q (q (q (q (w 0x1b9c47fc7390e01 0x184431c49018ac6 0x240e39687028c73 0x1b542c486110e41) (w 0x197436486aa8dab 0x9c2482c1c306ce 0x34400b4907849a 0x242e28185969213)) (q (w 0x197a486c33b002d 0x1c6232fc1c30c16 0x1624487c6650e5a 0x102a489c8f91223) (w 0xb342e5491587c6 0x24662d581d6922f 0xde248dc46d0815 0xd5a48ec45908d6))) (q (q (w 0x199248fc3550716 0x203400b49218e5a 0x1b5c335480d8f6a 0xfec12e89238d7a) (w 0x1242493c245124b 0xcec20b4929919e 0x23be47787369257 0x236c17d492d85f2)) (q (w 0x24c649483fe925f 0xfea499c6d70d79 0xa042c949359246 0x2436184890c926f) (w 0x1c6a49cc5190b9d 0x24f6344893b8e3a 0x250617c893f8b0e 0xfec4a1c8cd0e31)))) (q (q (q (w 0x1ce437349458b12 0x17624a4c6db128f 0x16a4216494b8b46 0x253e22d8378929b) (w 0x70a4a8c57107f5 0x117c478465d8cba 0x23fe47f873692a7 0x119c48b49558bae)) (q (w 0xfb4075842c92af 0x250e4a1858481d7 0x3f24acc8ef1121 0x23cc17a495b888a) (w 0x230e461872e91e7 0x1cba44ac91d1129 0x230c2dd491d8e3a 0x242606c890892bb))) (q (q (w 0x257e118892f04bd 0x146c2de4961829a 0x17ac41a844512c7 0x1cbc17a82e1106e) (w 0x199c306860f0d0e 0x2596122825b0cca 0x10441f2839906f1 0x7c40b6803b081a)) (q (w 0xc8426284c90342 0x2f415889651056 0x165c418813f0fbe 0xc413a49658b22) (w 0x11a41c682d506b2 0xde400b831b0822 0x259e2bf83e507ce 0x9344b4c4270b01)))))) (q (q (q (q (q (w 0xc8c18d801706f2 0x24244b3840d0816 0xa040c381c5039e 0x20c409f80f312ca) (w 0x35420849098b2e 0xde400b846b0636 0x225644a83e507ce 0x96a4b2c46b0411)) (q (w 0x8c417d496791b6 0xb8411888f492d7 0xd624b6c5eb106e 0x9fa4b7c3c1009e) (w 0x23cc13f497185c2 0x22d439548f385c2 0x19324bac2f512e7 0x65c33289778e5a))) (q (q (w 0x25e60a6823104b2 0x1a224bdc8c304b1 0x13224bec64f0e3a 0x16c42c0497f8642) (w 0x260e2b8825a9303 0x19ca4c2c5a70bc1 0x1802339c73d0e3a 0xc32c89878e2a)) (q (w 0x13240f885349313 0xb2c0eb498b898a 0x263e38e864e931b 0x1aa24c6c2c51319) (w 0x261e1b38003130e 0x9624c8c64f0329 0x1c543544993848a 0x265e2b384b8932b)))) (q (q (q (w 0x23d247bc61511ed 0x116c21648f585c2 0x92c0eb499981d2 0x267629584c49337) (w 0x131a4cfc2e105f1 0x16ac2c049a18a56 0x15bc13f49a3849e 0x269e122827e934b)) (q (w 0xb1e16382cf03ad 0x12ea4a7c46f129d 0xa6417649a9829a 0x182214cc125023e) (w 0x93405b46098c16 0xfdc2b684b68c17 0x1b7630686b70dba 0x26ae1fb830f0989))) (q (q (w 0x5c483c0cd120d 0x5340cb49ad90e6 0x26c62ce85b6935f 0xfea4d9c2e1134d) (w 0x16a42c049b58ada 0xde429781d6936f 0x173c2e585a90b56 0xbd24dcc94f058e)) (q (w 0x1f7a4ddc48b11ae 0x137c2c849bd8502 0x27061598884937f 0x20aa4e1c2b304b5) (w 0x271628c84c50a36 0xbd24bac9750b75 0x272612d89c791b6 0x75a4e5c23105f1))))) (q (q (q (q (w 0x25cc2dc45af8b5e 0x273e15982fb139b 0xacc4e8c5230b71 0x27562ac85b893a7) (w 0x273a319c6130c65 0x123a4e7c2310a36 0x146c2db49d7879a 0x276e05f876c93b3)) (q (w 0x1cba4eec3c10921 0x16dc1ff88df91be 0x131c2648519061e 0x16ec2b483f893bf) (w 0x184439786bd13c3 0x1846333866b0c1e 0x10f415989e3910a 0xa4f3c0c513cb))) (q (q (w 0x27ae30189e98c02 0x15c430786b907f1 0x18442dd825b0e5e 0x39c09046b98566) (w 0xb844e587c693db 0x27be19c88369397 0xbe235cc0c50d71 0x2e41ff49f18442)) (q (w 0x1b46368864e93e7 0x194a4fac19b0922 0x184c33c46538c26 0x21cc12680168cf3) (w 0x6040eb49f784e2 0x23e606288f893f3 0x70a309c6130cd9 0x14642db49899312)))) (q (q (q (w 0x15ac308825a93f7 0x184635c82b3018a 0x19640e146b98f7e 0x16dc46f83f893fb) (w 0xfe42b485b691bf 0x237a4ffc6b50e52 0x12da500c56b0ae2 0x1aa41b34a038ace)) (q (w 0xb2416181d6940b 0x27de14089f7140f 0x16ea504c9730b79 0x1cac1fb8a0b8ad2) (w 0x1c1a506c60d0d6e 0x283e36987078e12 0x2142508c4910aca 0x9d2509c84f0bd6))) (q (q (w 0x3a42164a158af2 0xfa450cc5ad142f 0x287602780e09437 0x9724d7c231135d) (w 0x4a40554a1f92a2 0x288e43e864c9443 0x1602512c0c504b9 0x276a2e1c26f0b86)) (q (w 0x2cc12849db818a 0x289e03881f88167 0xbe2514c24311e9 0x39c1504a2b8d12) (w 0x28be29684c6945b 0x3144d3888901c1 0x28c62b585d89113 0xfec519c8cd0c55))))))) (q (q (q (q (q (q (w 0x17ec0014a3581c2 0xa044d645fb8bfa 0x183435b83f8935b 0x28e621f83f8946f) (w 0x18bc328c7090ca1 0x28f619c88349477 0x16ba51fc43f0915 0x166c2f445af8a2e)) (q (w 0x183439585bb1483 0x2892521c2fb0d0e 0x17a2522c1350272 0x121c2fa4a478b5a) (w 0x1f7c26f88ac9493 0x292e19c8a3d13ce 0x2712447c88f01c1 0x1cac1ff85b7061e))) (q (q (w 0x223c315860d0d6e 0x70c32c86030c02 0x8c452182b70552 0x1e6c3fa843d1492) (w 0x17a441b49c5905e 0x8544e2859b0b3a 0x292c0c387c703f6 0x139426f804b027e)) (q (w 0xce451e89bf09c6 0x4fc4fb8186938b 0x290e18783f693ef 0x20ac28c85691355) (w 0x1adc4b185bd0b76 0xaa44c449ab8e56 0x10f44d58a4b856e 0x26ae417879b0fea)))) (q (q (q (w 0x18343438a4b12d5 0x7ec0c087c71356 0x30c05f877513ee 0x279c3ef89c50172) (w 0x1fd43cd882f1062 0x138c26f804b0612 0x27a24d5ca3d0672 0x196447c8603003e)) (q (w 0x89c30a81c30cc6 0x23d433782a5055e 0x9144b8888911e6 0x1c74316465985c2) (w 0x20da444c6890c5b 0x1fd43cd882f0cb2 0x1a1a4e2c5eb02ea 0x156c24849e9946e))) (q (q (w 0x183434386cf05f2 0x15ac1fc85d70d6e 0x20dc0ba82e112e2 0x10fc4d583390bd6) (w 0x1cde39b866f017e 0x1cdc4fbc57112e1 0xce42f5883702ea 0x65239bc66f1356)) (q (w 0x223c02b4195828a 0x17f430186170c02 0xf341b386a50d52 0x8423f847d078e) (w 0x3841ff848b0922 0x185431486b50d9a 0x1fd421f80bf0e6e 0x17ac41b882f0f36))))) (q (q (q (q (w 0x6522fec9ab0672 0x3fc3aa827500aa 0x193c09281270252 0x85434482430c1e) (w 0x272c118896d042e 0xb344d687c7030e 0x1f7c41b85fd0eea 0x4fc18485eb138a)) (q (w 0xce44d5804b02ea 0x1540a28990832b 0x1a243aa82750c1e 0x49c4e5812901fe) (w 0x15e42d38837024a 0xc24166894f0b96 0x17f63e382311062 0x25c44e5857113d1))) (q (q (w 0x180e2d385e28c03 0x10fc05f8601106e 0x85c10a85fd0eea 0x5d409f8937030e) (w 0xb644e345fd8096 0x169c15885e3110a 0x19644dc88370eea 0x17f414187df0302)) (q (w 0x1fd43cd882f1062 0x13940ba813f0612 0x26ac0ca83350b26 0x178e337833909be) (w 0x272a2fec8b50d6d 0x1e6c4178659137a 0x261441b46018fea 0x185434284e50c02)))) (q (q (q (w 0x137c0ca85930bc6 0x6560ba83391356 0x6560ca8339102d 0xd622f1c9090ee9) (w 0x22542f146018782 0xc2419c83351062 0x138c26f804b027e 0xcac2644195832a)) (q (w 0x1674170897489bf 0x183439585b689c7 0x183e15985b88bc7 0x16ea30ac0c101c1) (w 0x1cac327c25b0ad6 0x193a306c60d0cca 0x124232cc7330cd6 0x1b8c25e46a991ae))) (q (q (w 0x1ce432546b78dae 0x47a337c66f0e6f 0x271c12c4739815a 0xd9c45b86c2911f) (w 0xb5a45ac485112b 0x157a169c2d30392 0x22de2ea82d791fe 0x1994396864d135d)) (q (w 0x13241ca84c68ccb 0x24de18784109213 0x65a4a7c519098d 0xae417d496d8ca6) (w 0x27bc2f788289323 0x26ae19c8195137e 0x199e333891d0b79 0x9744d6c56f0971)))))) (q (q (q (q (q (w 0x1c7433686df1373 0x19b639a872f0d22 0x2a24aac9550abd 0x14e42ea49bd810a) (w 0x271622583f8937f 0x13aa4e3c71d0e79 0x4624e5c4f10956 0x247436f49e980e2)) (q (w 0x28f61f4841293df 0x165a525c3eb082d 0x25dc3954a4d89fa 0x92c0b7826e92ef) (w 0x51413b4a4f8392 0x294e23c849a94a3 0x165a52ac3b90aa9 0x1c743824a5789ee))) (q (q (w 0x1354375855f0e0b 0x12a429c851b14b3 0x21fe43f855e94b7 0x1b7a52ec56709a5) (w 0x14642e446df8e3a 0x271e4e386ea94bf 0x127a376c7090dd9 0x1cdc3734a6188aa)) (q (w 0x1cde28d85b88dcf 0x1af2531c5370bc1 0x248c1fe46b78d6e 0x1b8638486e08d7b) (w 0x1c6a491c4f10b2d 0x16142dd891d923a 0x299e458887494cb 0x29a6017803104ed)))) (q (q (q (w 0x2072528c0b914a1 0x11c2754a6b8a72 0x16dc452856494db 0x29c62be826e94df) (w 0x2a2304c6090005 0x112c2de4a738102 0x29de0b5827294eb 0x135253cc8ef0bb5)) (q (w 0x250c4e24a7b8952 0x29fe19e835694fb 0x157a382c7050e35 0x240c2af471b8a72) (w 0x14dc2f4472b8e56 0x1a3a540c2d91207 0x12a426b468f8d22 0x79e0f3823a9507))) (q (q (w 0xefa542c59d0b75 0x8cc3ac4a87810e 0x3400280dc9513 0x2a364e385da9517) (w 0x102a375c71d0dd5 0x7ac263471d88be 0x146c50482f6951f 0x2a4e2ce85d69523)) (q (w 0xc641b389950d29 0x2a562ba84ca932b 0x16bc0eb82e90bc9 0xdc0f7816e952f) (w 0x23e1de808e82df 0x5ba440c0391101 0x504128416f827a 0x153e289854e84a3))))) (q (q (q (q (w 0x154a1a2c3090689 0x144c2a845538a26 0x12b618684ac8aa3 0xcb21f7c30b07dd) (w 0x4fc0c3432d860e 0x62609f8188830f 0x14c22aac5130aa9 0x144429945318a22)) (q (w 0x14d628885348a67 0x5c20b6c13d02d9 0x4f40b94171827a 0x2ce14e80b282e7) (w 0x14a252ac51314a9 0x4dc0bf45298a12 0xc6617f831882ff 0x552198c3010661))) (q (q (w 0xbfc18b4155826a 0x15162858544862f 0x5620abc13502ad 0x74c5274159826a) (w 0x181e3038002949f 0xa2ffc5ff0005 0x19540e140038c0a 0x195632b81c28c0b)) (q (w 0x8320e1c65b0385 0x1a941b3420d8cc2 0x196e35383668caf 0xd9a330c6ab06cd) (w 0x1abc1d843678d5a 0x1a9638885728763 0x1a922b9c7130ae5 0x1c2431146a58e5a)))) (q (q (q (w 0x836384820c8c47 0x18ea318c6d70c61 0x1a44312463b8d22 0x1a46392869a8c4b) (w 0x195a302c7250c09 0x1c9c33e46578e4a 0x17fe39385fe8cfb 0x196a32ac7270ca9)) (q (w 0x1c5431f465b8e4e 0x191638a86448c7f 0x1a7a34ac7150d29 0x1bec001469b8e2a) (w 0x70e37d81c28007 0x187a30dc6c90c35 0x1b24310461f8d92 0x1a5e36486968c43))) (q (q (w 0x1aca34fc6c90d41 0x1b2436046a18d92 0x1aae36486c68d4f 0x1982303c6c90c0d) (w 0x1a0c32446618d92 0x1876341861c8c93 0x5a340c6830d01 0xdc400b46839012)) (q (w 0xc2e185801686e3 0x5a183c307002d 0x201c00b46ad8f22 0xbf617e80168d5f) (w 0x5a184c309002d 0xdac00b430d861a 0xdd61ba801686d7 0x5a359c7c3002d)))))))) (q (q (q (q (q (q (q (w 0x1fcc00b46c18ffa 0x1b2640880168d8f 0x5a36bc815002d 0x200400b46fb8fee) (w 0x1c463ed80168e13 0x5a389c751002d 0x541bc40178ee2 0x1c563ca8378802b)) (q (w 0xde2005c00b06f1 0x1ec438a40118022 0x1a0e3d8868286f3 0x2ca256c1430959) (w 0x4cc35640b38282 0x1abe3d786ae8d5b 0xc3217ec79305f9 0x1e24359430d8286))) (q (q (w 0x1b063d286c08d67 0x1b22363c7990d8d 0x1ef436b46c98f72 0x1bee3ce86fa8daf) (w 0x1c42384c7a90e11 0x1d2438947118f1a 0x5e3b480168e27 0x132a38ac14d1371)) (q (w 0x1c9e2de87258a32 0x1e0a396c93f05f5 0x26223a4c2b10566 0x544064751848e) (w 0x1dc642f800b0022 0x1a1c3c8c87d0971 0x146c4e782fb0ace 0x18343434795829a)))) (q (q (q (w 0xac422582fb0f63 0x26b412c47c3818e 0x1cd439786130dbe 0x1f6e0a6851b0b72) (w 0x1fce29981f50b95 0x102c20883950aee 0x96a3fbc45f1132 0x9142c387fd921e)) (q (w 0x201e187840c9003 0x20262c3893d05e9 0x2502408c5390fc9 0xae43b64815846a) (w 0x1fcc2e3493d8566 0x19a437084b88fe7 0x9644dcc567127f 0x273e28d814d0fb6))) (q (q (w 0x2a6603983d90155 0x1e5611882b30f29 0x1f6e3ed856b139d 0x28c0b7810b04ed) (w 0x116c3b8808707a6 0x14dc2eb49cf88de 0x2a6e2ba859b09de 0x2aa54ec5a511d1)) (q (w 0xa8c17d4a9f8782 0x2a8e01d826e9543 0xc5a527ca4f0496 0x195c0a78aa58d26) (w 0xf0c553c4b9096e 0x159c2cf843d0882 0x1c1c39b85bd0aca 0x1a1c345887d1116))))) (q (q (q (q (w 0x2aa6118851b05f6 0x1cd4555c68f133d 0x9dc0b78118955b 0x167455685b6955f) (w 0x14dc39585b6955b 0x1cae2f285e70b36 0x222c25c85670b6d 0xb643954ab190fa)) (q (w 0x21ac558868705f2 0x1cae118851b155a 0x197a4c3c3e1130d 0xd9c17c855f0416) (w 0x1aec2cf868f0e0e 0x2fc4984aad8d7e 0x28cc1ff4ab3887e 0x10fc05f8a3381c2))) (q (q (w 0x2ade16f8988956b 0x2ae628e83c71421 0x524101828b1209 0x66c17d82f907c2) (w 0x194434483f9033a 0x18ac317862d119a 0x7c4299462f81c2 0x15e408c85c908de)) (q (w 0x2aee13b827102de 0x261c1fc8aad0e1d 0x27fc500862f00a6 0x96a4ffc51b0462) (w 0x254649088cd12a2 0x173c2e581eb1231 0x24660bc898883d7 0x157a500c5a70bc9)))) (q (q (q (w 0x180c28c8aad8a6e 0xa8c170882711c6 0x8c417c82fb05b2 0x1c7c38387230d1e) (w 0x14c55b4abd8b1a 0x207c3f8879701c2 0x2b060ba8196957f 0x19ec16080bb13d5)) (q (w 0x147c55f860513fa 0xb7c2f485370abe 0xbec16c828b0b4e 0x121c11882f90bee) (w 0x1fc43cb85b304a6 0x293c138467b903e 0x5ec26a4a4f8496 0x2af255fc4a90a72))) (q (q (w 0x18cc347881b0cf6 0x163438f87070e46 0x11f44a5467b9046 0xf0c1e383669297) (w 0x2b0e06686c6957b 0x2b164a586091579 0x9d429985790b99 0x4640b7807100e6)) (q (w 0x2b2628e855c958f 0x382565c577082d 0x5ec53d4acd8176 0x124447e8564959f) (w 0x2b460c5828691fb 0x66a569c24b1459 0x142c2af4ad584fa 0x4d40cb4ad78a12)))))) (q (q (q (q (q (w 0x16a41504ad9826e 0x1dc40eb80e5049a 0x2040438085101a 0x2a4037807300e2) (w 0x2b6e42f87b50156 0x26662d483e91331 0x2b6c1e983d90ee1 0xfac05b4add809e)) (q (w 0x3340728adf849a 0x18402d880c95c3 0x2b5256dc3c115b6 0x266456e4ad58ca6) (w 0xfe4029898695bb 0x10fc05f80e115c7 0x198437a852895cb 0x12d44c383f695cf))) (q (q (w 0x1822574c19d029e 0x1822575c0e10186 0x2bae5758aed80a6 0x123c21d847f06cd) (w 0x2bbe5758abd0922 0x122a50aca150b99 0x11f44a588bb9176 0x14fc1b34af18862)) (q (w 0x2bce2b285630a3a 0x2bbc55e86d30e0e 0x53c3044af595d6 0x1c7a576caed033a) (w 0x2b6457bc58d0ca2 0x1c142c64af98f66 0x2bee42e8ad70e0b 0x233457ec0b907f5)))) (q (q (q (w 0x2c0621883f695ff 0x10c4581c47d0915 0x15942178938960b 0x146447149398922) (w 0xc143fd8813096e 0x12cc3524b0785fe 0x2c260ce819b04f6 0xfe2585c3990a65)) (q (w 0x1b34466889b10f2 0x12ea43cc48b0d9e 0xc143fd83fb14a2 0x2c22528c30305fe) (w 0x108c061831901be 0xf8424583f907ee 0x2bac34c8abd0862 0x18cc0c5828714a2))) (q (q (w 0x21f446687230ca6 0x163439088d50e32 0x2be42d388fd078e 0x1c1c39088d515f6) (w 0x2c2633d858d0e3e 0x1e1405c81291575 0xf8458283f90eca 0x2b945758abd0862)) (q (w 0x17dc0c5828714a2 0xf1c1e183cd090e 0x1c1c58485f71272 0x18cc466887d11aa) (w 0x1c8c38c87210e3e 0x121c2c68af915f6 0x84c0eb4a518cf6 0x4a45708adb03b2))))) (q (q (q (q (w 0x14c30387810cba 0x1ed43198ad515ca 0x202c42f885d0f66 0xf343b083c70786) (w 0x84c0f34abb85b2 0x1e04126812915b6 0x2e405f827104ee 0x10bc33083e107f2)) (q (w 0x146428f85cd0cba 0x14dc55d870d0abe 0xb6416d82df0bd2 0xa1c405885d0f66) (w 0xf1c1e185a70316 0x67255dc3cd0ec2 0x9dc4e78145009e 0xfe405c8129158e))) (q (q (w 0x2af43c0843107c2 0x18b44c78aeb15ca 0x1ecc55d82f90d12 0x293c426880b10ba) (w 0xf1c1e1818b050e 0x157a4e7c3cd0ec2 0x17a432e85370a3e 0xb7c56a80530c0e)) (q (w 0x1c1c17c82d905b6 0x1ecc35f86bb0d1e 0x2b7255dc80b10ba 0x76409481d70426) (w 0x1d8421f865d0f02 0x14c02a84910c0e 0x1c343858ad511aa 0xb7c2f485370ac6)))) (q (q (q (w 0x1ecc3da82d905b6 0x169c405885f10ba 0x1c1c46a88fc95b7 0x2b6c17c868b0d1a) (w 0x21342d38abb139e 0x273e0c58287149e 0x2bc4344862d15e9 0x21ac1708a4f85f2)) (q (w 0x202c42e87b3139e 0x2b8c31749cf909a 0x19fa55dc43f017e 0x2ae20e1c2c10386) (w 0x273c4194adb8876 0x2b1a33dc67b14a2 0x1d944e7c46d01ae 0x2af45794a518f0a))) (q (q (w 0x1dd256ecaed1296 0x189a4e7c755139e 0x67401380cb0006 0xe329863301c2) (w 0xc5a065c4351605 0x189e25b84b9029e 0x181a528c99f14a1 0xad4571c65d00a6)) (q (w 0xbec16d82df15aa 0x194c56c868f05f2 0x2b1257acad715e7 0x4a43c24ac585c2) (w 0x14c5288ac50eca 0x62c1298af50006 0x1c5c44d868f07e2 0x2b5c391865315b2))))))) (q (q (q (q (q (q (w 0xf342c6871f0e0e 0x294606b840a8007 0x24e2562c3e308da 0x235424385f70006) (w 0x163438f87070e42 0x2b8c56a40038cf6 0x2bcc391493985be 0x157c0f281c295c7)) (q (w 0xb7c16c85e90a6e 0x2b5c17c82fb05b6 0x2b642d385b304a6 0x2be60bd84d695eb) (w 0x2b8c2c64afb8952 0x194c347800315ea 0x1c7c3838ad70e46 0x36417e40038b1a))) (q (q (w 0x2bd64728ae381a2 0x12ec0a2828704ee 0xc17f83050ff6 0x1c6443e867b0316) (w 0x2bb41b340038b1a 0x158c1c483ad083e 0x2b64248848f0aca 0x4a43aa4b0395ae)) (q (w 0x2b543ba8055139e 0x1a3c0c582f915e6 0x1c7c3838ad70e46 0x19ec00187f50b1a) (w 0x273e46e88568007 0x273a584c65315d9 0x2c2437889cf957e 0x21740658abd0f66)))) (q (q (q (w 0x273a065c3e31016 0xf8c36689cf928e 0xf8c46e40cb8196 0x158c29c88571613) (w 0x2c344e78700961b 0x273e1f1884d0196 0x21ac4e78ac50f01 0x2b161cc85ca939f)) (q (w 0x2382586c3330825 0x3644864b0f88d2 0x10b42058413015a 0x2c34587877108ae) (w 0x2c462d383e30f6a 0xc33d8833139e 0x14e44808abe8007 0x12a429c84d28cf7))) (q (q (w 0x273e1e184909203 0x2b9656d843f15ca 0x2c4e00182a30e59 0x21ac40580cb1605) (w 0x1ecc57288231622 0x2354426880b10ba 0x2334316898f0e0e 0x1a1c344868b0d1a)) (q (w 0x2c4c419878105f6 0xe00182a3059a 0x1b5a065c56b04fd 0x2c0e433800b0022) (w 0x2c4e03780610155 0x1572539c05b14e5 0xf1c2484b158a32 0x1424285855c962f))))) (q (q (q (q (w 0x4ec25c87a29633 0xeb42ae4135826a 0xe11880029637 0x1fec407851b096d) (w 0x124258ec2ff060a 0x16e44304b1f887a 0x1cda590c5090a1e 0x197c55e4b238b3a)) (q (w 0x16dc248859f051e 0x10f45584b258b7a 0x109455e4b278a36 0x2fc07c848b0922) (w 0x92432e4b29887e 0x12c40cb86a502ee 0x14c1fb8607096a 0x2af457483e10846))) (q (q (w 0x233424584910786 0x12c628f8adb15b2 0xd9c2b183ad091d 0x2a9a574cad7157a) (w 0x2ab2553c5670b3e 0x2ba421885e70962 0xb641708aeb10da 0x1a3c42782f915b6)) (q (w 0x2c7439088d50c66 0x194c56c871910fa 0x1c7c3838ad70e46 0x82c59244b18b1a) (w 0x146c0a4855f05f2 0x10f456b888b164e 0xaa415b8938955b 0x1a3c25882fb05f2)))) (q (q (q (w 0x2b6438c887d163a 0x1c1c56b87230ca6 0x2ba2258c58d0e3e 0x82c32f8b250866) (w 0x157c15482b7078e 0x146c17d82f90aca 0x17e425888251036 0x121c1188ad915ae)) (q (w 0x222c39186530d1e 0x1c7c383872111aa 0x163438c887d163a 0x143c2db44b18006) (w 0xc5a592cb251273 0x2cae0ce84bd00a6 0x151432f828b14cd 0x2cb410582f8965b))) (q (q (w 0x189c2548b2b0292 0x195c32d86930df2 0x16dc219848915d2 0xf0c1e38aa70e6e) (w 0x1a3c28d85650abe 0x235438c888b10fa 0x1c8c3298ad90e42 0x163438f870715ae)) (q (w 0x1be612486a48c4f 0xab4553c5a10b75 0x12c646284b09657 0x20d41188aad0c4d) (w 0x2c74258879b1056 0x1a3c43e88d50e0e 0x1c8c38c87210e3e 0x2032258c0030b1a)))))) (q (q (q (q (q (w 0x12da313cb1314e6 0x203425480d1100e 0x228c19c833b10ae 0xa1c13b480787c6) (w 0x27fc0a280b9155b 0xa3c2fc872b056e 0x16f42db82a30ace 0x21743d9818b090e)) (q (w 0x28441e18adb1016 0x21aa395c8690a36 0xbe416c85d30bce 0x157c24585370bf2) (w 0x1ccc347870711aa 0x121c39587350e62 0x1dc2395c8690a36 0x102c586845908d6))) (q (q (w 0x1e02596c0d707c6 0x20cc2de8b2d0572 0x105a596c8230a36 0x2cb439786df100e) (w 0x20cc395882307c6 0x12c4434884d0a36 0x2942395c2310006 0x208c3c0880787c6)) (q (w 0x1cac217843d088a 0xc258883310d2 0x7fc10085d68007 0xc0c17f83f68963) (w 0x7f406584b08e57 0x182434c4a5183fe 0x2cb617f8029062e 0x4fc28982191319)))) (q (q (q (w 0x24e62848938965f 0x1b72598c1dd0b79 0x2a9a599c5250622 0x280c2db4aa78552) (w 0x1496292837d166b 0x2cde10081fd14f5 0x2ce602980c301c1 0x12e459dc6e10e3d)) (q (w 0x261a59ec4a90b16 0x1cac1fc83ff0622 0xea41d684d2967f 0x2d0e34c83169683) (w 0xc5a5a2c6330e45 0xb6413f4b4786fa 0x2d2e25484b69693 0xe261c183890979))) (q (q (w 0x2d3613a85790b95 0x139a5a7c3f51659 0xa8c17a4b518672 0x123c1d385d496a7) (w 0x7742dc4b5588fe 0xb7417a4b578a4e 0x280e50185b896b3 0x2d5a5adc03f060d)) (q (w 0x9d2293c527132e 0x9c0cc4b578172 0x5400886c096bb 0x77c5984b5f8016) (w 0x2d862fc85e49663 0x2d8e0a780530339 0x2d965b18ad91311 0x28ee0708a3b0339))))) (q (q (q (q (w 0x2d6a57bcaf70339 0xe0436e4b5b827a 0xcbc20c4b6786fa 0x176623f85d896d3) (w 0x2dae284850d096d 0x1fc25b6c5a50bad 0xe4c23b4b6f918a 0x1bb438f4b71881a)) (q (w 0x541844b738b16 0xdf41c0887696eb 0x2dde00586c090ef 0x19725acc2a916b1) (w 0x1bea5bcc2230452 0x20c400a800b0022 0x189e094862696f7 0x25f617c897d0335))) (q (q (w 0x2bac5bec6cb0909 0xe9445a8b330c56 0xb7c4be4b7f8922 0xf841fb4b8182ee) (w 0x222644480e09707 0x1dc253cca7905f1 0x17325c2c46f08b6 0x1b9c0cd4b878b56)) (q (w 0x27be4f784b68dcf 0xfdc28c81450d6d 0x15fc1ef85c904ea 0xeac26b46b78aee) (w 0x2e260bd84a9159e 0x135c5c5c6a30661 0x18cc4a38aeb1712 0x5ec25486d90d9a)))) (q (q (q (w 0x2e3619c83569713 0x1dfa45dc8bb10e9 0x15d42734b8f859a 0x19e43784b918bc2) (w 0xae44ba4b9384fe 0x273417a4975888a 0x11fc23e8660939b 0x2e061118b80972b)) (q (w 0x2e5e23f847d1409 0x21e621f80bf10f1 0x2c025ccc41f0909 0x23dc3254b0187c2) (w 0x219c00a8b0291ef 0x212c0088b769607 0x2e6e3a185da96ef 0x135a5cec8d70915))) (q (q (w 0x1b9e254817b0dce 0x15925cfc5eb11c5 0x2b5417c4ba18a36 0x2e9621e848a9747) (w 0x2e9e21d83c90921 0x219a5d4c4450915 0x9ba5d5c5170bc2 0x2eaa5d6c141027a)) (q (w 0x15e41394bab8a26 0x2ec6197841a975f 0x2ece20d857b09d5 0x2ed621e851b0db9) (w 0x2dd6199833b16e9 0x25d62ce82e112e9 0xc225dbc2b91551 0x2af42b14bb981a2))))))))) (q (q (q (q (q (q (q (q (w 0x2ef61f188a29777 0xf645dfc31f06b1 0x5ec29d8a589783 0x10cc40e83670952) (w 0x2f0e28d843d0882 0x222c2f4859b0b6d 0x135c52c86e90a6e 0x2f1628d84a902f6)) (q (w 0xce42758549030d 0x2f1c5e18b24978f 0x2b6458e82b70cbe 0x21f444588d505f6) (w 0x1c0c385868f0ca6 0x17a429b855f0e1a 0x62c16c82db05be 0x16da5e4c51b0462))) (q (q (w 0x2af45e18bcb8b3e 0x4d45b185650c12 0x263c3838339163a 0x1a2c20c887d1116) (w 0x2f2417c86870d12 0x2c925e1c51b0462 0x1c2c21e888b11aa 0x200c56b881f0e06)) (q (w 0x2f0c3d581bd037e 0xbea0dfc2310a36 0x1bc428f868f0386 0x12a40bd8acf14b2) (w 0x17a429b8bc710b2 0x62c16c82db05be 0x1eae3db88610462 0xfdc248830f0c01)))) (q (q (q (w 0x2bac57484310c03 0x2334316870711aa 0x1a1c344868b0d1a 0x2b6c03087ab05f2) (w 0x1edc3b1880f0d92 0x15ec1f581bf104a 0x94c20a857707be 0xbea0dfc23111ca)) (q (w 0xadc29187ab9412 0x212416d8ab69413 0x180255bc7fb0f46 0x1a1c34688cd11aa) (w 0x10541ef8ab705f2 0x1b0400c80611412 0x1de43ac843d15c2 0x8c40df881b1426))) (q (q (w 0x17ac47285d10b1e 0x1eaa0dfc003118a 0x146c22286018572 0x1b644e78aba8f57) (w 0x10fc56d8af30d7e 0x209443087b7101e 0x2ca23d5c2310f56 0x18d431688d515d6)) (q (w 0xbec34386890d1a 0x1fec40d8a130572 0x8c43d588490f46 0x17442f588c5037e) (w 0x16c1ab41bf8006 0x2ade1e983568f57 0x2b1c237800b0666 0x2aee166806101a6))))) (q (q (q (q (w 0x18cc46688d515c9 0x2b1e37886e90dde 0xde2574c3e3082d 0xc341848141136e) (w 0x139c10c818695d7 0x18b45154b2989d6 0x2f0e1188a4e9457 0xbf43578bc785c2)) (q (w 0x1b1c36086d70d5a 0x4a44cc8aba9793 0x20843b98753179b 0x1d944338bcc979f) (w 0x15ec2094bcd8f0a 0x9d45c7800a97a3 0xf420b857f07d2 0x247c1aa83d3007e))) (q (q (w 0x2f0a5c7c06106ae 0x1d1c3ac874f0eba 0x2e3e1708b8f17a7 0x2f0a5e0c0611781) (w 0xb843be876f0ece 0x1eb44028bc297ab 0x4a44cc8abb0a0e 0x2aee170818b17aa)) (q (w 0x2aec3bc899916ed 0x2e3c1998bd31782 0x2f245e78bcd05c2 0x2f543c24abb8316) (w 0x2aec57087790ee6 0x2926462858f1492 0x2aee3a7875d178d 0x19ea525ca4b1791)))) (q (q (q (w 0x206c413881d0462 0xc3c5e88b291566 0x1841ab83550782 0x2aec3b2467b8316) (w 0x2ace3a387590ea6 0x105233dc67b1495 0x2aee5e48a4b87d6 0x8c455f8af30de1)) (q (w 0x207c3f88827103a 0x2b1c26b4af39036 0x216c11884a902f6 0x204c43287bb10a2) (w 0x2b6456b8ae4958f 0x263c38388d50e56 0x1a2c34688cd0c5a 0x8c417c86870d12))) (q (q (w 0x28a42c04ae5887e 0x8c41f485a902f6 0x212c5bb8847095a 0xccc19c82e115ca) (w 0x1c5e08af3158e 0x19ec19783391576 0x239452485f51566 0x163c24381bf118a)) (q (w 0x247c1ee41bf8006 0x1454256467b86ae 0xd5c019834e895b 0x2926196834e9453) (w 0xf3428d843d1421 0x2b960bd897c9577 0x2bce413881d05c2 0x216c21e8b890915)))))) (q (q (q (q (q (w 0x2dde40987bb10da 0x2e3e42886e710b5 0x1b9c42c8abb1039 0x5ec4fa4abb80aa) (w 0x284c42383cd087a 0xce402a8abb1036 0x17442f58419065e 0x1e9c52749f5845e)) (q (w 0x2aee37387ff10a6 0x1e8c577c7fb15dd 0x18b446a8abb1092 0xbe457886890d1a) (w 0xce45c78af305c2 0x8bc4fa8419065e 0xc0df8055118a 0x27d6068840c837f))) (q (q (w 0x1abc5d682a31551 0x1abe18586c905fa 0x233e24588cf07f1 0x9c2357c6af0d81) (w 0x2bec42c4aa39546 0x136255dcb1d1552 0x16f40bd84910aae 0x206c5098847087a)) (q (w 0x1c1c46a8ad71576 0x1a344a3887d1116 0xbec34286870d16 0x1abc55182a30462) (w 0xcbc20a857f07d6 0x6fc2cb84f70832 0x23942f585d1118a 0x90c55146af8006)))) (q (q (q (w 0x19e417a89710546 0x28da509c2e10d1e 0x2aee343843f017e 0xd241a6839f0029) (w 0x17042d485bf02de 0x16042e184170a2e 0x2c344958bc9049a 0xd3624385f50316)) (q (w 0xd341f588e51791 0x284c378434d895a 0x2074413817b157e 0x2c23781188b83) (w 0xb34069812900de 0x1543c28ab31332 0x170e4338b8f158e 0x2b6456b87ff149d))) (q (q (w 0x251c4c78707157e 0xbe434286890d16 0x170a509c23105c2 0x284c5868417065e) (w 0x17d4118834d0b82 0x13dc46286af090e 0x293e00181bf0b2e 0xb3417d8abb0f09)) (q (w 0x15fc1ef8aa30546 0xd342e08a13149e 0x1abc24385f509ee 0xc0df8597118a) (w 0x226c2eb434d8462 0xbe447a86850ad6 0x211c170853902f6 0x13dc118834d10a2))))) (q (q (q (q (w 0x1abc00181bf0b2e 0xd244fa8308837f 0xd265de83e30676 0x26141a6c21b0aa5) (w 0x2b145cf45c19402 0x10fc46a848a8d5f 0x86c44f8552949f 0x10542bb88930bca)) (q (w 0xc0df859109ee 0x20940bd8a5a9577 0x181a562c81d104e 0x27fc563c65d0186) (w 0x29641af82a90a7a 0x146c21e82b716fe 0x2aa45c4817b0952 0x21943dd885b10da))) (q (q (w 0x284c5bb8adb1026 0x13dc4628231158a 0xc0df85911576 0x16744ac82f8958b) (w 0x2144427884705c2 0x2aec27b8231158a 0x256600181bf0b22 0x11fc5cb869b0661)) (q (w 0x297e1518a5e958b 0x10bc21f89170f09 0x1fcc166847295e7 0xc3c18f803d0d6e) (w 0xccc2e146b78aee 0x18435b8351065e 0x12441e083cd1566 0xfac1f4830b15e6)))) (q (q (q (w 0x216c5c484150aee 0x1ef43dd8851104e 0x239411884871026 0x13dc55d8959118a) (w 0x170e00181bf0b22 0x1ade40d8abf1039 0x2b5c35b8a1315dd 0x1c1c46a894b15b2)) (q (w 0x251c44d862d131e 0x1a14344868b0d1a 0x170c11882e105f2 0x6fc2c884f7118a) (w 0x6342af45c38006 0x1ade38384b914f6 0x17524acc3eb0615 0x2140534a138b3a))) (q (q (w 0x2aee37586889567 0x102c0b7857f04e9 0xefa0b7c0d70232 0x8ea577c3350a8e) (w 0xcbc0388bc505d6 0xd5c05480a3105a 0x2dec1e0808715de 0x10bc23584591422)) (q (w 0x1543aa812902de 0x146c118818b009e 0xe845bd416f9056 0x10441b383e50636) (w 0x10bc22084330816 0x2e8a577c82f0fea 0x16dc44587350d0e 0x2bbc5088abd0b3e))))))) (q (q (q (q (q (q (w 0x35c0b78b810cbe 0x1dd428d82310f36 0xadc15482a3176e 0x1fd4417882b1552) (w 0x159c4ff416f8b86 0x261c06f851b11be 0x2aa415b82a900a6 0x10f450883c315b6)) (q (w 0x18ba4ffc2310a36 0xf0c4ff8b81158e 0x205c21e8adb1422 0x2aa415482b702de) (w 0x1fd43cd82310a36 0x170c4158835105e 0x18be2fa859082df 0x5be001848702de))) (q (q (w 0x16dc39a865316c9 0x2bbc55c83670b3e 0x146c3fa881701ae 0x20bc3cd865f0eea) (w 0x66c4bb8b249573 0x2ae421e89ff1712 0xadc52c853b0a7a 0x2aa4254817b0552)) (q (w 0x20b4118851b176e 0x1e6c001816f09ee 0x20ac41a882f0fea 0x2304001416f8b86) (w 0x1c1c56e497782de 0x1a24345889b131e 0x20dc17082f90d0a 0x1fd43cd823112ee)))) (q (q (q (w 0x25de2e1882b105e 0x14643478aa1173d 0x8c45678a590de2 0x2e2a4ffc17b0952) (w 0x251c4c784d715da 0xb6417c86850d12 0x27fc29b853b0c06 0x5ec25482310bd6)) (q (w 0x2afc55d82f88c07 0x8c4301883705c2 0x5bc4bb84f7105a 0x20ac3fa879b0006) (w 0xed42aa40038b86 0xf8c1a4841282df 0x180e05f89c48693 0x2d5a4bbc6d50915))) (q (q (w 0x1b5424849c58546 0xbe2550c3c113ff 0x1cac3f84ab9966e 0x2b1e5a0848e9577) (w 0x1bd618c86970de9 0x9fa56dc04f0369 0x134a56ec2df02fa 0x2b1c576c3a70746)) (q (w 0x2a401680a6958f 0x8ae11582fa805b 0x2bbe18a80c307fd 0x13a2532c56914c9) (w 0x2bce2e884e71356 0x11d623d836d08e9 0x22da23dc3d10945 0x165245bc5390b3a))))) (q (q (q (q (w 0x17bc2ca4afb8be2 0xe6c085807c964b 0x28c05481e9006a 0x146c2ce89549683) (w 0x2d9622f841092ab 0x13325bbc51b1405 0x1145364b7f8a32 0x146c4f785bc94db)) (q (w 0x13742a949ef8566 0xf342b24b818772 0x8d41e68a109713 0x2e3e29c85da9717) (w 0xc625d1c3c106a5 0x1732349c5fb0d26 0x6542744bb78a5a 0x12ac2624bc389ce))) (q (q (w 0x3343594bc589e2 0x13c42558bc2978f 0x2f361b484729793 0x15725e7c339069d) (w 0x14e44df88ff91fe 0x2f561f1840897a7 0x3e24eec9dd06a5 0x5145584bd781c6)) (q (w 0x2f6e190840897b3 0x175a5eec45f0b9d 0x34c53b4bdf938e 0x2f8625484b894ef) (w 0xbea5e3c0d3178d 0x175a598c2b71662 0x425f1c59d1162 0x2f96228845d113e)))) (q (q (q (w 0x2f9e20f842107f1 0x2fa609b813904fd 0x2c745f5cb3b0b09 0xc0c062894497db) (w 0x221c38b4bef85fe 0x16025f9c58917e3 0x91412d4bf58956 0x2fe6170881297ef)) (q (w 0x2fee204803d0815 0xae45fec44b09c5 0x3006215841497ff 0x1caa601c8cd07ed) (w 0x17bc5fc4c05887a 0x10fc1ff4bf9893e 0x13f43f94c07817e 0xbcc4ea85d69813))) (q (q (w 0x1a1c39d872913ab 0x91415986a50e1e 0xb842ce83050606 0x1cae225872a9817) (w 0x3012600cc010fe9 0x16cc5f64c0d9286 0x3541918410981f 0x304e158876e9823)) (q (w 0x1f6406a824504b6 0x2e40568ae305fa 0x162439186130816 0x161c59d84b6982b) (w 0x305e18282ff1677 0x305a60cc3db0939 0xcd42734c1b8a36 0xa3c37c4c1d8a8e)))))) (q (q (q (q (q (w 0x251237cc3050606 0xf5c0054c1f8172 0xf4424e4c21893a 0x309660b87fa9847) (w 0x309e00a800b05f9 0x1c6235ec6bd04b5 0x1032601c5891806 0x31c12d4c298642)) (q (w 0x30b62558b289857 0x2be2617c1f102d9 0xbf2618c3050602 0x9dc138816b049a) (w 0x30d619c83549867 0x292261bc46d0b99 0x35417e4a499452 0x1cac5b74c39815a))) (q (q (w 0x1dbc2c48719119a 0xcac206472b8fea 0x308261ec3e31877 0x10bc3fc812b1846) (w 0x30f43f88abb181a 0x1c6407288cd05fa 0x1cac3fa88050b12 0x2b406982fc9843)) (q (w 0xbf2610c72b1842 0xf8c61c80e51876 0x30843ec8bef0fe2 0x300460787f50e56) (w 0x10543fa472b901e 0x3086255897e981f 0x303a61dc3210999 0xf8c3fa4c3d816a)))) (q (q (q (w 0xbf422f8bfb187f 0x9d40b082869883 0x1dbc1668c4384e2 0x1c6446683fb017e) (w 0xc0c5f785890fb2 0x31162bf858305fe 0x16246228aff0e31 0x303c3f882ff0606)) (q (w 0x30f417e872b1882 0x15f428084c895ff 0x5ac1928275155a 0x173428c8c170ff6) (w 0xfec05c85830b4e 0xfc455d842f0606 0x2334603876f059a 0x1f6417f85890e32))) (q (q (w 0x7740e14c0f97de 0x1be617a8a510df2 0x303c40982e11282 0x19e4466889b180e) (w 0x1c8c38c87170d1e 0x200c3c78bef0b12 0x310a607c5b305fe 0x2f43fe4c4195c6)) (q (w 0x1f6412285890562 0x3c414e82951882 0x1fc42c18c0101e6 0xbf457f87f9181e) (w 0x30523fec72b187a 0x1ff43b7846d187e 0x2bfc3fc8c0f0fe2 0x1cae3958c3d05fa))))) (q (q (q (q (w 0x3c40e481cf152d 0x7262f588050f26 0x11a43fecb0d0015 0x20143fa83e317f6) (w 0x14ac2e64aff85fa 0xd541d9800b071a 0xbd260ac4fd06b2 0x31c15883fd0bfa)) (q (w 0x3052620c2ff0606 0x2ad4001804f064a 0x1f6455182810f82 0xa7c40982e11882) (w 0x3c40e4843f052a 0x72617f88050ede 0x9d43e0816b0005 0xb3455180d30502))) (q (q (w 0x63c04880569547 0x186c06288f91466 0x12441578a510cba 0xbd417c89a70b4a) (w 0x184c44d870f0d9e 0x1ad4466868f0cf2 0x1e3c18183f70d7e 0xc1417f80011006)) (q (w 0x1f64000c24505c2 0x1ffa048c1c91546 0x28ce618861b89ee 0x26a618282ff1351) (w 0x14ca4b6c96d0dc9 0x2e7c357816b02ce 0x17ac16680d304ea 0x89c32a4ab58b4e)))) (q (q (q (w 0x121416c86c305f2 0x122c50082af054a 0x1a3c30986cf110a 0x1f641fb86bf119a) (w 0x24440985eb156a 0x200c3c7830306ba 0x2460e4836305fe 0xc14181859b0e1d)) (q (w 0x6d42c781b086bb 0x5d40c782210f82 0x204c17089b305f2 0xa8c1ae85cb0bd6) (w 0x184c0708885009e 0x51434786790c66 0xfec49386bf0d6a 0x91417f8303018a))) (q (q (w 0x10bc55187d90363 0x1fc417e81c90122 0x3004395880b15fe 0x169c17585e48123) (w 0x24d444241c98be2 0x1f6417f8303018a 0xa8c14a80f1059a 0xd8e095849e852b)) (q (w 0x24d62f8892788ce 0x2c551c89f0fe9 0x3c414f85cb08c6 0x1fe42f88295126a) (w 0x201457f87f10122 0xbf4395880b1802 0xa562f889568123 0x11bc0058b0d0fe9)))))))) (q (q (q (q (q (q (q (w 0x2ad64028917053f 0x30cc43981bf0f81 0xa7a0dfc7f501a6 0x1ff214fc57f100a) (w 0xa043e080030a56 0x1fe440287f5037e 0x17342bf8ab5052a 0x3c42bc82cd053e)) (q (w 0x300404880b3053a 0x24617e872b1016 0x9740dfc6130dc9 0xa7605a8414852b) (w 0xa7e12d88b301f1 0x16423fec5eb1401 0x31c35e487389ee 0x301a35ec2ff0606))) (q (q (w 0xb8417a8687119a 0x24661e80909167 0x91415e80bd053d 0x2ad61c9840c853f) (w 0x2bfe1f18b711229 0x102a55acab50815 0x2bfc3fa4b7196e2 0x111414f87d915c6)) (q (w 0x38c407876f0ff2 0xbf461c88a0853f 0x30fc6008091053e 0x244600829f01ca) (w 0x2bfe4668c04853f 0x1d3c5e084fd1639 0x1b8421e8491079a 0x301446686cf0d76)))) (q (q (q (w 0x2c3f887f9101e 0x1fd4402829d05fa 0xce427b891e853b 0x3004551829c982b) (w 0x24414f872b1016 0xa7e29b84d2853b 0x204c551c5ef0b21 0x30ce27e85909803)) (q (w 0x14e444889c709a5 0x175a4e3c3050602 0x1bb439f8c3985c2 0x295c3ff853909a6) (w 0x203c2ce83050602 0x31062788590987b 0x2c74372868f05f1 0x2ca419c87f49887))) (q (q (w 0x21cc2c78c430956 0x1ffc14087c10462 0xb8460589c70fb2 0x244407859d187a) (w 0x2aaa61ec72b1016 0x30f46004aab8462 0x3006395880b053a 0x311658e89491861)) (q (w 0x166c5314c478f82 0x251c38784d314c7 0x312618283030602 0x2c7427f82831649) (w 0x1f641228c490db6 0x118448a4c4b8bde 0x31405e87f10ede 0x312c3ff4c4d8172))))) (q (q (q (q (w 0xa52628c4f1189f 0x313a14ac9a9029a 0x1fec14a87c109f2 0x30043fa8c4d18a2) (w 0x204c04887d9048a 0x1cac405829d187a 0x13dc62287fe852b 0x17bc2ca82810f82)) (q (w 0x30062f78591095e 0xa546008c330ff5 0xa7461e88130bde 0x246395880b0122) (w 0x24aa14ac12d0945 0x140c623429d87c6 0x14ca395c4fd0c36 0x10bc0004c01872a))) (q (q (w 0x16442f887f90362 0x6c662488128003 0x310a048c8e50121 0xd5a61ec23105c2) (w 0x139c0c28c4582de 0x30f425589cb14da 0xcf452b82810f82 0x2c72623c81309ee)) (q (w 0x12fc2c84c498dc2 0x179225fc89916ca 0x25c244cc5e1069a 0x31463788c4f8cf2) (w 0x14e44e384db0ad6 0xb840bd83050602 0x1312629c7c109b7 0x2443fa4c558642)))) (q (q (q (w 0x315e1f18b0e8123 0x9d262cc5770b95 0x13aa0d5c2710356 0x316e19e84ab0306) (w 0xbe2612c52b1849 0xb84401878f0df2 0x1a3c33c889b0df3 0x162439187190e2e)) (q (w 0x17b44098b6f17de 0x3cc3fa85b30ff2 0x200e2bb84148f1f 0x1272612c5191849) (w 0x15451a4c5d87ae 0x4b43b7874f017e 0x28d617f83030256 0x1dba62fc3210821))) (q (q (w 0x23341fd80bf0256 0x318617f83030e32 0x1ffc3e08b731861 0x31961f3840a98c7) (w 0x309e4028011184d 0x318e279850118c5 0x1332633c1f70a69 0x30a2634cc6718c6)) (q (w 0x24456f4c6b87ce 0x12ac2644adf8fea 0x5ac1928c6898db 0x239424e82fd0722) (w 0x1dbc08982cd0222 0x2aec1fd842f017e 0x162438c8c61119a 0xbfc18187f515be)))))) (q (q (q (q (q (w 0xc0c60f83f10122 0x2f942044adf85fe 0x201457187f507c6 0x15ec631898a97cb) (w 0x10446148b6508ba 0x2b7c3f8832117ca 0x306c4074adf900a 0x1c763fd8c3f0e3a)) (q (w 0x203c4a68b0d0021 0x101c2028c1b0fea 0x1c745718be50636 0x2b7c3fd8091100a) (w 0xbfc1818944880b 0x2e420287f1080f 0x119c16681128e3b 0x2fc4078c610ede))) (q (q (w 0x1c742038c1b0b16 0x2b7c3fd84050fe2 0xb8417944058122 0x1fc45f787d8880f) (w 0x1e3c24f471d880a 0x1e3e38e8461090e 0x44c08881f31101 0x127405c83db0822)) (q (w 0x1e3c40782b304b6 0x2442c487230c26 0x118420287d9048a 0x22aa088c12b0e3a) (w 0x4443b781f3848a 0x1f642c487230c26 0xaf435e4111880a 0x118c232880f0ede)))) (q (q (q (w 0xd742e64405885e 0x161c40087170546 0x302c407435d848a 0x1af62f785f11026) (w 0x126c22e84050fe1 0x44440582450d7a 0x1c7615b89d0880b 0x11943c7c12b0939)) (q (w 0x1fd42258b6e9103 0x22043b782b909c6 0x17bc2f88813101e 0x25aa455c1111016) (w 0xa043e089458572 0xff435f868f0b2a 0x1fc4407876f017e 0x10bc22e846308ca))) (q (q (w 0x10143ec88ab0936 0x44440582ff0606 0x444519880a880b 0x24040d848ab928e) (w 0x1f643ff87fb048a 0x1f0414084f909fe 0x202c18085951156 0x202c2c889470222)) (q (w 0x164440541b18222 0xa0462948ab8222 0xa543a749d18fb2 0x5ec118819b00aa) (w 0xa0a519c2810f82 0x2c945198adf8316 0x44440581b10c96 0xa8c44287f095c7))))) (q (q (q (q (w 0x169c3f98b0708be 0x2b8c3e084ff1896 0x204c5928a330fb2 0x22ac331864b080a) (w 0x44440581b10db6 0x96c2338c129467 0x1fd4626849b163a 0x6c436d866309fe)) (q (w 0x91445581111016 0x202c4e88a3318a6 0x1f020d8ca330222 0x28cc0d884db0b32) (w 0x22ac30d81111016 0x14d20d8c1111016 0x16744e3459983ea 0xcd4616461b901e))) (q (q (w 0xa043e08c3d188e 0xb8430d87ff0b2e 0x17bc40986bd0fb2 0x44440581b10be2) (w 0x1f041188c429157 0x12724e3c4f109f2 0xfb451a8581084e 0xc943f882fd049a)) (q (w 0x22ac6138c470642 0x30f440284ab1316 0x271c2cb82810f82 0x1f64170861b0ffe) (w 0x10142f788130d7a 0x44440581b10be2 0xbf61f484148363 0x262c62383471651)))) (q (q (q (w 0xa0c26d8c3d0ffe 0x16442cb85ef1026 0x44440588050e56 0x10162d9818b0362) (w 0x1642213c3d1184d 0x15ec21684930e56 0x16cc04884050aea 0x44440581b1084e)) (q (w 0x22ae2298426880b 0x22ac21385a91811 0x203c2f881b10b22 0x1016088880b080a) (w 0x302c40784530fe5 0x22ae1b988991026 0x166c2d48c490ae5 0x164427c84ff1156))) (q (q (w 0xc0c14087d9048a 0x1f04088880b060a 0x4444058595080a 0x22ae27c85968ae7) (w 0x1f6430d82810ffe 0x126435e881317f2 0x15cc2f785f10926 0x1f040d881111016)) (q (w 0xf5c0d88427080a 0xc3fc41118362 0x21f44d487d90222 0x1ffc3fd8c310dd2) (w 0x140c27b84fd0f82 0x101611885628363 0x1fe20d8c1b10b21 0x16f2213c11113ce))))))) (q (q (q (q (q (q (w 0x94c14145738566 0x10f44948c048c37 0x1fd43fc88c50fe2 0x2bfc37446bd8222) (w 0x5ec46284d70fe2 0xc1418082810f82 0x1fe43fa872b0b2e 0x2dba180c1110b66)) (q (w 0xc043ec87f5084e 0x12ac2e143018ffe 0x16c3e082831652 0xc0419c835700ca) (w 0xf343a7872b0b2e 0x1fe42d986bd0782 0x1062180c7f50222 0x1af63fa84278672))) (q (q (w 0x1fc2395c6791735 0xa043ec800115d2 0x136c3e085030b2e 0x17ac40986bd0ffe) (w 0x1fd4180880f0362 0x16a422b842c8e9f 0xf8c3a78333184e 0x1f6400087f118ae)) (q (w 0x1f0428185970502 0x24435e87ff09b6 0x203c2f588130fea 0x176a000c1b10602) (w 0x25bc24841b1917a 0x102405c842f01c2 0x18cc46a8c290603 0x1c8c390832107c6)))) (q (q (q (w 0x162463187f10fea 0x202c08887f9181a 0x4a403d44db8002 0x169c2e68c250a5a) (w 0x44c60786f91026 0x2e43b782cd022e 0xfec603842f0fb2 0xc0c3f88abb17de)) (q (w 0x136c407809105fe 0x233439186790d1e 0x162438b889b0e32 0x440581110ff2) (w 0xf8c180840c80f7 0x18cc46a807b0642 0x318c3fa87230e42 0x202c08887f90b12))) (q (q (w 0x2bd43ec407b8002 0x2e41fd835d0fe2 0x1fd460b85190606 0x162438c88cd17da) (w 0x202c03d87fb05fe 0x24543fa40918002 0xb3450a41178122 0x2fbc60387d90ede)) (q (w 0x146404881170fe2 0x5144668bed182e 0x162438c887d0976 0xbfc18281110ff2) (w 0x4405807b0ff6 0x115c5868c268123 0x10bc55d8c5707c6 0x1fd438c88cd0122))))) (q (q (q (q (w 0x202c03d858917da 0xc841a740018002 0x24619a835680f7 0x2f52088c33d09cd) (w 0x5d40cd41178642 0xc162bd84c48603 0x15ec2648c2f0989 0x136e11882f286bb)) (q (w 0x102235ec5eb0b29 0x7bc0b646f988be 0x1d3e166827483df 0xd423fdc2b305e9) (w 0xba456948bd80c2 0x10541a189589253 0x20447649598832 0x84c2aa48ed8686))) (q (q (w 0x26a601f816c92df 0x2a1a4e3c51b1675 0xb1c5c349d187a6 0x3443054a1583ae) (w 0xf5c008460b87ce 0xa4c0eb4a3387a2 0xa4e2e585c703ea 0x28d6057826304a1)) (q (w 0x6d23a8c75104b5 0x57602f815d0472 0x15ec470c45d11c1 0x8741de8552950f) (w 0x2b4e29b85e6843b 0x2fa453d87bb05b2 0x192c443894712e2 0x13dc3d3823115b2)))) (q (q (q (w 0x2b8e3d18139026e 0x1e6c2e1890b0f0d 0x2bd61188ad88b87 0x29257fc5390f4d) (w 0x288c09a4b078782 0x1e8c118851b15b2 0x4d627c84f10f0e 0x1d9a3d1c53909a9)) (q (w 0xb644a04767887e 0x16245a280e09447 0x6da59dc04f163b 0x382017c161005e) (w 0x2fcc4b84b4580aa 0x2dbe16c8a0096cb 0x4dc4b88be90f76 0x15fc1394b9b8272))) (q (q (w 0x1ecc5b287ba97cb 0x4e409b85f10bda 0x2e6e5f98b9a96cb 0x2d942c84bed96ca) (w 0x2b8a5f7cbed0f66 0x1ecc5b28ae389fa 0x1e1a5b2cbef17da 0x1ecc5f78b650a06)) (q (w 0x2b8c3c34b6597da 0x2bd2475c59111d6 0xf8c6144ae38ca2 0x2fbe2bd897e97db) (w 0x2fce09c813712e1 0x1eca5fcc7230cf2 0x1732475c8eb1736 0x1cb421785190546)))))) (q (q (q (w 0x8d41e684910aca 0x9c40ad899a9737 0x266e3d6813304ee 0x1ab40eb80ad0541) (w 0x4cc0b0815b04ce 0x13940174c058f5a 0x93420d86ad09ba 0x266c602826f0afe)) (q (w 0x23b602c88ec805f 0x1524476898d005d 0x17a429b84d50f4e 0x1eb409981370f36) (w 0xb6438b89470276 0x2fa43298af50f0e 0x2e6c3a387230cf2 0x1c8446a871f0e0e))) (q (w 0x169c2f587b30b0a 0xbe5b2879f11d6 0x13862c084e10835 0x1ab41fc80d30ecd) (w 0xf7c1f183eb0f2e 0x1e7c05c826309c2 0x76796ca 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,125356473065513),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(22,7674638256168252850309),(23,1148557005549903907),(61,1044961021927227590),(71,131401304367238),(72,1044962121103302792),(89,12081062043),(101,170432557203494),(117,1126020867819806867),(136,1071984270166999175),(139,125908847091925),(154,1121524415823061027),(170,10773132750418941878276),(171,10773348923201055662084),(172,10773348927599370608644),(174,8560068465856640852101),(182,810742502202318980),(183,139654017458350),(184,1026919682362613892),(185,1026919682631049348),(191,1324114368627277863),(195,95668787273862),(196,126455515504774),(202,1121523314164293729),(213,8597029514596345782420),(216,4685968444013859700798),(223,2924853),(225,2515281252579394438835855339831324),(228,1148557009912340655),(243,97318457376933),(245,633901773306272447823716139170),(246,6383316631413488566420),(247,810740302977540228),(249,20669964317),(258,170427658133519),(260,120960574922900),(262,128452426897000134244352014),(270,16040902799),(277,175925887344657),(296,102266662445202),(299,227799103071384261606796066828),(329,633901773896631326170330546338),(330,140752589553809),(332,139649654980750),(334,14430150791),(335,1612420065151172678),(355,9335106447525364908189),(361,138551150149788),(363,210563859578928),(382,1794263),(384,1333157302144147464),(386,1062977070777917636),(387,887298196832829572),(388,896305396087570564),(389,950348591616016516),(390,124804368744580),(395,1459212463857246212),(396,1459221259950268420),(406,1026937276964839556),(408,21878128711),(418,1035945575865442438),(420,1049456924972982434),(422,131407076245695),(430,70126147096801536703266948),(433,140752589652125),(435,15053020595190753755202),(437,923326993851793540),(440,932334193106534532),(442,986377388634980484),(444,119860593524899),(452,1603336998922854436),(472,126941269766614630185615374),(503,981902380739747986),(514,202317522141225),(515,175930383761456),(531,1892567),(570,1135030266232471708),(573,140752589545632),(598,15436906723),(600,1720444884831576111),(607,633901773859715322775500136596),(621,175926021685289),(623,8560320698775009263749),(624,9224448524173740490930),(625,69827377725500),(658,114861087508175737731031117),(659,114861087508175734845055012),(660,13429788191944442740780),(664,138554371768524),(665,130307430383788),(666,138554371571884),(674,13503584176538181550126),(679,139654017630414),(680,139654017630382),(681,131407076245678),(682,139654017433774),(697,1711436585126035509),(716,138554371571901),(727,1148555905367113890),(736,1153061709319815374),(737,9187505470589614432291),(748,14093884496543492988990),(753,1878069772278399068),(765,213859441065988),(766,2793793),(767,216058464321540),(768,563009333223620637),(769,1531292598487629853),(770,14352044302795457003554),(771,222655534088196),(772,224854557343748),(773,117110136324243),(774,15385147558008749203476),(775,1711436586065690677),(776,68725651447861),(777,3547445),(778,153935184723973),(781,12416516149),(782,3350793),(783,3318029),(784,3318031),(785,3481873),(786,3547409),(787,74961075454361527884324984),(790,3449113),(791,1144052860529213664),(792,3514649),(793,3547417),(794,3416349),(795,227806659927749087301724176396),(796,3514653),(797,3547421),(799,3252517),(802,3252519),(804,3350823),(807,114859316620739711664037908),(808,3481897),(809,3547433),(810,14499618255385133416482),(811,14352044320389790793794),(812,15790975927630359339028),(813,14499618272979467206722),(814,14905446625006743552034),(815,15089914065743839068194),(816,14942340130748496445506),(818,1391667813751791654),(819,1391681011582730300),(822,14056905428455328612372),(823,2548009),(825,3137847),(828,3547447),(829,8560298169780749336712),(830,3219773),(832,3350845),(833,129202415255684),(839,3547457),(840,3187015),(841,3689691126251171102724),(842,3252549),(843,3318085),(845,3252551),(847,3318087),(848,3318097),(850,1878068121400131634),(851,3318109),(852,176478126571600),(853,3318111),(854,80273342496803),(855,77380661434362020442513596),(857,756685010740740136),(859,8620910554218544978298013603348521),(860,6641584539998488272936),(862,140204713124024),(864,1026900988382969956),(867,954843394345042004),(868,1134987379439861884),(872,2892073),(874,2891897),(875,1143994578694602878),(878,15385071001765033975876),(879,3449189),(880,3481957),(883,3800484181232660586504),(885,3449191),(886,3481959),(889,3285357),(890,1643868844672458756),(892,1139534415078768836),(893,117657543164036),(898,3022969),(899,3481969),(900,1035908187637710950),(903,1860053722890649650),(904,810728206269186100),(905,657604719426961424),(906,107605761626495690282967060),(909,1657394489109307440),(910,208915598884909),(914,1031448572636463213),(915,940903649198873063455611125820),(917,1400689310483333182),(918,8120664112),(923,1711436586065633340),(924,87970930647182),(932,138548934582325),(935,9334867750697129189524),(936,51177427936563469212387987541343764484),(947,462826060919037214349765082725677549010979),(952,1117012568181407864),(967,123709823778973),(968,1878060425020194852),(970,68726255165481),(977,1612358492500017190),(981,1044949476047986823),(984,11843372695856515293204),(993,562996686222655517),(1005,563005482785480745),(1017,9445872513899271258316),(1019,9445872501804441968788),(1021,175930249560117),(1022,140204713124030),(1024,66524480446484),(1025,2056407),(1027,990910129817165981),(1028,8120680508),(1030,1116972980930379896),(1032,1035926878865449012),(1034,8120680465),(1079,2892057),(1080,828761848849604741),(1081,17181909223),(1082,1720444885033271358),(1083,114860497212360430753292365),(1084,4685909895568832315421),(1085,8523332619641111781512),(1086,3416421),(1087,196270208417840),(1088,123709018448029),(1089,1387155418501259314),(1090,169330495422517),(1091,3383607),(1092,21542109192),(1093,3416445),(1094,4612235516962065334364),(1095,279256165802983460),(1096,1720444884832018494),(1097,140754603065555),(1098,12950091770787864870978),(1099,138003474981012),(1100,1153061709118488782),(1101,3383679),(1102,3137917),(1103,1761487),(1104,117112082432133),(1105,117112082702469),(1106,3121521),(1107,4612235518062315143248),(1108,1387141674136125469),(1109,136904701313193),(1110,136904768397481),(1111,1612349146651205702),(1112,3137657),(1113,4685909890619889123357),(1114,38085074455495893286748226),(1115,4686036004056188305456),(1116,1153061709319733436),(1117,4686035998008270356542),(1118,936857587298738309),(1119,9408979012007419617453),(1120,140204713124072),(1121,3121461),(1122,1761493),(1123,118209580269620),(1124,12080283700),(1125,968365188880334983),(1126,3416405),(1127,3579091739247865643028),(1128,3448953),(1129,1044962122311327910),(1130,3514721),(1131,2892097),(1132,176478126587984),(1133,2629941),(1134,15503909074),(1135,37783433354950489835978772),(1136,123709354033357),(1137,1153061709319864508),(1138,1761415),(1139,6863004042621361627236),(1140,210015244730462),(1141,140754468380707),(1142,1040449722765156487),(1143,3137857),(1144,1148557008301686972),(1145,69823015305254),(1146,69822344200230),(1147,163281637883942),(1148,169330495365156),(1149,1139548159443697773),(1150,911230263721344474257608540208),(1151,210563859578960),(1152,1612358492500041798),(1153,140204511314031),(1154,2150158270771006118241827568320546),(1155,846777897163399315),(1156,1044961022799618212),(1157,16711614633),(1158,968383332164452484),(1159,3088693),(1160,2531449),(1161,66524010545172),(1162,120960709206164),(1163,9445872513898734067869),(1164,2150190453584585897409895756742660),(1165,1139527817807241364),(1166,3121529),(1167,127557107761288),(1168,3416373),(1169,136904701681848),(1170,25692699239112873404039188),(1171,140754468741277),(1172,9408965480865357799581),(1173,14430126215),(1174,25703202864),(1175,20737130544),(1176,3579082728199984545812),(1177,3514709),(1178,139104932864157),(1179,120960574455877),(1180,208915598762076),(1181,3449209),(1182,98966516506685),(1183,1391671665264181284),(1184,8120680496),(1185,2793593),(1186,175930249388061),(1187,3383655),(1188,2941285),(1189,1720444883154198590),(1190,1139531666702352538),(1191,1044961022799282285),(1192,15384967400829514850324),(1193,1148557008301629628),(1194,4686036005155565453360),(1195,9445872513899069612189),(1196,127008022741124),(1197,85838345315539249942134796),(1198,1391681012522254396),(1199,270245117452124180),(1200,454896551270359060),(1201,1711436584656273468),(1202,117111746961556),(1203,1445688469291941908),(1204,1017935026519163058),(1205,21475328041),(1206,1607811458002108452),(1207,139654017433777),(1208,170432825540646),(1209,3121473),(1210,69827377766429),(1211,66526963810396),(1212,3726512548007385571366),(1213,1715904446934171684),(1214,279249567927812104),(1215,1044961022799683748),(1216,1017933926403367090),(1217,1387154318989631508),(1218,140754603188462),(1219,262468981064678267941168627716),(1220,32038969451239472898523140),(1221,76170960756909156876255428),(1222,9335106447525834768546),(1223,3449129),(1224,175930249445405),(1225,169328817643556),(1226,262473514794756239832709087236),(1227,1603349094557589540),(1228,139102919516317),(1230,9335097462319832735940),(1231,21475876912),(1232,9335097462319832735908),(1233,1139534964633067667),(1234,170430946590758),(1235,170428463489062),(1236,887308094182588581),(1237,1121523314164293758),(1238,1603340847750209572),(1239,1333121018595975206),(1240,1711437685778645084),(1241,170432825565222),(1242,1531278304836354068),(1243,1139534965237235890),(1244,1391679912071176228),(1245,436900847075967036),(1246,7674638264415596716168),(1247,1720444884832018526),(1248,169333179981877),(1249,1387177408264028180),(1250,815249400095285269),(1251,563016480653590596),(1252,279256165802983444),(1253,1121523316177813670),(1254,563017030878871612),(1255,193520556802127),(1256,130855776862353),(1257,1711436586065240109),(1258,945901049773382152848981606460),(1259,193520556818449),(1260,1711436586065633372),(1261,98966516178965),(1262,106394032307158056092573788),(1263,4706086072895540145821421006397460),(1264,114860497212360430753120276),(1265,4612100396326377136148),(1266,563003285439946772),(1267,68725986992181),(1268,66497856833787026402869393),(1269,218257487577092),(1270,104466155307165),(1271,4612140935871996657717),(1272,21476286526),(1273,1531305793096949828),(1274,959382182505652371),(1275,170432825810982),(1276,70730683680981960566825122),(1277,1711498158918287452),(1278,14610298719827390726178),(1279,66526963794000),(1280,140754603188414),(1281,114861087508179586625601596),(1282,14610298737421724516418),(1283,8633927506343123763357),(1284,68725651144749),(1285,1711436584052219964),(1286,15385147558010427047996),(1287,3023201),(1288,486442092244631600),(1289,1720444885033402462),(1290,626468995135826796303411855517),(1291,1126020867820241053),(1292,1148538865957093533),(1293,1148538865957134493),(1294,18791604244),(1295,102770058244436240212721684),(1296,7674638254518985392264),(1297,12818784304),(1298,1387155418031472676),(1299,71333560125763489279221905),(1300,127557309087877),(1301,18858098736),(1302,9224227824150620029085),(1303,9335097462319832473764),(1304,1720444882952634419),(1305,1053966022494265479),(1306,102266997989525),(1307,1878051627853299732),(1308,12544222866021097381908),(1309,216195324518236168),(1310,14698602694),(1311,1585320401457291293),(1312,140203706007675),(1313,1531332181376016466),(1314,169330495365155),(1315,140203706245310),(1316,8560316187478465282246),(1317,1761427),(1318,16711983288),(1319,1932097572764819485),(1320,1720545490481061935),(1321,633901470742767156836615946396),(1322,139654017376430),(1323,16711999672),(1324,4058770141607283261478),(1325,4686036001307274641446),(1326,1612356293946564678),(1327,1153060609605869629),(1328,1153045214363123869),(1329,140754602123375),(1330,563016480049487932),(1331,572025880273731646),(1332,846777897163235461),(1333,1035944471051493460),(1334,1044962122310688903),(1335,4612235516961729675312),(1336,1022420481855627428),(1337,936845490254913671),(1338,14020088505352013185053),(1339,8449437547608159789189),(1340,572017632124321840),(1341,1612349146651205670),(1342,4612231000717047078932),(1343,1044962121102721159),(1344,140204510666815),(1345,1612345298226036774),(1346,1711437685778513980),(1347,124809670992077),(1348,1026899886588960809),(1349,116558702747783),(1350,1616862092597116990),(1351,8560320698772593418404),(1352,4612140932571448442928),(1353,1720444885033402430),(1354,1130533264211607716),(1355,9445881512298808705186),(1356,7563957791726800871560),(1357,115461677079162465094197310),(1358,210015244501051),(1359,6493974569610130817105),(1360,114907086069852),(1361,140204444549345),(1362,1747442840008957956),(1363,208915598639163),(1364,37782843027617681242554409),(1365,29059178537),(1366,9150431836806961201300),(1367,4624934140076169162931527503552660),(1368,15385147566807594008612),(1369,7674638264415596716172),(1370,117112082899092),(1371,1044948926292172936),(1372,13209309965288424849455),(1373,186931204554819),(1374,15053020599039849799746),(1375,1612358492500041769),(1376,1333157302144147492),(1377,64079746868077093224218708),(1378,38387305919409498479976514),(1379,13209454080476299665487),(1380,1657385142790520909),(1381,16846086342),(1382,153933574111237),(1383,1612349146651205673),(1384,16644513833),(1385,140754602672239),(1386,1950093276489261064),(1387,24696938544),(1388,162730942472227),(1389,8560081976655523119113),(1390,170431214927919),(1391,12416614441),(1392,118209647976595),(1393,28521603107),(1394,463904849701183496),(1395,2515288693821595319438654726225964),(1396,14430150854),(1397,626461136084909589234153734276),(1398,1612345298024800335),(1399,1531279404817883141),(1400,572010485097603134),(1401,9408961004756541432034),(1402,19864559651),(1403,544961945942654984),(1404,1612345298024710185),(1405,139104932864184),(1406,1531305792627163204),(1407,126452360929315),(1408,1531277205727518788),(1409,1144034165945630846),(1410,1585336894333083733),(1411,6493907013966452818001),(1412,15503909077),(1413,130307430523052),(1414,14430126287),(1415,139102516822221),(1416,77078356169944826304176248),(1417,7674638256169058181253),(1418,202326045212752),(1419,193520556802125),(1420,24696938576),(1421,1657384042876239951),(1422,8120336392),(1423,1585335794821406800),(1424,208924121587772),(1425,1711437685778587708),(1426,140204444491960),(1427,15385147562959034818596),(1428,8560329705973257404550),(1429,1711436584052023325),(1430,378344154771767317),(1431,1139542110049312935),(1432,1711543788650594349),(1433,15385147562958699274317),(1434,114861087508179586625798212),(1435,1612345298225864751),(1436,153937332477957),(1437,9194905620),(1438,544994935452770340),(1439,6896281739058667973788144832249860),(1440,66800826099900788803485832),(1441,1837514832556367876),(1442,153934379515921),(1443,1459212464192790532),(1444,170437120507942),(1445,1603340847884836932),(1446,77380587498732848476881044),(1447,418876551418101781),(1448,1071984270166999255),(1449,21476384830),(1450,14094897809210108289103),(1451,846776247694688277),(1452,175930384293947),(1453,108312969494662),(1454,10920657160112907026437),(1455,8634103167071704154212),(1456,9408974522153566994622),(1457,1333121018260430853),(1458,16980385827),(1459,15385039471619370262605),(1460,1761351),(1461,195720251220036),(1462,1720444884026376251),(1463,140754603188287),(1464,76170591758968490734878868),(1465,2941049),(1466,70730204196258027511496836),(1467,14021128846212858413116),(1468,14905446625006944854050),(1469,119861130412236),(1470,1837537923575791694),(1471,1044961020786016365),(1472,131407277514926),(1473,1531274456948449348),(1474,9335169515514481582200),(1475,1139540462862303419),(1476,1657384043010195473),(1477,59380138213393),(1478,1044962121573073032),(1479,1720444883556876350),(1480,9445881514501724758214),(1481,197366498344998),(1482,122408425186410819356295234),(1483,119688342092277903713206338),(1484,1576329145188327502),(1485,111234163051921928396480529),(1486,176478126587996),(1487,1148557009912430780),(1488,1657393389127729200),(1489,1044943978355556433),(1490,1585335794821480533),(1491,1585320400853245969),(1492,1585335794821480477),(1493,17181794430),(1494,103366442524835),(1495,1130504673687797908),(1496,14430126151),(1497,1044962121572991142),(1498,15385147562959034818628),(1499,9335178527112722612397),(1500,64382642513860942950875268),(1501,1010270297291035981310715248688),(1502,118211795656837),(1503,1044949476517675141),(1504,127557107327109),(1505,9187550532977523703905),(1506,1121526065091354820),(1507,6678478045741919027240),(1508,1121527164602982497),(1509,1711436585126035547),(1510,8265136760400524206236),(1511,1044962121573073092),(1512,15235473606),(1513,4686022493257306194000),(1514,120960709206212),(1515,10478448742390829391892),(1516,15385327720139007500380),(1517,125908847075538),(1518,9445872506202488479932),(1519,1616862093402554430),(1520,1603340847884836900),(1521,572025880273862718),(1522,950360688592978068),(1523,1531276106215890964),(1524,20804255779),(1525,2924665),(1526,125908511531156),(1527,1044961021927252132),(1528,3088695),(1529,20804788259),(1530,1126026915805282482),(1531,169328817643540),(1532,25301082147),(1533,120960574963845),(1534,572025877857533981),(1535,69827377668125),(1536,130307430326444),(1537,544986138151632964),(1539,1531277205324726301),(1541,69827377520693),(1544,120960574529669),(1546,1121523315238346888),(1548,123709823385745),(1550,1148545463832297679),(1552,1044962122512638116),(1553,123709823770784),(1556,125908377288852),(1557,11363577188362316300317),(1561,17181909221),(1562,1044962121572974728),(1563,9335178530960543547549),(1564,210015244730478),(1565,1062977070777933988),(1568,140754200355045),(1570,9372022477312031572104),(1575,238052790648870),(1576,197370860421158),(1578,1062977070778040533),(1579,139102651064525),(1580,1153060607593439420),(1581,1044962122512277639),(1582,123709823754400),(1583,125908847075476),(1586,120960574455955),(1587,138554371571853),(1589,125908376780947),(1590,1044962122512498852)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752573,get4 s2752573 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752573 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13840b083eb0d59 0x13940ae44e184ea 0x106c35681d709ba 0x13842bf824d0496) (w 0x1524476898d0ece 0x17a429b84d50f4e 0x2e6c3a3802f0f36 0x2fa457a82d90f0e)) (q (w 0x23344a388d50e0e 0x1c8438f86790ca6 0x161439187190e2e 0x4dc2d385eb0f66) (w 0x1e7c09d87ad0266 0x1e1a017c8eb16ca 0x16343d9828115ea 0x19d444386510e2e))) (q (q (w 0x5762558b508267 0x4e409b813312e1 0x1e8a099c02f0f76 0x4dc4b886750dda) (w 0x161226ec13b0272 0x1e9c52b87b317f2 0xbc3dd813309ba 0x4ce1408a56805f)) (q (w 0x135a26eca8d09a9 0x4dc4a384e196d2 0x192c57a46ad8276 0x1e1c21387a70d5a) (w 0x19cc2eb46ad8502 0x4dc2ce897105c2 0x4e601787b70272 0x13543a3c4270f4d)))) (q (q (q (w 0x8c456c864b128e 0x170a3b3c13b026e 0x13fc2cb45c38d5a 0x1e1c35685c30f47) (w 0x2b2c2f445c38ece 0x165a3d3c32f0ecf 0x17a23d6c5030d5a 0x221c5f482d91006)) (q (w 0x1e1c1188ad90c96 0x1e7c2e185370f5a 0x2bfa2e1c6ad164a 0x1eec09c8597026a) (w 0x1ab401787b70b86 0x1e44326402f8f36 0x135c29b87a6826b 0x1d1c09d813709aa))) (q (q (w 0x1eec5f482d90f36 0x1c5c4a3867917e6 0xbc3d985890e46 0x60c19e84ea805f) (w 0x4ee1c783588273 0x29122e1c38f0989 0x14ca356c7b31222 0x2c5a3a3c39d03ee)) (q (w 0x29143c547918876 0x244412c47a7805e 0x1ece57186688f5b 0x278a3cdc8c50f35) (w 0x27943cf48eb887a 0x1eec2f585ef0f6e 0x4dc2c889b3018a 0x1e6c3cb802f0f16))))) (q (q (q (q (w 0x1e1c2818663110e 0x1e9c3cb41378f66 0x245209bc1370f36 0x4dc356478788da) (w 0x1e5a017c02f0f16 0x2c4a017c02f0f36 0x319a09bc12f07b6 0x111c59946ad873a)) (q (w 0x1abe2d386ae8f17 0x149a3cbc50915cd 0x8b4504452783b6 0x8fc0e282408f37) (w 0x9062f586ae847f 0x1492357c37f16cd 0x111c43b452586fe 0x1f4c03287608f3f))) (q (q (w 0x1ece0a689128f4f 0xe5e1c983970229 0x1ede218843b06cd 0x1eee01780bb0c0d) (w 0x173c43bc7470231 0x7fc14589889337 0x184c4d3819704b2 0x5ec12286790ca6)) (q (w 0x77412c49e3805e 0x194c30989e3032e 0x65a4f1c17b048a 0x5ec59b820b11ee) (w 0xa430348f7959e 0x248443e825d0976 0x12a400082450c9a 0x9724f2c02f029a)))) (q (q (q (w 0x91430989e3003a 0x156425c49e38002 0x65c4f1c9e30dca 0x5ec32e89e50332) (w 0x53412288f70952 0x23de0178acf0a16 0x65c567850b13c5 0x278e254817b0332)) (q (w 0x1a4a4f2c15304b9 0x17b44c24693805e 0x29161ca85ce9413 0x6fe12e81bf0975) (w 0x2a36145828d04fd 0x7fc4d2c9a509a9 0x212c5af42018402 0xbc59680e09597))) (q (q (w 0x12de28e84b695b3 0x562571c0d91771 0x15242764ae783b6 0x2bfe2ee858095eb) (w 0x26124cbc9970e6d 0x119c2e64b2d8bd6 0x7f4103856296bf 0x184c43e871496cb)) (q (w 0x2d9e2c587230e32 0x15742b181df0f2d 0x2fa602384189773 0x2fce009800712b1) (w 0x22f25fcc3391479 0xc4c1fd48bd8646 0x1cd434782f28627 0x220e1238882980b)))))) (q (q (q (q (q (w 0x17ea48cc02f1231 0xbc2ff45fb805e 0x261e01789868bff 0x27aa304c02f0c11) (w 0xbc30349eb805e 0x1976017865c8c0f 0x27f232fc02f0cbd 0xbc30249fd805e)) (q (w 0x195601786548c0b 0x241259fc02f167d 0xbc5bc4905805e 0x70e01781c296f3) (w 0x26225a7c02f169d 0xbc3a84989805e 0x181c323817e805f 0x20ac610882c8c8f))) (q (q (w 0x576279815c8ea3 0x185a604c0c51391 0x53430bc0570bf6 0x1902606c25d13ca) (w 0x304e0ab8c0f8c0e 0x28946068193003e 0x18241b34193818a 0xbec16d8b78981b)) (q (w 0x15bc26a4c1785ea 0x29161c98a449837 0x1dca60fc14d04b9 0x462610c0c5017a) (w 0x27e2612c1f703ea 0x10ac07849f9827e 0x9c60940f1816a 0x1572609c25904b6)))) (q (q (q (w 0x226c29f85d5074a 0x309e38f87070e2e 0x30b60e281cf05a1 0x30be0c1834309d5) (w 0x248422580c70c9d 0xac4615464f9116 0x65c4c7873c9857 0x167429c817b0bae)) (q (w 0x144428b85c89863 0x14542898110987b 0x310e0bd89a6987f 0x3152623c59d1121) (w 0x2552624c5150a22 0x13f42634c4b8a72 0x14440cb8145189b 0x148c4824c538a2a))) (q (q (w 0x31860bd819a98ab 0x23da5d1c32f1745 0x310c12c82e503ca 0x251c4438921048a) (w 0x193443e84b90c96 0x12e2631c4a9029a 0x318c0cb496d92da 0x319e05e877e98c7)) (q (w 0x1fa2634c0550335 0x30dc3bf4c6f8006 0x2d444184c3790c6 0x1312638c5130a2a) (w 0x14440e584c71352 0x10bc4ff49a98a2a 0x72c27d823a98e7 0xa8c13a4c7583a2))))) (q (q (q (q (w 0xf4056830898ef 0x7440e5823a807b 0x31ee1d28c0c98f3 0x74442588e7098d) (w 0x239e28a851103aa 0x219c63ec2e11281 0x144c63a8bc310be 0x31fe41f82210a2a)) (q (w 0x31fc511ca230bd1 0x20fc63a8bc310be 0x88428a85130a2e 0x34c066868298ff) (w 0xa8c15c82770efe 0x17a443182d905e6 0x88428985171412 0x67c0d1818318fe))) (q (q (w 0x90c1374c8198f2 0x219c20389710546 0x5d40d1819f1902 0x19e43478c790442) (w 0x145428984e90e46 0x218c5af877e833f 0xbcc15182b30562 0x1a3c11085110a2e)) (q (w 0xb842f488669903 0x320e289851705b2 0x67c3918c810fd1 0x31d46418c7f0b12) (w 0x13a40d18596833f 0x144c0cf885f09f2 0x1be20cfcc790a2a 0xacc61b4c7587c6)))) (q (q (q (w 0x144428b82a30562 0x144c28b85e8986f 0x31fe013815498f3 0x32060f081e50971) (w 0x32161108c831281 0x1782643cc491095 0x2cb2644c5130a2e 0xc3c5bb4c8b8a26)) (q (w 0x312403283591096 0xf04343887d1116 0x235c110848f05f6 0x1fa246bc22105f6) (w 0x218c15988ad915a 0x12242b24b779916 0xb64643851b1522 0x235c34587070bd2))) (q (q (w 0x144c28b8b7705f6 0x8f464588630442 0x22b246bc1cb03a2 0x235c410843d0c22) (w 0x321442f8c8b10c6 0x20fc2f785e0915b 0x217c2898517115a 0xabc32f48ad990a)) (q (w 0x236c17948d7854a 0x24844f2898891b7 0x1a1c15282af02fa 0x141c17c8c0911ea) (w 0x67c42a8221100a 0x1fa442580c5048a 0x165c0d38281098e 0x20c20cfc5150a22))))))) (q (q (q (q (q (q (w 0x67c0d3c821118a 0x217c456886705c2 0x534631419f990a 0x67c11d48ad82f6) (w 0x8ea0cfc1d10396 0x250442f4b778316 0x67c11d82210a06 0x67e64181d10396)) (q (w 0x554631c63f13f9 0x167c21b85b6990b 0x2502645cb47190f 0x197c37f4c8d8442) (w 0x323e29e89048dff 0x324628a8511098d 0x30fe2748c3f030d 0x5345f0894911ed))) (q (q (w 0x7442898c3e9293 0xaac4a44c3f8a2a 0xaae28d87db0576 0x1a244c78c530005) (w 0x16e23edc23105f2 0x324400149498b3a 0x20fc14082610fa2 0x20c41f185810be2)) (q (w 0x16442cb85150a2e 0x246c63389c884c3 0x90c0ea8a3505c2 0x20c41f18581186e) (w 0x219c2cb85150a2e 0x164413087e90bd6 0x1f440bd87da84c3 0x20fc5e188550502)))) (q (q (q (w 0x165c28a85130be2 0x16442f5886705c2 0x38411a8192986f 0x1a3c319861305f2) (w 0x10541ef83f90d7e 0xa8c15785cd085e 0x1fa406282451392 0x144428b82e1186e)) (q (w 0x20842f58867100a 0x986418859104c2 0x1cdc1228c431825 0x19e42ce82b30e3a) (w 0x1cec44587430c26 0x26ca609c2e1188e 0x145428984e902ea 0xa0400187d0986f))) (q (q (w 0x12bc2f7883f0b2e 0x2b744c44c538b22 0x54c0a8888718cf 0xbd444785a10d0a) (w 0xacc1228c83139a 0x141c28d8c530fd2 0x21541308863100a 0x223e28a851315e6)) (q (w 0x1f440bd8c830fb5 0x2bcc42a85970502 0x17bc41f85150a26 0x312441047db8b22) (w 0x212c3ed87e913ce 0x218c2f7883f111e 0x312a3edc59104c2 0x1f4417088550462))))) (q (q (q (q (w 0x9844318281187e 0x223e3ed88670b2e 0x30dc624cc1310a9 0xacc39b87350cf2) (w 0x1674402888f0fd2 0x98443187db10ce 0x21541188c30911f 0xa0461f87d105c2)) (q (w 0x219c2cb826110c6 0x212c64881450fb6 0x13a46244c31911e 0x30c43f489a90342) (w 0x219c447884b1922 0x98443185970fb6 0x98640285150a26 0x1cc44a386df0d6d))) (q (q (w 0x144e25487290e5e 0x1cdc2af82ef1121 0x1bb444587010e7e 0x14e428d86e9128e) (w 0x140c3e846b78b3a 0x2e7417d47db84c2 0x212c3ca8c6e911f 0x13f43ed85eb10c6)) (q (w 0x1fa22cac59504c2 0x219c4258003115a 0x13f43ed82310b2a 0x165613084f710aa) (w 0x147628f851d1209 0x22b62ca8b25107d 0xbec3428947157d 0x8c42f88c3d0546)))) (q (q (q (w 0x219c3ed8595107e 0x1adc55f4595915a 0x21542ca88631353 0x13dc45688670fb6) (w 0xbea2cac84b04c2 0x13f42ca47db9112 0x13dc130459584c2 0x16542c78baa9113)) (q (w 0x53412c48ad84c2 0x2eae1ef83f8973b 0x9142368c091041 0xa043f482d105c2) (w 0x171c45681d50396 0x30f415185170a22 0x72e13085950b1e 0x251c27b8abf10a9))) (q (q (w 0xa8c45682fb0d0a 0x9842ca858f187a 0x72e0e587d10462 0x72c2c7c4fd1095) (w 0x304c3f441cb84c2 0x201427c828110aa 0x218c456859504c2 0x301439b45958396)) (q (w 0x218c4d488ac957f 0x21542ca87d10396 0x72e130858f1112 0x1a0a130c0c11311) (w 0x10dc5c1458f8102 0x524114819c8b2b 0x53c18a84ba9113 0x26a616e8b6c915b)))))) (q (q (q (q (q (w 0x2d7a618c4b5032d 0x2d7e2888517059a 0x1c8a61bc231133d 0x1f4461fc58d1556) (w 0x1fa2624c1cb10be 0x2af2629c77f16be 0x8c42b24c6f8cbe 0x219c16c8c789923)) (q (w 0x1c8c34782f91892 0x8c40e5885f0b1a 0x107c2db47d18fa2 0xf0c4824c498b3e) (w 0xabc15a8c5298f3 0x27ac2a089fc9927 0x32262f68c88992b 0x26fa64bc1dd1209))) (q (q (w 0x13ec6384c998b3a 0x14044734c718fa2 0x221439b87e91096 0x552473c8210fa2) (w 0x212c28d8b3d181e 0x18c0b081b50a02 0x23940c486830032 0x1f440c5819f100a)) (q (w 0x222c38e885503a2 0x72c42f85890e32 0x1fa43bf8ae10fd2 0x184c47382b30572) (w 0x231463887191116 0x72c42f85890e46 0xadc11682f28313 0x1fa40b184ca8d07)))) (q (q (q (w 0xac18a88f91096 0x262406183fb061e 0x15ac2b485a115ba 0x201428a85110a0e) (w 0x1c8c30986790fa2 0x217c2c48719119a 0x215434181890396 0x1a3c462882118e2)) (q (w 0x15720c4c5890e46 0x314a283c56303be 0x2aa341c0c5017e 0x10bc24980f700d2) (w 0x2d7c61e85cd0efe 0x1dfe0cf85110a2e 0x1dfc3f482450325 0x1d7c096812101c6))) (q (q (w 0xbe440a82a31926 0x74417082ed05ea 0x184c347880503aa 0x1a0c070804f0c76) (w 0x219c2c287230c66 0x218c64481cb10be 0x9942c040e3907e 0xa8c05c88010fd2)) (q (w 0x117c1f185cd0816 0x145c41880e31042 0x72c42f85150a22 0x2412071c83f10c6) (w 0x2c4c2c741d1844e 0x19457081290152 0x10bc23984910782 0x145c5cd875f0b9a))))) (q (q (q (q (w 0x67c288837706de 0x1c8446a84870fa2 0xbd4151871f0e0e 0x1634391868f1906) (w 0x3820cfc1cb10be 0x31412281938326 0x8b40cf88150fd2 0x20144188c8305f2)) (q (w 0x1c8c30986330d1e 0x72c42f83f10b1a 0x38e0d380e310c6 0x190a0cfc3db0941) (w 0xdfc2ae41a78caa 0x1c6444585210b6e 0x2f8a0eac71f0e0e 0x320c0c442658a72))) (q (q (w 0x20c40e5885f01c6 0x6260d3817e81c7 0x69e17182dd0cb9 0x22420e5ca5d1121) (w 0x159c26a436f8b4a 0x144629c89bf06ef 0x1456179818d134d 0x135228bc7911209)) (q (w 0x1592101c2030416 0x5cc0da458f83ca 0x19840a4865c8d07 0xeb41d285628ebf) (w 0x1f462f68a008eff 0x27fa3f4c61d00ad 0x1540ce46af8d5e 0x20162d085b89003)))) (q (q (q (w 0x66a349c2ff0d25 0x183a0ccc19915ce 0x97a410c5090a1e 0x29ea418c2af02a2) (w 0x8742f4418d831a 0xaa4402483f824a 0x21561188ad69097 0x2d7242fc28f0e1d)) (q (w 0xeac2ae401d803a 0xabc12f43ab8746 0x15042ed4863828e 0x239e29684ca90cf) (w 0xc6252ec0810099 0xacc4304ae78d2a 0x10dc5024b219642 0xe142b24b5d888e))) (q (q (w 0x132c01b81ee96bf 0x2af45af836683df 0x303e0bd84d896bf 0x75a61ec5491411) (w 0x38c16341d781c6 0x281e0718a06858f 0x26324c5c0e31315 0x38c54b498d81c6)) (q (w 0x2e071800a952f 0x420f5c0e303d5 0x38c00a401181c6 0x2dd60718b74802b) (w 0x28ca149c0e30525 0x38c50a4a3381c6 0x38e07189f8942b 0x217a4fcc37d0921)))))))) (q (q (q (q (q (q (q (w 0x24e4430485f8492 0x5660f1815898a7 0x19720f1c00b0e21 0x30942994c7185be) (w 0xb3408c85cd073a 0xf5c299439d8b4e 0x169c45f849b0b8e 0x5436448bf8bda)) (q (w 0xf44519800b184b 0xf445814c8387ae 0x443844c8987ae 0x1fca649c00b002a) (w 0x440f14c9b871e 0xc3c39341e3802a 0x2c00a86b28e4f 0x327e17581d6993b))) (q (q (w 0x962650c06f0081 0x13d46364ca38ad6 0x2c0088c2498db 0xa94157865c984b) (w 0x329e06287ec994b 0x1f82654c2b90ed5 0x328c2dd4cab818a 0x32b625484ba9947)) (q (w 0x1282657c2eb0bcd 0xf5c1bc44a18256 0x39436b4cb187a2 0x32d615188089967) (w 0x28265bc2a91011 0x39c0eb40a1810a 0x46408980711973 0xe0c1fd4113858e)))) (q (q (q (w 0x32ee1dc85e08233 0xd4a17bcb3705ed 0x54412c4b37871e 0x4464e4cbd855e) (w 0x32fe21f8784993b 0x330616f82271281 0x1822661c2a103ad 0x15042eb4cc58186)) (q (w 0x26fe2d189be998f 0x33262eb855905e5 0x157a665c4b105e5 0x226c61c4ccd8a82) (w 0x13a2667c5850e2e 0x2fc3c04cd194aa 0x335605f877699a7 0x335e26686ad0081))) (q (q (w 0x1e1266cca0f0ac5 0x140c0d94cdb817e 0x22e62f588b899bb 0x1cda517c15f145d) (w 0x11543b848a5914a 0x75c2d7892899bf 0x33861878a0c9253 0x2a42671c52d03ad)) (q (w 0x281c4944a91846a 0x33961ca85349253 0x3332673c68f0e19 0x76c2af4ce98962) (w 0x14f40be84d499d7 0x31562908c5499db 0x33be22a84650029 0x157a678ccc51579))))) (q (q (q (q (w 0x102679c565074e 0x841fd407780ee 0x6bc0d680a899eb 0x6be11382f8835b) (w 0x128a67bc54d0bd1 0x140c2c84cf98256 0xfba67ec5ef19f7 0x151c5044cff8162)) (q (w 0x337e2328cde9a03 0x340e229846303c5 0xa12665c2e31995 0x89c666428584a6) (w 0xd641d983449a0b 0x1564307434586aa 0x1a1c39a85d705e6 0x198c49086131136))) (q (q (w 0x1332684c25b1a0f 0x342e2808165064a 0x2a3e0af8a8f0369 0x2412686c3d70ee1) (w 0x10dc4824d0f8a7e 0x12cc1fd4d11888e 0x344e1e684908967 0x1f6a4f6c2e913d9)) (q (w 0x4fc0d947db846a 0xf342b141b3827a 0x345e11a82f89a2b 0x2a262dc50118b5) (w 0x236468b4d19810e 0x150453c48d9879a 0x114c23187709a37 0x347e11a8b889a3b)))) (q (q (q (w 0x238a638c2db18e1 0x184c44248e38a5a 0x28de51b86709a43 0x283e2ae8a0f091d) (w 0xfe2691c94713c5 0xef414c4d258876 0x194c6914d278a96 0x53425c86e50db6)) (q (w 0x1b8438a4d238952 0x1c5635f86bb0c26 0x2a5a694c61304bd 0x2804175898d11c6) (w 0x34b604581d69a57 0x34be192816b0991 0x31b2698c54909d1 0x278a636c32502ca))) (q (q (w 0x53433a86510dda 0x251c44d85109a67 0x334666884ea8a23 0x34c269ac03b02e1) (w 0x2672698c1d701c6 0x34cc621499d863a 0x23bc5184d3785c2 0x28c6002816c91df)) (q (w 0x34e62d4845b0b99 0x23c264fc2e9193d 0x7dc08748f188ce 0x34ee1e980a283ef) (w 0x126a43fc87f17c1 0x84411d4d3d87a2 0x28ea11dc0ab0146 0x181c6524d3f80aa)))))) (q (q (q (q (q (w 0x26bc33789a69a83 0x343a337c2df02ee 0x16ac6714d0f8a82 0x350e1c0879699c7) (w 0x13743a1856f189d 0x91c48244dd8bb6 0x172c67185ce989f 0x326c2e34ce3858e)) (q (w 0x174e2e985628b8f 0x338a64dc2271949 0x14ec6474d4588ce 0xf64039839e991f) (w 0x351e295831d08de 0xfba477c8ef1391 0x96a05ac0b50856 0xfbe12282e111b6))) (q (q (w 0x261a215c383169d 0xbfc4ca43038606 0x26562a38d26930f 0x14725a7c50918a9) (w 0x142c647451d8a12 0x8060be820098ab 0x2d7a4f1c14d13c5 0xb344834b5f85fe)) (q (w 0x130c0f88c00991f 0x15e42e6857f081e 0x35c13b846d04e2 0xa04485440f859a) (w 0x193e15e864e8987 0x21ca5afcad716bd 0x30f41494d278be2 0x14e426e4c3d9402)))) (q (q (q (w 0x350e6a1856289bb 0x278e4a3865113c5 0x2a6a4c1e50abd 0x27426a5c3d707a2) (w 0x7840e14d4d8a8e 0x1bfe37f85449a9f 0xbd212ec14b04b9 0x6144e548ef91de)) (q (w 0x13f41aa4d51867a 0x2fc3b44d53864a 0x1ed465789289aab 0xf343548d168f6b) (w 0x32be1758cf68d53 0x1c469dc0871a75 0x356605f876a9aaf 0x5ec6adc3771121))) (q (q (w 0x353619a8d4c9abb 0xb842a1872b15b9 0x357e05f877a8e57 0x358611682270cbd) (w 0x4400a800b0619 0x69c68d865c9ac7 0x359615282af1a37 0x20c412f8153005d)) (q (w 0x359664d8d649063 0x1fca6b3c5f10b21 0x33642474d698b52 0x33c1f3891a99b3) (w 0x35ae30f865c9237 0xbe26b6c03b0821 0x69c64dc2f51936 0x12ac279897e9adf))))) (q (q (q (q (w 0x5ce0f881729ae3 0x25bc0e2c1c50d05 0x3841108ada8d07 0x8b40d34adb85f6) (w 0x12ac0b284de9ae7 0x20c665288309aeb 0x35de15382b50cb9 0x35ce17a8d7305f5)) (q (w 0x30f26bcc0210975 0x329261ec5a70bda 0x35be6b78d730376 0x29726bdc22505f1) (w 0x91c12d405980b2 0x35f61ed835894bb 0xabc12f81db05f5 0xabc11683ee9aff))) (q (q (w 0x360611a872c87df 0xf9c1f283790611 0xcd419e83230636 0x13dc1ab83590816) (w 0x29b409f830a9b07 0xd2c2bd83e709d6 0x360c20584110066 0xa0c52b4d8389ee)) (q (w 0xbd416e8b789b0b 0xb6465a4b7985f6 0x361e22f8c3c996b 0x362622b846903c5) (w 0xe601c80330145 0xc2a089c1290225 0x5dc4d34d8b8032 0x8d43a54d8d85ce)))) (q (q (q (w 0x2040514d8f8462 0xe2c1da80109b23 0x36560a684b89b27 0x35c246dc8db1739) (w 0x251c47b4d97828a 0x36661f2840891ef 0xf942c04d9b88ae 0x36760a0814306f2)) (q (w 0x2e72174c2e904a1 0x297e1228d2314be 0x126a5cec5770811 0x117c25f4d9f87ae) (w 0x36861bc830a897f 0x12426d1cd77182d 0x88c17c44438886 0x368c6d2c2df0447))) (q (q (w 0x88e17182229b47 0x14425cecb9d0b95 0x2eb43c6451182f6 0x369e118872c975b) (w 0xbec17a822d18e1 0x38400d80f49b53 0x3d631d86330176 0x110a6d5c0fb00da)) (q (w 0x29cc3594443878e 0x2b32539c1291626 0x14c30a4acd80a6 0xad411482fa9b5b) (w 0x36be10989d08453 0x36c61ec83d31939 0x36ce1ec83d31605 0x2af26dacd771b51))))))) (q (q (q (q (q (q (w 0x36de247848b086a 0x36a46bb82df035d 0x2426dcc661035f 0x32946d4409187a6) (w 0x110c6dc4dbb8cc2 0x34661e98d189b7b 0x35e630a81531af1 0x36fe00f80210979)) (q (w 0x37061c7838b0989 0x303a6e1c00b0615 0xf9450c4dc596e6 0x3726116871a9b8f) (w 0x34126e5c12f1831 0x350e0dd82271a86 0x70a400c2331001 0x13ec09c4dcd9902))) (q (q (w 0xe542e641398af6 0x5ac19584ca9b9f 0x216c69188508657 0x374617087d69a47) (w 0x2122299ca450a65 0x13ec2754a459b2a 0x24742c34d958672 0x260e4c183f89ba7)) (q (w 0x26226eac4f709cd 0x9146844dd782ee 0x129c2634d098b3a 0x1bb40cb84d5028a) (w 0x146c2af4dd98ca2 0x274c0a8897a9bb7 0x12c0c3497b8576 0x1702025c4e909ce)))) (q (q (q (w 0xbf441949d38bda 0x158667385609bbb 0x16a42298c330b8d 0x171e229849b1bba) (w 0x171c17e8d810ea9 0x172c24f82a3025a 0x2d2a2e3c5a908a6 0x35ac0364d8197d6)) (q (w 0x67e096819e9ad7 0x1602176c21b05d9 0x2d2a6eec1410286 0x24fc60f4ddf90fa) (w 0x104c2bd84ee927f 0x2fc65f889a69bc3 0x176a6f1cbd10991 0xffa6f2c47f0a7e))) (q (q (w 0x18cc06180e10042 0x379e36788cd0db2 0x139a6e3c4591b8d 0x27f26f4c547067e) (w 0x2cfa6f5cb31154e 0x169c2fb4b3f95de 0x6d26f6c5cf0b9a 0xce0b284c90066)) (q (w 0x37be25584f109cd 0x21f4375818d0971 0x14e445b873b0e7a 0x63628d84a91932) (w 0xffc1fc80210605 0x22c45284df181c2 0x37ce2bf84129163 0x37d6184830b0825))))) (q (q (q (q (w 0xb6417087d10dad 0xb842ce8abe9bef 0x1cbc5f58a02957f 0x1bdc29448d191a2) (w 0xf1c5644beb8cbe 0x37e63ca88249593 0x1eb26fdc4f10991 0x50c27547ad8566)) (q (w 0x37f63ce8339027e 0x76c198869b13f9 0x37fe5f0871b0756 0x132426388c119c9) (w 0x33960a1813d038e 0x38062d383e31bb9 0x367244ac8950901 0x10bc2de4d9d8b5a))) (q (q (w 0x380e18784b50822 0xc74702c52b0995 0x3172703c143027a 0x14ac43b4c5d88ca) (w 0x1d9a43bc46f0b9a 0xfe21dec3bb077a 0xacc5d6476794ca 0x4f44844e098546)) (q (w 0x71c26385350286 0x3672484c143027a 0x1bea6cec37306da 0x3c0098009113e) (w 0x45c2fb87f29c17 0x382c1bc84570b52 0x1bec2438c571c02 0x1fce00780130012)))) (q (q (q (w 0x28fc24883a51be1 0x5c6aa843f0886 0x2437d87af1332 0x1c8c319800f0026) (w 0x1c8446a8719119a 0x1e4c5624c578b0a 0x2b1c28e4ac58f5e 0x21f43d787931bfe)) (q (w 0x1c1c39088d50e32 0x80c2d285a30e3e 0x17542b384d3171e 0x1c5c29c89471136) (w 0x331469245a58b0a 0xcc434d86a3140a 0x1e9470383790742 0x15a42d184d30b4a))) (q (q (w 0x1ebc3c985d50ace 0x226c4a38719119a 0x315c29c85850e2e 0xf343c88bb88b4b) (w 0xde419989d10e26 0x2400987a51c0e 0x17562d98793001e 0x17544808ac91589)) (q (w 0x315c2d2847d08fe 0x7343de85510a72 0x3c00980090df6 0x235438b8947099e) (w 0x161438f87070e42 0x196c6628be68b4b 0xea4198869d0d46 0x1ebc3c988af1592)))))) (q (q (q (q (q (w 0x35543a7878c8bab 0x4f40a080b9018a 0x122421d8bb88e9f 0xe843a783f917ce) (w 0x37741ef83e906f2 0x1e4c2ea87a51c0e 0x4c00486fb0b66 0x8458e45d5801e)) (q (w 0xde421d83a1130e 0xf7c1f483f907f6 0x1ebc2578e071bba 0x1bec2c28719119a) (w 0x169c00780130012 0xcc42694ac58b4a 0x1e943a78ac498af 0x281434d8c570952))) (q (q (w 0xf0c3c887af0f26 0x175439088d5091e 0x1c7c38385a50b4e 0x1c644668717128e) (w 0x175424584310b0a 0x1c5c4a38719119a 0x1c7c383872111aa 0x17562d285a70b0a)) (q (w 0x261c02b84af0005 0xf7c5cd83fb0042 0x169c38f87071bba 0x1edc30e8b1d0862) (w 0x233439186331be2 0x16943c8874f0e32 0x1ebc2c2872111aa 0x16962ea853b0f26)))) (q (q (q (w 0x35fc652888318a9 0x1e4c29d86610a7a 0x10c42d287110f5e 0x175429d874f1be2) (w 0x184c46688d50f22 0x1c64390868f0c66 0x243d785850e46 0x1c422d2c00f0026)) (q (w 0x1acc3a780030f66 0x37f427986c109f6 0x2400985a50f52 0x20343f98799001e) (w 0x169600780130012 0x1756220865f1685 0x222c2de8805087a 0x7fc11687190052))) (q (q (w 0x2024396858d11a2 0x4c004880d0f5e 0x16943dc851b001e 0x4f40a0878d18ee) (w 0x10bc49b474f8172 0x243638ab1097a 0x1fce43e800f0026 0x954468842b0b79)) (q (w 0x163438c888b0fe6 0x1ee428d874f018a 0x4c004880d0b4a 0x2f2a12ac0b9001e) (w 0x2fb43ce442b8866 0x4c06286c70e9f 0x1fce05c800f0012 0x1e6421e87271419))))) (q (q (q (q (w 0x163438c888b0e9e 0x1fcc3c682750546 0x50405c82550f4a 0x16943dc8143027a) (w 0x3c0098009101a 0xc3c39285b684ab 0x10f41fc83ff0ad2 0x1e72392c143027a)) (q (w 0x14d41cc8727822e 0x1c9436383210996 0x161438c88cd1116 0x1ee40a1813d038e) (w 0x4c004880d0b4a 0x1c963d28255001e 0x1acc5b380030f19 0x954392851b095e))) (q (q (w 0x2440685a50f72 0x185a3a7c00f0026 0x1c1c0708dbf1a3e 0x1c6438f863310fa) (w 0x146c3c9858d0e46 0x16943dc82550e4a 0x3c0098009101a 0x242212ac74f0316)) (q (w 0x271451d45a589fa 0x14c0a782311552 0x1ebc3c9813d0282 0x4c2d985a50d82) (w 0x1c9612a800f0012 0x6dc0d980650479 0x1e2428182810367 0x4fc09e81c70e4a)))) (q (q (q (w 0x16e211ec255039a 0x54c336825f1372 0x8f438880c10566 0x4c2d985a50d82) (w 0x8f612a800f0012 0x1b843188dbf01c1 0x54c12f86690cd6 0x2b6c3c4466d8182)) (q (w 0x2544343862b1672 0x25fc2648799061e 0x4f433687a509fa 0x19b60608143027e) (w 0x1c1c3678d430a2d 0xde435d88cd0742 0x2bc41ef83e907f6 0x16fc17085391bba))) (q (q (w 0x1c2467285910f7a 0x1e6418786fb1bfa 0x381c4bf84c70992 0x2400987a509fa) (w 0x1e4c0a1813d001e 0x145e12a87b90f5e 0x1b94309824513c9 0x27922dfc0c11b7e)) (q (w 0x54c490887d135a 0x18ac2df80e08e4b 0xa9415785170e4a 0x30412a823d0cda) (w 0x14c118897c847b 0x1ef435982e102f6 0x29343848ce50502 0x2400984fd1bfa))))))))) (q (q (q (q (q (q (q (q (w 0x8f43c68255001e 0xc26187888a2f 0x8f43c685170b7f 0x4f4626423d84aa) (w 0x14642df85178286 0x1b02336c255047a 0x4c3dc85a50a36 0x1c9612a800f0012)) (q (w 0x4fc09e81c70365 0x37f43d441b3839a 0x1b843188d790952 0x9144f286690cd6) (w 0x28ea0e6c5030182 0x73435980530462 0x30428b86c102a6 0x8f428c866d0e22))) (q (q (w 0x95400780090026 0x198c4f1866880a7 0x8f627b8dfc839b 0x145e16f82db1311) (w 0x1ebc3c989cd12f6 0x194389466d848a 0x4c1108235036a 0x4fc09e800f0012)) (q (w 0x37741f1879c8e9f 0x279c363866d0b36 0x140c0d982810e22 0x1ebc3c98aa90f12) (w 0x1b0439287b900a6 0x3c00482550b4a 0x16fc3c641b38026 0x1ee42d281b30566)))) (q (q (q (w 0x1ff43de41b384aa 0x1d3a2dfc2d905c2 0x95411887890a06 0x1c9611e82548cdb) (w 0x1e4c4a585391775 0x227c44c474f8f5e 0x1ef43d4c5eb0b4e 0x1c1c30486fb0e9e)) (q (w 0xbe4342868b1136 0x14c12a87930b7e 0x6cc39287090cda 0x14e00780090026) (w 0x2eb413980d705a9 0x74c09e8141038e 0x180400b41b38f1a 0x126a12ac42f08c2))) (q (q (w 0x17bc6ce82551962 0x8c40bd8a5b0f7a 0x1e840d982810d66 0x4c11e870900a6) (w 0x1ee428d800f0012 0x16b444c41b384a6 0xf5c1e8837904ab 0x2262139c5ef0936)) (q (w 0xf041e88a6f0b36 0x9d2336c42f0bde 0x4c0e382d501ba 0x74c09e80090282) (w 0x9cc3368cf88e4b 0x5ec52d87bd0bde 0x1e8414086b30462 0x4c11e870900a6))))) (q (q (q (q (w 0x9ce28d800f0012 0x14e42ce88a50abd 0x2c943d0466d8a36 0x8c466e87888e9f) (w 0x1d3c3de866d0442 0x6cc39282731c12 0x1c24029813f027a 0x3c0048013047a)) (q (w 0x1e4c609413f8f72 0x24009823d0e12 0x33f43de41b3801e 0x1e2402987a10366) (w 0x1ee409f87110f2a 0x4fe00780090026 0x4fe09f85a50f49 0x117c5ee85331739))) (q (q (w 0xb44083849e8367 0x30cc3fb81b304d6 0x2bec0e981c708be 0x14c3d0813f0be2) (w 0x5c1588c08820f 0x1e642df8245124e 0x14c3d085f1020e 0x240078711027e)) (q (w 0x14e416b41b38026 0x173c3de88910a32 0xb3423388f10b36 0x17c42df870912ae) (w 0xa043598231047a 0x1e8409f8afb0366 0x3c004801300a6 0x9fc2b784e084e7)))) (q (q (q (w 0xbc43428887128e 0x9cc06e82750546 0x1acc2df817b0462 0x41c37d81b30502) (w 0x8f4384813f15f6 0x3c00481410026 0x41e02987a1027a 0x4fe1518df71011)) (q (w 0x1c9a0d9c2e11011 0x8f602987a108be 0x8f460088030b99 0x9d406e845f18ea) (w 0x1bec09e8141038e 0x4c00780530f42 0x14c3d0813f0012 0x4c0078107101a))) (q (q (w 0x74c16a813f8012 0x5045ab41d3838e 0x146c468423d827a 0x10243608273861e) (w 0x24083880d022e 0x9fe1f1800f0026 0x9fc2288b0d06f1 0xf8c02987a111c2)) (q (w 0x1bec09f87b90572 0x24009800f002e 0x112c5328a7c84ff 0x8f413f879905a3) (w 0x4fc3dc81d30572 0x24083880d002e 0xde200bc00f0026 0x4fe0958c2318ba)))))) (q (q (q (q (q (w 0x4fa0e9c3f50b79 0x166c2178ddd07d2 0x1e8428d87370b7a 0x163438c888b00a6) (w 0x4c0048107101a 0x8d417d413f801e 0x10bc67084ca847b 0xf6c62e849d0a6a)) (q (w 0x1e9411e8713025e 0x1c8c38c868f027e 0x50c09e81c70b1a 0x1e6400b80530f42) (w 0x24083880d0b66 0xa1a09fc00f0026 0x94c4848bad0a02 0x4fc15181070b66))) (q (q (w 0x33046df8988838f 0x18cc3d7879301c2 0x163438c887d0e46 0x4c0048107101a) (w 0x146c15b82a9001e 0xa8c09e814116ae 0x3c00480130d82 0x306209ec13f038e)) (q (w 0x1e8409787b908ce 0x37dc40a871300a6 0x203402987a10f72 0x3c0048013020e) (w 0x201a09ec017027a 0x14c3d0813d08c2 0xb844ea4017802e 0x5c3ce413d8b3a)))) (q (q (q (w 0x1ee44788768802f 0x2fdc15182b30562 0x3142c687230c26 0x1c44083880d0f32) (w 0x3c0098009002e 0x372a09fc0530f42 0x1c4c05e876908c2 0x1a3c309823d17ee)) (q (w 0x14c3d0858d0e46 0x1ee41598107101a 0x1c4437d813f1c02 0x4c004800f002e) (w 0x1a3c159813c827f 0x226c38c888b0e46 0x4fc3de85870e2e 0x41c40680170e22))) (q (q (w 0x50600780130012 0x4b43b484670939 0xbd438982b107b6 0x1a3c02987a1102a) (w 0x5c38885870e46 0x4c0048107101a 0xb840a087b9001e 0x16ea004c13f0f7a)) (q (w 0xadc638400f886e 0x140c46040179b52 0x41e29085b680a7 0x181a09fc0091be9) (w 0x8642aa41418186 0x315a0e3c4eb09ce 0xb56502827f8d36 0x43a16bc4f71651))))) (q (q (q (q (w 0x13f44c542f180e2 0x138609f8b7a86f3 0x241b5837106ea 0x18f4676860486d7) (w 0xdd60158c8102aa 0x262a1b1c5ef06c5 0x14d4265452189fe 0xafc67489048a67)) (q (w 0xab62268439055a 0x262a29ac5ed0b8d 0x14fc50945a58b86 0xafc2dc45bf8efe) (w 0x373a15fc65f169e 0x1cda2e1c5750726 0x16744d88c27055a 0x226c38c888b0a36))) (q (q (w 0xab638f87070e2e 0x1a3c254820305ed 0xbde38b89470e46 0x80e25482031571) (w 0x54388c00b06d5 0x127a389c3d71466 0x16c6c847258bde 0x16f44b9896a8e4f)) (q (w 0x29223b4c2b90e9f 0x328a3c9c4f7066a 0x21b23d0c9211116 0x12fc3fb47af887a) (w 0x1ef63038da2897f 0x209c3f9c8c5106d 0x5ec254896c8fef 0xfc2608170914b)))) (q (q (q (w 0x2fec19081708983 0x34d420848d18812 0x35b2260c4c109fa 0xc841ae403f807e) (w 0x5c446884c106bb 0xd74614403f807e 0xd76118819682e3 0x1cda077c0ef0859)) (q (w 0x1cc412c84c18ad6 0x2f8437286e10c26 0x1cd42b948d18a36 0x249e1dc84189213) (w 0x24de23584590015 0x1cb24a8c4a9037d 0x25ee0f2896d83be 0x1eb24d6c3e713e9))) (q (q (w 0x5344a847ad848a 0x26e62558dfa92a3 0x13224e2c4590815 0xc8427e8c290af6) (w 0xf9c068840a939b 0xffc1c3869293ab 0x18e44998acd01fa 0x27224f1c0bf0c62)) (q (w 0xb844fac245017a 0x1e7c4ff4a3b8572 0xdcc23b4a5b887a 0x13f403d447786d2) (w 0x2dd4199800a80f7 0x12ac49381c694cb 0x1e4a537c3391792 0x37540e38369076a))))))) (q (q (q (q (q (q (w 0x29f62bd88dc8f27 0xce45378ab98f26 0x2b1620a87de94df 0x14e40bd8c1b12e1) (w 0x2d0e5ef8ace95b7 0x14fc15482b71a21 0xb841188955157e 0x2d9e29f8d1096af)) (q (w 0x26425bac6b71201 0x151c2764bad9b1e 0x14e02987ec9777 0x14c3f682830d79) (w 0x1f944088d5c80a7 0x1a144a3889b1b0a 0x14c3f782e105f2 0x26fa5e5c2310316))) (q (q (w 0x1a7434d865b172e 0x2db46f281d0937f 0xbe417a8c810f22 0x1a3c43e88d50e7e) (w 0x1bc437486ef0dda 0x74657884a91202 0x8b41138db90385 0xbd43c88b6d1bca)) (q (w 0x1a3c46a873f05f2 0x1f6437886ef0dda 0x2f761708af10fce 0x267453283e91589) (w 0x7443f184d3094e 0x1f9c3ec878d065e 0xfac09f41d18fbe 0xcc20b805917bf)))) (q (q (q (w 0xbe468b82210e9a 0x5d42eb87430d1e 0x134c26c8567094e 0x136602987ef05c2) (w 0x13442eb867312e1 0x1346170856f0ace 0xb563c88ac705a9 0x8b413fc27f13f9)) (q (w 0x226c17c8b6d1bca 0xb5436c86cd0d1e 0x19ce1708af119da 0x12a426884d90fc5) (w 0x20445ee81d10ce6 0x140c3f387d90fca 0x1efc02987ef05c2 0x29bc3f687df1796))) (q (q (w 0x14c5e587bf0a06 0x2d0a029c3f10fbe 0x1bc433c817b0196 0x140c14140cb959e) (w 0x17c457d859103a3 0x231c3f680530fc2 0x1406d40538fbe 0x19e437589a489a3)) (q (w 0x19ce225876889b3 0xf8c4708b0d03c5 0x13dc2578ab8934b 0x26965fc89a50672) (w 0x5740c081a51889 0x26943f18a4d1396 0x26966c2833909ee 0x1f9439e86eb15b5))))) (q (q (q (q (w 0x311c3a186790f7e 0x29be3f2805305c2 0x147c38d81db17c1 0x2d0e5f4830a95b7) (w 0x1f925e5c51b1695 0x2f7619783391202 0x2d8a5f4cc330fc5 0x104a09ac14f026a)) (q (w 0x233a0a7c5911702 0x22d2446c88d0ad2 0x22d2467c3c3078e 0x8cc6344b818786) (w 0x1d0c26c873c9837 0x26fc62b44d98bae 0x31366e989b0937f 0xf041e88c730fc1))) (q (q (w 0x1f842178aa098d3 0x31a66348d0318e7 0x115411a893d0e59 0x1d341c683d103c6) (w 0x31a43f68c7307b6 0xf445fc81e298d3 0x31d61e881e298e7 0x31d263bc8930825)) (q (w 0x1f841c687df05fa 0xed41d98c7698eb 0x24c01180e098ef 0x15ec1bc402380a2) (w 0x11c2049cc290642 0xe341b983b315d2 0xde417e81e286f3 0x16cc63a84870fbe)))) (q (q (q (w 0xe3463487eb00a6 0x251c44d81ca86f3 0x250c3b341cb8a72 0x3cc15c844b13b6) (w 0x1f9c4ed8df088e3 0x1c6446687230c66 0x250e01489868ecf 0x31d629b815d1021)) (q (w 0xfe2651c4190fbd 0x15b424483f71286 0x250e3c882d51772 0x78a5dccc6d06d5) (w 0x13cc2a3899d147a 0x1f7c19c815d0956 0x337605985809963 0x10fc3b34ce1885a))) (q (q (w 0x10c445a4ce58eda 0x1f7424789ff0f22 0x17144a081170ab6 0x1f642f4898505b2) (w 0x28243f0853b0fce 0x1fbc2d3872111aa 0x5743f2858518ea 0x14c3f587df0a6e)) (q (w 0x32d42e64ce98b66 0x169c4ff842f0bd2 0x32d42ad8a22996b 0x28243f085a719d2) (w 0x1f7c29b8c750fde 0x288e2d980530fd6 0xf8c08b8b0d1b11 0xf0c4a14cb58fbe)))))) (q (q (q (q (q (w 0x116c3b68a3f13fe 0x12bc3f387d9083a 0x1c6446687dd1446 0x1c8446a8717128e) (w 0x32d42c3871f0e0e 0x14c3f58cb10fca 0x1d9a4a1c42f0b66 0xdec6a389ff0786)) (q (w 0x1f74217894303c6 0x1c8446a8b9b0e9a 0x161c38f87070b4e 0x1fac3ef8b0d196a) (w 0x27423b3c5b300a6 0x1d343c681e314ca 0x169c39088d51736 0xfa42c3871f0e0e))) (q (q (w 0x14c3f587df158a 0x276c51c4ce98b66 0x33a46a38d038eda 0x23343ee8ac507be) (w 0x23545cd874d0e32 0x1c7c38385a70e42 0x14c3f58cb50b0e 0x351c4ed4ce98b66)) (q (w 0x34963a68cb50fba 0x29941a880611685 0xfe41fb830f1a4a 0x250c3b383df07d6) (w 0x1f7c3c6842f18d2 0x1d3438c88cd0fba 0x169c39088d51736 0x32d42c3871f0e0e)))) (q (q (q (w 0x1d9e2d980530fd6 0x1efc1188ad51281 0x1d34391804f00ca 0x169c39088d51736) (w 0x1fac2c3871f0e0e 0x1e5a4a1c5b300a6 0x157c1e383c312f6 0x10743df8231080a)) (q (w 0xd441ac8a650a02 0x288c257878d0fb2 0x250c2c3871f0e0e 0x16cc02987eb0fbe) (w 0x1f741fb830f1542 0x32d42c38719119a 0x250e2d980530fd6 0x15b4209832f09a5))) (q (q (w 0x286c532497b87be 0x10fc3b687670f1a 0x1c5c4a3897b1286 0x288c65887e50b0e) (w 0x16cc02987eb0fbe 0x250e6518cb50fba 0x351c2a98c2d0b99 0x1d9c4a183690a56)) (q (w 0x169c5cd874d19d2 0x1c7c383872111aa 0x14c3f58cb10b0e 0x276c1fc47678b66) (w 0x34f44bd8d45085e 0x1f442f6834d0436 0x1e343b387e11412 0x23343ee87df1446))))) (q (q (q (q (w 0x161c38b89470e32 0x1fac65887e5196a 0x13aa3b3c5b300a6 0xce425584f30432) (w 0x72a2a7c54f0aaa 0xcbc19c87e505c2 0x1fbc2c287170832 0x14c3f587df0ece)) (q (w 0x2dcc5ee47678b66 0x1d9c3f187df1946 0x250e2d980530fd6 0x157a50dc3db0529) (w 0x240e3f7851f1206 0x3cc6db877f19c9 0x1f9c3ec865f0386 0x23543c8871f0e0e))) (q (q (w 0x11bc0f14a238e42 0x17a467285471bda 0x158c2af83c30a32 0x1f743c88a230416) (w 0x235419c8b09147a 0x240c151828b0e42 0xbe416c87d10fc2 0x1c7c383868f05f6)) (q (w 0x1fbc2d3858d0e46 0x1f7c3b387e31286 0x2a862d980530fd6 0x1f941018a23118d) (w 0x1f443f089031542 0xbe417d82d90516 0x1a3c2d387df0fc6 0x1c1c38b89470e46)))) (q (q (q (w 0x250c3f7858d0e3e 0x16cc02987eb0ece 0x288e46287de9207 0xb5418a85591695) (w 0xa3435283e10606 0x339407981c3051e 0x1f9c3ec84a9158e 0x21f451187dd0fc6)) (q (w 0x235438b89470e32 0x1fac3b3858d0e42 0x89c11685b300a6 0x274c3f0428d9206) (w 0x250c3f784cf051a 0xc2a146c37b06d2 0xce409c887b063e 0x1e341ec828d0fca))) (q (q (w 0x1d3411887bf00ca 0x2b141f58903046a 0x227c0f141398fbe 0x1f7c56283e90272) (w 0x1c40808cc28273 0x339405280a9058e 0xe841e983bd0a9a 0x17a42bf83e903c6)) (q (w 0x1f742d3878d158a 0x1efc03282211446 0x1f8411a874d0462 0x250c3f787df0fa2) (w 0x340c0398a208203 0xf643f0806507be 0x14dc45787e483c7 0x106c2f4832f0672)))))))) (q (q (q (q (q (q (q (w 0x1f843c8810103c6 0x4e440482d90fa2 0x8d4118874d0f7e 0x251c46a89030442) (w 0x1c6438b8721119a 0x1f7c3b387e30b1a 0x169c2d980530fd6 0x250c3f78a230fba)) (q (w 0x4e658282d48203 0x30ba0f1c92713a1 0x127a146c4ab09ea 0xfda16ac4a306f2) (w 0x24121dec0c30606 0xd0c20b454d9352 0x1a966ef8702882f 0x22ba3b3c1010fd9))) (q (q (w 0x78425e47d18d6e 0x240e22c8a1690f7 0x10b2268c00d09a1 0xbe201ec409007a) (w 0x204053494383ba 0xa4c10d8984814f 0x1272149c5a70bca 0x29621c8c3910736)) (q (w 0xb8429c84d90ace 0x21f44458a028737 0x1a96352855e930b 0x13d45174a038a72) (w 0x1a443584a178956 0xe8c11a83cf0662 0x14e43e88bd3116e 0x26e2348c51b0b3a)))) (q (q (q (w 0x6940d484eb0696 0x244a1a5c4ab09fa 0x1ac630a80c1003e 0xe7a3e8c3d90e4d) (w 0x2f43ba41ef83de 0x22de0108316873f 0xfec1fc83830d25 0x28be2b681be9443)) (q (w 0x2602550c3ed12d1 0xae43b9498187da 0x131c0fa8274958b 0x137c1834ad582d2) (w 0x5ac1b544df8992 0xfa44db44df89be 0x2c1948e04936f 0x1f411d432982d6))) (q (q (w 0x334069836a9687 0x239e0b488e696e7 0x13425e9c33d06d5 0xf94206840908b2) (w 0x1c8c3478cc8985b 0x167430787171136 0x31a638c888b0566 0x2412651c3991315)) (q (w 0xbd42de81ff0702 0x32c65988aa705f6 0x5ac138824d06d5 0x17b41494cb584ee) (w 0xef61de83fe9987 0x166c2b3829f0bd1 0xbcc0ef85b8853f 0x11743b84cc9856e))))) (q (q (q (q (w 0x25cc5424ce588a2 0x25ce17082b905e6 0x367a674c4f51ae9 0x4b460c4d0388ba) (w 0x12fe2f884be9833 0x304a481c3e51205 0x14245f54c0b9816 0x304e19f841297d7)) (q (w 0x21da639c3d718e5 0x8bc69f48778b4e 0x349649c8dea845f 0x2ee2658c9391961) (w 0x283438c4bb998b6 0x8ae15b822a941b 0x16ee2cf841f0b75 0x12e262dccc501c1))) (q (q (w 0x16744ec4d3583b6 0x22a615e88a89a7f 0x350e27983250991 0x234e25584f311a5) (w 0x328e2558ca30821 0xd8a3e8c0730fa1 0xb8426c4d4588c2 0x31960678c649aab)) (q (w 0x15725abcb571a7d 0xf446494d5d97d6 0x119c0958999093a 0x4ac62e4d6d905a) (w 0xe0c0834d6d9ada 0xd9c21983ce820f 0x6941ab43cf86fe 0x362617e8c249aeb)))) (q (q (q (w 0x1d246cec12b18ba 0x2a8c0e88b248e93 0x1f5469b885883a3 0x13f428184f7109e) (w 0xf445748a489a6f 0x1e0a6e7c3690666 0x373c3a489f51b3a 0x20926cecd3705c2)) (q (w 0x6a42648a871812 0xdc2543c31d06b2 0x28a41ab83eb00ba 0x2a1c6128a65161a) (w 0x9143dc82fd1906 0xdc2543c2530506 0xf4451483eb11ca 0x2a1c3a48333161a))) (q (q (w 0x1ee469b85971b3a 0x744436437185c2 0xd220e8c25306e2 0xd2655180530f72) (w 0x1b9c02a82950ec5 0x15dc1188413065e 0x21cc42788591132 0xa043ea85ef1866)) (q (w 0x11e214ac053164a 0x125414a836906e6 0x31dc6c442958692 0xa521b8c5ef0936) (w 0x320c24d846503a2 0x33e214ac36d0bde 0x17bc22a8c2518ee 0x11e40e88348892b)))))) (q (q (q (q (q (w 0x86c0a74349892a 0xfa42d685e10bca 0x53e1b885ef0692 0xa5424f838d0945) (w 0x1f520a7c5ef029e 0x7443f642959216 0x7463ea82950502 0x20d214ac235133d)) (q (w 0x14646ec41d183a2 0x14e40bd82310736 0x32e29c80ca8693 0x13f44b883490ce9) (w 0x32c26c884f0ad6 0xd26170817b0a72 0xdc61a783931491 0xd2442c84271069))) (q (q (w 0x53c41a41d183a2 0x286a0a7c1d110da 0x118460841d18bde 0xe6e62e8a648693) (w 0x125607484550859 0x1b9e1f2845117b5 0x145633c868f0a29 0x1d2618e8b370989)) (q (w 0x23544a58de51b79 0x1c5c390868f1136 0x1ee6170858d0e46 0x242e00086b11a81) (w 0x286e00082310c8d 0x6436483431bc1 0x26a40ba85371436 0x1e0c0e18ae1151a)))) (q (q (q (w 0x1fb442c886103ba 0x218441a890b0f72 0x22c431981b30002 0x1c8c347899f0cf2) (w 0xd0e2c687171136 0x1dca364c0010f71 0x4457547b99612 0x16a454d8335002a)) (q (w 0x27fc21785cb0aee 0x196c1bd8abd0bee 0x5fc00c86430c92 0x2a342ec81750c8e) (w 0x121c1a181c3051e 0x252c15185d10b06 0x242c0ee87171136 0x1a3c4cf88b10002))) (q (q (w 0x1c8c31982e10cf2 0x133c36481b30b1a 0x2d3c22085b69437 0x167415485d9120a) (w 0x222c0008a1b150f 0x252c33c88b10e32 0x77417087171136 0x1634391868f133e)) (q (w 0x45434a1b8366 0x19e445887191116 0x1c5c44d894b0e46 0x2a1e0ee82e10b1a) (w 0x8d41a080590eb5 0x1c2432d837b1926 0x191c0bf80190c86 0xa3c54685d902ea))))) (q (q (q (q (w 0x2a1c1a181c31332 0x1f943bd87cd15c2 0x1c5c44d894b105a 0x22c4000890b03ba) (w 0xb8433c868f133e 0x6cc2c687230c66 0xd5a02cca1b0d92 0x26a413f428f866e)) (q (w 0x2c044ec83188683 0x2c7c3c88abd0846 0x232421e8b39174a 0x233434c87d90fce) (w 0x1a2431686871116 0x26421a1c68d11aa 0x69c66345d9846a 0x226c445871d057e))) (q (q (w 0xd9c6b986850d0e 0x113415c859d0cc2 0x301440242bf8872 0x13a2321c2a905ba) (w 0x161c3f584f71582 0x12e46ed84a70a6e 0x24ec36f87070fca 0x1cbc398866d0ca6)) (q (w 0x1c740a482b70e6a 0x2a92336c59d0a36 0x1d7c25c46578cae 0xbcc2b3859f0416) (w 0x1c8c34788050e6e 0x14941188ddb074e 0x146c38f87071922 0x1a6638c887d1116)))) (q (q (q (w 0x1f943ee8b090fbd 0x1f84639878e8e13 0x242e3ef842f087a 0x14dc02783011bc1) (w 0x1c1c1878ddb06a2 0x1c6438f86530dba 0x8c428d858d0e46 0x242c3ef8c730672)) (q (w 0xc063b384710eda 0x1c1c4ec8a631bb5 0x163438c871f1116 0x1db448583010bf2) (w 0x1f942d9870908e2 0xc062c182310ece 0x241421984a10fc1 0x333421783c10a4a))) (q (q (w 0x1c1c3b68d3f1922 0xab4613887d1116 0x190c2c387190e3e 0x1fbc2f9859d0cda) (w 0x1f643f385830602 0x8c43b3851b0b66 0x1f940c58d84855b 0x1eaa156c2ad0fd6)) (q (w 0x13dc5e74301867a 0x376c29e865e8943 0x14962d0859f16be 0x16863b3843d1191) (w 0x197448286971915 0x1c2642586dd86fa 0x5e629e817909a9 0x31241d481070cc1))))))) (q (q (q (q (q (w 0x312c0c68513034e 0x167433689011022 0x133c28d87d90fce 0x41e1188767055a) (w 0x52429d853d0e11 0x1c045f08c911bb6 0x1ba44a3887d1116 0x12320c6c2310a36)) (q (w 0x10ac55e448d8752 0x1adc08345138a36 0xab43b3851b1406 0x1b7464841078462) (w 0x222c38382a9056e 0x360438c871f0d32 0x14f429d851b0b0e 0x19b459287ea8cdb))) (q (q (w 0x4d456f87d90fce 0x146c15684a90462 0x19b63b381070fde 0x4d4352818d159d) (w 0x1f9c3ec851b0952 0x8c43b3866d055a 0x168424683308cdb 0x197432f869f0a26)) (q (w 0xadc15488af02f2 0x2354381888b1552 0x4d4352818d0e16 0x1f9c3ec851b0952) (w 0x1d9c1188ddb055a 0x31520bcc66d0fc2 0x146c21589d90882 0xf840a088de831b)))) (q (q (q (w 0x14945af8b47079e 0x1c1c5a58c911a3e 0x146c39787310dbe 0x1a8434b865f0462) (w 0x29040c643cf8cba 0xd0c17c82d9079e 0x14dc29d853d0cbe 0x2aa415482b702f2)) (q (w 0x1f643f3866d0fc2 0xab42548231026a 0x1d9c08387ef0a36 0x5e61938410820f) (w 0x6363df810717d1 0x1fba156c5ef1865 0x140c3f18aa3157e 0x14c095893d1866))) (q (q (w 0xb54096874d046a 0x29bc3f7418d831a 0x25ca16ac18d0bde 0x292c09f43278896) (w 0xcec3f18325027f 0x1941ab835917ba 0x1bac14a874d07b6 0x30e43a1873d0d1e)) (q (w 0x269440882d50a06 0x6342f787ef0b3a 0xd620c6c0530fbe 0x299216ac32500c6) (w 0xd0e20c878d05fa 0xd3c0d4838f0999 0xb521e7c31d123e 0xcec09f8d0b071e))))) (w 0x140c5268343079e 0x5ab 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,125356473065513),(4,163),(5,119860593524869),(7,14020088513048997437500),(8,119860593524871),(10,119860593524883),(11,1819630179707600959),(14,1333088032240345093),(17,10331401704357599756293),(22,7674638256168252850309),(23,6247244621162532862840330510303236),(25,70126147164344535259332741),(28,7674732831760427630725),(30,5071147160726751056049450047938694),(31,9187469457735447543973),(37,8781695141208057561256),(41,136901278269492),(44,4686017988558100111400),(59,59243748473242993550229637),(61,1121522215592526022),(71,131401304367238),(72,1044962121035686024),(73,9298280535365206507668),(80,6494042131851214160008),(83,7674638256168252833927),(89,12081062043),(90,117661972979867),(101,572013784303386665),(113,1040433780048076967),(117,1126020867819806867),(119,1126020867820241043),(120,116010960257179),(122,1950091625946628101),(128,16980017204),(131,98962824921129),(136,1071984270166999175),(137,76472675441733133644497041),(139,125908847091925),(140,12544204851622588293140),(153,136904701288617),(154,3984951637362918891525),(155,1013406683718885509),(156,59490092534025490050134255777304191042),(157,1067480668794552456),(158,14095024016102882517052),(159,14429503620),(160,222656809418773),(167,138555177050236),(170,10773132750418941878276),(171,10773348923201055662084),(172,10773389486384832880644),(174,130857387729111),(182,810742502202318980),(183,139654017458350),(184,70126147105799939059515524),(185,1067478468093321348),(188,990909029768396933),(191,1324114368627277863),(195,95668787273862),(196,32040297616812779986288679),(198,136904298627124),(201,51180957122878039484633643900955951120),(202,1121523314164293729),(204,732948758531360015135107252228),(207,140752589652113),(211,1819524075560099884),(213,8597029514596345782420),(214,70427603671345663134802062),(215,222122824515613),(216,4685968444013859700798),(217,8523817020),(223,30528992813381748808515604),(225,307041168527758110209454997532),(226,4706083583113257596556229586518148),(227,9371990951566763475142),(228,1148557009912340655),(229,1860056472005165118),(230,1391668916484743209),(232,140204444491921),(233,114852565035843692616187925),(234,1697925787183595597),(235,102266259734690),(241,118211393142929),(243,97318457376933),(245,77380587498732848208527522),(246,6383316631413488566420),(247,4787215711312213236697871265726632),(249,20669964317),(251,71635791567149200395419796),(256,1612459097813557295),(257,1612464595372122159),(258,170427658133519),(260,120960574922900),(262,128452426897000134244352014),(270,16040902799),(273,175930383654953),(276,175924880678941),(277,175930249420817),(279,22542404452369),(285,62870489056614781230874760),(286,21475328017),(287,11879645328),(288,1148557009912176828),(296,102266662445202),(298,1153061707776221390),(299,227799103071384261606796066828),(302,11363433067675876753413),(304,32038969451243321323520021),(306,572025880273805374),(313,887277854189723708),(319,7261375016956275485896099393552428),(322,16644513845),(326,1040457422433755271),(327,1044949476651892871),(329,1153061709319733410),(330,21475876881),(332,139649654980750),(334,14430150791),(335,13209017279142878306374),(341,563006585048571945),(342,140204444524769),(351,314474552821478168263240663069),(355,1139514621251829917),(360,4612231000715570683924),(361,138551150149788),(362,9187509991231605514292),(363,9187519004479382159494),(372,1148522920420991122),(374,139654017310906),(376,56825896815999337094086801),(379,1697913691145994287),(382,1794263),(384,1044962121102794887),(385,3911092595229719101444),(386,1062977070777917636),(387,887298196832829572),(388,896305396087570564),(389,950348591616016516),(390,124804368744580),(393,12544168821175965876229),(395,1459212463857246212),(396,1459221259950268420),(403,572025877857435677),(404,76473007717344430653874309),(405,8707894651364685815941),(406,1026937276964839556),(408,21878128711),(416,63477898215837859578868220640377552940),(418,8560325195776425787526),(420,123709353599109),(421,9187519006127777194121),(422,131407076245695),(430,162730472685604),(433,1148554809278431389),(435,15053020595190753755202),(437,9798992004),(439,1720444883556614203),(440,8560316192426536075462),(442,3992317970241837241139686018426957246018945061),(443,1612356293946564646),(444,121510062096436),(452,1603336998922854436),(456,123708816752781),(459,7564052382712339865754),(461,68010121102122360606294173),(462,631425893006340754539971584148),(463,117658213589013),(469,202317387915335),(472,126941269766614630185615374),(478,102762605791365006472347716),(503,69822545502228),(514,202317522141225),(515,175930383761456),(519,1139527816062607517),(523,127008023134343),(531,1892567),(533,1711436585126076507),(545,193520556679197),(568,810716660524294173),(570,1135030266232471708),(571,1135030266232430748),(573,140752589545632),(586,1126023616599310493),(592,1121523315238371524),(598,15436906723),(600,1720444884831576111),(601,102762421355449467036540948),(603,1603336999258398788),(607,1139547610023633044),(608,1711436584656011315),(609,16711590057),(616,98966516703367),(620,4686022494356817559590),(621,175926021685289),(622,572013783833624614),(623,574473397570477072627467960454),(624,8043708269820587851908),(625,69827377725500),(643,202317522141229),(648,1860056472005361705),(649,1010273924621897149609019056194),(650,15975159623998274609189),(651,477417848613208068),(654,32946955232168386186657838),(656,76171514145718918536790185),(659,14021128846212858257453),(660,13429788191944442740780),(664,138554371768524),(665,76170776262433076107640996),(666,140204712927451),(674,13503584176538181550126),(678,63473212937128245191069332404762427436),(679,1144045712361316558),(680,139654017630382),(681,131407076245678),(682,139654017433774),(688,1445715960773869616),(697,1711436585126035509),(711,1657368647431487533),(714,1531292598890307652),(716,138554371571901),(722,9298203974172413665476),(727,1148555905367113890),(733,1711436584253612092),(735,14094969866804347396144),(736,1153061709319815374),(737,1139535514053419196),(739,140754468741339),(745,13577375647635077586992),(746,20771337609745775837220521830676529156),(748,175930249289745),(753,1878069772278399068),(765,26105888772),(766,2793793),(767,26374324228),(768,563009333223620637),(769,1531292598487629853),(770,1751958533056086060),(771,27179630596),(772,27448066052),(773,117110136324243),(774,15385147558008749203476),(775,1711436586065690677),(776,68725651447861),(777,3547445),(778,153935184723973),(779,297259566712823812),(781,12416516149),(782,3350793),(783,3318029),(784,3318031),(785,3481873),(786,3547409),(787,74961075454361527884324984),(790,3449113),(791,1144052860529213664),(792,3514649),(793,3547417),(794,3416349),(795,227806659927749087301724176396),(796,3514653),(797,3547421),(799,3252517),(801,572025879401029680),(802,3252519),(803,3763433053903607095300),(804,3350823),(807,1878069769794920477),(808,3481897),(809,3547433),(810,1769972931565568044),(811,262470492258846274375257702404),(812,15790975927630359339028),(813,14499618272979467206722),(814,1819512527466643500),(815,1842030525603495980),(816,14942340130748496445506),(818,1391667813751791654),(819,1391681011582730300),(823,55528894357545),(825,563009332753801245),(828,3547447),(829,8560298169780749336712),(830,3219773),(832,3350845),(833,345766600184131144211914600390511276654724),(839,3547457),(840,38388006922709197084409932),(841,54980682227716),(842,3252549),(843,3318085),(845,3252551),(847,3318087),(851,3318109),(852,53332488470545),(853,3318111),(854,16913375373),(855,126034981261807824027689037),(856,153939748495365),(857,756685010740740136),(859,1616862093603823717),(860,6641584539998488272936),(862,140204713124024),(864,1026900988382969956),(867,954843394345042004),(868,572023680243867677),(872,2892073),(874,2891897),(875,1143994578694602878),(879,3449189),(880,3481957),(883,125909182669013),(885,3449191),(886,3481959),(889,3285357),(890,1643868844672458756),(892,1139534415078768836),(893,117657543164036),(895,311994441502579288907440308268),(898,3022969),(899,3481969),(903,1860053722890649650),(904,981897982155833478),(905,123709689569486),(906,12581165902558564524052),(909,1657394489109307440),(910,208915598884909),(914,1148554809278431392),(915,936836693155217543),(917,572013783833526319),(918,8120664112),(923,1711436586065633340),(924,87970930647182),(931,15906668685),(932,8560320698774472671368),(935,563009333223718953),(936,8560253137630484283492),(943,17614319690372888063741565640026431525),(947,12080611380),(948,563009333223563293),(952,1117012568181407864),(959,202316515500080),(963,1139528917520195732),(965,1878069770868924493),(967,123709823778973),(968,193520556744781),(969,628948804149573897389529006278),(970,68726255165481),(971,307042076661112988414421516332),(973,8389361709),(975,14021056788617746849869),(976,15385147558008749203492),(977,136904567095465),(979,1116968032187777040),(980,1148557009912381655),(982,68727597342756),(983,9372080965826292457557),(984,11843372695856515293204),(985,544991083806138388),(986,633902378285772150146837225592),(987,123314344747336099095494722),(988,1040449721892241436),(989,222655534047253),(990,11806393625021249724420),(993,562996686222655517),(1000,923325895078453383),(1005,32986691149832),(1012,1841994238900903940),(1017,17047396478),(1019,17046683732),(1021,175930249560117),(1022,140204713124030),(1024,162730472669201),(1025,2056407),(1026,1711436585125773371),(1027,990910129817165981),(1028,8120680508),(1030,1116972980930379896),(1034,8120680465),(1040,208915598762037),(1048,1000348642941862232041174974484),(1055,1148555359369543840),(1061,208915598770235),(1066,24696938537),(1071,1860040527677202491),(1073,1387137825308483604),(1075,1720444882952634415),(1079,2892057),(1080,828761848849604741),(1081,17181909223),(1082,1720444885033271358),(1083,77078355976275195363303572),(1084,4685909895568832315421),(1085,13134568224770857869357),(1086,3416421),(1087,4058770141607484588068),(1088,123709018448029),(1089,1387155418501308469),(1090,169330495422517),(1091,3383607),(1092,1333121018059104264),(1093,3416445),(1094,37782916796577930048872468),(1095,436900847075950640),(1096,1720444884832018494),(1097,140754603065555),(1098,32040076422541273222185026),(1099,138003474981012),(1100,1153061709118488782),(1101,3383679),(1102,3137917),(1103,1761487),(1104,117112082432133),(1105,117112082702469),(1106,3984960646211441074212),(1107,4612235518062315143248),(1108,1387177408264028189),(1109,136904701313193),(1110,13134536697925339521029),(1111,1612349146651205702),(1112,1396185711593791535),(1113,4685909890619889123357),(1114,38085074455495893286748226),(1115,1459212463857246217),(1116,1148557009912299708),(1117,4686035998008270356542),(1118,959381083127947397),(1119,9408979013657022922933),(1120,140204713124072),(1121,3121461),(1122,1761493),(1123,118209580269620),(1124,12080283700),(1125,968365188880334983),(1126,3416405),(1127,38085074464505842125905986),(1128,4612149944718371233828),(1129,127008962699430),(1130,3514721),(1131,1842030525804879918),(1132,53332622688273),(1133,30527664611779644701933609),(1134,15503909074),(1136,123709354033357),(1137,9445881522747860287661),(1138,1761415),(1139,9335083949869669720237),(1140,210015244730462),(1141,4612122914324513988628),(1142,1040449722765156487),(1143,4685896367176086364180),(1144,1148557008301424797),(1145,69823015305254),(1146,69822344200230),(1147,124825391359385098214801449),(1148,169330495365156),(1149,1139548159443697773),(1150,911230263721344474257608540208),(1151,210563859578960),(1152,1612358492500041798),(1153,137453652058269),(1154,262470492037476332793191841836),(1155,846777897163399315),(1156,1945623765749301301),(1158,968383332164452484),(1159,3088693),(1160,2531449),(1161,66524010545172),(1162,120960709206164),(1163,9445872513898734067869),(1164,262474420603587145679918915588),(1165,139102516387987),(1166,3121529),(1168,3416373),(1169,136904701681848),(1170,25692699239112873404039188),(1171,16040779983),(1172,9408654724793481052317),(1173,14430126215),(1174,25703202864),(1175,20737130544),(1176,3579082728199984545812),(1177,3514709),(1178,139104932864157),(1179,995412629462950021),(1180,208915598762076),(1181,3449209),(1182,98966516506685),(1183,267425577478387965482737369108),(1184,8120680496),(1185,175926021693485),(1186,175930249388061),(1187,3383655),(1188,1711437685778645052),(1189,1720444883154198590),(1190,1139531666702352538),(1191,1044961022799282285),(1192,31133566403653505653219348),(1193,1148557008301629628),(1194,4686036005155565453360),(1195,9445872513899069612189),(1196,127008022741124),(1197,85838345315539249942134796),(1198,1391681012522254396),(1199,270245117452124180),(1200,454896551270359060),(1201,1711436584656273468),(1202,117111746961556),(1203,1445688469291941908),(1204,1017935026519163058),(1205,21475328041),(1206,66527768838189),(1207,139654017433777),(1208,170432825540646),(1210,69827377766429),(1211,66526963810396),(1212,3726512548007385571366),(1213,1612406871481442387),(1214,279249567927812104),(1215,1044961022799683748),(1216,1017933924859789459),(1217,102770058275970783923052564),(1218,15385147566807593812028),(1219,32040223973969267557703684),(1220,3911007013090755969028),(1221,9298203974172413624516),(1222,1139514621721690274),(1223,3449129),(1224,175930249445405),(1225,169328817643556),(1226,131407143362720),(1227,114861087508179586625536036),(1228,139102919516317),(1229,633901773084911518938060529812),(1230,1139538264443338957),(1231,21475876912),(1232,9335097462319832735908),(1233,1139534964633067667),(1235,170428463489062),(1236,210015244632123),(1237,1121523314164293758),(1238,117111143178387),(1239,1333121018595975206),(1240,1711437685778645084),(1241,170432825565222),(1242,1531278304836354068),(1243,1139534965237276850),(1244,1121523316177797284),(1245,436900847075967036),(1246,7674638264415596716168),(1247,520010942184143745670088463496420421894210),(1248,169333179981877),(1249,1387177408264028180),(1250,986405430476644500),(1251,563016480653590596),(1252,279256165802983444),(1253,1121523316177813670),(1254,1121522215592165524),(1255,193520556802127),(1256,130855776862353),(1257,1148557008637272270),(1258,120960574726291),(1259,193520556818449),(1260,1711436586065633372),(1261,98966516178965),(1262,106394032307158056092573788),(1263,4706086072895540145821421006397460),(1264,114860497212360430753120276),(1265,129660983916861619886694429),(1266,11363649242107861958661),(1267,68725986992181),(1268,66497856833787026402869393),(1269,26642759684),(1270,140200283209885),(1271,4612140935871996657717),(1272,21476286526),(1273,1531305793096949828),(1274,34088887427101),(1275,170432825810982),(1276,1585320401323008069),(1277,1711498158918287452),(1278,1783483730447679532),(1279,66526963794000),(1280,140754603188414),(1282,14610298737421724516418),(1283,851279847053607069),(1284,140204713033953),(1285,1711436584052219964),(1286,13909408032113662918716),(1287,495455339148984400),(1288,486442092244631600),(1289,1720444885033402462),(1290,76473265944715673285705885),(1291,1139537714687090857),(1292,1148538865957093533),(1294,18791604244),(1295,102770058244436240212721684),(1296,12544236376819979419652),(1297,14295662644),(1298,1387155418031472676),(1299,71333560125763489279221905),(1300,127557309087877),(1301,18858098736),(1302,9224227824150620029085),(1303,30528439411059537521967124),(1304,810742502202318983),(1305,123709689569415),(1306,102266997989525),(1307,1400670067352027156),(1308,12544222866021097381908),(1309,69827377405981),(1310,14698602694),(1311,1585320401457291293),(1313,1531332181376016466),(1314,107602810147447198309589033),(1315,140203706245310),(1316,8560316187478465282246),(1317,1761427),(1318,16711983288),(1319,1932097572764819485),(1320,1720545490481061935),(1321,633901470742767156836615946396),(1322,139654017376430),(1323,16711999672),(1324,4058770141607283261478),(1325,114860497212376374477234253),(1326,1387141674538803220),(1327,762648444787428043440544718889),(1328,1153045214363123869),(1330,981902929958592674),(1331,572025880273731646),(1332,846777897163235461),(1333,1035944471051493460),(1334,1044962122310688903),(1336,1022420481855627428),(1337,62870636630565721706995752),(1338,14020088505352013185053),(1339,8449437547608159789189),(1340,572017632124321840),(1341,1612349146651205670),(1342,15504007383),(1343,1044962121102721159),(1344,140204510666815),(1345,1612345298226036774),(1346,1711437685778513980),(1348,1026899886588960809),(1349,116558702747783),(1350,170428396429350),(1351,70126147164342885991891080),(1352,4612140932571448442897),(1353,1720444885033402430),(1354,1130533264211607716),(1355,1153061704017739938),(1356,7563957791726800871560),(1358,210015244501051),(1359,6493974569610130817105),(1360,1017935026518900883),(1361,140204444549345),(1363,208915598639163),(1365,29059178537),(1366,9150431836806961201300),(1367,4624934140076169162931527503552660),(1368,15385147566807594008612),(1369,7674638264415596716172),(1370,117112082899092),(1371,1044948926292172936),(1372,628948804149573897388790808774),(1373,186931204554819),(1374,15053020599039849799746),(1375,572025878931275824),(1377,64079746868077093224218708),(1378,954848891298807869),(1379,13209454080476299665487),(1380,1657385142790660173),(1381,1026940575633997924),(1382,153934379589637),(1383,1612349146651205673),(1384,16644513833),(1385,140754602672239),(1386,70126147164347284642439316),(1387,24696938544),(1388,1261054080252944392),(1389,13578406989543475290157),(1390,170431214927919),(1392,118209647976595),(1393,7859209291242790887558),(1394,463904849701183496),(1395,1787984032748314628),(1396,14430150854),(1398,1612345298024800335),(1399,1531279404817883141),(1400,572010485097603134),(1401,9408961004756541432034),(1402,9408884439712303276198),(1403,544961945942654984),(1404,1612345298024710185),(1405,139104932864184),(1406,1531305792627163204),(1407,9482775003198496850098),(1408,1531277205727518788),(1409,1144034165945630846),(1410,1585336894333083733),(1411,6493907013966452818001),(1412,15503909077),(1413,130307430523052),(1414,14430126287),(1415,139102516822221),(1416,77078356169944826304176248),(1417,7674638256169058181253),(1418,202326045212752),(1419,193520556802125),(1420,24696938576),(1421,1657384042876239951),(1422,8120336392),(1423,1585335794821406800),(1424,208924121587765),(1425,1711437685778587708),(1426,140204444491960),(1427,15385147562959034818596),(1428,8560329705973257404550),(1429,1711436584052023325),(1430,140204713124078),(1431,1139542110049312935),(1432,1711543788650594349),(1433,15385147562958699274317),(1434,114861087508179586625798212),(1436,153937332477957),(1437,9194905620),(1438,544994935452770340),(1439,102762605831901251879157780),(1440,66800826099900788803485832),(1441,4219246329085584953432720050028676),(1442,153934379515921),(1444,170437120507942),(1445,1603340847884836932),(1446,77380587498732848476881044),(1448,1071984270166999255),(1449,21476384830),(1450,14094897809210108289103),(1451,7707630123940456275300864038912041),(1452,175930384293947),(1453,108312969494662),(1454,119688268305299409180672066),(1455,123324010841229073163264048),(1456,9408974522153566994622),(1457,1333121018260430853),(1458,202315508604967),(1459,21104030009140724628202379155176013868),(1460,1761351),(1461,195720251220036),(1462,1720444884026376251),(1463,140754603188287),(1464,76170591758968490734878868),(1465,99516339626118),(1466,572025879065829446),(1467,97318457409577),(1468,14906410433264178659369),(1469,119861130412236),(1470,1837537923575791694),(1471,1044961020786016365),(1472,311992930013231858695421919298),(1473,1531274456948449348),(1474,9335169515514481582200),(1475,1139540462862303419),(1476,1657384043010195473),(1477,59380138213393),(1478,1044962121573073032),(1479,1720444883556876350),(1480,9445881514501724758214),(1481,197366498344998),(1482,122408425186410819356295234),(1483,119688342092277903713206338),(1484,1576329145188327502),(1485,111234163051921928396480529),(1486,9445872497405590012092),(1487,1148557009912430780),(1488,1657393389127729200),(1489,1044942874816946247),(1490,1585335794821480533),(1491,1585320400853245969),(1492,1585335794821480477),(1493,1531339877957410836),(1494,1441244249399992349),(1495,1130504673687797908),(1496,14430126151),(1497,1044962121572991142),(1498,15385147562959034818628),(1499,9335178527112722612397),(1500,127008962322578),(1501,9408884439712907444390),(1502,118211795656837),(1503,1044949476517675141),(1504,127557107327109),(1505,9187550532977523703905),(1506,1121526065091354820),(1507,6678478045741919027240),(1508,1121527164602982497),(1509,1603350193733673028),(1510,8265136760400524206236),(1512,15235473606),(1513,127006948868228),(1514,120960709206212),(1515,10478448742390829391892),(1516,15385327720139007500380),(1519,118211661054084),(1520,1603340847884836900),(1521,572025880273862718),(1522,950360688592978068),(1523,1531276106215890964),(1525,37480722248663321169739820),(1526,125908511531156),(1527,1044961021927252132),(1528,207262103019558),(1529,15503909011),(1530,1126026915805282482),(1531,169328817643540),(1532,15503941847),(1533,120960574963845),(1534,572025877857533981),(1535,69827377668125),(1536,130307430326444),(1537,544986138151632964),(1539,1531277205324726301),(1540,382840057213919282),(1541,69827377815605),(1542,3911115110478942584836),(1543,1612349146650951721),(1544,120960574529669),(1545,127008023134415),(1546,1121523315238346888),(1547,1819630178432155689),(1548,15101296785),(1549,162730472685585),(1550,1148545463832297679),(1551,11363649242107862130708),(1552,116558701961237),(1553,123709823770784),(1555,1697926886695206991),(1556,125908377288852),(1557,1387155418031472669),(1558,986405429537308807),(1559,8560329705974398263431),(1560,89464532496592126347649062),(1561,17181909221),(1562,1044962121572974728),(1563,21475876905),(1564,210015244730478),(1565,1062977070777933988),(1566,9408979015306290364578),(1567,8523817001),(1568,140754200355045),(1569,1396172513494868009),(1570,9372022477312031572104),(1571,1720444885033345086),(1572,1711436585126060123),(1573,4686036001307274756144),(1574,572025880273846364),(1575,2150158270771006118239079124811820),(1576,197370860421158),(1577,208924121587804),(1578,33551491928950896100589612),(1579,13209336990734614282318),(1580,1153060607593439420),(1581,1842126184927215624),(1582,123708816752797),(1583,125908847075476),(1584,1333122117772058632),(1585,1319612968828518444),(1586,120960574529683),(1587,767554864691482106759353827332),(1588,1697926886896156725),(1589,125908376780947),(1590,127008962322565),(1591,262472608100405034161413668908),(1592,222108462866476),(1594,8449577158643429531700),(1596,2150175605558518084890695901233196),(1597,32040039506530179729604612),(1598,8523817008),(1599,10773132750418941878293),(1600,1603336999258267693),(1602,262460819671553603842240454660),(1603,1711436585126027349),(1604,1144038015041675390),(1606,11879260222),(1607,1139511872942481555),(1608,202317387923497),(1610,38387490427366688095043588),(1611,2150158270771006118243477641109550),(1612,1720444885033345118),(1613,1819630178432172085),(1614,981897982156013608),(1615,140200551743650),(1616,59243416400319521383055493),(1617,623993417214973532951291658388),(1618,1819512527668027438),(1619,1135006070466060309),(1620,756690507694317608),(1621,1008905279020638229),(1622,1603338098971279396),(1623,140204511453359),(1624,7708107968795103873711117114556476),(1625,9371653139807094210686),(1626,8449455563656137965702),(1627,68727597416507),(1628,783720904035377307),(1629,1153061709118300359),(1630,1387164214124494893),(1631,9371648620262064889941),(1632,991279),(1633,1148557008301686946),(1634,224855832674325),(1635,1720444884831682607),(1636,14020966716627682312237),(1637,14094753694022032130095),(1639,69827176636526),(1640,9371990951566763212966),(1641,1116978477548609557),(1642,1008892084881104917),(1643,623991905946860888497117528197),(1644,495449291633590320),(1645,1144000075715485717),(1646,1126024165750898843),(1647,9150598491985956544632),(1648,9224389971331539157172),(1649,77380587539282836839481501),(1650,9150598491986426708088),(1651,3023169),(1652,1040457422299537541),(1653,1657385143259996197),(1654,196819494387759),(1655,1013431426018943123),(1656,32040113293508673926610965),(1657,202317387915312),(1658,12544168821172140580869),(1659,1148555357826039983),(1660,140752589553821),(1661,17181909161),(1662,140204444491945),(1663,981902380739747989),(1664,1148557008704381135),(1665,140752589594829),(1666,202318663221295),(1667,93394205601241853764010037),(1668,4686035978764534849556),(1670,9150598490336890830968),(1671,314470321581096005162735452204),(1672,2535563671855448907461402672087084),(1673,193520556802065),(1674,1657385142521823249),(1675,21475344401),(1676,932341890627543176),(1677,122106193731505510311919660),(1678,9335169517714511872120),(1679,202317388062737),(1680,238049972158517),(1681,76775276074692850508800041),(1682,14611532850166615474222),(1683,139104932913377),(1684,1950091627557322772),(1685,9445881522747860230306),(1686,837764099563708551),(1687,1044961022799421573),(1688,631419546256495266526410383522),(1689,1400676115739484201),(1690,13134568224772871036973),(1692,1139540462795194525),(1693,932333093527847048),(1694,140752589652175),(1695,1711437685778587740),(1696,3911007014740493189124),(1697,1040457423171911813),(1698,1148554809278374045),(1699,1139536613564719249),(1700,1657385140105904173),(1701,123709689569413),(1702,140203236384913),(1703,307041168527758110209454940188),(1704,1121523316177625223),(1705,1121522214585303173),(1706,572024230268166182),(1707,7637731257222756966536),(1708,756690505009790997),(1709,115465624213971494951698470),(1710,7464233776522707238867563194990636),(1711,1035913683047981077),(1712,224857241894961),(1713,124809201172684),(1714,14905541226990418763829),(1715,139104932921569),(1716,9445872501804106473676),(1717,262466260059102798556430442500),(1718,1139537164662710374),(1719,1819630179841818677),(1720,127008962683044),(1721,1819630179841818684),(1722,8560226107787792687271),(1723,1819512527667970077),(1724,13135342843908778795013),(1725,175926021578769),(1726,1044958821762605192),(1727,1441321209106374676),(1729,9187519001181854236820),(1730,136904701280424),(1731,9408979015306290307234),(1733,950348591616016389),(1734,1396185707030372393),(1735,11275468849),(1736,7674566190327542120583),(1737,1076480171736342663),(1738,1040455773166313638),(1739,127008962682917),(1740,120960977641668),(1741,139102919499972),(1743,140752589652173),(1744,65894242622850078675615876),(1745,1819630178432000029),(1746,21475221545),(1747,8120664105),(1748,222122824515644),(1749,71950226139749677850309261346683961360),(1750,153935184994309),(1751,932353986396545169),(1752,981899629007347752),(1753,1144034166146474110),(1754,1819630178432040989),(1755,123323420585954960468361245),(1756,96717976684280812919078941),(1757,792313664997628419433094881326),(1759,1603340847749865477),(1760,1044961022799651021),(1761,65894242622850079749456006),(1762,544996034964144169),(1763,140202431127709),(1764,1657394489109307437),(1765,123709823361169),(1766,59153161093693426472634461220579426332),(1768,139649251532840),(1769,3121273),(1770,1121527164602958022),(1771,32038969451238373185609732),(1773,1657393389731881008),(1777,8560320692726688940196),(1778,1720444883154100286),(1779,194069977014277),(1780,9408884439714182652111),(1782,9335169523762027266236),(1783,1121527164602982598),(1784,841883855432555732500256227348),(1785,14430027955),(1788,9298113831801591341097),(1793,940898810617582739228304310309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752573 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fa1a1c063177d 0xd0c1e7c4190676 0xadc6d443438a06 0x134c29d8c550cc2) (w 0x222c4a3842b1096 0x1c3438187010d1e 0x1f9419784a91712 0xf3c0318c1506aa)) (q (w 0xf641c5874d046a 0x1f643f3837b0686 0x146c281818d0fc2 0xd0e02982d50fc6) (w 0x16b41f4837919c1 0x14c3f28b750fde 0x16dc174829e86f3 0x10f44a387310b02))) (q (q (w 0x2d2c3ee86db0dc2 0xde41ac830f0646 0xfa45ba87ef0b5a 0xce453287e5095a) (w 0x6343f0878d065e 0xb543f1851b0a06 0x18c003834300a6 0x1b8c46a8b1e853f)) (q (w 0x146c0c687e11696 0x28f4005405380a6 0x2f445e187930a8e 0xf043ee80530fca) (w 0xd541ab830f0646 0x6343f08063053e 0xd0c16a87e30a06 0xa0c5264053879e)))) (q (q (q (w 0x14c3df81070fc6 0x41e141859680a7 0xfe204803f17dd 0x3372029c0530fbd) (w 0x169c2fc418d816a 0x122c21e8766853f 0xba6658849085ab 0xf7c2b68bb109ad)) (q (w 0x2f9c01483188687 0x840158af68053 0x34fc63a87e286f3 0x2f8c44581010fda) (w 0x1f7c2c482e10e32 0x1fb451187dd087a 0x1f8402987eb0202 0x1c8446a82d486f7))) (q (q (w 0x231c02987eb0b12 0x349216ac7df0fc2 0x1a3c660851b15ce 0x162438c888b0e46) (w 0x22d40618c871706 0x296c58f83a51be2 0xdec3ec87e7087a 0x2334391863305aa)) (q (w 0x1c8446a87191116 0x1fac3f088c90b12 0x234a16ac76700a6 0xf94205437b82ea) (w 0x9561b982548717 0x10621e7c12b05a9 0x1e341e782fd0736 0x1fb216ac7df05aa))))) (q (q (q (q (w 0x14c3f5810108e2 0x1db43ef88c50fba 0x293c3ba405385aa 0xecc5bd41019052) (w 0x161a1c7c38f05ab 0x118c5bd43cf97e2 0x349c419447188a6 0x1236344893b0b0e)) (q (w 0x4d226bc2491311 0x32046e684d70a36 0x1fd44178aab0dca 0x3cc12482450ade) (w 0xb84118892d198e 0x123441a42498ad6 0x20a41248abf05e6 0x20b411884af0006))) (q (q (w 0x91402982e10196 0x123648888848493 0x26e023809b077d 0x3ac127810d1459) (w 0x2b2c0eb86c10b62 0x1e9404380850102 0x494037807300e2 0xecc026410d8252)) (q (w 0x854107809b0152 0x1e9464f81d705da 0x26c0e782988137 0x47a04dc7a5193e) (w 0x4a404d8acb01d2 0x26e038810d00e6 0x26c36080e5023d 0x10b204dc06f0252)))) (q (q (q (w 0xa6c14b80b70216 0x2b2c0eb86c107da 0x21c0428081023a 0x1cc037810d0136) (w 0x264a04dc7a500e2 0x1f4205bc6130a2a 0x73460f410b8252 0x10f41fc410d848a)) (q (w 0x73606a88a0823b 0x4320e7c0c511d5 0x27ac5cb410d818a 0xa6e472836a841f) (w 0x150c0be82010419 0x27aa102c2e7040a 0x3ac486420d8d62 0xaf4225895c81d7))) (q (q (w 0x82622e820885cf 0xbb65ad803106a1 0xf84010837d18f5 0x301c51f849101c2) (w 0x18cc21f80bf1472 0x235438c88cd0e46 0x124226bc5890e42 0x273c59f4515874a)) (q (w 0x14f66e989488a4b 0x150e21e84450ee5 0x20722d0ca650835 0xe1445b45b1818a) (w 0xdaa1c2cb3d195a 0x13c42558c2f17e6 0x131c0fa81f68b6f 0x278c34641ed83da)))))) (q (q (q (q (q (w 0x328c5e241f592d6 0x13c46b8832104da 0x158417d41f79246 0x19b615288828ac3) (w 0x88e1118ca516f1 0x2fd234cc9810029 0x1a962d686a187da 0x1dd22e3c5f10b8d)) (q (w 0x1b063e388170ce6 0x210a36ec5f11051 0x2e546b746e3829e 0x3044632836a8e13) (w 0xd54191836a8e17 0x1d9e02a87da8e9b 0x1e4a3b6ca0704e1 0x206a3c6c4f70672))) (q (q (w 0xc02947a59bf2 0xa9416e88da8f57 0x1e5441a42dd848e 0x1f4612986b88f7f) (w 0x1db605c876d1ab1 0x146c43e888b132d 0xac405e89608fb3 0x119422a800a8fb7)) (q (w 0x1f7e4f387aa8fbb 0x1f863b980d31585 0xb5c10c80451889 0x376a3f1c4ab1396) (w 0x1e7c48247e58462 0x1f9e12289c28f3f 0x1e361f88a7d0f19 0xa0a3f5c427106d)))) (q (q (q (w 0x2cd23f6c41101b2 0x1fbe28d887d1116 0x5e6005893702f1 0xd5a408c2a31b51) (w 0x60c1aa84ed1b26 0x220e385833d00ba 0x1e1c48d80d506d5 0x3422450c41701ab)) (q (w 0xabc68748b785c2 0x16ac1278bf4918f 0x232407188d29193 0x2eca464ca1707d6) (w 0x1f8a46fc9b302ea 0x13c4255804b14aa 0xb8416f86fe8097 0x25542a08b5691d7))) (q (q (w 0x242e118800105c2 0x2c008801509c1 0x2712488c46309c3 0x380c3ec491f87ca) (w 0x24b6445851b130a 0x242249bca6d14fd 0xa4a484c613088a 0xf1c3af49498bd6)) (q (w 0x14742b385650972 0x1c1c4a588e9153a 0x150429f889b10fa 0x1a14343868b0a16) (w 0x8c400082f914f2 0x11b43ba43c785c2 0x23a6342899e8ebf 0x1f146e888790ed5))))) (q (q (q (q (w 0x934350494b8f92 0x152c5bd836b0b52 0x34bc025899d1aa2 0x230409984ab1792) (w 0x17c4213882909ee 0x1f1c414800310e6 0x21cc09985f1084e 0x21417581228d43)) (q (w 0x24a450382f08247 0x33606680e50246 0x48c08780711251 0xbc60088710821f) (w 0x75c4dc82690541 0x2c45bd8ad5063a 0x17742ef86a5016a 0x1e7427b8aff0a92))) (q (q (w 0xee42fa824d0956 0x12ac69786fb05ae 0x50463840b589ee 0x1b6434782f91262) (w 0xc3c58f82310f36 0x29b449b83550782 0x12ac5e480b5067a 0x1f1c4178003087a)) (q (w 0x4cc0008487102e 0x20d427b859710e6 0x37ba05ac0530d42 0x3252134c4f70fc6) (w 0x190c09a8955056e 0x20ac253851b157e 0x13dc00082690f26 0xb843e38231105e)))) (q (q (q (w 0x2d8c6eb41358fd6 0xadc33c865312e2 0x2afc12487350c86 0x20bc000890b0a36) (w 0x92611883270eea 0x85c10a80e5024d 0x226c2eb853709d2 0x34bc1848c370d0a)) (q (w 0x92441584ab0096 0xc9c3ba8135067a 0x1fac118859d05c2 0x20a440b87c71546) (w 0x20d427b81330f3a 0x352c514404b8d42 0x14c05a804a826b 0x126414c404b884e))) (q (q (w 0x1140c2804906ae 0x8c44aa40b5867a 0x14dc3e3882b05c2 0x7dc19e80b509da) (w 0x2a8c3f581331612 0x21cc0258d27029e 0x5205ac05309ee 0x2d41b589d508a2)) (q (w 0x14c02588a311c2 0x1de415c84da816b 0x1a3c4458d3f0f96 0x61a10ac7430e76) (w 0x22627683bf0112 0x167417082151871 0x11840448537042b 0xdac03389d5085e))))))) (q (q (q (q (q (q (w 0x349c0fb814f0266 0xf441ab8aa30fd6 0x852033c33509ee 0x22629b842f08c2) (w 0x1dd414482bf0429 0x1e40fc81d7105e 0x102c136826b01ae 0x13b429b854b0112)) (q (w 0x19c1808045047e 0xe841e8833506ae 0x23844518531016a 0x7dc0a785970002) (w 0x2a8c3f580091a4e 0x4cc0258b0909ee 0x364185404580a6 0x15ec27b89371b06))) (q (q (w 0x28cc6e1406787ce 0x2a03cc3d707a2 0xc2c16b845d066a 0xf9c03c893700ce) (w 0x24022857b07ca 0x12c27b80530266 0x177c0478124808b 0x2f042fa813115e6)) (q (w 0xcd40bc800b08d2 0x21cc099830b05ae 0xf9c1f2857b09ee 0xd52033c0090806) (w 0x3682044c33d14da 0xae4271408f8016 0x19a05ac6e30eee 0x13dc2bd84010112)))) (q (q (q (w 0x10340048ae280cf 0x856004830882f3 0x182a10bc51b0ed1 0xc6c10a80150852) (w 0x228c19a833d02f2 0x109c414406780ce 0xc21387c682f3 0x92665487d4847f)) (q (w 0x7dc0018b090f8d 0x7de43981330bd6 0x4cc0fb8269047d 0x14c025804500ce) (w 0x19c584882880cf 0x1fb2033c0450096 0x364c27341f78646 0x102c208857b07ca))) (q (q (w 0xc14e87c684d3 0x4cc134826d1ae2 0x8fa001c4f70b2e 0x5e4099800300f6) (w 0xc18682d68007 0x13dc2cb81f713aa 0x27540fb8bd30266 0x165c025804500ce)) (q (w 0xe029813309ee 0x1f2022c2b90ee9 0x12e05480a303d2 0x1194677845505e1) (w 0x1ee29f81b080cf 0x1f659c87911819 0x23a099c3ad1129 0x25d43ba408f8022))))) (q (q (q (q (w 0x369432e4179906a 0x7de061869283d3 0x8b4113855b0a99 0x1e44248899f1bca) (w 0x1a1c00082e1160a 0x138211fc73b0d9e 0xac4120877508b6 0xa4c16c8c090546)) (q (w 0x2400182450ffa 0x90659685470bd6 0x27f2134c43f0a49 0x3844f58617044a) (w 0x27940f0899f054a 0x1a144428a25183e 0x19dc44389210c62 0x31412280010ce2))) (q (q (w 0x1492112c0031056 0x11fc46688d50f6e 0x267c53c86870d1a 0x191c30481fd040e) (w 0x307c4f282e112e2 0x3141228001099e 0x622103c0031056 0x3841578a510322)) (q (w 0x25c417a82a5133e 0x314267824505c2 0x19ac31886631136 0x89410389210d0e) (w 0x81e15889f48323 0x89668084711879 0x272c0d08a31030d 0xc12983b90a96)))) (q (q (q (w 0x116c23784e0830f 0xa4e51789248513 0x13dc19c88c11571 0xc1a14cc817095e) (w 0xf8c5ea8bfb082e 0x5cc69c42bf8012 0x1944418183036a 0x13e42368c110e16)) (q (w 0x8c411a87c70eaa 0x23d41518221057e 0x9142f587eb11e6 0x246c257800304a6) (w 0x27220b9c87308da 0x84c0e242bf854a 0xcf41ab84ed02de 0x3044141836b00ba))) (q (q (w 0x5cc0ba84f714ae 0x11b448d800304a6 0xa6425788730bd6 0x115c23484e082df) (w 0x716170820682e7 0x81c3dc42998eea 0x17ac3f5829905c2 0x5be001816f10e6)) (q (w 0x248c1418ce912b1 0x21cc2f886dd1072 0xa66004800304a6 0xb5e17082070005) (w 0xf8c16b88a10ef1 0x21cc2f587eb1056 0x366c61a8b7a85af 0xc844ce834b030e)))))) (q (q (q (q (q (w 0x248c27884ab1ae2 0x248c5e48283142e 0xc129829905ae 0x23042a78816830f) (w 0x13c46b388191792 0xa660b781871036 0xcfc1da8d751395 0x20641418bc90532)) (q (w 0x206c27889231ace 0x94c0b78187102e 0x23241b5416f8006 0x71c0ca896f0066) (w 0x13c44608bc9124e 0x94c141828d0956 0x3342019c9230006 0x133c0ba818903f6))) (q (q (w 0x24843188192830f 0x23d43388677046a 0x30241528187134e 0xcc41782e107de) (w 0x23043f582830316 0x425584f11246 0xc0628253048a 0x6440b7403382de)) (q (w 0x1fac0018033105e 0x1e320c3c16f0482 0x21cc2f581870066 0x23043c6403382de) (w 0x21cc0b786dd09ee 0x31b42db416f8066 0x165c36e828302de 0x94c01984f710e6)))) (q (q (q (w 0x4a433d40338006 0x11d454781ed1356 0x2bc127842d1a62 0xc8435283ed031a) (w 0x109c019852109c2 0x2bcc2ee8c1d0ba2 0xd2c5dc84f70956 0xc1298c410506)) (q (w 0x2f120b7c0091246 0xd2c0b7831d0276 0x13dc00182530506 0x310401985f51246) (w 0x61e127869882df 0x1dda0c6c1790169 0x26408f41919476 0x247c16981f9013a))) (q (q (w 0xd5c33d80b3015e 0x6940d180e315fe 0x13ac0e38b290342 0xcc00182531baa) (w 0x3443984f70b2e 0x199c454409987da 0x20ac3ba893d0a36 0x10bc04ec253106a)) (q (w 0x2bc216891f01c7 0x2bcc2ee8aff0166 0xc12282530bea 0x247a08fc3ed0066) (w 0xce408f4193819e 0xcc19685310132 0x1c43984f702de 0x2a82003c015030e))))) (q (q (q (q (w 0x165c204840d146a 0x205a04cc3ed09ee 0xcc41a811f93ce 0x69461a41958006) (w 0x20a20d0c4f71b2a 0xa0c0d08195832a 0x2640d0c00304a6 0x165c00a8187000e)) (q (w 0x25a45fd400789ee 0x2fe40ca409987ca 0x5bc0d0832d0016 0x4820c3c4f70b2e) (w 0x13941ee81b5013e 0x2f0c05a87ea813f 0x10bc01d809f15e6 0x2cc1288297039a))) (q (q (w 0xd641f28409081a 0x18c00583230132 0x1c019833d042a 0x165c00182530506) (w 0x1d32005c18709ee 0x2c2758183034a 0x94c0038283030e 0x1e27b85970006)) (q (w 0x21cc0038c1d0be9 0x20a2003c4f70066 0x23740ca400b823e 0x266003857b0077) (w 0x240c06d80e30815 0x914129800d000a 0x15ec2ba80330006 0x358c0b7809914fa)))) (q (q (q (w 0x91404e409f800e 0xc1a04ec0330006 0x102c5fd842d015a 0x371c04e842f0812) (w 0x11640c640b58fd6 0x642071c033085e 0x2fec183819302f2 0xcc00180e30812)) (q (w 0x15d46b1809f016a 0x26453e857b0286 0x2a4204fc16f000e 0xc41587550566) (w 0x69404885e905b2 0xa0c2fa854709da 0xc129870b085e 0x13dc2cb85750066))) (q (q (w 0xcd40b78a7d10e6 0x2d60038099013e 0xa0c2fa81831775 0xcc0018253016a) (w 0xcd427b859710e6 0x4c439c40b5813e 0x6941ab8091076e 0xa0c2fa854709da)) (q (w 0xcd443984f70b2e 0x2fec1b98b7101b6 0x27c01980b508ee 0x94c04c80070af6) (w 0x1c53e88350006 0x29f46ca40078066 0x165c41a8c15034a 0x3614019800709ee)))))))) (q (q (q (q (q (q (q (w 0x128204cc00304a6 0x27e18d8bd5071a 0x2d66ca81a51829 0x2bc0bc8aff0fd5) (w 0x8541f38ab5019e 0xcc0d2806309d6 0xc6c0448bc310e6 0x1c45580b5032a)) (q (w 0x146c2b0408989ee 0xf643aa82b3046a 0xc6c04483590782 0x2f0c29b80b5032a) (w 0x26400384f70006 0x11ac04e40899156 0x27c04cc409085e 0xec003816f0636))) (q (q (w 0x224415403b8af6 0x5bc455803b016a 0x22aa01dc829000e 0xee003803b016a) (w 0xc6c04c408994fa 0xec2bd8089032a 0x41a003c00702de 0x13dc003800304a6)) (q (w 0xb8455187ea800f 0x74468487ea8077 0x1a1c11e87550076 0x205c06288851242) (w 0x53c27b80030566 0x1552019c033000e 0xdcc37384ed0d06 0x220c19e818300ba)))) (q (q (q (w 0x1dd423083490e16 0x1fac170820704a6 0xc00384f71546 0x94c0198a570506) (w 0x344a001c4270006 0x22da003cb4510de 0x341c44240338566 0xee170859d0566)) (q (w 0x16e4044c8c317ed 0x27665d88988133 0x17bc392847b00cd 0x274c4938a08813f) (w 0xda41da8a52815f 0x2d612a88990bc2 0x2c8a071c28100a5 0x130c0294107913a))) (q (q (w 0x26140e9825a823f 0x22ba098c9211116 0x111c6888c550756 0x146c2de884b190e) (w 0x50c69087348287 0x19c4374870315ba 0x146c12280010262 0x216c468815110ca)) (q (w 0x31520b7c2b30006 0x5e62af856506fe 0x157c34f81db034d 0x1c1c62b8c4717c2) (w 0x1cc4576889b0dbe 0x34fc45387290e5e 0x146c29c86b70952 0x12a44f741878b3a))))) (q (q (q (q (w 0x6462288d98831b 0x53c159892f1109 0x209c26185c700a6 0x32243b282350322) (w 0x33f4281835907b6 0x32241a38a3c8323 0x17c40b7814e8327 0xc741c988510936)) (q (w 0x130c02982fd1606 0x64c1ab83330326 0x33f441b88270a06 0x5be67e87f30322) (w 0x17436b8a4b106d 0x5be67e816f00c6 0x4c20c8c46118c9 0x4c628d888b0982))) (q (q (w 0x359c0a7803b02dd 0x53a0c9c11f0a06 0x130c0298d671816 0x140c0018193103a) (w 0xb844e4419382de 0x302c4164195848a 0x5bc00184c300a6 0x13820b7c193118a)) (q (w 0x171c68181a19a7a 0x5bc37185f108be 0xa3a0b7c4870326 0x2d2a0c9c4e11466) (w 0x31bc0d841a3861e 0x69617085390e56 0x1c1c6f28ac9137d 0x198c33489471136)))) (q (q (q (w 0x315a0e6c4a90a72 0x14e437887431bca 0x138453281e283a7 0x7b60bd835c83c7) (w 0x8563e48aa30fad 0x16a422b803d0815 0x9061b68d68807b 0x6fa127c00304a9)) (q (w 0xb20dfc31502a6 0xfac18585510426 0x299458689d1010e 0xb66d88789193a) (w 0x29ca120c4570481 0x15dc20642518782 0x10fc4fc8df08503 0x1f3c3b58d59180e))) (q (q (w 0x15b42598a248507 0x233439186130ade 0x12e2146c0c50e32 0x37c2147c51f19d6) (w 0xf343f44297818a 0x9245fe4299957a 0x1f4a169c5b30ed6 0x35c02942d78b12)) (q (w 0x14e400187cc81af 0x29ca178c7d70be6 0x8841248db115c2 0x345c17c82f50e96) (w 0xc0416f89888603 0x379c347888b154e 0x1f0424886d90d9e 0x1e6c35c836d0f9e)))))) (q (q (q (q (q (w 0xc063ea87c5087a 0x18402081670475 0x4a403986b3063e 0x185a020cae1178e) (w 0x18ec4ad80e10036 0x282c30141678c66 0x59c35f8735060f 0x1f043b582491ab2)) (q (w 0x1020b3c7d5087a 0xf343a5816711ca 0x10f435c83010782 0x1f1c46287c50faa) (w 0x49c07f81248083 0xbf4532841881ff 0x32ba020c0410f12 0x14a0b3cb0d0aee))) (q (q (w 0x313c12d424d849a 0xbd417d81ff1afe 0x10602087c68603 0xc262a084b10ac5) (w 0x1c8c34785d305f1 0x35fa186c71f0e0e 0x6c303431d817a 0x18ec6d480e101fa)) (q (w 0x2782191c68f0c66 0xc8a19fc6bf0e6a 0xb2402943238572 0x56e0ad80528593) (w 0x14a137c26f00a5 0x9c4029434790e2 0x9d613a805284e3 0x36a13bc27700a5)))) (q (q (q (w 0x34c02940db84a6 0x346068805281a7 0x14a135c26b00a5 0x9b402940d981b2) (w 0x5860b0805284db 0x14a131c26300a5 0x92c029426784ce 0xb0e16180528497)) (q (w 0x14a162c2c500a5 0x5a4029416382c6 0x5ae0b5805282d3 0x14a0b6c25302d9) (w 0xb2c02942cd859a 0xd2e48b80528597 0x2ca1aeca0700a5 0x29a402940b384a6))) (q (q (w 0xdfe4c6805286db 0x14a1c9ca7100a5 0x2c4402943ab95c2 0xf5e5568052876f) (w 0x14a1eec8a300a5 0x2cbc02943ed969a 0x100e4ab80528803 0x14a20bcaaf00a5)) (q (w 0x29dc0294429900e 0x115e5de8052885b 0x32aa234cae300a5 0x22fc029447784a6) (w 0x128612989da8933 0x14a259c92900a5 0xe7402944b9920e 0x103e2078052873b))))) (q (q (q (q (w 0x14a260cd2b00a5 0x1ed402944c3991e 0x1396697805289b7 0x14a0d5c1ab00a5) (w 0x2754029432b8656 0x13a64d6805289cf 0x14a278c253194d 0xca402944df89be)) (q (w 0x7be12981ee8653 0x14a27bc2531859 0x94c26844f996e6 0x148665a805289a3) (w 0x14a298c8e700a5 0x94c01f454b975e 0x15365f28052807f 0x14a2a8c7e100a5))) (q (q (w 0x94c0b845618eda 0x336066805282e3 0x287a029c10f00a5 0x2072087c021003e) (w 0x350a129c8230006 0x4cc43a45b78956 0x16fa099c59d0bae 0x1c7c38387171136)) (q (w 0x116423584e08b73 0x16fe6c6898888b3 0x9722e9c8f70c95 0xb942df425d8182) (w 0xb960a58147134e 0x23d22dfc6071061 0x1e422eec17d044e 0x11fc5ca87b71bce)))) (q (q (q (w 0xa9446b8607034a 0x31460483ef194a 0x1a3c38445df95e2 0xa2c2588c968beb) (w 0x14f4613855f1892 0x1c7c38387191116 0x1c5c44d8a1317c6 0x180e2ce858703aa)) (q (w 0x24603284fb0121 0xa7e2f4829f0bcd 0x182e0bd8b93159d 0x7c413a8243105a) (w 0x2cb416c8b9f0a6e 0x7242f28a9706fe 0x243e3882b0c36 0x2bec0b785ef0006))) (q (q (w 0x53c057814f0b4e 0x72600185ef1866 0x28242a38d1d1985 0x21a40048833015e) (w 0x22f440641c98392 0x8cc572464b80b6 0xd44027864b0ec2 0x17842f283b905b2)) (q (w 0x31ac03c857709c2 0x13cc42b86e70012 0x15ec4c585010fa6 0x16cc04983211852) (w 0x1d82119c2090392 0x5a4195804f1686 0x5143d0819d1002 0x1a1c34484cb131e))))))) (q (q (q (q (q (q (w 0xae4118896b0a32 0x1f4c11984970ed2 0x1e43c0898b0a02 0x24c21784610af6) (w 0xc8462f8c2918d6 0x7242d980090dce 0x15341ee419d8412 0xd6405e8505035a)) (q (w 0xe401b80fd066a 0x28c0258069117a 0x12e4b587d2806f 0xeec42b81a306a1) (w 0x1e0442680370122 0xdc2ec8760806f 0x1a3c31d86df0096 0x33942de87350e5e))) (q (q (w 0x146c104849d085e 0xde3c082b9109a 0xae449686870bb1 0x4b4034c7610f02) (w 0x7240ce884d006e 0x12c4968686806f 0x2134034884d00ca 0x1dc2034c7810572)) (q (w 0xdc1e88ce50716 0x7240ce820900d2 0x24b4343823c806f 0x1a62308dcb0ec2) (w 0x14dc2a3887f10ad 0x13bc0d585048123 0xefc02180490326 0x9d419b81450122)))) (q (q (q (w 0x15fc2bd80790022 0x139c205870b123e 0x8d403482a30566 0xdc2308dcb0ec2) (w 0x213428d82090012 0x1d2a008c1c9033a 0x180201bc759042e 0x2b92021c51b1b1e)) (q (w 0x10c3e588471512 0x1dec6c78ae48087 0xd4402780430ed6 0x224c2f283b905b2) (w 0x5bc001840d0502 0x34f4230842f07a2 0x17bc104824f09c2 0x1de42ec87588087))) (q (q (w 0x194443e868b1796 0x1260bd819b0c9a 0x1a642382170ef5 0x12201bc0370e89) (w 0x126034823100aa 0x1fbc6c786871321 0xdc02487cb0ed6 0xc0e88043061e)) (q (w 0x34f4230842f02de 0x8242f7824f09c2 0x10e3d8896a806f 0x7240ce80370021) (w 0xde1e887128023 0x5bc415851b0d81 0x2d2024c1c90022 0x16cc02480699006))))) (q (q (q (q (w 0x72400885ef0006 0x124095809e8093 0x19cc09587808093 0x1bfa03cc51b0fa6) (w 0x22243f28c91074e 0x222c4c787071096 0x146c34386890d16 0x24413e82f88123)) (q (w 0x8c442e817b02ee 0x1982048c84d0fa6 0x1f9464883cb074e 0x1a2c3868c87002e) (w 0x193432886531116 0x154048819b12fa 0x213428d880b10ba 0x2f6200bc7d30462))) (q (q (w 0x15620b8277085e 0x40c051862d1439 0x48c042868907ea 0xd74025874f130a) (w 0x1e043ca80550546 0x213428d87d30ce6 0xa8c0a28276816b 0x1a1c326804b032e)) (q (w 0x1e5405a87d30462 0x1f6205ac84d0fa6 0x15628d80550546 0xaa415b83a711d5) (w 0x12c17c87e51922 0x63c02a86870e06 0xf6c05a817b0122 0xa1c03c80170ec2)))) (q (q (q (w 0x1e54118885d0ba2 0x146c3e986730f02 0x440248823109a 0x241200bc0090392) (w 0x222c6438d111666 0x27a4259404b8a36 0x230c0a1405586ba 0x23440a8856b04b6)) (q (w 0xacc09887030dd2 0x146c17d82270132 0xacc0988687018a 0x92c161827480f3) (w 0x2661d5829a8123 0xd1c192857d0a65 0x26462e842d02d6 0x343425240b58256))) (q (q (w 0x40e23d8cdf14c2 0x11a426f857b1851 0x13a41a78359008e 0x14c091835c808f) (w 0x148c631815880a7 0x54446841238a36 0xf8c58641318576 0x5461f188e08287)) (q (w 0x54444f82fd0029 0xf8c5fd836a802b 0x313200ac01511ca 0x215c42d88470a36) (w 0x227c270415190b2 0x5600a845d08a2 0x566229846314c9 0x34d20bbcac505e9)))))) (q (q (q (q (q (w 0xac642418f83be 0x222c55887ef1656 0xe465041978a36 0x21c1ea816100be) (w 0x23b403386c70aa2 0xeac40a87531832 0x1a3c0bb80f30256 0x1643918c691032)) (q (w 0xb8440b881f0b0e 0x2f8a01cc81d0316 0x306202fc15d0a6e 0x313440c8177885e) (w 0x205428d87ab0ea6 0x16cc01c87c50f4a 0x207402f881b05c2 0x2f8a01cc2e1102e))) (q (q (w 0xb8401c84cf14d6 0x17e2a7815c8073 0x66e49088cd1305 0x13820cec6810ded) (w 0x10241d9857b133a 0xc8427b835906aa 0x20ac0e689e48347 0x11b437d88370346)) (q (w 0x20d43ba891b1182 0xbbc15982b10182 0x20b400c87f5105e 0x9140b788290006) (w 0x20d20d1c503102e 0xac43ba891b0566 0x640d1805d0df6 0x32f441541a3902e)))) (q (q (q (w 0x3040a28989139a 0x26a40ca82590172 0x5f43fa882f0a72 0xc416824511e6) (w 0x1a1c49086851136 0x20d20d5c2e105ea 0x6b615982b10ebe 0x7263e3814512bd)) (q (w 0x13342e280431069 0x6b4217832109fa 0x1f1c05c81c9102e 0xc8401f81ad0b22) (w 0xd120e4c81709fa 0x5c44e680050062 0xc8427e80030392 0xe640494171902e))) (q (q (w 0x15ec2c884c50b8a 0xc8427e8c290822 0x1143a741c9902e 0x102421785c5106a) (w 0x13342bd85910a32 0x35c526826d12fe 0x205c19084fd0392 0x6b404485728393)) (q (w 0x102421785c5106a 0x13342bd85910a32 0x205c19084fd12fe 0x13dc1c682d48113) (w 0x6a41a2835906aa 0x5c60b885970006 0x2e404488170642 0xd541c784c4835b))))) (q (q (q (q (w 0x10240d4857b06b2 0x2240d6803f1b32 0x205c19085970172 0x27340b88410807f) (w 0xfe40b8321007e 0xfc07181c90f8d 0xb84065403f8b2e 0x32e5aa89048113)) (q (w 0x26cc16c8a01106d 0x30ac33188871886 0x20b40bd85f1048a 0x41c62341718006) (w 0x15ac6288376820f 0x13643768376835b 0xb844d985390cea 0x7360bd8d548393))) (q (q (w 0x32b20c6c30f0319 0x117c41442178dc2 0xf9c1f2808e8467 0x33e0678c6a811f) (w 0x21a4021c2b30085 0xa06462883284b3 0x2fb422b80d106d5 0x20cc15dc8e50537)) (q (w 0xb561e984e08587 0x1272195c06106d5 0x5a413a4335806e 0xe2e46287c6869f) (w 0x10cc0ef8b590195 0x183c665872d0882 0x1a3c2ce82b3150a 0x235438b889b0e46)))) (q (q (q (w 0x1d2a065c5890e42 0x104a0efc3bf010e 0x2c3449584e1007a 0x95401b403d961e) (w 0x126a1c6c0030936 0x89c68d438f806e 0x35cc15a82a71aee 0x1b3424783c30cc2)) (q (w 0x30643a543998d0a 0x1f243a1868f047a 0x1cec4458a85087a 0xece1c587c51932) (w 0x92414a8dcb0e95 0x16cc02083b30f92 0xece64c87430d1e 0x226c1dccdd10bb5))) (q (q (w 0x14e42e885870e2e 0x174429c83b88777 0x314152825a8773 0xa9452e43d18ade) (w 0x157c0f282f287ab 0xeac12842f3845a 0xe640d283d10ed6 0x6c43c8813904f6)) (q (w 0x14e43e087cf160a 0x184c1c587c50f8e 0x1a3c14a874b09ba 0x9462f88c32834b) (w 0xecc3ea83bb0fa6 0xbe411081a484f7 0x3744179827b0f92 0x1a3c375870711aa))))))))) (q (q (q (q (q (q (q (q (w 0x1cf439f87411136 0x14e42e883b90e86 0x33046dd84c2834b 0x160c3e087cf050e) (w 0x184094823a84f7 0x9ec359423b80de 0x16841ef83fa84f7 0x28f458e80570042)) (q (w 0x1f043c4833b198a 0xbce30e838b0f8a 0xa8c16680c50601 0x9ec296823a8603) (w 0x351c17983011bda 0xf041e187d5157a 0x123c5d2874b0862 0x1f1c4eb87910916))) (q (q (w 0x233446a8a3f0ed6 0x1c64390868f0c26 0x1f3c2c185890e46 0x121c1c587c50f82) (w 0x1f4c4a480408477 0x6943eb87890476 0x9ee3c48cc28477 0x1dac1248d5905a1)) (q (w 0xbce3ea838b0f8a 0x367c12a8d3d1939 0x4bc24e4399899e 0x1a3c179823d0e96) (w 0x17bc3e985870e46 0x1d2c1ed827b0732 0x161c391868f047a 0xece1cc85ef0fa6)))) (q (q (q (w 0xecc15982870169 0x17bc3e987d505e6 0x6943eb827b0732 0x2d63e3823b0f92) (w 0x6962d683e90929 0x1f4a11dc2e310cd 0x1f1421e800312ee 0x76c4c9427b8716)) (q (w 0xfa4076894c8733 0x30742968c9d03ae 0x267400185f71bda 0x1e241638ce30956) (w 0x1f1c469815d0432 0x1dac05a87cd09e6 0xe2c3e287c9147e 0xdc49b8b2881db))) (q (q (w 0xce427984ab17f2 0x1f5436a80ec8767 0x1f2400187d304f6 0x2d43e687c70766) (w 0x17dc6718282816b 0x1c8c31987c90f12 0x1c8446a8719119a 0xe2c3e287d30b12)) (q (w 0x267464e83a11bd2 0x86427980030956 0x2fe41d988d302ba 0x23342b0811c81db) (w 0x106c38c857f07be 0x10f43e882870b12 0x8643e480ed0faa 0x57446983390766))))) (q (q (q (q (w 0x1f1400187d30f12 0xb6414f40ed8716 0x47600184871a2e 0x9ee2e88dd10395) (w 0x166c2f88b530b95 0x14e462385d70faa 0x1c0444d870d0d1e 0xdda1e8c5d11ba2)) (q (w 0x251c29c830916ca 0x1c7c38387171136 0xf7611385628613 0x311a1f2c9431011) (w 0x1c5c44d85d11ba2 0x3b41f3c7cd0b0e 0x104c197827a881b 0xcc213dc5cd0aee))) (q (q (w 0xe9432a81cb0d3a 0x15746828dc905de 0x26a413d85190e36 0x1c1c38b889b0f9e) (w 0x14e415185870e3e 0x159c34e8c5684f7 0x105e5b685d70caa 0x7f625881fd06ed)) (q (w 0x3b43e6827b0169 0x105a13dc40d0faa 0x251c2e887cf1ba2 0x14e42c387171136) (w 0x1f2460c8d8e86ef 0x1c1c1bb847f0efe 0x37221bbc5870e3e 0x161c38f870712da)))) (q (q (q (w 0x108c17185d6882f 0xe9438d83810f2e 0x105c1bb830903fa 0x226c4a387c10a72) (w 0x161c38f87070e2e 0x1f3405a84af04f6 0x105205ac40d01da 0xc46f141fd8af6)) (q (w 0x9ee19284fd1aa6 0x132453280310275 0xc2c19284c504f6 0x10541f583e911ca) (w 0x2d43e984fd03fa 0x10410a40318f12 0x1f5c3c4894909fa 0x158c54082f8816b))) (q (q (w 0x4ee1e08db11b1e 0x7be29581ef0651 0x7bc2fc888105e5 0x15ec1998a651132) (w 0x1c7c383813b064a 0x1e242c387230d1e 0x15dc1f480b50fa6 0x106407680310fae)) (q (w 0xc4472830a8063 0xc620a878907d6 0x22d46f881f71705 0xe2c3e287c10f9e) (w 0xc601887c6816b 0x652076c323067d 0x234026413b8562 0x10541878304809b)))))) (q (q (q (q (q (w 0x171411f88cd180e 0x135c3e984fd0b22 0x1dac21787c10f9e 0xc423a87c70f8a) (w 0x261a046c38b090e 0xfdc1fc837d0186 0xffc1be8df083df 0xef41e4874a83ef)) (q (w 0xeac4cf822114e6 0x7bc0fb80c507e6 0x122c3e383c108fe 0x233446a8491160a) (w 0x1c64390868f0c66 0x12bc3e785890e46 0xe2c3e28031085e 0x4a401641ef811a))) (q (q (w 0x10bc354874b11ca 0x234237845b0ba2 0xc02087c70062 0x17446e881ef0fa6) (w 0xd6c6628b7c805b 0x18cc25787c1016a 0x122c38c88cd0e46 0x1c8446a8031085e)) (q (w 0xe940fb838b0f8a 0xc421787cf0916 0x23343918633005a 0x162439088d50e32) (w 0x10bc248838b0f8a 0x162439088d50062 0x2d64f98274811b 0x1f4c02085eb1865)))) (q (q (q (w 0xb601687d7011a 0x1f243e383b307cd 0x16c185408d805a 0x2c3409a835707d6) (w 0x92422a80670736 0x222c14a8a850e96 0x30e43a1873b0d1e 0x13f46198493092e)) (q (w 0x167429c808d0fa6 0xc421787890b66 0x1f243e383b30f9a 0x227c64e4067805a) (w 0x2363ea846308a6 0x1f243e3803100ce 0xab41434067805a 0xb43e480670fae))) (q (q (w 0x1dac124830680cf 0x4d62d9838b0f8a 0xc423284551939 0x2320f7c02d0f92) (w 0x2334018842f026a 0x1f1c2c487191116 0x7ba016c02d0f92 0x29343e9802d113e)) (q (w 0x34fa016c7c700ce 0x5a018c7d5087a 0x14142c1809f0212 0x1154532842706e2) (w 0xb41c5878908ca 0x1c143e940678f1e 0x1f542f7851b0aca 0x363c5fc853504aa))))) (q (q (q (q (w 0x19c1e083db006e 0x1472033c02d0f96 0x158c3bf820b0516 0x1a3c17c872d0aca) (w 0x123c38f87070e46 0x2362c6872111aa 0x2346c789991b61 0x27fc21e84310faa)) (q (w 0x1f2401687cb0f82 0xf041c587c500ce 0x2cb41da834c826b 0x7be00180410ffa) (w 0x1f240f781350fa5 0x1ea4020413580ce 0x7be03387c90006 0xe2c21385051491))) (q (q (w 0x82e1998369005a 0x51462b855717c1 0x2e466283d70d46 0x1f3c4ff8df1052e) (w 0x1c6443e88cd0f82 0x12a439088d50f22 0x1c8c3198717128e 0x1f4c1c587c50b1a)) (q (w 0x70a10ac02d0f96 0x36a41ef83e510be 0xcc454185a104fa 0x1984662869d1062) (w 0x85421887b70cb6 0x1e243e784a90406 0x1a3c01687cb0f82 0x1c5c4a387230c26)))) (q (q (q (w 0x163439088d50f22 0x16cc1c587c50fa6 0x8561d0837306d2 0x1f342a3811d03bd) (w 0x1a3c09a80f3042a 0x7bc3e9858d0e46 0x47619980670f92 0xb341808431052d)) (q (w 0x1f043e783a1023a 0x1c8c30986330d1e 0x23543c88719119a 0x7bc3e9858d0e42) (w 0x19c3e4838b0f8a 0xa8c24682cc823b 0x23411a8616826b 0x2c7429284310532))) (q (q (w 0x1f3c062828d1af2 0x18cc01687cb0f82 0x1c6443e88cd0e46 0x1f142c6872111aa) (w 0xeb432d408d8716 0xa6430c848f0aba 0x14946df843100ae 0x1c6443e88cd163a)) (q (w 0x23543c8871f0e0e 0xe7202bc58d0e42 0x146402b80b90252 0x4d45cd85cd0e96) (w 0x1f3c2d3811d0512 0x1c8446a87cb0f82 0x1f142c6871f0e0e 0x1f4c016808d0716))))))) (q (q (q (q (q (q (w 0x47603387c903de 0x2c7c5d2842b1701 0x1e4438c888b0a36 0x4d62c6872111aa) (w 0x1f4c09a811d0fa9 0x174403387c903de 0xb43e587c10f9e 0x36ba033c38b0f8a)) (q (w 0x11bc14481e714ca 0xb344cd8a7307ae 0x3146d881290756 0x347c02b874b0172) (w 0x17dc01687cb0f12 0x1c7c38384870b06 0x1f1403389990b12 0x15e3e787c10716))) (q (q (w 0x173c144821500b1 0x160c2fb80f3059a 0x1f3c03387d7090e 0xc404680570a32) (w 0x1f142c487191116 0x1f5c01687cb0716 0x26a4160403180ce 0x1cfc3408d73051e)) (q (w 0x2af45ca868f0e02 0x1bc44a386ed018a 0x4e429284910916 0x12a429c8b050f22) (w 0x241202bc87d119a 0x11f423f8ac9051e 0xee438382031352 0x1b4c34789471136)))) (q (q (q (w 0x1f043e786d90d9a 0x14e401687cb0952 0x12241ee8904811b 0x31e4247411d88fe) (w 0xa3c4d4811d0476 0x251c37687010e7e 0x2c143c8813900ae 0x1f043e7887d011a)) (q (w 0x1f2c254838b0f8a 0x4e202bc539005a 0x14e402b86cf0dd2 0x1043e685b30952) (w 0x1f3c01887d30006 0x3cc01687cb0f82 0xe2c3e280670fae 0x119c69f87d48063))) (q (q (w 0x15e01687cb085e 0xc29f86030fa5 0x1a4468d87cd0cc2 0x1f2c28d87c10f9e) (w 0xf440bc408d805a 0x4763e080030f9a 0x1f4c2c485b91129 0x372c6c7808d023a)) (q (w 0x1c74643884b088e 0x1f143e087cf1a7e 0x146c01887c90716 0x1f5c2ce802d0f96) (w 0xbc461c408d80ce 0x1ca444d812b093e 0x167401887c9011a 0x23603387d70faa))))) (q (q (q (q (w 0x1f3449d800305ad 0x10bc02b81870e5e 0x1f2c3e787d5011a 0x1f2403387d7005a) (w 0x1f2449a80578062 0xf04186408d8062 0x4ac6e5849d1b1e 0x1f345fc8334823b)) (q (w 0x226c095811d0772 0x2343e985890e2e 0xc43e4805708ce 0x21ea018c0670fae) (w 0x4241c6405783ca 0x19e024809f0bde 0x1062018c0310f8d 0xdc24d808d82b2))) (q (q (w 0xb4c3ea85f10b8e 0xe2c3e287890fae 0x2eb204fc0310f8e 0x16f439a81d10d1e) (w 0x1f54124844b0a36 0xe2c3e2809f015e 0xc43b5802d0f96 0x252204fc0030f8e)) (q (w 0x17ac12a85c1179a 0x1043c481098006 0x10601887c90716 0xc41c5894b0fad) (w 0x8fc4668b3e823b 0xb43e587cf1ab2 0x1dac1c587c5087e 0x1f2408e847f0062)))) (q (q (q (w 0x10604f80410fae 0x15c42b482e71855 0x27e32c893307fa 0x18cc46688d50505) (w 0x1c8c38c87210786 0x1f1421f858d13fe 0x1f4c018876b0716 0xea41a0411d8082)) (q (w 0x2b6c10189010a72 0x1f2c3e784a90776 0x21f4391868f005a 0x1c5c44d89470e32) (w 0x1043e9871f0e0e 0xf7c46e87cc826b 0x1f146ac83f9026a 0x23343e380310716))) (q (q (w 0x1043e9858d0e32 0x1f5412489628273 0xb6018802d0f96 0x1043e383b50415) (w 0xdc488849a82b3 0x28242f6853502b2 0x1f2409c87d7005a 0x163438c888b023a)) (q (w 0xe3a016c0410fa6 0x1f3209cc5ed0a6a 0x1f4c2c68135084e 0x1f5409c87d70082) (w 0x1dac1c587c50896 0x1f24016842f0062 0x2442016c7c7023a 0x339c202403188a6)))))) (q (q (q (q (q (w 0x47610b86ba8083 0x4d62e48b0b0b95 0x5666d686070445 0x14e44a3889b1ab5) (w 0x3e2cf800e830f 0x16242b485e30e31 0x61c47441d19806 0xb84001882d0462)) (q (w 0x24843438158830f 0x56612f866b0c62 0x77e1b4837308e5 0x79e1888315041d) (w 0x101466c85f50e19 0x51c0ac41ef8462 0x198453c81a71aca 0x10c40f783c30912))) (q (q (w 0x31429c82310876 0x20dc3ce8948828f 0xc416817b030e 0x33fc2c04159805a) (w 0x182c1218017034f 0x14dc260882b095a 0x28040b885e105b2 0x117c23388170eea)) (q (w 0x160c3ce824f02b2 0x61c41b85eb0b4e 0xb4001882d02f6 0x1eac3328a5e802f) (w 0x20dc2f585a71056 0xc416817b030e 0x5e00b8829005a 0x17ac30d84fd0b25)))) (q (q (q (w 0x20b40bd8187106e 0x56600b802d0006 0xbac64f837f11c5 0x5c0ac85eb0ffa) (w 0xb40bd8187106e 0x5e001882d0f3a 0x283a0acc5eb19f6 0x23fc2eb41718a32)) (q (w 0x47e08f8016830f 0x9142ee82e10bbd 0x267c0d189ea83df 0x27f434f81d30d1e) (w 0xa941578ca50952 0x205c01f81ab1056 0x140c3fa882f03de 0x20a412285dd05c2))) (q (q (w 0x47c001882d02de 0x5e00b8159106e 0x27a01fca0d0b11 0x1a3c174409f818e) (w 0x235438c888b0e46 0x6e401640c78e42 0x5662be8270823f 0xa820b1c1630059)) (q (w 0x1e8c016416f8496 0x6ae0db802c8347 0x2c720dbc0d304e9 0x7fc01741b98c2e) (w 0x1a3c30982f5063a 0xac42c4872d0e46 0x2fc168402f817a 0x7fe001882c83a7))))) (q (q (q (q (w 0x2d2105c30f0b29 0xfc38c82a3119a 0x17bc127403f8b12 0x85e28586fe842b) (w 0x1052111c00316c1 0xbfc32b40b18162 0x8fe28588ea8477 0x6fa009c0130199)) (q (w 0xc14f40c98192 0x48e2848122819b 0x14a0dfc2b31a11 0x160c02440538252) (w 0x15609480548093 0x27a087c0c3021d 0x8e4016409f857a 0x56e0ad802c8473))) (q (q (w 0xb2124c4ff0059 0x13d4016424f8a06 0x9ee280802c84bf 0xb2141c4fb0059) (w 0x1940164237846e 0x17602e802c80cb 0xb20b0c1610059 0x60c01641818302)) (q (w 0x57e0af802c8307 0xb20b2c1650059 0x6a4016406380c6 0x38e071802c8353) (w 0x5b2016c1b50059 0x62c30d416d8316 0x6d605f82688317 0x5b2134c1630991)))) (q (q (q (w 0x5b626284c903e2 0x32e2c4891d0195 0x1c6444585bb018d 0x1c8446a8491074a) (w 0x10ac4d888b4818f 0xa1e4f58d2483e3 0x34a2146c0bf1639 0xbc58e8723003e)) (q (w 0xbe05e82b10b12 0x334c076c2b901d9 0x332147c85d0f02 0x12ca14bc2eb0a92) (w 0x34c1a3854b195e 0xb7c5158c5a8533 0x95c2b88636853f 0x95e00f80210036))) (q (q (w 0xb4642e800310a5 0xfe42b8856d127d 0x36a2169c14d0e2a 0xc9466b42d792ce) (w 0x112c14742e382ca 0x2aca147c7811016 0x28a41b542e7846e 0x12ac2a783b5126e)) (q (w 0xba619c815d09e6 0x14dc2b78b490bd1 0x221c4a38c0f15f2 0x60c27642f182f6) (w 0x5240bc42f3867a 0x1f643b488050b3e 0x222c118851b0e6e 0x25ac34587070d0e)))))))) (q (q (q (q (q (q (w 0x38c2cb41498572 0x2da40e542ff849e 0x93c0a2802c8397 0x310c512822102ea) (w 0x19e4309899f1366 0xc0612282e10d1e 0xdaa0b6c57b02d9 0x49407280e71a5a)) (q (w 0x5ec0e440e58242 0xc840b684088243 0x2c41b5416d89fa 0xc161f1892b122a) (w 0x236004808d0271 0x57c038823903f1 0x14b40af84c683f3 0xc1e6b0836682bf))) (q (q (w 0x1652184c1dd0b1d 0x22ba061c0c30632 0x35fc4c4430b8752 0x2b14063848a861b) (w 0x1c8446a87f10a86 0xc8e2bf8274863b 0x2a4039808309c1 0x8dc0eb4083814e)) (q (w 0xca611a8d14814f 0x35fc1a0ccc113f9 0x1624391868f0c26 0xd1c2848d1e868f) (w 0x1ac433681b913d6 0x184c3198001018a 0x162438f87070e46 0xeb41858156868f)))) (q (q (q (w 0x344c4eb863d0f6e 0x1ac40dc85fb0c12 0x1c5c4a386330002 0x784062872111aa) (w 0x1624391861311f2 0x41064157891a 0x8362c487230c66 0x19b4157830b93fa)) (q (w 0x20f441d8add091a 0x1c8c33c8613068e 0xdaa1a3c2450b12 0x12845d5434d85c6) (w 0x4e42338b0d085e 0x2b74185435b93a6 0x12343368859055e 0xd6c59082451382))) (q (q (w 0x233439186130cf2 0xd1c2c687191116 0xb6c1168988868f 0x1ac466088090e5a) (w 0x35042c387230c66 0x1c8c3198cc10d62 0xd1c3f8881f0b0e 0x20b44178156868f)) (q (w 0x1dd20abc3471052 0xacc158883511e2 0xd1c0ab848d0546 0x7e629681f882af) (w 0x205a1adc3251941 0xb8a0abc34702ae 0x32bc270434784f6 0x351c0fc89990966))))) (q (q (q (q (w 0x20fa1b8c5a7059a 0xdce094880905b2 0x1ddc0e9c2b903a5 0x80c577828686ef) (w 0x15fc49584f8850f 0x19721bec26f04ee 0xc0c0a08da910be 0x2cf418a851f0372)) (q (w 0x21f43478001195a 0x1c8c66084a90e32 0x6e2181c5850e2e 0xe2e0008b1d003e) (w 0xf7c20d80eb0b41 0x64010842f07f6 0x458e81b91be2 0x1c6446687230c66))) (q (q (w 0x14ac6f640eb8b0a 0x160c6f8842f01d6 0x1c6446687230c66 0x1682075c0090b0a) (w 0xece2be857f133a 0xed601089b5158d 0x2e458e81b901d6 0x9ec0b183b304ea)) (q (w 0x251c38c88cd0002 0x161439088d50e2e 0x3ae4cc82cd0012 0x138443b810b09f1) (w 0x26c03281291a76 0x3aa04dc2cd0eb2 0x2e6c4cc809b0f22 0x1c7c383872111aa)))) (q (q (q (w 0x2432075c5a70b0a 0x14ac20d85a101de 0x10bc1fd8ded07be 0x6e46f880190042) (w 0x18cc0008583163a 0x161438c88cd0e46 0x15fc20a40ef8012 0x6e41da80ee8767)) (q (w 0x413a80b9163a 0x1c5c4a38719119a 0x58c2c2872111aa 0x100401640ef8766) (w 0xdfc17582370bd2 0x9ec0b1806501de 0x1e4426b87790e8a 0x2e6c004800101d6))) (q (q (w 0x1c7c383872111aa 0x31fa075c5a70b0a 0x5043208da91902 0x3be56383030716) (w 0x1c8c34780010f22 0x1c5c4a3871910fa 0x12a42c2872111aa 0x1c8446a8b9b01d6)) (q (w 0x169c2c2871f0e0e 0xb0440440eb82ae 0x1b14242827d147e 0x315c34e869b0cfa) (w 0xd94285850d09aa 0x251c1b081c1037a 0x161439088d50e2e 0x7942188796837b)))))) (q (q (q (w 0x347c689823d0a76 0x355c64f41c18652 0x4a400485e51132 0xd96032880306c3) (w 0x37320e0c1c10ec6 0xed611e881505b6 0x5042bc881104e9 0x5141c583610172)) (q (w 0xed43b1830300ca 0x1e0c0e084a9158e 0x17e426b8cc10f22 0x17442c181bd01d6) (w 0x1c8c347800102ae 0x1c5c4a3871910fa 0x1c7c383872111aa 0x7945f540eb8b0a))) (q (q (w 0x14dc2b1855f0796 0x330416c82db0bd2 0x1a3c11e8815046a 0x161438f87070e46) (w 0x14ec57683b08283 0x106c3308483065e 0xf7c2b683e10892 0x8403f83fb07fe)) (q (w 0x2c740dc86210d56 0x1ddc66a8cc11b6a 0x20e40a0875706e2 0x233449d80010ba2) (w 0x2438b89470e32 0x1a3c41e88430b4e 0x3fc5850e46 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,2040039),(3,436899744141443089),(4,163),(5,1008923978503266357),(7,1711436583985127484),(8,1148541614333001848),(9,9408560139853779574836),(10,15101255893),(11,16980582614),(14,1333088032240345093),(17,10331401704357599756293),(20,841897153395224078634550132805),(22,8560081975006121230376),(23,544993833457721373),(24,139103322218702),(25,69827377405972),(27,15101280465),(28,954832948380508244),(29,69827377668149),(30,1139528917520629922),(31,440756224556430582225790599220),(32,176478998888489),(33,563000534513295380),(34,117658214178877),(35,70126147105815334101467188),(36,1148554809479798932),(37,69288544843963013175657633678134460460),(38,932353985658028167),(41,77074998452662305608048692),(42,631415917375819351915316256820),(43,1603336997245001773),(44,4686017988558100111400),(46,9195020328),(47,1144041314314805454),(49,9195003944),(50,9731907624),(51,9408960999258512924792),(52,633902378433310098131636617372),(59,59243748473242993550229637),(60,37782843036627080795668533),(61,4685909895568496910398),(62,7140101458947501095692049687527465),(63,347125237004264320865741844669387136991272),(65,539804727765020336780639010951),(68,69825901404201),(70,140204712927447),(71,117112150016204),(72,842263300809064500),(73,9298280535365206507668),(76,118208037158964),(77,5172640915507869566095768926093328),(78,1153061709118488775),(79,4612100396326914007069),(80,6494042131851214160008),(83,6862986027122870591528),(87,1148557008637272279),(88,14429626515),(89,12013756469),(90,841856052795360005665344487476),(91,1950092727538851881),(97,841897154317583800318164566037),(99,113945870621598623935774780),(100,3726683702385613094917),(101,38388007003776739223027765),(102,1148548762367164606),(103,125908376854675),(104,117107988783156),(105,86321663090740),(106,1139528917520195718),(107,117108525670452),(108,117107988668468),(109,702643465285042229),(113,136901613223976),(114,7010537456216717893764),(117,347126234108028178576498749613590046220328),(118,37782842987078687526199316),(119,17979801907224549201770650133474777381855731699421431286005776),(120,116010960257179),(122,1950091625946628101),(127,104464141951118),(128,15828315339217540202581),(129,9445849982152675139704),(131,4686036001307274756156),(132,77078356174453373666607260),(133,112710479126663),(134,463926292661051433),(135,12545173125540526235653),(136,1071984270166999175),(137,76472675441733133644497041),(139,125908847091925),(140,12544204851622588293140),(142,1535784104560721956),(143,8560118009300698333224),(144,69825901010985),(145,37782953514402599168942084),(152,563006585048571949),(153,7748194943147759593633509854953534),(154,9445872513899270996140),(155,1013406683718885509),(156,140204712927452),(157,69822545371156),(158,14095024016102882517052),(159,14429503620),(161,14430150863),(163,2576128494085509586768079448612905),(164,4612149944718773788701),(167,138555177050236),(168,76776087821561268934590556),(170,10773132750418941878276),(171,9408875422062519689256),(172,1022420481855356980),(173,95118829191208),(174,130857387729111),(175,9335097462319832473640),(176,90718635196456),(177,125905154768936),(178,125905155432488),(179,140202162643119),(180,125905692565556),(181,125905155432500),(182,75264081870705449968771113),(183,9224227824150619832372),(184,1067413591336665168),(185,139103053717710),(187,15100682333),(188,7464194160325571712986632149139500),(191,1324114368627277863),(192,127005338427432),(193,127004801294376),(195,4686022494357153251390),(196,32040297616812779986288679),(197,12415574057),(198,7268580171626612228149),(199,1603336999258169389),(200,123709353599123),(201,8560302679977849061511),(202,69823015329812),(203,69288544843963013433794946123700699165),(204,732948758531360015135107252228),(205,15384998935372755279892),(206,2990397),(207,140752589652113),(208,1153045214430707916),(209,136904567095336),(210,1148541614736203933),(211,75566202636138020875944085),(212,101715899654184),(213,8560118003803140194344),(214,572024780023980070),(215,222122824515613),(216,4685968444013859700798),(217,8523817020),(218,106398016389494582217973789),(219,6936777502618954014772),(220,4464409325404692807684),(223,572025876313972756),(225,307041168527758110209454997532),(226,8523259933),(227,9371990951566763475142),(228,69825901010982),(229,1860104852127670334),(230,572024230268166185),(231,563003285440004149),(232,4612231013362102345796),(233,68727597604893),(234,1697925787183595597),(235,102266259734690),(239,1008927826794635420),(241,981902929958289553),(243,314468810239385581783198769218),(244,14906410421716085211177),(245,77380587498732848208527522),(246,162734633459748),(247,38387305946432196359766069),(248,63140865368411049020691998668090867778),(249,20669964317),(250,3689763192640899457053),(251,841883855432555732500457570324),(252,76473007546182902513541160),(254,1859799),(255,16711860326),(256,1612459097813557295),(257,1612464595372122159),(258,128461577598996836237328431),(259,4161183773),(260,123709353992340),(261,1531332183590658133),(262,26643210293),(263,38387305919409498479935492),(266,140204444491995),(267,38085258954455229361668140),(270,16040902799),(273,9408974522152426143934),(274,9408979015306290315426),(276,175924880678941),(277,175930249420817),(279,22542404452369),(281,1139532216122646624),(283,97318524297256),(284,97318390079528),(285,32039855012066195602448388),(286,21475328017),(287,4095636594410694066220),(288,1153060608130375893),(292,136904835899432),(293,12550823988),(294,12013690932),(295,16712015912),(296,139104932896993),(297,116556286443604),(298,140754603000027),(299,227806659116024777021059047429),(300,76171476761264734320533524),(302,1387137825644027909),(303,128108608659496),(304,32038969451243321323520021),(305,101716839276596),(306,572025880273805374),(307,98417364869172),(308,8560320698773867495464),(309,103916265185332),(310,101715899752500),(311,846777896962129972),(312,846777896961998900),(313,887277854189723708),(314,846774597487591476),(315,846777896022474804),(317,15638241320),(319,7261375016956275485896099393552428),(320,16644743288),(321,15638257704),(322,16644513845),(323,63145591744317556652720310465176707138),(324,139103053660317),(326,66526157971464),(327,1116978477884440661),(329,30528513198035832360173588),(330,21475876881),(331,140203236524207),(332,631411988735849495793327185972),(333,1031442526463115316),(334,14430150791),(335,15089819494549845041160),(341,563006585048571945),(342,140204444524769),(349,125908511531060),(351,279255616047169556),(353,1117018615964434484),(354,139100906020916),(355,1139514621251829917),(356,103915459944500),(357,139100905906228),(358,139100905775156),(360,8053940326),(361,32644723786275775565864980),(362,119860794851473),(363,14905446626106724990996),(366,4685927890723740713001),(369,76170886956377526894633000),(370,767561211662715545255395246117),(371,7674633752568625463336),(372,1144041314314805394),(374,7674737338108901113989),(376,15238159160234935369769),(377,1071984270166253608),(379,1697913691145994287),(382,1794263),(383,16710533160),(384,130875407064391690742308917),(386,120960709206148),(387,32039854985043497655418929),(388,202315508719661),(389,4464589479287607115820),(390,6491133676271703781155779595370500),(393,12544168821175965876229),(395,1459212463857246212),(396,1459221259950268420),(398,13909799880468300832852),(401,950362886475251764),(403,572025877857435677),(404,202317522280465),(405,80274080735366),(406,1026937276964839556),(408,21878128711),(410,123709823860896),(415,15938549880221713530900),(416,1783491980006211628),(417,1612406871011516454),(418,8560325195776425787526),(419,9298190418837270208552),(420,123709353599109),(421,9445872513898733871156),(422,623991905946644705818593771560),(423,8449455560357066211380),(429,69217054412140212074381445),(430,851275997957562420),(432,77380661420840220269617288),(433,1148554809278431389),(434,77380661330759981384998952),(435,15053020595190753755202),(437,9798992004),(438,846777894210412596),(439,1720444883556614203),(440,5172640915809990363084324421926952),(441,77078245408383700353097788),(442,3992317970241837241139686018426957246018945061),(443,8264843975291346616405),(444,544973491284549637),(445,127008962699303),(446,7932946729591129743412),(447,1139514621251829812),(450,881511235427155532821632942089),(452,1603336998922854436),(453,544957547627577360),(454,1153061709051338972),(455,140752589652186),(456,123708816752781),(457,1022420481855488052),(459,7564052382712339865754),(460,1387141674136117293),(461,68010121102122360606294173),(462,631425893006340742994898092084),(463,117658213589013),(469,118208037281844),(473,1761459),(474,484615262130566172989336691333150225432593),(475,77078356169944826303676468),(483,572012684523585577),(487,66524614664230),(490,169328750534676),(498,175929981124653),(502,77380587498732847335899188),(503,69822545502228),(512,1139542110049198132),(513,9445872513899069415476),(515,175930383761456),(519,1139527816062410804),(531,1892567),(532,990910129816969268),(533,1711436585126076507),(545,193520556679197),(555,118211795263540),(556,121510330744989),(568,1139534415615672526),(571,1008859098793811989),(573,140752589545632),(582,66526158225461),(586,1126023616599310493),(588,9408979013657022922804),(592,85767611654165),(598,15436906723),(601,9408623198495906701364),(603,1603336999258398788),(604,846777895552704564),(607,1139547610023633044),(609,1139511871331786804),(616,85771907293237),(619,4464589500730231504925),(621,633902378285772145198027964468),(624,14631420108),(625,69827377725500),(626,1044961022799028276),(632,1134975281522974741),(636,86321663098932),(643,202317522141229),(648,1860056472005361705),(649,1010273924621897149609019056194),(650,1585320401524457551),(651,477417848613208068),(654,32946955232168386186657838),(656,8449455563653923258420),(659,14021128846212858257453),(660,13429788191944442740780),(664,9335083949869669654580),(670,572025880273846332),(674,13503584176538181550126),(681,131407076245678),(682,139654017433774),(697,1711436585126035509),(714,1531292598890307652),(716,138554371571901),(722,9298203974172413665476),(727,1148555905367113890),(728,1035944469373296661),(731,127008962281605),(735,762603104460553606615871422468),(737,1139535514053419196),(739,139104932864219),(745,89766542590560852148322345),(746,20771337609745775837220521830676529156),(748,175930249289745),(750,69825900986415),(765,26105888772),(766,2793793),(767,26374324228),(769,38388007003778938984808514),(770,1751958533056086060),(771,27179630596),(774,15385147558008749203476),(776,68725651447861),(777,3547445),(778,153935184723973),(779,297259566712823812),(783,3318029),(785,3481873),(786,3547409),(787,74961075454361527884324984),(790,3449113),(791,1144052860529213664),(792,3514649),(793,3547417),(794,3416349),(796,3514653),(797,3547421),(799,3252517),(801,572025879401029680),(802,3252519),(803,3763433053903607095300),(804,3350823),(807,1878069769794920477),(809,3547433),(812,15790975927630359339028),(813,14499618272979467206722),(815,1842030525603495980),(816,14942340130748496445506),(822,169330495414325),(823,55528894357545),(825,563009332753801245),(828,3547447),(839,3547457),(842,3252549),(843,3318085),(847,3318087),(851,3318109),(852,53332488470545),(854,16913375373),(855,126034981261807824027689037),(856,153939748495365),(859,1616862093603823717),(862,140204713124024),(868,572023680243867677),(872,2892073),(881,138555176222816),(883,125909182669013),(889,3285357),(890,1643868844672458756),(892,1139534415078768836),(899,3481969),(903,1860053722890649650),(910,208915598884909),(915,936836693155217543),(917,572013783833526319),(918,8120664112),(923,1711436586065633340),(931,15906668685),(932,8560320698774472671368),(935,563009333223718953),(936,8560253137630484283492),(947,32988100460561),(948,563009333223563293),(952,1117012568181407864),(959,202316515500080),(963,1139528917520195732),(965,1878069770868924493),(968,193520556744781),(970,68726255165481),(971,307042076661112988414421516332),(973,8389361709),(975,4237604392511168465614293986215336967884095532),(979,1116968032187777040),(980,1148557009912381655),(981,125350835552297),(982,68727597342756),(983,9372080965826292457557),(985,544991083806138388),(987,123314344747336099095494722),(989,222655534047253),(990,11806393625021249724420),(991,1135024760619966505),(993,562996686222655517),(1004,1878069770868719652),(1005,55528894308381),(1006,1013431426018943109),(1007,1026889441027465257),(1011,169333179719700),(1019,17046683732),(1021,175930249560117),(1028,8120680508),(1034,8120680465),(1040,208915598762037),(1048,1000348642941862232041174974484),(1061,208915598770235),(1066,24696938537),(1071,1860040527677202491),(1073,1387137825308483604),(1084,4685909895568832315421),(1086,3416421),(1090,169330495422517),(1091,3383607),(1093,3416445),(1094,37782916796577930048872468),(1095,436900847075950640),(1096,1720444884832018494),(1098,32040076422541273222185026),(1099,138003474981012),(1101,3383679),(1103,1761487),(1106,3984960646211441074212),(1108,1387177408264028189),(1110,13134536697925339521029),(1112,1396185711593791535),(1113,4685909890619889123357),(1114,38085074455495893286748226),(1116,1148557009912299708),(1117,4686035998008270356542),(1120,140204713124072),(1122,1761493),(1123,2576140874392338474293129025896501),(1125,968365188880334983),(1126,3416405),(1127,38085074464505842125905986),(1128,4612149944718371233828),(1129,127008962699430),(1130,3514721),(1131,1842030525804879918),(1132,53332622688273),(1133,30527664611779644701933609),(1134,15503909074),(1135,93700311349833686982844469),(1138,1761415),(1143,4685896367176086364180),(1148,169330495365156),(1149,1139548159443697773),(1150,911230263721344474257608540208),(1154,262470492037476332793191841836),(1156,11400650846886062104605),(1158,968383332164452484),(1159,3088693),(1161,66524010545172),(1162,120960709206164),(1164,262474420603587145679918915588),(1167,120410818715796),(1168,3416373),(1173,14430126215),(1176,3579082728199984545812),(1177,3514709),(1178,139104932864157),(1180,208915598762076),(1184,8120680496),(1186,175930249388061),(1187,3383655),(1188,1148557009912299682),(1190,1139531666702352538),(1191,1044961022799282285),(1192,31133566403653505653219348),(1193,1148557008301629628),(1194,4686036005155565453360),(1198,1391681012522254396),(1200,454896551270359060),(1202,117111746961556),(1205,21475328041),(1208,170432825540646),(1211,66526963810396),(1212,3726512548007385571366),(1213,1612406871481442387),(1215,1044961022799683748),(1218,15385147566807593812028),(1219,32040223973969267557703684),(1220,3911007013090755969028),(1221,9298203974172413624516),(1224,175930249445405),(1225,169328817643556),(1226,131407143362720),(1228,139102919516317),(1230,1139538264443338957),(1231,21475876912),(1232,9335097462319832735908),(1233,1139534964633067667),(1236,210015244632123),(1239,1333121018595975206),(1240,1711437685778645084),(1241,170432825565222),(1242,1531278304836354068),(1243,1139534965237276850),(1245,436900847075967036),(1246,7674638264415596716168),(1251,563016480653590596),(1256,130855776862353),(1259,193520556818449),(1260,1711436586065633372),(1262,106394032307158056092573788),(1263,4706086072895540145821421006397460),(1267,68725986992181),(1269,26642759684),(1270,140200283209885),(1272,21476286526),(1275,170432825810982),(1277,1711498158918287452),(1278,1783483730447679532),(1279,66526963794000),(1282,14610298737421724516418),(1288,486442092244631600),(1289,1720444885033402462),(1290,76473265944715673285705885),(1292,1148538865957093533),(1296,12544236376819979419652),(1299,71333560125763489279221905),(1307,1400670067352027156),(1309,69827377405981),(1311,1585320401457291293),(1313,1531332181376016466),(1314,107602810147447198309589033),(1315,140203706245310),(1317,1761427),(1318,16711983288),(1320,1720545490481061935),(1324,4058770141607283261478),(1325,114860497212376374477234253),(1328,1153045214363123869),(1330,981902929958592674),(1331,572025880273731646),(1333,1035944471051493460),(1338,14020088505352013185053),(1340,572017632124321840),(1341,1612349146651205670),(1345,1612345298226036774),(1346,1711437685778513980),(1349,116558702747783),(1350,170428396429350),(1353,1720444885033402430),(1354,1130533264211607716),(1355,1153061704017739938),(1356,7563957791726800871560),(1358,210015244501051),(1359,6493974569610130817105),(1360,1017935026518900883),(1361,140204444549345),(1363,208915598639163),(1371,1044948926292172936),(1373,186931204554819),(1374,15053020599039849799746),(1375,572025878931275824),(1378,954848891298807869),(1379,13209454080476299665487),(1382,153934379589637),(1384,16644513833),(1385,140754602672239),(1387,24696938544),(1388,1261054080252944392),(1390,170431214927919),(1396,14430150854),(1399,1531279404817883141),(1400,572010485097603134),(1402,9408884439712303276198),(1405,139104932864184),(1406,1531305792627163204),(1408,1531277205727518788),(1410,1585336894333083733),(1411,6493907013966452818001),(1412,15503909077),(1414,14430126287),(1415,139102516822221),(1417,7674638256169058181253),(1418,202326045212752),(1419,193520556802125),(1420,24696938576),(1421,1657384042876239951),(1422,8120336392),(1423,1585335794821406800),(1426,140204444491960),(1427,15385147562959034818596),(1432,1711543788650594349),(1436,153937332477957),(1437,9194905620),(1438,544994935452770340),(1440,66800826099900788803485832),(1442,153934379515921),(1448,1071984270166999255),(1454,119688268305299409180672066),(1455,123324010841229073163264048),(1457,1333121018260430853),(1459,21104030009140724628202379155176013868),(1461,195720251220036),(1463,140754603188287),(1464,76170591758968490734878868),(1466,572025879065829446),(1467,97318457409577),(1471,1044961020786016365),(1472,311992930013231858695421919298),(1474,9335169515514481582200),(1475,1139540462862303419),(1477,59380138213393),(1478,1044962121573073032),(1479,1720444883556876350),(1480,9445881514501724758214),(1482,122408425186410819356295234),(1483,119688342092277903713206338),(1484,1576329145188327502),(1485,111234163051921928396480529),(1486,9445872497405590012092),(1488,1657393389127729200),(1489,1044942874816946247),(1490,1585335794821480533),(1491,1585320400853245969),(1492,1585335794821480477),(1496,14430126151),(1497,1044962121572991142),(1498,15385147562959034818628),(1499,9335178527112722612397),(1504,127557107327109),(1509,1603350193733673028),(1514,120960709206212),(1515,10478448742390829391892),(1519,118211661054084),(1520,1603340847884836900),(1521,572025880273862718),(1523,1531276106215890964),(1525,37480722248663321169739820),(1526,125908511531156),(1529,15503909011),(1531,169328817643540),(1532,15503941847),(1533,120960574963845),(1535,69827377668125),(1536,130307430326444),(1539,1531277205324726301),(1540,382840057213919282),(1541,69827377815605),(1544,120960574529669),(1545,127008023134415),(1547,1819630178432155689),(1548,15101296785),(1549,162730472685585),(1550,1148545463832297679),(1552,116558701961237),(1553,123709823770784),(1556,125908377288852),(1560,89464532496592126347649062),(1563,21475876905),(1564,210015244730478),(1565,1062977070777933988),(1566,9408979015306290364578),(1567,8523817001),(1573,4686036001307274756144),(1574,572025880273846364),(1577,208924121587804),(1578,33551491928950896100589612),(1579,13209336990734614282318),(1580,1153060607593439420),(1581,1842126184927215624),(1582,123708816752797),(1583,125908847075476),(1584,1333122117772058632),(1587,767554864691482106759353827332),(1592,222108462866476),(1598,8523817008),(1599,10773132750418941878293),(1600,1603336999258267693),(1603,1711436585126027349),(1606,11879260222),(1613,1819630178432172085),(1615,140200551743650),(1616,59243416400319521383055493),(1622,1603338098971279396),(1625,9371653139807094210686),(1627,68727597416507),(1628,783720904035377307),(1630,1387164214124494893),(1631,9371648620262064889941),(1632,991279),(1634,224855832674325),(1636,14020966716627682312237),(1639,69827176636526),(1641,1116978477548609557),(1642,1008892084881104917),(1644,495449291633590320),(1645,1144000075715485717),(1647,9150598491985956544632),(1651,3023169),(1654,196819494387759),(1656,32040113293508673926610965),(1657,202317387915312),(1658,12544168821172140580869),(1659,1148555357826039983),(1660,140752589553821),(1672,2535563671855448907461402672087084),(1673,193520556802065),(1675,21475344401),(1676,932341890627543176),(1679,202317388062737),(1681,76775276074692850508800041),(1682,14611532850166615474222),(1689,1400676115739484201),(1693,932333093527847048),(1695,1711437685778587740),(1696,3911007014740493189124),(1698,1148554809278374045),(1699,1139536613564719249),(1700,1657385140105904173),(1702,140203236384913),(1703,307041168527758110209454940188),(1705,1121522214585303173),(1710,7464233776522707238867563194990636),(1711,1035913683047981077),(1715,139104932921569),(1717,262466260059102798556430442500),(1718,1139537164662710374),(1719,1819630179841818677),(1723,1819512527667970077),(1725,175926021578769),(1726,1044958821762605192),(1727,1441321209106374676),(1731,9408979015306290307234),(1733,950348591616016389),(1734,1396185707030372393),(1736,7674566190327542120583),(1739,127008962682917),(1741,139102919499972),(1745,1819630178432000029),(1747,8120664105),(1748,222122824515644),(1749,71950226139749677850309261346683961360),(1753,1144034166146474110),(1754,1819630178432040989),(1755,123323420585954960468361245),(1756,96717976684280812919078941),(1759,1603340847749865477),(1760,1044961022799651021),(1762,544996034964144169),(1763,140202431127709),(1765,123709823361169),(1766,59153161093693426472634461220579426332),(1771,32038969451238373185609732),(1778,1720444883154100286),(1779,194069977014277),(1780,9408884439714182652111),(1782,9335169523762027266236),(1785,14430027955)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752573 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5064fe805113d5 0xed464082a7051a 0x1c8c3478001047a 0x12a4676871910fa) (w 0x6f62c28717128e 0x373442f83df0829 0x21f438b80f306e6 0x7062d385850e32)) (q (w 0x6e41c580211959 0x40e08cd5163a 0x20f4421871910fa 0x6f43ab84a90b0a) (w 0x20f403f84a919da 0x1c5c4a3815701d6 0x33d40dc407f8b0a 0x1c644668001163a))) (q (q (w 0x34ec14440eb8b0a 0x2e4029839d020a 0x26c0e0856d01d6 0x1944cc83710252) (w 0x135c3ad8cc10ef6 0x214c42c85a71736 0x40ab807f1076 0x1c7c383872111aa)) (q (w 0x1652029c0090b0a 0xe9434a89050052 0x25dc3cd89ff1a4a 0x1a3c0008cc10f22) (w 0x1c8446a88cd0e46 0x10f455385b318a6 0xa62c287191116 0x21f42548375138d)))) (q (q (q (w 0x161438b89470e32 0x18fc6608d2480ff 0x2ed401582b702aa 0xa4593851b0b7a) (w 0x222c391868f087a 0x3fa082c5850e32 0x1ddc13a85e7043a 0x20542ec82a305b2)) (q (w 0xd941bb41bd847a 0x58c1d981bd0eae 0x4142c287230d1e 0x6f62c185b30bf2) (w 0x8f43ab806506c1 0x16f42cd844b0eee 0x212c5f0807f0e6e 0x20ec0de88390a36))) (q (q (w 0x16cc2fc8105107a 0x1a3c0ab858300a6 0x1c64445887d0e46 0x2c546f640538b0a) (w 0x10bc21888b5075a 0x6f618884b6820b 0x8dc01682190bd1 0x58c0fc8c9f0966)) (q (w 0xb342d3879d04f6 0x12a4077421980ca 0x2e6c3aa82191056 0x251c38c887d0b4e) (w 0x1e4438f87070e2e 0x1c8c347872111aa 0x20bc26b87750b0a 0x146c0f840ef8fea))))) (q (q (q (q (w 0x2c7c5d280290786 0x1e440778835087a 0x1fd4417882d02ae 0x235438c888b1052) (w 0x14e02985850e42 0x4bc1ab84550735 0x241ed80651b96 0x13e403182e281df)) (q (w 0x7c613d88e50132 0x5e621b85b502f1 0x321c679879f0ac9 0xc3c2be80b48433) (w 0x33d205ac4cd098e 0x36d420a860707be 0x1e0c05f8cc1163a 0x1c6446687230d1e))) (q (q (w 0xa3643080010b1a 0xd4421783df1485 0xe6c031849d0826 0x6940958099006e) (w 0x1c644668009051a 0x146405a428d8b1a 0xaa40bc821905c7 0x8f411a822b0546)) (q (w 0x10bc187803e82f3 0xf6c0328c1906b2 0x5e66608178807f 0x1df41d9803f0e8a) (w 0x9ec0b181f10ef6 0x222c46687230d1e 0x163438f87070e32 0x9d201fc1d30002)))) (q (q (q (w 0x5846f9816706ba 0x26427c839b09c2 0x4ac62e88e5034a 0xfd407541678012) (w 0x21245b5897b046a 0x142c49c8ad710a6 0x251c38c888b10fa 0x163438f87070e2e)) (q (w 0x16f40bb874481d7 0x2cf4425807f047a 0x59c3bd87790a36 0xa340e9803f01d6) (w 0x1c8c38c868f1116 0x55c02980af0b1a 0x1dd40228a74807f 0xffc217819e81d7))) (q (q (w 0x181c02880210eaa 0x2fc6608b1d1b6a 0x17b42d384030eea 0x1c8c34787f5105e) (w 0x5de2c38719119a 0x1c405482370965 0x20603287270102 0x4c04084f90699)) (q (w 0x1d541ed827b00ca 0x1e7413d816302f2 0x1dd4417812b0fea 0xdaa0bcc83503a6) (w 0x4c04084f91942 0x8f43aa83db00ca 0x212c187814500fe 0x20ac28d8bcb17c2)))))) (q (q (q (q (q (w 0x74c3ba812b02f2 0x20bc3ce8177106a 0x21f446687230d1e 0x1c7c38387191116) (w 0x14c01f882d0b0e 0x135c3c1403f82ae 0x14e000884310c2 0x169c5cd83710ea5)) (q (w 0x1c1c39088d50f32 0x8f20bbc58d0e3e 0x1d4c68f8d130b6a 0x5dc41285f906ca) (w 0x1c7c34788d50e0e 0x160c2c687230e42 0x5de01f881902ae 0x169c5cd81c10ea5))) (q (q (w 0x235440f81570b66 0x33b438f87070e42 0x12a42c38717128e 0xdca0bcc03f103a) (w 0x1d4c03f87370b36 0x146c68f8be11096 0x222c3838179104a 0x161c38c871f10fa)) (q (w 0x207c0ab81771036 0x1fe01f8819103a 0x2b1c2ae84a7129d 0x1b20bbc3c30a76) (w 0x1cb407a80fb045a 0x235422187230c76 0x106a036c58d0e42 0x3d619d8a8b0646)))) (q (q (q (w 0x2c740dc801b01ed 0x6e2c687230c76 0xa9c00d80bb1311 0x36d430f806d056a) (w 0x1634391868f1982 0x36e421a848b084a 0x1c1c2218b9b02ee 0x1c7c347894711aa)) (q (w 0x163439187170e42 0x1fc440f827b02c6 0x2c741c583848037 0x36d434b8b9b0f76) (w 0x251c46a87070406 0x1c8438f868f10fa 0x161c39187190e2e 0x55c2d3801b1036))) (q (q (w 0x1dcc40e87f1103e 0x6e01f881900fe 0x6c412831d0b19 0x6e01f881900fe) (w 0xe4410e8a4708f1 0x4b460c80ab0152 0x1d4c16c806507b6 0x26442ec88090442)) (q (w 0x1a3c0b38773158a 0x2bc41285870e46 0x205c01f81570036 0xa8c171401b807e) (w 0x123c08289fe807f 0x16da036c5830f22 0xfa44d1836b02ca 0x26740af84e103ae))))) (q (q (q (q (w 0x6040c184ab0506 0x2b5c4fe407f91a6 0x8841e782df041a 0x2cec0d5811f02ea) (w 0x123448981e1028a 0x1c7c30987070cda 0x314141858d0e46 0x2ee00d8583050a)) (q (w 0xa0c2558c1d00fd 0x60c27c805480ff 0x307427585490512 0x15619c828316a2) (w 0x132428c830f03a1 0x3de2558163098e 0x135c3bc89990135 0x138204dc0011092))) (q (q (w 0x3ee1e983d91332 0x12ec1968145036d 0x3ec1a9830f0b86 0x19402a857d094e) (w 0x6c03f83390506 0xb3438c887d0012 0x18c1b540558176 0x5fc54640fb80ba)) (q (w 0x24143248da9020b 0xc3c5808abd0cc2 0x12cc0ec80fb06a6 0xf041e183ab052e) (w 0xb34660879100da 0xa0c00084cf0ba2 0x1c8c33c868f0672 0x1c8446a8719119a)))) (q (q (q (w 0x6c2c4871f0e0e 0x277208fc0bb0012 0x6e43a283f500ca 0x4187831509ae) (w 0x55e2c4872111aa 0x10fc51f85151b71 0x24120b3c7910002 0x19246d48057020a)) (q (w 0x1b41e18abd0cc2 0x55c580829706fe 0x174408f8cc10f22 0xce41418001099e) (w 0x233439186790d1e 0x2e6c04d871910fa 0x1c1c2d3872111aa 0x6c03f85890e3e))) (q (q (w 0xd4a02bc0bb0012 0x1d741e0830f00ca 0x26c02b8b1916d6 0x169c19c82831736) (w 0x2400d807f0176 0x1c8446a871910fa 0x15e2c4871f0e0e 0x4a403882390155)) (q (w 0x330416d81c28137 0x1d5c0ec823d102a 0x2ec07980550966 0x1c8c34782971072) (w 0x20f4004807f0b16 0x362a02ac01b00ae 0x106c303818307d6 0x1ddc6608db51766))))))) (q (q (q (q (q (q (w 0x162c391868f00aa 0x40048057107a 0x15600d83390506 0x234c2db818306d5) (w 0x1d8c28c8a2680af 0xeb411082350aba 0x123c21888b50efe 0x1fe3c8886113fe)) (q (w 0xf041e6809b0ec5 0x2a5c07d815b00fe 0x1c1c14b83ab06ba 0x1624390871f11aa) (w 0x1542fc884300a6 0x6c00485d10b06 0x3da029c0010176 0x144c061405584be))) (q (q (w 0x197c0fb89050d2a 0x296c59883c31a4a 0x1a3c0008b1f1982 0x235446687230c66) (w 0x222c6298aa70e42 0x16cc21e85890e32 0x1dda061c05300ff 0x15402b844b0756)) (q (w 0x8d404d875681ef 0x14dc2ae855f0782 0xddc1d580fb1722 0x56c07b88390a36) (w 0xa0c19c8297152e 0x30c2c4871f0e0e 0x160c02985b30bf2 0x14e05d801b0012)))) (q (q (q (w 0x327c25985490bd1 0xa0c2d384ab02be 0xa246008dec8187 0x1946a6809b06b2) (w 0x2e6c03687550782 0x135c3ba82cd0186 0x1c7c46a87070506 0x20bc2d385890e42)) (q (w 0x17442c188350fea 0x14c05d801b0012 0x14e029882900fe 0x8d41158cc10431) (w 0x2334391868f0002 0x222c425871f0e0e 0x6a036c5850e32 0x24112407f884e))) (q (q (w 0x1382061c0530036 0x4ac08a80e9183a 0x154217844b0eea 0x132435683950b32) (w 0x12ac12f8163098e 0x30c41a80bb0036 0x8dc09b401b80a6 0x20404d836b0966)) (q (w 0x1d5400983db00ca 0x2ec004806d0256 0x1c6444580eb105e 0x6c415851b0b0e) (w 0x14c03f80c3106a 0x6c03f88168037 0x15741108a9e8037 0x8dc10f40538abe))))) (q (q (q (q (w 0x15240c082eb010a 0x27ac431834080ab 0x4062866d1672 0x162439186130c66) (w 0x162438f870710aa 0x31546ae406d8036 0x15dc19782f080ff 0x2672040c4150832)) (q (w 0x157a05dc4ab09e6 0xb02061cdd71862 0x157c0f28529033a 0xb6414585e90a6e) (w 0x8c44b5879105f2 0x3a425787aa81d3 0x1c7c38387230d1e 0x6c2c6872111aa))) (q (q (w 0x357a074c5a700da 0x2c045f384b503da 0x154c0fd890517d6 0x157c28c85cd03be) (w 0xa9c16c85e90a6e 0x8a417c83a50546 0x110c55d89ff12d6 0x3a4079843f147e)) (q (w 0x1c8c329868f0462 0x1c8446a8719119a 0x163438f870710aa 0x14a2074c5a70036) (w 0xb04101867f0de6 0x157c1c081e50386 0xa2c2f485370ac6 0x8c44b582f905b2)))) (q (q (q (w 0x1c5c4a387230d1e 0x163438f870710aa 0x20ec03685a70036 0x24641a140eb81d2) (w 0x14642e6842f07f2 0xb642f485370abe 0x8a417c82a3054e 0x3ac05f8acd12d6)) (q (w 0x8c407487f91076 0x233439186330d1e 0x215438b89470e32 0x6c2c6871f0e0e) (w 0x1bd458040e98b4e 0xf0c0f287970a52 0xb6456985630abe 0xbe459c84af0f22))) (q (q (w 0x203c2fc87ab0e5a 0x235438380e91086 0x1c7c3478633119a 0x163439187190e42) (w 0x6c03685830462 0x3ae486841a81d3 0x107427080bb0f55 0x10bc2458abb116a)) (q (w 0x151c2af85190b9a 0x23f406683c30a6e 0x1e4417c82a305b2 0x8c407485d112d6) (w 0x1c6446687230d1e 0x235438f870710aa 0x1b400d858d0e42 0xf7c46e40f78b4e)))))) (q (q (q (q (q (w 0x10bc1448cd507f2 0x151c2af85190b9a 0x23342d380cd0a6e 0xa8c38f87070e32) (w 0x8c417c82d912d6 0x6c2c687230d1e 0x16ba066c0f701d2 0xa5c0e1822303b2)) (q (w 0x1cb466082d90516 0x135c004823105f2 0x2184421806d01d2 0x1634391868f101e) (w 0xa2066c01b019a 0xb642f2859b13b2 0x1c8c347823105f2 0x10f42c687191116))) (q (q (w 0x3a609182188053 0x16cc2c185f90051 0x3a2014c01b019a 0x25ac66082b70552) (w 0x222c46687230d1e 0x8c438f87070e32 0x3ae00480ea81d3 0x25ac17c82b70a2d)) (q (w 0x18cc59c868f0462 0x33407bc5850e46 0xa400d883d0ff2 0x161c04087168053) (w 0x416164834e819b 0x216208fc4f90a41 0x334057885301ee 0x109c000801b0052)))) (q (q (q (w 0x5ac030835a8053 0x48e2bf80ea80c3 0x3a209bcc5d09c1 0x7b41188c61003e) (w 0x3a62c287230ca6 0x1cb46608a8d1a9d 0x8c40f680e909ae 0x20a441787f500da)) (q (w 0x1c8c32986790052 0x20b400d817b0b0a 0x30c18c40e98052 0x1a5c153823f06f2) (w 0x368c6d389411602 0x1dfc22181670452 0x20bc3fa81010eea 0x1c8c329868f1052))) (q (q (w 0x1c8446a8719119a 0x8c42c2871f0e0e 0xcf40c28af48187 0x70c0ec84b309e6) (w 0x3dc151828b023e 0x1cb417c8ad11982 0x8c406180f30f56 0x1fd403680090b06)) (q (w 0x1a3c0148829105e 0x133c00d85850e46 0x17b45b7406d81d2 0x6c11882f9106a) (w 0x161c391868f01ee 0x6c3fa882f00da 0x110458b40298052 0x37c31e819880db))))) (q (q (q (q (w 0x207200ec01d0bf6 0x6c01480cd084e 0x181a00dc029102e 0x2b7418640298002) (w 0xf8c01e40c3848a 0x231400d403d8012 0x2ea422280c6819b 0x31e39088d50572)) (q (w 0x1ac45fb82a50185 0x3a665f882681bf 0x3de287850b1871 0x2da080c1650999) (w 0x19e46c682e11a82 0x55e12382be816f 0xca203dc47f00f5 0xc1a0adcd1719ce))) (q (q (w 0x231c0d88a790786 0x31c20b2c15711de 0x1a3c30980291afe 0x1a3c0148c9a82cf) (w 0x336462a885a82ef 0x35fc15182ef1172 0x184c347800304b6 0x25220bcc48f0db2)) (q (w 0x327c07241858012 0x1be004806f00e2 0x29945e08cb3072d 0x36cc1ac83570676) (w 0x39600480650252 0x2664072815b0ec9 0x22e442d824f18aa 0x55c60482a3055e)))) (q (q (q (w 0x66600180c5048a 0x184c31280230185 0x1c3434786790c66 0x1d940bc8563075e) (w 0x3944828c55157a 0xa8c15782ef11ae 0x216c16d82df048a 0x93c46089990006)) (q (w 0x29ec283807e8047 0x251c38383c30a76 0x198c334827d0cc2 0x16cc011888505ae) (w 0xb6c16f80c5048a 0xc12788c110b6 0x66412788c110ca 0x1a3c4f880aa8047))) (q (q (w 0x1b6409483d900e6 0x236424787a70ec2 0x2ac07380a680ff 0xf64039809b022a) (w 0x56c3d387610252 0xf0c3b8807f075a 0x43a03fc0090742 0x1a1c4f58921119a)) (q (w 0xc1c4828c9b053e 0x10c43db8661140a 0xabc06281570876 0x1fa053c2451812) (w 0x302415180a71332 0x1fe42e8245085e 0x2334070810f13d5 0x1c3438186330c26)))))))) (q (q (q (q (q (q (q (w 0xabc17789fd0ac6 0x30e16d82df018a 0x8400f829317d5 0x181c283855d01c2) (w 0x19a433587070c62 0x914061888505ae 0x39616d82df018a 0x39e33088d705ad)) (q (w 0x14dc07283c3157a 0x1fc16c82df0bd2 0x8c435885d0b4e 0x10c42d9842f018a) (w 0x8e12280010876 0x10c4053847f02c9 0x1fe17080c50876 0x1d0c3ae80650601))) (q (q (w 0x142c16880f702b6 0x39600082e100fe 0x4072885d00fd 0x39c3db40238046) (w 0x396122843b0862 0x208a073c85300fd 0x596011810f807a 0x5e60048949104d)) (q (w 0x245328ab709c1 0x8dc1ca8a148333 0xf6404d80ab06b2 0x2664094819900e6) (w 0xb840ad875300ca 0xc0bc8a6b049e 0x24217802302ca 0x1ce14e80d48047)))) (q (q (q (w 0x7f44ce40238046 0xdac0318d5282cb 0x594532841307d6 0x10fc087416591ca) (w 0x1fa087c0230f02 0x3a421f876f0efa 0x4ea0cec42f030a 0x3a40ce87731842)) (q (w 0x43c011842f030a 0x2fec05880da81d3 0x3a4058c3e3122a 0x208a011c42f0046) (w 0x8c434843d118a 0x8b4013898881b7 0x2b744c987e705b6 0x19e430987fb05f6))) (q (q (w 0x9e12282b30d1e 0xf346e08ba11035 0xc7c3a98359046a 0x10642bd8a651782) (w 0x3a600482fd082a 0x43e50c8b0d09c1 0x207c013870d01d1 0x292c1b580630fe2)) (q (w 0x231421e824f11ca 0x36c462843d04a6 0x91430382d681d3 0xf0c072413b818a) (w 0x30e06282df0186 0x1d8c17e8bc10331 0x6409d80c302b6 0xa9462a880f10c2))))) (q (q (q (q (w 0x64031813b055e 0x203c4728a4b06d6 0x10c421d824f10c2 0xc42c88c5104a) (w 0x8e06d802301d2 0x2932061c2811045 0x1e5440d80db8316 0x8c21e80c3118a)) (q (w 0x217403f886a81d3 0x1fe14088231016 0xfa44a680b3136d 0x13cc05d8de909c2) (w 0x14bc65c40b38956 0x35343a38771022a 0x37b44cc82970252 0x258411782a30ec2))) (q (q (w 0x121c059884d029a 0x1fc0048857018a 0xa04411843f0f02 0x8c21780e910d2) (w 0x29c0dd8c7080ff 0x10ec218866101ca 0x14ec66c40a7818a 0x208c11880a70786)) (q (w 0x202c011828100fe 0xbc438040a790ba 0x29c45a83a90efe 0x8c40a3886b0b4e) (w 0x3a4434880b10ba 0x208c21d84310046 0x39a03fc07f0502 0x61442d80030ffe)))) (q (q (q (w 0x216421788c504a6 0x29e03f800301d2 0x244cc8d4703c5 0x245409081788167) (w 0x2e448a88250172 0x1fc0748023085e 0x231441240bb814e 0x2144122895081cb)) (q (w 0x2f541878185022e 0x10bc072812102f2 0x1fc07480230176 0x61442840bb814e) (w 0x43406d884e81cb 0x62c52680e481cf 0x484217810d01ce 0x1fc07480230176))) (q (q (w 0x35b441d4023814e 0xf8c5fd830480ff 0x20640c58afa814f 0x93c6b340a7814e) (w 0x10bc05388c51032 0x17bc1c640a78046 0x206460588270177 0x29c37188c504a6)) (q (w 0x1fa053c023085e 0x2112072c0030242 0x10bc07280e7830a 0x3a617081ca81cb) (w 0x20e4124899902c9 0x7e2072c00901ca 0x198c2df4115859e 0x91407480c90e56)))))) (q (q (q (q (q (w 0x11dc3fc883d0952 0x6f4353844e822f 0x5f433186db1062 0x107c25481c901d2) (w 0x1fe441e85b3022e 0x1fc07980e508ee 0x29c21780e70006 0x20e203fc9350046)) (q (w 0x396371879501b6 0xc41d8c0b0dc5 0x43c1f4819881cf 0x194525836b1782) (w 0x8f43ab824f11ca 0x21143f389210d0e 0x1b8c23b82b301ce 0x29c03f842f01ca))) (q (q (w 0xf6c3b240e58046 0x22144908687047a 0xacc1b1812b093a 0x1fc37180e50076) (w 0xee011842f014e 0x1fe2e385f1071d 0x29e37180b11032 0x1dcc05d8a3b104d)) (q (w 0x29e05880a71032 0x1b8c0c281951089 0x10bc3bb844b0562 0x1fc37140e58942) (w 0x1e1203fc0e5085e 0x1fc225877b1816 0x10bc05380e50176 0xee01d80030046)))) (q (q (q (w 0xcd203fc0151045 0x2104053c12b1332 0x2ee01d842f0046 0x40a072c5691121) (w 0x8c42085f30256 0x2ee01d80bb0ba2 0x10bc0d2812b0669 0xec42080bb10d6)) (q (w 0xc9408040bb8046 0x21a4225807e81cf 0x3ce0e2878080ff 0x1fa080c03b0176) (w 0x10bc080886b0272 0x2ec3c080231082 0x8dc05040238076 0x1fe29c81868077))) (q (q (w 0x2d9a050c7af104d 0x33b413f40bb8a82 0x43e4ae8bf68203 0x4ec31582570c29) (w 0x45e05e82b10336 0x202c42e80230186 0x237c1ef8a368187 0x215c19c82830836)) (q (w 0x202c42e802303de 0x379c0b34139818a 0x3143548d130db2 0x26c17381d6828f) (w 0x124403789ed0782 0x59600481291bce 0x22d45f381770d7d 0x1e4424584910786))))) (q (q (q (q (w 0x5dc36c4167818a 0xabc4c4416782ce 0x59c09d82db05be 0x21ac40581650277) (w 0x8c42e81470ec2 0x208c09c81470f4e 0x8c06187810502 0x122a061c84110ba)) (q (w 0x1b646b78791172a 0x4e631886330d1a 0x122c24883e11701 0x233436c83f90f22) (w 0x122a0b2c62b0c66 0x1b3c59c8791041e 0x59e062819b0c56 0x5de15887db03e9))) (q (q (w 0x2a4038821b16ed 0xf4c1df8d3b024a 0x4a43b88a65010e 0x146416941258012) (w 0x11bc6a385cf109a 0x4964cc812482f3 0x384151804f02f2 0x21ac2fb813902ce)) (q (w 0x279c434880b10ba 0x1e0406280070ec2 0x59e011884102ee 0x84416982c711f5) (w 0x351c05580a3109a 0x1bc092846f07b2 0x4a40b280e1009e 0x1c3b0880b10ba)))) (q (q (q (w 0x8c0bb8781018a 0x30c0b385a70ba2 0xa0441189e710d2 0x1382037c0091082) (w 0xd1a051c89f05fa 0x240eb40c380c6 0x59e00482c6824b 0x7aa0bbc00906fd)) (q (w 0x2453241798012 0x61600484b282fb 0x30f20c3c0091b0d 0x2408941958012) (w 0x66e0048c9e8227 0x11a0cec0090735 0x2448640478012 0x4260048108833f))) (q (q (w 0xfe2004c0090531 0x18a4466889b01ca 0x125427040e58c56 0x3cc046886a8357) (w 0xe1c6b540f380de 0x3e407e8291004a 0x89c343863905ea 0x27c3278659046a)) (q (w 0xac442e879b0f86 0x8c3c080f310d2 0x1bc00a8823018a 0x27e23380a6804b) (w 0xd42053c02500de 0x9ec199884d031a 0x372c077885719be 0x1d843d383db084e))))))) (q (q (q (q (q (q (w 0xacc3068687047a 0x31401180a710d2 0x9403780151046 0x3140118258814f) (w 0x29c03780151046 0x96012806f013e 0x210a037c5f30945 0x1642053c8190c22)) (q (w 0x93c31740ef8492 0x366c0be8ae881e7 0x3e61f18b0f0642 0x10645258019033d) (w 0x1aa407ec0e10c2e 0x1cc40e80c50272 0x216c17082070ef6 0x8c012800310a6))) (q (q (w 0xc043a140738002 0x3840f7804f01ee 0xb8400080c501ca 0x4a41108a98809f) (w 0x266417c80650332 0x56c3b986850ea6 0xb8429c820701d2 0x93c011803d009e)) (q (w 0x2cc3c2404f804a 0x209c0a381170eca 0x2ce432800101f2 0x2c3406a81730161) (w 0x4ea058c3e31256 0x12a405888270192 0x13c43280b310a2 0x4011824500e6)))) (q (q (q (w 0x408b8776809f 0x55c0a04073907a 0x9143ab85dd01c2 0xfbc170883d0002) (w 0x42c09f40b188ee 0x2c403281991782 0x11dc07280731332 0x211417088c51032)) (q (w 0x93c001804f1076 0x940798023004a 0x302c2d881be809f 0x1946be407385c2) (w 0x8f41fe8765061e 0x43c49986870ad2 0x2214062866b1242 0x1b8c1598073104e))) (q (q (w 0x13c24380151ace 0x9412780030046 0x1ce48488a8809f 0x13c40a3816501f9) (w 0x42e88861104a 0x146c073881a8163 0x292c2b9836b0a32 0x207c013873511ca)) (q (w 0xc05889e7103a 0x2314000824f1182 0x93c4608aa3014e 0x940278023118a) (w 0x13e53080368047 0x1c1c28e8b5f0979 0x11fc23e88d710fa 0xb7446d86870d16))))) (q (q (q (q (w 0xbe40a6866f078e 0x8c40908853108e 0x29e1708001048a 0x26bc4bc8a8d0ba5) (w 0x348c699817b0a3e 0x2c6122885b10a2 0x1e540a740a7814e 0x48441d884715f6)) (q (w 0x293405880a70006 0x9401180030316 0x213c0868824814f 0x62c35e40b190b2) (w 0x1e543ef881a8167 0x62c35e88c50162 0x20e2058c0db0006 0x2934592883b0556))) (q (q (w 0xc059818b0dc6 0x9401180a70162 0x132012c8330047 0x11b4089404d866e) (w 0xd142688c28814f 0x133426281a90af6 0x293427e83210316 0x205c28c851b1056)) (q (w 0xc12281cf00e6 0x8c00b8835057a 0x8c3ba4073804a 0x1ce011882900e6) (w 0x1b8c0128023002d 0x2c60128073090e 0x8c1cf8033106d 0x9412780731546)))) (q (q (q (w 0x24843f340338162 0x8c405e89910d0e 0x8c3ba80330162 0x5e00b88348067) (w 0x1ce11b816702f1 0xd64204857b0b49 0x30440b640b18642 0x8c00b80248167)) (q (w 0xd1419b84588193 0x33c07d80b106aa 0x2c612780030642 0x54c5e58ced0ba9) (w 0x1bc439a884b0ae6 0x146c46881310dca 0x20b441580270952 0x940018023105e))) (q (q (w 0x8c05880010566 0xfc42d98033004a 0x9e01188290192 0x11ac04980b90085) (w 0x1efc41580b3085e 0x16cc01980250046 0x20da013c0270192 0x8c4168c0b1a8a)) (q (w 0xcc01380250006 0xc945bf40278192 0x9c011800a8127 0x1e4415400b8192) (w 0x32441b85ef01de 0xc416882f0fea 0x940118027102e 0x8c4168c0b0016)))))) (q (q (q (q (q (w 0x1e606480250006 0x1d541e080410479 0x4ac29c8dcb093a 0x10bc02140418566) (w 0x20b440b80c50082 0x2c03c80330046 0x9400180270192 0x206c15688268047)) (q (w 0xd8c6e587648083 0x1844062842f0ece 0x9c01980230082 0x32403c87950566) (w 0x492005c00b004a 0x7746a44023810a 0x9e017800a804b 0xbe42d80cd1059))) (q (q (w 0xce43680cd1069 0x106284850d1489 0x2112021c25d016d 0xbd203cc829019a) (w 0x91410282e11a82 0x91463340b18182 0x20bc06688648167 0xabc1cc84068193)) (q (w 0x2c32383ce819f 0x1e143c3882681ab 0x6244d940db906e 0x1c8c309867907aa) (w 0x352072c00b0b1a 0x35607280c105c2 0x1c8c30983d50615 0x44a072c00b0b1a)))) (q (q (q (w 0x2e6c236875500aa 0x6c06685a70eea 0x39405c80c501b6 0x1c7c383872111aa) (w 0x1634391861303e6 0x61c41440e78016 0x31406d801b019a 0x7cc07380e50172)) (q (w 0xbc2c687230c26 0x33441540e58016 0x39401940e790a2 0x2a06ac00b01aa) (w 0x3ea06ac0d51982 0x2fe401b8b8d17e6 0x333c06440e58506 0x2c06a850f0a16))) (q (q (w 0x1c8c33c88de81ab 0x35600080d481df 0x2c48981e117ed 0x20743c3877a81e7) (w 0x3e605c80c5017a 0x3f62c4890f01e5 0x3e407e410d8016 0x36a07ec00b10b2)) (q (w 0x2e406280bd01de 0x1624391861301e6 0xce4141800b019a 0x2092087c0d501fa) (w 0x43c08680c51612 0x1d4207ec0d501fa 0xabc65e8993028a 0x184c07980c5102e))))) (q (q (q (q (w 0xa0c06a85890e46 0x2c12280fd105a 0x1c8c0a580b681ab 0xbc07c85891226) (w 0x2de000800b10a6 0x412286130085 0x21f427980408087 0x1c8c38c80ef0086)) (q (w 0x2dc00585890672 0x26540e3404181aa 0x12ac0ae84f30252 0x1ecc5a280e70eca) (w 0x1e145848827018a 0x16243918633004e 0x2dc19c80410192 0x400580cd01aa))) (q (q (w 0x1061ec82d4804f 0x1ecc172837b109d 0x2c2441280c511f2 0x184c33c8861101e) (w 0x2c01985890e46 0x9e06a802710b2 0x1ecc4898d971055 0x10c06a40b78016)) (q (w 0x16243918027105e 0x35046d340438016 0x1fd405b80c11982 0x2c41b801b105e) (w 0x9c41680d50086 0xbd415280b2804f 0x407b82e1019e 0x2e406280da8087)))) (q (q (q (w 0x402180c901be 0x19e434781f30d62 0x226c39186130c66 0x2c06685890e2e) (w 0xa941304043804e 0x91456e8001055e 0x76c16d82608167 0x2cc39682f51326)) (q (w 0x184c319868f01be 0x19e41228add0002 0x2ce00585890e46 0x29c02082371379) (w 0x29e0328dc70252 0x20da05bc82f0165 0x10c05b40c18036 0x30643b24043804e))) (q (q (w 0x9c43080b2816f 0x16c04140278086 0x32a021cb1306d6 0x1c6444588210002) (w 0x20e00580270b12 0x2ce3c280cd0ee9 0x18cc3fd86b10a2d 0x1cb439181db0d1e)) (q (w 0xacc00587ad0b12 0x20c00080c9004e 0x6c41340838016 0x33e13d8c3a8197) (w 0x206206acbf305d1 0x36e41d88291612 0x308c44b808f0355 0x23e09584610412))))))))) (q (q (q (q (q (q (q (q (w 0xe405c8015073e 0x37e01380c50016 0x317c208827301cd 0x37c05980cb08c2) (w 0x2e401382b30016 0x2c205ec0bd018a 0x36c3478679128e 0x162439187170e3e)) (q (w 0x2f441e87f900f2 0x20e041800b018a 0x162439186130fcd 0x2e04180270016) (w 0x3062013c0410085 0x10dc09940438062 0x1b243c14083888e 0xcc4308bed01ae))) (q (q (w 0x70a058c00b106a 0x1b240d9805906de 0x20d205ec00b05c2 0x2c60588843002a) (w 0x9ec19d805d06a9 0x17600583210536 0x163417081cb0e2d 0xf9410080bc818b)) (q (w 0x1a3c170805905f2 0x3dc4a387230cf2 0x36e2c687171136 0x14dc2698ba30ab9) (w 0x1d540cd80650bd2 0x251c06d88371a3e 0x163438f87070e2e 0x15ec25386f91052)))) (q (q (q (w 0x25fc28c852d0aea 0xc8413d80cf0ea2 0x2c402e8163095e 0x2c15d40db8016) (w 0xb7c566898881bf 0xbe43ba828b056a 0x2b44118840f1b4e 0x18cc34787f50b06)) (q (w 0x20bc005858d0e46 0x2c606f80b101b6 0x2c06dc0e30345 0x2c05882c281c7) (w 0x492058c0df002e 0xdc02340ef8122 0x2c190827b0dce 0x3e629c81cc81e7))) (q (q (w 0x17428c882f0c05 0x40588539019e 0x1d4207ec00b02c6 0x12bc07e805d04f6) (w 0x61207ec00b02c6 0x4a408280650076 0x347c059875501ae 0x146438f8707018e)) (q (w 0x2c42d980cf0d5a 0x25fc2be805d106e 0x1e4005816304f6 0xee2c4800101fa) (w 0x16402ec2e104c9 0xb0c079803a80b3 0x13cc088403b8016 0x7b40c2802f0a92))))) (q (q (q (q (w 0x5640a287f702d2 0xa8c06b811f04ee 0xfc44cf872d0166 0x1c8c34789910ca6) (w 0x2c05882310b0e 0x1e406b808e819f 0x33a047c00b0166 0x2c161803b15a2)) (q (w 0x1da2067c0e30077 0x10bc3ba84cd0a32 0x30a420480d704da 0x293402385a50af6) (w 0x2c42d9832109fa 0x37c067800b0076 0x11e2cc84c68077 0x2c542803f1361))) (q (q (w 0x2c65c38124807f 0x6b2067c42710ad 0x37e29c80f902f6 0x3aa007c88b001d) (w 0xb3462c83ed01a6 0x1dca079c00b0756 0x17dc07980fd8d92 0xe4412881f090e)) (q (w 0x58c01d801b104e 0x84c07741058016 0x27440438d191682 0x454094817d0082) (w 0x58c4cc828908de 0x3f4043c00b00ca 0x41421786a90ea6 0xe441282e1103e)))) (q (q (q (w 0x30fc01d801b104e 0xec00d8817104e 0x191429c817e81df 0x2a744d48a8d172e) (w 0x77421e843b0386 0x33c40fb40fd8016 0x3f44bb849108fe 0x2c1417a84d71162)) (q (w 0x1a3c17080f7133e 0x233439186330cf2 0x235438b889b0e32 0x28207ec5890e42) (w 0x17dc01d842f01e6 0x8dc01340a1890e 0x4a420e8091024a 0x22d405c80fb0136))) (q (q (w 0xf041e181f70eca 0x28424584911a26 0x135c3c880b30756 0x58c07e883710ca) (w 0x233439186330036 0x162439088d50e32 0x246005803b01de 0x7841d381ed0a89)) (q (w 0x250463880250612 0x305c61b8cc10462 0x2ce442a80290dfa 0x18cc32987070122) (w 0x1624391871f0d1e 0x2d2012c00101de 0x2c466888b13f6 0x22c07f82708123)))))) (q (q (q (q (q (w 0x2a9c59881e88143 0x379c347888b0052 0x21a205ac6d90d9e 0x17dc217843d01e6) (w 0x208c41984870ba2 0x21c07940ef8076 0x3aa043c00b02c6 0xeac2be857b036e)) (q (w 0x1e4418340f38016 0x1a1c367899f01ff 0xa8c154847f0122 0x21a42ce84e31176) (w 0x3bc3548761010e 0x17dc13d816310ba 0x2bc441984870ba2 0x2c01d882305c2))) (q (q (w 0x301c2fe8db88123 0x185c6f380210f22 0x36e2077c43f01c2 0x18cc34686d90f22) (w 0x1ea077c0ef0c62 0x10fc35480ef0786 0x2bc4048878119a6 0x217401d882305c2)) (q (w 0x61467b84e080f7 0x2c2d389990336 0x17345db852b0123 0x21a441985a7059a) (w 0xec411842f087a 0x416005807b10d6 0x3cc4d0815f0121 0x58c4348833059a)))) (q (q (q (w 0x233c44640918016 0xc3c28c859f1262 0x3ce26484c713be 0x15d42bd809d0835) (w 0x58c1d5805701e6 0x17e4419800b04f6 0x208c24380910b66 0x21ac13d885d0076)) (q (w 0x24202bc10500f6 0x11c13a409184f6 0x67c2bf857b0e92 0x58c1d580eb01f6) (w 0x20cc00580c304f6 0x15c05c80910b66 0x94000807b10d6 0x13945ef8580808f))) (q (q (w 0x9ec1d981fd0016 0x15e41988690b4e 0x3c40cd808b024d 0x3ac1658177058a) (w 0x15c006800501ea 0xec0b188691066 0x334c21f80ed0016 0x1ec43580470f02)) (q (w 0x217401d88230002 0x379403e4047804a 0x1a3444d862d11aa 0x267c57886850d12) (w 0x208c000823105c2 0x11c012885d0076 0x66c050818480af 0xdf407581690afe))))) (q (q (q (q (w 0x2b44261811f000a 0x11c4348833059a 0x2c012805710d6 0x61410984da800b) (w 0x189c094872700e2 0x47c25c83c10ec2 0x2b442fc8b1f1a26 0x11c42e8487016a)) (q (w 0x10f42d9805710d6 0x9401d8823000a 0x3c45a407b8016 0x1e4444786870786) (w 0x8c405a896b163e 0x1421e807b0546 0xec411800100ae 0x16012804710ba))) (q (q (w 0x301c59c8443130d 0x233431688d51bca 0x1a1c344868d1136 0xb844cf8af10d0a) (w 0x84c583400f8462 0x14642f480851422 0x14c4265819b024a 0x3ac192836d006a)) (q (w 0x9bc2bf824d0496 0x21a42d382770726 0x48a01ac00b1066 0x2c2908271001a) (w 0xa840118126801b 0x3413380dd015a 0xd40b4816b0336 0x21a42d38781087e)))) (q (q (q (w 0x2c01d88231066 0x49c31a8bd6801b 0x25ac0cd80850d0e 0x3415182cb02ee) (w 0x2b44118800f10d6 0x1c3b0885d095e 0x146698781087e 0xec4118869008e)) (q (w 0x3b2003c00b004a 0x2174003800d887e 0x143c08cd30002 0x16012803b1046) (w 0x292c1b581fd09c9 0x2c27e800791ca 0x344c3688c1a801f 0x1e00580068047))) (q (q (w 0x205a012c00b00c1 0x11e00780358076 0x15e00580db0009 0x61202dc05b0655) (w 0x1c419b89d10426 0x16c0858d9109c2 0x16e00581290026 0x16c27c802506d5)) (q (w 0x2c0948013004e 0x1dd405f800c8027 0xf0c45a841d0026 0x2c7c5d287910782) (w 0x8c4178755016a 0x11c41b8017087a 0x3c02b817b01be 0x3c4168001000a))))))) (q (q (q (q (q (q (w 0x9d2002c0050006 0x2c06b400d8016 0x4e00580d0801f 0x362011c00b04d5) (w 0x2c12640258016 0x15e0058154808f 0x92a02dc00b04c5 0x2c0b540618016)) (q (w 0x1ee00582cc80e3 0x5da03ec00b0695 0x2c1d540918016 0x28600583b6813b) (w 0x1002056c00b0385 0x2c3d540b58016 0x30e00584288173 0x612068c00b08ad))) (q (q (w 0x2c27240d78016 0x36e005849881b3 0x34a06ec00b09f1 0x2c0cb40d38016) (w 0x266005809881db 0x58a078c00b04d1 0x2c0b740f38016 0x416005816081eb)) (q (w 0x31fa085c00b05fd 0x2c004410d8016 0x2e005801c8013 0xfa00ec11907f1) (w 0x222c44d850b0106 0x1c6438b8be3119a 0x401d80390b12 0x1e0201fc2e1000a)))) (q (q (q (w 0x82c44a408397fe 0x15f42cc800c821f 0x1c419280d9099a 0x4ac04c8c5d01ba) (w 0x27dc1fd411191ca 0xb401081750227 0x267c07082210c2e 0x1d5c032808719aa)) (q (w 0x19e431988cd052a 0x17dc39187190d1e 0x174400085830b12 0x9ec079803b1032) (w 0x38c4204087800a 0x21e0028087022b 0x37c41d4117987e 0x1408b88410006))) (q (q (w 0x21e0028843010e 0xea42b6801d1129 0x14446e284d517ce 0x5ec00589470a72) (w 0x3cc01f80868017 0x76002811504f6 0x262c50981d5021d 0x13cc29b83690742)) (q (w 0x16cc2e8815d00be 0x20ec255889b0b3a 0x194c38c88cd0016 0x21c2c487170e46) (w 0xec40c883d003a 0x2e00284af0002 0x210400180f91075 0x21c2ce801d0016))))) (q (q (q (q (w 0x2e0028829000a 0x8d444f80430eb5 0xb8406288591282 0xfc021c00b003b) (w 0xc202fc27b01e6 0x88460c812d1a32 0xa544cf87a70ec2 0xf141d78094810f)) (q (w 0x1ac1e58096812b 0x2882035c095112a 0x1d8411a806b00a2 0x168c44f80311832) (w 0x188c4488b8f0ad2 0x1a1c345889b119a 0x21c3c08cd30d0a 0x217443482e1013e))) (q (q (w 0x4bc14a876080d7 0x20c3a181030d1e 0x174417088910be6 0x215c035859d0b66) (w 0xec257805f1046 0x2c07180050002 0x17fc662831280bf 0x225424086c30d96)) (q (w 0x15a42d184d30752 0x23342eb8b8f0ace 0x1c5c44d89470e32 0x32035c5390b1a) (w 0x2d40c0812500c2 0x174406a805e80c3 0x215c128885880bf 0x10c005805f01be)))) (q (q (q (w 0x25637188688087 0x10e2e880d50085 0x44204bcc3f00bd 0x16cc42b877b09fa) (w 0xec04b8253064e 0x8c4021859d01f2 0x174406a800b00be 0x3cc646802c8017)) (q (w 0x1d54032827b05c2 0x1624391868f052a 0xc3c57e800c805b 0x12ac0c080f10122) (w 0x15ac2b88891105a 0xb40ba89710486 0x20d433c88cd1136 0xfc39187190e2e))) (q (q (w 0xd4170827b0b12 0x20ca016c0f30016 0x2c4194035802e 0x30fc016c0e3005a) (w 0x10e0ff8832807f 0xb401a859d01f2 0x208a005c00b007e 0x1e4420402d8196)) (q (w 0xc402880b6807f 0x6bc58e889f0c0e 0xcc04f8cdb0166 0x1624391868f0192) (w 0x1e13d800680a3 0x1c02fc0c11065 0x1e071800b0076 0x25e422801b1081)))))) (q (q (q (q (q (w 0x1d941ed812d00dd 0xbc329817b1836 0x14406a87230b66 0xb4000801b0b0e) (w 0x140058097000e 0x2409b406f8076 0x292c1b5812b034a 0x2ec4178400991ca)) (q (w 0x1a142658a950af6 0x1e0433989450a32 0xdac03883250012 0x2544728a4b15a2) (w 0x21ac06784cf015e 0x25c003802d00de 0x1be01d80050016 0x1bc005803b00bd))) (q (q (w 0xdac0fe80d880df 0x27403784fd11ca 0x112c347833e812f 0x42442189450572) (w 0x1bc04b877719aa 0x2c422803b1032 0x1a1205ac007000a 0x20611882f90102)) (q (w 0xdac33980710125 0x94447284fd0dc6 0x292c01d8827000a 0x1e1405a800700de) (w 0x2d2003c00b012e 0x1e003806f055a 0x1600380051051 0xab4003800b106d)))) (q (q (q (w 0x1242002c06f000a 0x18a435a86cd03ee 0x2e069800c800f 0xdaa01ac0c10069) (w 0x2f2009c013004a 0x2e41f28cc100b2 0x1c8c38b868f1136 0x208c012c58705c2)) (q (w 0xee00288c5103e 0xec419882f0049 0x23144144025800a 0x492012c0251032) (w 0x8e411b81350b56 0x274013803b800a 0x1664cc807b0252 0x3f2037c43b0d5d))) (q (q (w 0x1400080718172 0x4a44cc80268127 0xc540894027813a 0x6bc15386070312) (w 0xbd441c877719aa 0x2ea04bc00505c2 0x210c69f8be3196e 0xf941108097004e)) (q (w 0x233433c8cc1133e 0xb8441c87191116 0x1c8c34782950eae 0x461b80050b12) (w 0x1ac2c487230d1e 0x226c07b809305c2 0x401285890e2e 0xee01d802680d7))))) (q (q (q (q (w 0x27407581050015 0x1ec62c807d0af2 0x2e217843d10d2 0x22ec151803b10d1) (w 0x3fc17c403b9376 0x1ccc154868f11aa 0xb8469f84e30e6a 0x1f402c886880fb)) (q (w 0x1aa43b0803b08fe 0x217400085f70016 0x17444208af1109a 0x2e9a005c00505c2) (w 0x35dc48286071bce 0x22ca01dc43f054e 0x166170887903ce 0x6d201dc2b50075))) (q (q (w 0x1a1c34688cd11aa 0x294401d80ee80fb 0x226c02c807d05f2 0x21e423f8007110e) (w 0x2c3c08cd3087e 0x210417080b915e2 0x94035885d109a 0x1c2003c0050002)) (q (w 0x20cc01288290fea 0x22b2003c005000e 0x1a005c315136a 0x1405c80258216) (w 0x20e404480248077 0x1c001803b1076 0x2440584007800a 0x1c072801c804b)))) (q (q (q (w 0x21c04a401d987e 0x1a1201dc007090e 0x215a01dc03b01d2 0x74003803b01ca) (w 0xec06f80ce8077 0x3940a8401d803a 0x332409e82a91a22 0x14fc347888b1136)) (q (w 0x1c6438b850b0a82 0xe42c48be30e46 0x400385d1002a 0x174170859d0b66) (w 0xe661f801d000a 0x208c041812f0205 0x16cc2f98007002a 0xee14a87610ba2))) (q (q (w 0x1c7469f884b0175 0x1a1c44d888b1526 0xec28d859d0d0a 0x217417080151046) (w 0x400e8039109a 0xc200ec005000e 0x1c018c49b113e 0x53c2f885c7006e)) (q (w 0x42c00e4039800e 0x1407c88468077 0x19345b189ea80b3 0x14fc53589fd0096) (w 0xb4415b80150a82 0xb8406f8abf12aa 0x8c428d8643000e 0xc000803b00b2)))))))) (q (q (q (q (w 0x7401c859d0b06 0x16a403a84e0803b 0x1d1c04285cd004a 0x346405580a908e2) (w 0x202417c82a30442 0x161c391868f07b6 0xb8440a8755025a 0x1940028007003a)) (q (w 0x20d441988150eaa 0x1e170801d002e 0x15c00f810d1639 0x21f430283890c7a) (w 0x1c6415482b7120a 0x14f420f85410a7e 0x299c5f18c4d0b0e 0xb8441787f51066))) (q (q (w 0x7441580070a36 0xe8c0804025800a 0x41c03f822d0552 0x12a45ba86b71896) (w 0x94001882d0a72 0x20ac003859d0a36 0x14170801d105e 0x22463e8042800f)) (q (w 0x7441580070462 0x18f402b4007800a 0x68200ec02b0c0a 0x8c1208b9d0636) (w 0x2132011c4bf0be2 0x96003800501ce 0x36fa01cc00f014d 0x27fc62b8b1d0aae)))) (q (q (q (w 0x10d434f87bb0c0e 0x1dd42218db9035e 0x32438c887d0072 0x251c56387230d1e) (w 0x2e6c3aa84a90e2e 0x1c7c383872111aa 0x20a441b85a70b0e 0xe60008007007a)) (q (w 0xe401dc45f01b5 0x14019803d106e 0x17fa01cc025000e 0x12e32d843115de) (w 0x1d942178073004d 0x15e00389d70916 0x27fc13c855b1281 0x108c2108b990e1e))) (q (q (w 0x2a0c2fb8057090a 0x1a743618c570662 0x1bc56380b30096 0x12a4000803f09ae) (w 0x1c5c4a38719119a 0x942c3872111aa 0x4028800710ca 0x6c436802d006a)) (w 0x1ac0070072 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,67),(1,2040039),(2,229),(3,127),(4,9408852905717879046301),(5,107606942186582413404176389),(6,103366039732372),(7,14295474325),(8,1148541614333001848),(9,14295408774),(10,15101255893),(11,16711860348),(13,17114497145),(14,32039080131703915155882021),(17,76473745596118427521163449),(18,2031716),(19,1139528915037167761),(20,3317764),(22,136353669955668),(23,126452293902438),(24,1153060607929016528),(25,138546921832569),(26,1116960885429821480),(27,15101280465),(29,1148557008503054549),(30,16980304085),(31,136354475262048),(32,14631444625),(33,14362280038),(34,117658214178877),(35,1466515),(36,1148554809479798932),(38,113810594660487),(39,1153045213692035229),(41,111227079015748392039858284),(42,1148544910317723688),(45,12416606357),(47,136353804877950),(48,626469901719294866202094108712),(49,9195003944),(50,9731907624),(51,9408960999258512924792),(52,633902378433310098131636617372),(54,193522435891277),(59,59243748473242993550229637),(60,123153759019104),(61,16980091037),(62,11843287132413880868893),(64,1148536109392183337),(70,140204712927447),(71,959335997983424540),(72,16980091054),(74,138546787582048),(76,14429692036),(77,7674624743720103247912),(78,14429692051),(79,139103322169501),(80,9408979024651468054648),(81,1761484),(86,37480611392548597035008028),(87,1148557008637272279),(89,85770363674652),(92,15301615657),(97,120960709206173),(99,1697925785505513501),(100,8456708203),(101,116556689252436),(102,17114521721),(103,136353871233126),(104,14430150789),(105,10537312389),(107,140199410892957),(110,10537312390),(114,127008694263848),(115,125352782274660),(118,8458074321772828788301748465106973),(122,1126004373065261210),(125,9799016488),(130,11074052136),(133,2039848),(142,1535784104560721956),(146,12483674284),(161,14430150863),(164,4612149944718773788701),(167,138555177050236),(178,695760387152848218685830610964),(184,1067413591336665168),(185,139103053717710),(193,127004801294376),(199,1603336999258169389),(200,123709353599123),(201,8560302679977849061511),(202,1148557008704381148),(205,17114325164),(206,8302016736098920956061),(210,1148541614736203933),(211,75566202636138020875944085),(215,222122824515613),(222,1603336999258464333),(233,68727597604893),(261,1531332183590658133),(266,140204444491995),(267,38085258954455229361668140),(281,1139532216122646624),(283,97318524297256),(285,32039855012066195602448388),(286,21475328017),(297,116556286443604),(298,140754603000027),(321,15638257704),(323,63145591744317556652720310465176707138),(327,1116978477884440661),(374,7674737338108901113989),(377,1071984270166253608),(379,1697913691145994287),(395,1459212463857246212),(420,123709353599109),(435,15053020595190753755202),(437,9798992004),(533,1711436585126076507),(545,193520556679197),(556,121510330744989),(573,140752589545632),(598,15436906723),(619,4464589500730231504925),(624,14631420108),(659,14021128846212858257453),(682,139654017433774),(739,139104932864219),(783,3318029),(787,74961075454361527884324984),(793,3547417),(797,3547421),(813,14499618272979467206722),(815,1842030525603495980),(816,14942340130748496445506),(825,563009332753801245),(839,3547457),(843,3318085),(881,138555176222816),(899,3481969),(918,8120664112),(931,15906668685),(935,563009333223718953),(948,563009333223563293),(959,202316515500080),(965,1878069770868924493),(968,193520556744781),(979,1116968032187777040),(980,1148557009912381655),(990,11806393625021249724420),(1004,1878069770868719652),(1006,1013431426018943109),(1028,8120680508),(1034,8120680465),(1071,1860040527677202491),(1086,3416421),(1093,3416445),(1106,3984960646211441074212),(1114,38085074455495893286748226),(1125,968365188880334983),(1126,3416405),(1130,3514721),(1138,1761415),(1167,120410818715796),(1186,175930249388061),(1187,3383655),(1193,1148557008301629628),(1202,117111746961556),(1218,15385147566807593812028),(1224,175930249445405),(1228,139102919516317),(1251,563016480653590596),(1259,193520556818449),(1269,26642759684),(1282,14610298737421724516418),(1317,1761427),(1324,4058770141607283261478),(1360,1017935026518900883),(1374,15053020599039849799746),(1379,13209454080476299665487),(1384,16644513833),(1388,1261054080252944392),(1399,1531279404817883141),(1405,139104932864184),(1412,15503909077),(1421,1657384042876239951),(1423,1585335794821406800),(1426,140204444491960),(1448,1071984270166999255),(1454,119688268305299409180672066),(1464,76170591758968490734878868),(1474,9335169515514481582200),(1477,59380138213393),(1485,111234163051921928396480529),(1490,1585335794821480533),(1509,1603350193733673028),(1520,1603340847884836900),(1545,127008023134415),(1579,13209336990734614282318),(1581,1842126184927215624),(1582,123708816752797),(1592,222108462866476),(1600,1603336999258267693),(1632,991279),(1645,1144000075715485717),(1654,196819494387759),(1657,202317387915312),(1660,140752589553821),(1673,193520556802065),(1679,202317388062737),(1702,140203236384913),(1725,175926021578769),(1748,222122824515644),(1749,71950226139749677850309261346683961360),(1755,123323420585954960468361245),(1756,96717976684280812919078941),(1759,1603340847749865477),(1763,140202431127709),(1782,9335169523762027266236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752573 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x21ac41980a110d1 0x35a01cc007006a 0x9c025c09b046e 0x123c028c7610782) (w 0x27407d886b13ae 0x1442484057800e 0x15c45a84311a26 0x3ec435885d0f22)) (q (w 0x1460038833013a 0xbe44f585591b7d 0x1a746408c5718e2 0x196c5028da918b6) (w 0x12a40de866106ce 0x320442f80ac80b3 0x176367887d0d9a 0xbec3b08221004d))) (q (q (w 0xf8402c406b847a 0x1b3c43e863300ba 0x217400080510db2 0xfc3c0806b005a) (w 0xe467684cf015e 0xd4419886b10d2 0x16600380250952 0x134c6f683a902e1)) (q (w 0xe8429d83c3170a 0x2bc01f84a900b2 0x20cc4358025099e 0xd4434878100f6) (w 0x9c3b04059800e 0x1443bf8221046a 0x251c46a870100ae 0x43c080590dde)))) (q (q (q (w 0x133c057803f005a 0x20cc43588690072 0x472013c007006a 0xa418a8aef003e) (w 0x10fc0d7816501c2 0x21740008027017e 0x133c057803f005a 0x21ac43480250072)) (q (w 0x7e00380351066 0x23543c08ac700a1 0x1a14346807d128e 0x133c057803f003e) (w 0x217401284a90002 0xd4419886910d6 0x7e0038039005a 0x10ac56c80210475))) (q (q (w 0xfc428d89c700da 0x18cc38c888b0192 0x1c5c4a38ac70e46 0x161c39088d50952) (w 0x10f41434021800e 0x222c46687230d1e 0x161c38b89470e32 0x9c010802c804f)) (q (w 0x1c012801f0002 0x10441878bca8043 0xc5a013c461001e 0x2f8407683830056) (w 0x31c434b851b1796 0x264417a82f7031e 0x5401380b3008a 0x1a3c06484a907e2))))) (q (q (q (q (w 0x161c38c887d0e46 0x13c2514027800e 0x74c059812b0be6 0x16cc013802d0036) (w 0x8403c8025003e 0x11640614021800e 0x2dc40238aa0804f 0x2394009836b0816)) (q (w 0x3441f18143004e 0x4e41985b3002a 0xa615482db05e9 0x189a01ac2df1af5) (w 0x1c435809d0096 0x9543b087a70082 0x10f428d85f91716 0x20cc43585b3090e))) (q (q (w 0x7c0108013005a 0x1c26784ad004a 0x67420c4025800a 0x9401f812b034a) (w 0x1c010883310d6 0x12b4009802d051e 0x1c010801f099e 0xf40164013800a)) (q (w 0x155200fc007106e 0x232c179804d0116 0x2741b580fb0306 0x39401f84d70166) (w 0x1c41b88650506 0x1c010c01310b6 0xc7c60984e0804b 0x2d44275806100ee)))) (q (q (q (w 0x34c006857d0afe 0x135c059807b1332 0xa0c0728339007e 0x94003810500c6) (w 0x20dc009885b003e 0x2c2442d401f90ca 0x9600388370026 0x1c01280210059)) (q (w 0xd4c10588b48043 0x2e9458f83c1074a 0xa0c0728339007e 0x4c42d886500c6) (w 0x1e2c0108007106e 0x1c012802c8043 0x7e003801e804b 0x233400f802110d9))) (q (q (w 0x162439088d50e32 0x14003802510a2 0x64c1b5401f8002 0x247c4b2834901f6) (w 0x86141800f0322 0x10402a809b01ad 0xb6c056402580ca 0x205411e851b03ca)) (q (w 0x943aa80351a3e 0x33400d80b31b8e 0x1c8c347871f0e0e 0x1c07380c90b12) (w 0x2af458d4025800a 0x46c07a40359b72 0x884092819b014a 0x1384029855f0a5e)))))) (q (q (q (q (q (w 0xd7c20e82170082 0xa9c32f8db7006a 0x146404885a7056a 0xe600280070e8e) (w 0xd421a84251b55 0xb6c116865f1b6e 0x146401c88090e5a 0x1540b980911bda)) (q (w 0x187c3aa80651a9a 0x110c66081af1736 0x9406380330b4e 0x1a3c31d88d50e0e) (w 0x162439187210e3e 0x32400d80cd090e 0x960038013005e 0x89c3ec801d1309))) (q (q (w 0xa428d82b90a4e 0x76445887d1322 0x7401982330329 0x161c39187190d1e) (w 0x9403c80210166 0x7c066801b0002 0x39c009802f0192 0x9a00ec005000e)) (q (w 0x4c067401f8286 0x4e085801d1066 0x211200ec0050172 0x1400380130172) (w 0x1c00e80788043 0x20a401e8842804b 0x9e00980050172 0x5243bb801f1051)))) (q (q (q (w 0x20e442080031076 0x9c0128001003a 0xca00fc0050026 0xa8c003883712a6) (w 0x252012c0150e5a 0x14243886b0076 0x4c1188025000e 0x117c0118afa804b)) (q (w 0x7c0028025029e 0x1c243808e8047 0x161c391868f128a 0x33cc11d40258026) (w 0x26143ec87070056 0x10e422686870d16 0x1e0415c8769128a 0x2134008851b001e))) (q (q (w 0x8c4012886b10ba 0x14009801f0046 0x3c3ba4011800e 0x10c41580490292) (w 0x4c2c18015106e 0x40088007000a 0x2062007c023003e 0x14009800f0172)) (q (w 0x2bc2d381a68023 0x1dca00ac005095a 0x54412814919f2 0x854592805b006e) (w 0xc00885ef0092 0x209c129881b0fe2 0x4c007802d0196 0xfa007c007000a))))) (q (q (q (q (w 0x4c00280070172 0x561f8800e8023 0x336c059800b0f79 0x1c8c347881310ca) (w 0x163438c887d119a 0x1c007801310a2 0x1f7424f400b800a 0x17cc1b5801f88f6)) (q (w 0x4409588e5013e 0x21ac02f800b013a 0x21a2005c015000e 0x2c008801b011a) (w 0x6741764023802a 0x240958099006e 0x1e040d288e51496 0x8c28d8ad10ce6))) (q (q (w 0x2c00d8011109a 0x1400a8013001e 0x1c00a805e8013 0x7c04c40098012) (w 0xdc018400b8256 0x204c0a486e30b8e 0xc42d848710a2 0x1e1400280070026)) (q (w 0x1c00480210016 0x4ac62e80a28017 0x17c40a781490f0a 0x8442888130016) (w 0x1c004800310b6 0x1ea2005c0050026 0x15e400640118006 0x1d3c16c82a30bd2)))) (q (q (q (w 0x239406e80130102 0x344f58b5c801b 0x1ddc0a285370a76 0x146c0a488a514b2) (w 0xdac00c8011012a 0x12a40bd88e51496 0x20e441e883b0462 0x3c2c18003003a)) (q (w 0x2c00480050026 0x19c03440018002 0x17bc2c18003011a 0x54004800b0002) (w 0x744144001800a 0x33e43ba40038002 0x85401b851b0ce6 0x5c41b882b0bde))) (q (w 0x4c00180090002 0x38005001e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h11 h12 h16 h27 h28 h32 h44 h52 h56 h58 h59 h64 h79 h91 h100 h108 h111 h120 h122 h123
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u9 := (R u27 (R u12 (R u11 Z515 11) 12) 27)
  have u15 := (R u27 (R u12 (R u11 Z518 11) 12) 27)
  have u3 := (R u27 (R u12 (R u11 Z520 11) 12) 27)
  have u43 := (R u27 (R u12 (R u11 Z522 11) 12) 27)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752573 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4090,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1133 21),Z2148,Z3321⟩,⟨(R u79 Z331 79),Z1435,(R (R Z2404 u15 15) u43 43),Z3604⟩,⟨Z699,(R u37 (R u1 Z1672 1) 37),(R u100 Z2689 100),Z3826⟩,⟨Z969,(R u37 Z1908 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3958⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4119,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1182,(R u37 Z2287 37),Z3388⟩,⟨Z400,Z1496,(R Z2485 u111 111),Z3649⟩,⟨(R (R u79 (R Z773 u75 75) 79) u111 111),(R u100 Z1752 100),(R u56 Z2767 56),Z3863⟩,⟨Z1017,Z1958,(R u57 Z3112 57),Z4000⟩⟩,⟨⟨⟨Z87,Z4138,Z87,Z87⟩,(R (R Z1234 u96 96) u120 120),Z2343,Z3495⟩,⟨(R u12 Z473 12),Z1525,Z2583,Z3747⟩,⟨(R u85 (R u65 Z873 65) 85),Z1809,(R u56 Z2815 56),Z3885⟩,⟨(R u21 Z1057 21),Z2011,Z3187,Z4020⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4158,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1316,Z2368,Z3540⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u32 (R u27 Z1560 27) 32),Z2632,Z3780⟩,⟨Z923,(R u37 Z1880 37),(R (R u56 Z2883 56) u64 64),Z3915⟩,⟨(R u21 Z1081 21),(R u57 Z2070 57),(R (R Z3258 u111 111) u123 123),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4094,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1143 21),(R (R Z2164 u108 108) u122 122),Z3327⟩,⟨Z336,Z1447,Z2437,Z3616⟩,⟨Z710,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z3830⟩,⟨(R Z988 u91 91),(R u37 Z1913 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3982⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4124 u43 43),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u32 Z1193 32),(R u101 Z2311 101),Z3432⟩,⟨Z404,(R u32 Z1504 32),(R u57 Z2490 57),Z3665⟩,⟨(R u79 Z805 79),Z1757,Z2778,Z3873⟩,⟨Z1029,(R u37 Z1969 37),(R u121 Z3137 121),Z4004⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4142,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 (R u27 Z1248 27) 57),Z2347,Z3506⟩,⟨Z479,Z1543,(R Z2591 u122 122),Z3756⟩,⟨Z896,(R u100 Z1847 100),Z2850,Z3899⟩,⟨(R u85 Z1062 85),Z2026,(R Z3206 u122 122),Z4025⟩⟩,⟨⟨⟨Z247,Z4165,Z247,Z247⟩,Z1325,Z2372,Z3568⟩,⟨(R u79 Z648 79),(R u79 Z1595 79),(R Z2642 u123 123),Z3786⟩,⟨Z927,(R u101 Z1889 101),(R u57 Z2924 57),Z3942⟩,⟨(R u85 Z1105 85),(R u121 Z2102 121),(R (R Z3263 u111 111) u123 123),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4100,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1158 85),(R (R Z2169 u108 108) u122 122),Z3337⟩,⟨Z372,(R u21 Z1461 21),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3620⟩,⟨Z719,Z1729,(R u101 (R u85 Z2736 85) 101),Z3835⟩,⟨Z995,(R u101 Z1935 101),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3990⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4128 u43 43),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u56 (R u32 Z1200 32) 56),Z2330,Z3437⟩,⟨(R u65 Z441 65),(R u32 Z1512 32),Z2547,Z3689⟩,⟨(R (R Z829 u76 76) u96 96),(R (R (R Z1787 u3 3) u36 36) u43 43),(R Z2800 u120 120),Z3877⟩,⟨Z1036,Z1983,(R u121 Z3150 121),Z4008⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4147,(R u12 Z152 12),(R u12 Z152 12)⟩,(R Z1282 u91 91),Z2356,Z3512⟩,⟨Z495,(R Z1547 u96 96),Z2610,Z3760⟩,⟨Z901,(R (R u100 Z1866 100) u108 108),(R Z2854 u120 120),Z3905⟩,⟨(R u85 Z1068 85),(R u100 Z2042 100),Z3211,Z4029⟩⟩,⟨⟨Z287,(R Z1337 u122 122),Z2376,Z3574⟩,⟨(R Z669 u69 69),(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2675,Z3792⟩,⟨Z933,(R u101 Z1894 101),(R u57 Z2928 57),Z3948⟩,⟨(R u85 Z1109 85),Z2117,Z3302,Z4081⟩⟩⟩,⟨⟨⟨⟨Z35,Z4115,Z35,Z35⟩,(R u85 Z1168 85),(R (R (R (R Z2221 u75 75) u108 108) u111 111) u123 123),Z3352⟩,⟨Z383,(R u85 Z1487 85),Z2481,Z3641⟩,⟨Z723,(R Z1735 u36 36),Z2753,Z3859⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1939 101),(R (R Z3104 u108 108) u122 122),Z3996⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4133,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1220,Z2339,Z3456⟩,⟨Z459,(R u32 Z1516 32),(R (R Z2563 u52 52) u58 58),Z3710⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1799 100),(R u56 Z2811 56),Z3881⟩,⟨Z1041,(R u101 Z1996 101),(R (R Z3180 u58 58) u64 64),Z4014⟩⟩,⟨⟨⟨Z173,Z4152,Z173,Z173⟩,(R (R Z1310 u28 28) u58 58),Z2362,Z3521⟩,⟨Z505,Z1553,(R (R Z2619 u52 52) u59 59),Z3764⟩,⟨Z908,(R (R u100 Z1870 100) u108 108),(R u56 Z2863 56),Z3910⟩,⟨Z1076,(R u100 Z2050 100),(R (R Z3234 u59 59) u64 64),Z4036⟩⟩,⟨⟨(R Z295 u69 69),(R u27 Z1352 27),Z2380,Z3579⟩,⟨(R Z694 u16 16),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2682,Z3820⟩,⟨Z943,(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121),Z3953⟩,⟨Z1128,(R (R Z2140 u44 44) u58 58),(R (R Z3316 u96 96) u120 120),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z4091,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,(R u21 Z1140 21),Z2150,Z3322⟩,⟨Z333,(R (R (R Z1441 u76 76) u91 91) u96 96),(R (R Z2405 u15 15) u43 43),Z3613⟩,⟨Z705,(R u37 (R u1 Z1677 1) 37),(R u100 Z2693 100),Z3827⟩,⟨Z972,(R u37 Z1910 37),Z3052,Z3959⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4121,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u32 Z1187 32),(R u37 Z2290 37),Z3395⟩,⟨Z401,Z1500,(R (R Z2486 u108 108) u111 111),Z3651⟩,⟨(R (R u79 Z774 79) u111 111),(R u100 Z1753 100),(R u56 Z2768 56),Z3864⟩,⟨Z1020,(R u37 Z1959 37),(R u57 Z3117 57),Z4001⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4139,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1235,Z2344,Z3500⟩,⟨(R u12 Z474 12),Z1532,Z2586,Z3752⟩,⟨(R u85 (R u65 Z875 65) 85),Z1811,Z2824,Z3886⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u56 Z2019 56),Z3188,Z4021⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4159,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1317,Z2369,Z3563⟩,⟨Z618,(R u32 Z1562 32),Z2636,Z3782⟩,⟨Z924,(R u37 Z1882 37),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3916⟩,⟨(R u21 Z1083 21),(R u121 Z2093 121),(R Z3259 u123 123),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4097,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1144 21),(R (R Z2166 u108 108) u122 122),Z3328⟩,⟨(R u79 Z343 79),(R u21 Z1449 21),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3617⟩,⟨Z715,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37),Z3831⟩,⟨Z989,(R u101 Z1932 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3983⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4125 u43 43),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1196 32),(R u101 Z2320 101),Z3433⟩,⟨Z405,Z1507,(R u121 Z2516 121),Z3668⟩,⟨(R u79 Z807 79),Z1758,Z2796,Z3874⟩,⟨Z1030,(R u37 Z1970 37),(R u121 Z3138 121),Z4005⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4143,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1268 121),Z2348,Z3508⟩,⟨(R Z484 u9 9),Z1544,(R Z2592 u122 122),Z3757⟩,⟨Z897,(R u100 Z1848 100),Z2851,Z3900⟩,⟨(R u85 Z1064 85),(R u56 Z2027 56),(R Z3207 u122 122),Z4026⟩⟩,⟨⟨⟨Z262,Z4166,Z262,Z262⟩,Z1326,Z2373,Z3569⟩,⟨Z651,(R u79 Z1599 79),(R Z2644 u123 123),Z3787⟩,⟨Z929,(R u101 Z1890 101),(R u57 Z2925 57),Z3943⟩,⟨(R u85 Z1106 85),(R u121 Z2106 121),Z3291,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4101,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1159 85),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3339⟩,⟨(R Z375 u16 16),(R u85 Z1475 85),Z2475,Z3632⟩,⟨Z720,Z1730,(R u101 (R u85 Z2742 85) 101),Z3839⟩,⟨Z1001,(R u101 Z1936 101),(R (R Z3100 u122 122) u123 123),Z3991⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4130 u43 43),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u56 Z1201 56),Z2332,Z3439⟩,⟨(R u65 Z449 65),(R u32 Z1513 32),Z2551,Z3694⟩,⟨Z830,(R u100 Z1796 100),(R Z2802 u120 120),Z3878⟩,⟨Z1037,(R u101 Z1985 101),Z3158,Z4011⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4148,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1288,Z2358,Z3515⟩,⟨Z502,(R Z1549 u96 96),(R (R Z2615 u52 52) u59 59),Z3761⟩,⟨Z903,(R u100 Z1867 100),(R Z2855 u120 120),Z3907⟩,⟨(R u85 Z1069 85),(R u100 Z2044 100),Z3231,Z4031⟩⟩,⟨⟨Z288,(R Z1338 u122 122),Z2377,Z3575⟩,⟨Z671,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u100 Z2676 100),Z3814⟩,⟨Z934,(R u101 Z1895 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3950⟩,⟨(R u85 Z1110 85),Z2126,(R (R Z3312 u96 96) u120 120),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4116,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1170 85),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3357⟩,⟨Z392,(R u85 Z1488 85),(R (R Z2482 u108 108) u111 111),Z3642⟩,⟨(R u79 Z752 79),(R u100 Z1749 100),(R u56 Z2764 56),Z3860⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1940 101),Z3105,(R Z3997 u43 43)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4134,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1230 u96 96) u120 120),Z2340,Z3458⟩,⟨(R u12 Z470 12),Z1518,(R (R Z2565 u52 52) u58 58),Z3712⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1800 100),(R u56 Z2812 56),Z3882⟩,⟨(R u21 Z1044 21),(R u101 Z1997 101),(R (R Z3181 u58 58) u64 64),Z4015⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4153,(R u100 Z174 100),(R u100 Z174 100)⟩,(R (R Z1311 u28 28) u58 58),Z2365,Z3522⟩,⟨(R Z506 u76 76),(R u32 (R u27 Z1554 27) 32),(R Z2620 u59 59),Z3775⟩,⟨Z920,(R u37 Z1875 37),(R u56 Z2869 56),Z3911⟩,⟨(R u21 Z1077 21),(R u100 Z2055 100),(R (R Z3236 u59 59) u64 64),Z4037⟩⟩,⟨⟨(R Z296 u69 69),(R u27 (R u11 Z1355 11) 27),Z2381,Z3598⟩,⟨(R Z695 u16 16),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u100 Z2683 100),Z3823⟩,⟨(R u27 Z945 27),Z1905,(R u121 Z2942 121),Z3954⟩,⟨Z1129,(R (R Z2141 u44 44) u58 58),Z3317,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4092,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1141 21),Z2152,Z3323⟩,⟨(R u79 Z334 79),(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R Z2408 u15 15) u43 43),Z3614⟩,⟨Z706,(R u37 (R u1 Z1678 1) 37),(R Z2695 u120 120),Z3828⟩,⟨Z981,(R u37 Z1911 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3960⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4122,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u32 Z1190 32),(R u37 Z2291 37),Z3399⟩,⟨Z402,(R u32 Z1501 32),(R Z2487 u108 108),Z3661⟩,⟨(R (R u79 (R Z775 u75 75) 79) u111 111),(R u100 Z1754 100),Z2770,Z3866⟩,⟨Z1023,(R u37 Z1960 37),(R u57 Z3118 57),Z4002⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4140,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 (R u27 Z1239 27) 57),Z2345,Z3501⟩,⟨(R u12 Z475 12),Z1533,(R Z2588 u122 122),Z3753⟩,⟨Z883,Z1817,Z2832,Z3896⟩,⟨(R u85 Z1060 85),(R u56 Z2021 56),Z3198,Z4023⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4160,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1320,Z2370,Z3564⟩,⟨(R u79 Z645 79),(R u27 Z1566 27),Z2639,Z3783⟩,⟨Z925,(R u37 Z1885 37),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3917⟩,⟨(R u21 Z1085 21),(R u121 Z2096 121),(R (R Z3260 u111 111) u123 123),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4098,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1154,(R (R Z2167 u108 108) u122 122),Z3331⟩,⟨(R u79 Z344 79),(R u21 Z1452 21),(R (R Z2459 u16 16) u64 64),Z3618⟩,⟨Z717,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2719 21) 37),Z3832⟩,⟨Z990,(R u101 Z1933 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3984⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4126 u43 43),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u56 (R u32 Z1197 32) 56),(R Z2325 u111 111),Z3434⟩,⟨(R u65 Z437 65),Z1510,Z2537,Z3670⟩,⟨(R u79 Z812 79),Z1763,Z2797,Z3875⟩,⟨Z1033,(R u37 Z1972 37),(R u121 Z3143 121),Z4006⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4145,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u121 Z1271 121),Z2349,Z3509⟩,⟨Z491,Z1545,(R Z2593 u122 122),Z3758⟩,⟨Z898,(R u100 Z1850 100),Z2852,Z3901⟩,⟨(R u85 Z1065 85),(R u56 Z2031 56),(R Z3209 u122 122),Z4027⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4167,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1328,Z2374,Z3570⟩,⟨Z654,(R (R Z1601 u91 91) u96 96),(R Z2645 u123 123),Z3789⟩,⟨Z930,(R u101 Z1891 101),(R u57 Z2926 57),Z3944⟩,⟨(R u85 Z1107 85),(R u121 Z2109 121),Z3293,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4102,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1166 85),(R (R (R (R Z2219 u75 75) u108 108) u111 111) u123 123),Z3341⟩,⟨(R Z378 u16 16),(R u85 Z1481 85),Z2476,Z3635⟩,⟨Z721,Z1732,(R u101 (R u85 Z2745 85) 101),Z3854⟩,⟨(R Z1010 u28 28),(R u101 Z1937 101),(R (R (R Z3101 u108 108) u122 122) u123 123),Z3992⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4131 u43 43),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u56 (R u32 Z1202 32) 56),Z2333,Z3452⟩,⟨(R u65 Z450 65),(R u32 Z1514 32),Z2560,Z3707⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1797 100),(R Z2803 u120 120),Z3879⟩,⟨Z1038,(R u101 Z1987 101),Z3178,Z4012⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4149,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1305,Z2359,Z3517⟩,⟨Z503,(R Z1550 u96 96),(R (R Z2616 u52 52) u59 59),Z3762⟩,⟨Z904,(R (R u100 Z1868 100) u108 108),(R Z2856 u120 120),(R Z3908 u43 43)⟩,⟨(R u85 Z1073 85),Z2046,(R (R Z3232 u59 59) u64 64),Z4032⟩⟩,⟨⟨Z289,(R Z1339 u122 122),Z2378,Z3577⟩,⟨(R Z692 u16 16),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2677,Z3816⟩,⟨Z936,(R u101 Z1898 101),(R u121 Z2939 121),(R Z3951 u43 43)⟩,⟨(R u85 Z1111 85),Z2135,(R (R Z3314 u96 96) u120 120),(R Z4083 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4117,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1171 85),Z2276,Z3359⟩,⟨Z394,(R u85 Z1490 85),(R (R Z2483 u108 108) u111 111),Z3644⟩,⟨(R u79 Z764 79),(R u100 Z1750 100),(R u56 Z2765 56),Z3861⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1941 101),(R u57 Z3106 57),(R Z3998 u43 43)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4135,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1232 u96 96) u120 120),Z2341,Z3488⟩,⟨(R u12 Z471 12),Z1519,(R (R Z2567 u52 52) u58 58),Z3713⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1801 100),(R u56 Z2813 56),Z3883⟩,⟨(R u21 Z1048 21),(R u101 Z2000 101),(R (R Z3184 u58 58) u64 64),Z4016⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4156,(R u100 Z177 100),(R u100 Z177 100)⟩,(R (R Z1312 u28 28) u58 58),Z2366,Z3524⟩,⟨(R Z507 u76 76),(R u32 Z1557 32),Z2626,Z3776⟩,⟨Z921,(R u37 Z1878 37),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3912⟩,⟨(R u21 Z1078 21),(R Z2061 u120 120),Z3239,Z4039⟩⟩,⟨⟨(R Z298 u69 69),(R u27 (R u11 Z1358 11) 27),Z2385,Z3599⟩,⟨(R Z697 u16 16),Z1659,(R u100 Z2687 100),Z3824⟩,⟨(R u27 Z954 27),(R u37 Z1906 37),(R u121 Z2943 121),Z3955⟩,⟨(R u21 Z1130 21),(R Z2142 u58 58),Z3318,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4093,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1142 21),Z2161,Z3325⟩,⟨(R u79 Z335 79),(R (R (R Z1445 u76 76) u91 91) u96 96),Z2435,Z3615⟩,⟨Z709,(R u101 (R u65 Z1692 65) 101),Z2700,Z3829⟩,⟨(R Z983 u91 91),(R u37 Z1912 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3981⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4123,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u56 (R u32 Z1191 32) 56),(R u101 Z2310 101),Z3417⟩,⟨Z403,(R u32 Z1503 32),Z2488,Z3663⟩,⟨(R (R u79 (R Z776 u75 75) 79) u111 111),Z1756,Z2771,Z3868⟩,⟨Z1026,(R u37 Z1961 37),(R u121 Z3132 121),Z4003⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4141,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1242 57),Z2346,Z3505⟩,⟨Z478,Z1536,(R Z2589 u122 122),Z3755⟩,⟨Z894,(R u100 Z1845 100),Z2849,Z3898⟩,⟨(R u85 Z1061 85),(R u56 Z2025 56),(R Z3205 u122 122),(R Z4024 u43 43)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4161,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1322,Z2371,Z3566⟩,⟨(R u79 Z647 79),(R u27 Z1571 27),(R Z2641 u123 123),Z3784⟩,⟨Z926,(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57),Z3941⟩,⟨(R u85 Z1103 85),(R u121 Z2100 121),(R (R Z3262 u111 111) u123 123),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4099,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1157 85),(R Z2168 u122 122),Z3333⟩,⟨(R Z349 u69 69),(R u21 Z1456 21),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3619⟩,⟨Z718,Z1712,(R u37 (R u21 Z2720 21) 37),Z3833⟩,⟨Z992,(R u101 Z1934 101),Z3096,Z3989⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4127 u43 43),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u32 Z1199 32),Z2329,Z3436⟩,⟨(R u65 Z440 65),(R u32 Z1511 32),Z2541,Z3683⟩,⟨Z818,Z1765,Z2799,Z3876⟩,⟨Z1035,(R u37 Z1973 37),(R u121 Z3144 121),Z4007⟩⟩,⟨⟨⟨Z141,Z4146,Z141,Z141⟩,(R u121 Z1280 121),Z2353,Z3510⟩,⟨Z492,Z1546,Z2594,Z3759⟩,⟨Z899,(R (R u100 Z1865 100) u108 108),(R Z2853 u120 120),Z3904⟩,⟨(R u85 Z1066 85),(R Z2033 u36 36),(R Z3210 u122 122),Z4028⟩⟩,⟨⟨Z284,(R Z1336 u122 122),Z2375,Z3572⟩,⟨(R u79 Z657 79),(R u32 Z1608 32),(R Z2646 u123 123),Z3791⟩,⟨Z932,(R u101 Z1892 101),(R u57 Z2927 57),Z3947⟩,⟨(R u85 Z1108 85),Z2112,Z3296,Z4049⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4114 u43 43),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1167 85),(R (R (R Z2220 u75 75) u108 108) u123 123),Z3351⟩,⟨(R Z379 u16 16),(R u85 Z1484 85),Z2477,Z3639⟩,⟨Z722,(R Z1734 u36 36),(R u101 (R u85 Z2746 85) 101),Z3858⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1938 101),(R (R (R Z3102 u108 108) u122 122) u123 123),Z3995⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4132 u43 43),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1214,Z2335,Z3454⟩,⟨(R Z455 u75 75),(R u32 Z1515 32),(R (R Z2562 u52 52) u58 58),Z3708⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1798 100),Z2806,Z3880⟩,⟨Z1039,(R u101 Z1988 101),(R (R Z3179 u58 58) u64 64),Z4013⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z4151,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,(R Z1309 u28 28),Z2361,Z3519⟩,⟨Z504,(R Z1552 u96 96),(R (R Z2618 u52 52) u59 59),Z3763⟩,⟨Z906,(R (R u100 Z1869 100) u108 108),(R u56 Z2862 56),Z3909⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u100 Z2048 100),(R (R Z3233 u59 59) u64 64),Z4033⟩⟩,⟨⟨Z290,(R Z1340 u122 122),Z2379,Z3578⟩,⟨(R Z693 u16 16),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u100 Z2681 100),Z3817⟩,⟨(R u27 Z941 27),(R u101 Z1901 101),(R u121 Z2940 121),Z3952⟩,⟨(R u85 Z1112 85),(R (R Z2138 u44 44) u58 58),(R (R Z3315 u96 96) u120 120),(R Z4084 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4118,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1180,(R u37 Z2278 37),Z3378⟩,⟨Z399,(R u85 Z1493 85),(R (R Z2484 u108 108) u111 111),Z3645⟩,⟨(R (R u79 (R Z772 u75 75) 79) u111 111),(R u100 Z1751 100),(R u56 Z2766 56),Z3862⟩,⟨Z1016,Z1957,(R u57 Z3111 57),Z3999⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4136,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1233 u96 96) u120 120),Z2342,Z3491⟩,⟨(R u12 Z472 12),Z1520,Z2579,Z3715⟩,⟨(R u85 (R u65 Z868 65) 85),Z1808,(R u56 Z2814 56),Z3884⟩,⟨(R u21 Z1052 21),(R Z2009 u111 111),Z3186,Z4017⟩⟩,⟨⟨⟨Z179,Z4157,Z179,Z179⟩,(R (R Z1314 u28 28) u58 58),Z2367,Z3525⟩,⟨(R u12 (R u11 Z567 11) 12),(R u32 (R u27 Z1558 27) 32),Z2630,Z3778⟩,⟨Z922,(R u37 Z1879 37),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3913⟩,⟨(R u21 Z1080 21),Z2064,Z3246,(R Z4040 u43 43)⟩⟩,⟨⟨(R (R (R Z321 u3 3) u5 5) u15 15),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2390,Z3602⟩,⟨Z698,(R u37 (R u1 Z1666 1) 37),Z2688,Z3825⟩,⟨(R Z959 u3 3),(R u37 Z1907 37),(R u121 Z2944 121),Z3956⟩,⟨(R u21 Z1131 21),(R (R Z2143 u44 44) u58 58),Z3319,Z4089⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
