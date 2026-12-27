import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2721270 : Store4 := (node (node (node (node (node (lf 548869) (lf 97318121808009) (lf 1540282755446358086) (lf 3506497)) (node (lf 44533509398537) (lf 1387137825643986964) (lf 1843297) (lf 3391859)) (node (lf 47832446984211) (lf 581699) (lf 132506789388457) (lf 14362001443)) (node (lf 10551960982613844475918) (lf 14027432077) (lf 15973728446) (lf 16107044931))) (node (node (lf 2483200005) (lf 1433647) (lf 123709622509781) (lf 3342667)) (node (lf 12013756563) (lf 104465886920854) (lf 123709555343520) (lf 11275468816)) (node (lf 18143619751945) (lf 117111747289221) (lf 62129856897103) (lf 1376363)) (node (lf 53330676293661) (lf 16040714439) (lf 3178761) (lf 136353804124246))) (node (node (lf 4764917767) (lf 12819226767) (lf 6376104027) (lf 3277149)) (node (lf 46731190509573) (lf 1581237) (lf 1044961022799544484) (lf 98966247473176)) (node (lf 972865490711134344) (lf 127008023109831) (lf 1657386792662138928) (lf 12214362166)) (node (lf 303139) (lf 132506252353741) (lf 3359007) (lf 303139))) (node (node (lf 92919001325703) (lf 1466419) (lf 1826911) (lf 3359079)) (node (lf 117108525670533) (lf 12953575599) (lf 66527500755045) (lf 105563585773596)) (node (lf 88521223397525) (lf 647245) (lf 2039929) (lf 126456722931776)) (node (lf 56628540137479) (lf 14698602707) (lf 3309875) (lf 56628540137479)))) (node (node (node (lf 1106053) (lf 8560081976655523119240) (lf 12617996332616565440534) (lf 3342663)) (node (lf 7674638256168252850316) (lf 1499191) (lf 12986944728738600452128) (lf 3424633)) (node (lf 47832446984199) (lf 1630403) (lf 1080992019110461608) (lf 16107044899)) (node (lf 4362346525) (lf 5436465223) (lf 3195139) (lf 117661971955796))) (node (node (lf 11074084997) (lf 7449485359) (lf 123709622509721) (lf 3473749)) (node (lf 29138736029715) (lf 1532083) (lf 15504023779) (lf 9664225296)) (node (lf 1261025489527685128) (lf 1026932878448541828) (lf 16175194343) (lf 105565196386356)) (node (lf 88521223381137) (lf 6510223439) (lf 3358995) (lf 131956428636256))) (node (node (lf 13355786375) (lf 62126769446959) (lf 14967070875) (lf 3408225)) (node (lf 83418980840616371454885892) (lf 1564735) (lf 13208364209916567371814) (lf 13087473688)) (node (lf 6107144219) (lf 1035941177349128326) (lf 16175194289) (lf 123157516910646)) (node (lf 1351717) (lf 1080987069898670284) (lf 3178789) (lf 1351717))) (node (node (lf 684626317392527492) (lf 3959873587) (lf 6510338135) (lf 3539303)) (node (lf 1237015) (lf 1581121) (lf 8121032807) (lf 117658213859356)) (node (lf 10805813397) (lf 1679555) (lf 25233924200) (lf 14227767363)) (node (lf 96218610196615) (lf 51132995510293) (lf 3506485) (lf 96218610196615)))) (node (node (node (lf 1597575) (lf 483373) (lf 122610110881943) (lf 3457353)) (node (lf 1812111379) (lf 1396149973036613654) (lf 1585320401323032608) (lf 3539321)) (node (lf 118207768879239) (lf 5704884293) (lf 876643) (lf 12886278208)) (node (lf 6509830169) (lf 6375989319) (lf 3293443) (lf 14227955796))) (node (node (lf 13221798021) (lf 7449600047) (lf 136903762026649) (lf 3408215)) (node (lf 46732801122323) (lf 12550824091) (lf 1603338648727339076) (lf 123154966773776)) (node (lf 119307817394327) (lf 6912860231) (lf 16175194287) (lf 117659824472116)) (node (lf 123705863938193) (lf 7583965261) (lf 3375385) (lf 131956697071716))) (node (node (lf 13356032135) (lf 106114751783081) (lf 53332555816989) (lf 3514795)) (node (lf 117108525670547) (lf 4362592311) (lf 128108608413863) (lf 125354526933016)) (node (lf 119859250954395) (lf 5436383241) (lf 1007667) (lf 131953610063926)) (node (lf 10773348923200854310916) (lf 5839167571) (lf 3211559) (lf 10773348923200854310916))) (node (node (lf 112709673787525) (lf 12550840499) (lf 123710025195735) (lf 3309935)) (node (lf 1677910023) (lf 1441187619047604256) (lf 8121098345) (lf 10469859356)) (node (lf 2214780943) (lf 1794243) (lf 2040024) (lf 15033172035)) (node (lf 127004935774343) (lf 1531274456545656852) (lf 3473719) (lf 127004935774343)))) (node (node (node (lf 1409359877) (lf 1532079) (lf 999917878962176150) (lf 3195211)) (node (lf 12013707411) (lf 105015642742935) (lf 1013431976446263456) (lf 3342715)) (node (lf 819738705199775878) (lf 6778560517) (lf 1974477) (lf 14362673238)) (node (lf 18143888220177) (lf 14027448519) (lf 3449251) (lf 125358687682646))) (node (node (lf 2617319431) (lf 16040468655) (lf 1117012018962530456) (lf 3539287)) (node (lf 29138736029701) (lf 12550840477) (lf 15369789637) (lf 136349106503696)) (node (lf 720660063086346376) (lf 56630687948871) (lf 16040714415) (lf 12080472116)) (node (lf 123708011454617) (lf 7583965201) (lf 3490073) (lf 136354877866086))) (node (node (lf 1677795333) (lf 132504104607919) (lf 53332555702301) (lf 3391845)) (node (lf 117108525703317) (lf 106115691405495) (lf 1071984270166769830) (lf 136349643374616)) (node (lf 51129505521685) (lf 1477224662940811272) (lf 1666398938913718322) (lf 116561118134336)) (node (lf 125906229436549) (lf 5839151123) (lf 3162411) (lf 125906229436549))) (node (node (lf 112160656195725) (lf 837769598330101906) (lf 15101321423) (lf 3482023)) (node (lf 47830433718279) (lf 12953460897) (lf 136905372803303) (lf 12080021539)) (node (lf 6375563287) (lf 6241787981) (lf 16040845503) (lf 15435874371)) (node (lf 819750800968704134) (lf 117112082825364) (lf 3375425) (lf 819750800968704134))))) (node (node (node (node (lf 155655) (lf 128104447385737) (lf 1540282755446358038) (lf 3522881)) (node (lf 6493974569610265067656) (lf 169328347742228) (lf 53332690051153) (lf 3252619)) (node (lf 3691175943) (lf 680003) (lf 136904835899561) (lf 15033172003)) (node (lf 1318945) (lf 1679557) (lf 15973728446) (lf 16107724912))) (node (node (lf 4630683653) (lf 3288719399) (lf 136903762043093) (lf 3359055)) (node (lf 14161240211) (lf 855784546461073558) (lf 1859683) (lf 98965710602256)) (node (lf 10330320810210796666888) (lf 125907840311429) (lf 62129856897071) (lf 16107503728)) (node (lf 35736342700049) (lf 16040845519) (lf 3211529) (lf 125359358771296))) (node (node (lf 4765048839) (lf 16040583343) (lf 6241869907) (lf 3342685)) (node (lf 46732801187861) (lf 1581213) (lf 1892455) (lf 100065759117336)) (node (lf 972865490711117960) (lf 127007486173319) (lf 13577312605488242360368) (lf 13087719478)) (node (lf 319523) (lf 123709085556881) (lf 3440927) (lf 319523))) (node (node (lf 92918464454789) (lf 3691421747) (lf 53332690034775) (lf 3408231)) (node (lf 117110136348821) (lf 12819325111) (lf 7047274597) (lf 10469531676)) (node (lf 10805813403) (lf 745551) (lf 25233924200) (lf 12885778496)) (node (lf 10846928735012479320070) (lf 14430134419) (lf 3375413) (lf 10846928735012479320070)))) (node (node (node (lf 1204357) (lf 1044928033423917192) (lf 122610110882003) (lf 3375433)) (node (lf 7674638256168252850312) (lf 1396149973036711974) (lf 1585320401457348640) (lf 3449251)) (node (lf 100615582834835) (lf 1728707) (lf 1117020816129425576) (lf 16643981347)) (node (lf 6509830173) (lf 6376005711) (lf 3227907) (lf 123159530176596))) (node (node (lf 13221568645) (lf 4228243495) (lf 136903762043033) (lf 3490133)) (node (lf 46730922074131) (lf 1532059) (lf 126459139875010) (lf 13087408144)) (node (lf 1261025489527668744) (lf 1026937276495052932) (lf 132507192058063) (lf 12080144436)) (node (lf 106113677893785) (lf 7583965263) (lf 3178773) (lf 136354475212896))) (node (node (lf 11208351879) (lf 35737416605713) (lf 14698569883) (lf 3440993)) (node (lf 86321931657363) (lf 35738356244535) (lf 13208337187768711561254) (lf 116558433779736)) (node (lf 120407060603027) (lf 5436399685) (lf 16175145169) (lf 125356540198966)) (node (lf 55528894341157) (lf 1008921229322190992) (lf 3227941) (lf 55528894341157))) (node (node (lf 24740957921293) (lf 3691405331) (lf 6510338127) (lf 3211631)) (node (lf 1677910035) (lf 175926223028272) (lf 66528037642341) (lf 123155772080156)) (node (lf 720662262378037388) (lf 1794253) (lf 25233924200) (lf 14228676692)) (node (lf 127005338443943) (lf 1531274456545771588) (lf 3522869) (lf 127005338443943)))) (node (node (node (lf 1597587) (lf 876591) (lf 118211661586583) (lf 3490121)) (node (lf 82814444134824463330082835) (lf 11437260579116744491030) (lf 123710025179345) (lf 3187075)) (node (lf 118209782161559) (lf 6778626117) (lf 1007723) (lf 1376323)) (node (lf 4362346513) (lf 7449731143) (lf 3326211) (lf 131955623329876))) (node (node (lf 7231862348606289805445) (lf 11879702695) (lf 136904298930329) (lf 3424599)) (node (lf 15944596496389) (lf 12953542837) (lf 1603338648727339044) (lf 125353990062096)) (node (lf 88520954912905) (lf 6912925767) (lf 16040911055) (lf 123157382692916)) (node (lf 123708011454621) (lf 62128917192781) (lf 3408153) (lf 136354743648356))) (node (node (lf 7305658333200028598407) (lf 97318524493969) (lf 51133398294557) (lf 3539297)) (node (lf 117110136283283) (lf 4362592303) (lf 1071984270166999238) (lf 126454038577176)) (node (lf 119859250946194) (lf 7046995977) (lf 811091) (lf 136351656640566)) (node (lf 99517145063557) (lf 6107603027) (lf 3227943) (lf 99517145063557))) (node (node (lf 112710479126669) (lf 12148170899) (lf 15101321435) (lf 3342703)) (node (lf 3691192343) (lf 175926222913568) (lf 132506789404901) (lf 131951865233436)) (node (lf 4228128791) (lf 119860593524930) (lf 16712007896) (lf 15033983072)) (node (lf 127005875364007) (lf 118761551708356) (lf 3506487) (lf 127005875364007)))) (node (node (node (lf 2483101701) (lf 1523886) (lf 972895731106496662) (lf 3244363)) (node (lf 10403111059) (lf 104465887019174) (lf 123709958062240) (lf 3416479)) (node (lf 963853893275631750) (lf 55531042086981) (lf 1876173) (lf 15033761888)) (node (lf 35736342732825) (lf 14966989007) (lf 3514795) (lf 126458199326806))) (node (node (lf 4764803079) (lf 12819226791) (lf 1117015867454570648) (lf 3178845)) (node (lf 46730922074117) (lf 1532085) (lf 15638241477) (lf 85772107743256)) (node (lf 7969714099905612644488) (lf 47834057990151) (lf 1080995317645164718) (lf 131953475846196)) (node (lf 123708011454609) (lf 62128917192721) (lf 3522841) (lf 16107044971))) (node (node (lf 1677860873) (lf 132504104607913) (lf 51132995575837) (lf 3457381)) (node (lf 99516071190661) (lf 12953575611) (lf 1071983720075411622) (lf 11275567132)) (node (lf 10477894764999764770828) (lf 1477237857080344584) (lf 1859763) (lf 117660629778496)) (node (lf 125356406513796) (lf 14430150867) (lf 3244331) (lf 125356406513796))) (node (node (lf 9961593105863934074886) (lf 1482805) (lf 14967070935) (lf 3506545)) (node (lf 47832447000599) (lf 106115624206496) (lf 132506789404841) (lf 12214255651)) (node (lf 6375858199) (lf 6241755205) (lf 1949918) (lf 15436636262)) (node (lf 1035927981531652230) (lf 118761551593620) (lf 3408193) (lf 1035927981531652230))))) (node (node (node (node (lf 548871) (lf 792726454291169416) (lf 1540278906820018198) (lf 3547567)) (node (lf 7674566190327676371080) (lf 12148056213) (lf 53332690051105) (lf 3375481)) (node (lf 5838659591) (lf 811075) (lf 136905372803241) (lf 15301640227)) (node (lf 2214830105) (lf 1679501) (lf 3162371) (lf 16643981379))) (node (node (lf 4630814725) (lf 4228259887) (lf 119311441764505) (lf 3375445)) (node (lf 1220629) (lf 1531963) (lf 6913040483) (lf 100065222246416)) (node (lf 1261025489527685140) (lf 125908377182341) (lf 13503521126143666798638) (lf 16644374648)) (node (lf 53330676293657) (lf 16040714383) (lf 3293449) (lf 126458870415456))) (node (node (lf 10134560903) (lf 16040452239) (lf 8255152219) (lf 3318163)) (node (lf 46732801122309) (lf 1482909) (lf 56631493189671) (lf 105563317338136)) (node (lf 1269787) (lf 127008023044231) (lf 1657386792259289136) (lf 116560447045686)) (node (lf 417827) (lf 132505178579089) (lf 3490079) (lf 417827))) (node (node (lf 92919001325701) (lf 3959857203) (lf 6510338139) (lf 3457383)) (node (lf 117110136283269) (lf 12819292335) (lf 66528037642343) (lf 13087506460)) (node (lf 10537361557) (lf 12175328519692063703106) (lf 25233924200) (lf 131954281152576)) (node (lf 10847144907794593103878) (lf 14698569875) (lf 3391797) (lf 10847144907794593103878)))) (node (node (node (lf 1597573) (lf 1044931881915957384) (lf 119311441748119) (lf 3408201)) (node (lf 7674638256168252833928) (lf 1396149973036711958) (lf 12986944728738600452128) (lf 3473785)) (node (lf 118207768879251) (lf 1859779) (lf 1117024664621449384) (lf 12080971828)) (node (lf 2214797329) (lf 7449747535) (lf 3252619) (lf 125358553464916))) (node (node (lf 11074183301) (lf 7449468967) (lf 136904298930389) (lf 3539285)) (node (lf 29139004465171) (lf 12819325107) (lf 1876069) (lf 116557896908816)) (node (lf 88520954929301) (lf 1630279) (lf 132507192058031) (lf 13087703092)) (node (lf 123705863938201) (lf 62128917192783) (lf 3277077) (lf 126459138850916))) (node (node (lf 11208417415) (lf 62126769446957) (lf 122060489244826) (lf 3473761)) (node (lf 99516071190675) (lf 4362592315) (lf 13208364209916567142438) (lf 117657945423896)) (node (lf 102265051635858) (lf 4765294601) (lf 16174948529) (lf 126456051843126)) (node (lf 55528894275589) (lf 1080978823360118928) (lf 3309861) (lf 55528894275589))) (node (node (lf 42333143965709) (lf 92484965266054652776169490) (lf 6376087639) (lf 3244399)) (node (lf 30238247673875) (lf 175926223028256) (lf 7584161893) (lf 125354795368476)) (node (lf 2214813719) (lf 1695939) (lf 16712007896) (lf 14362001475)) (node (lf 100616656707719) (lf 1531274456545771540) (lf 3359031) (lf 100616656707719)))) (node (node (node (lf 106662426886276) (lf 876603) (lf 122609976533143) (lf 3539273)) (node (lf 10134659219) (lf 105015642841239) (lf 123710025179297) (lf 3219847)) (node (lf 118209782145171) (lf 6778691653) (lf 1974501) (lf 1597608)) (node (lf 6509830161) (lf 7449862223) (lf 3350935) (lf 136353669906516))) (node (node (lf 1006706695) (lf 12819243183) (lf 1117015867454570708) (lf 3473751)) (node (lf 29139004497941) (lf 12953542813) (lf 13134550210374361710628) (lf 126453501706256)) (node (lf 119307817394325) (lf 5839052807) (lf 16040911023) (lf 125356405981236)) (node (lf 106113677861009) (lf 7584096337) (lf 3424537) (lf 15435915366))) (node (node (lf 1122313) (lf 132503030849705) (lf 53332555767885) (lf 3309923)) (node (lf 86321931657349) (lf 4228341815) (lf 1071984270166999206) (lf 10201423896)) (node (lf 1286173) (lf 7047094281) (lf 811059) (lf 12885450816)) (node (lf 125906229469349) (lf 5704933395) (lf 3309863) (lf 125906229469349))) (node (node (lf 112710479093893) (lf 12550856883) (lf 123710025162959) (lf 3408241)) (node (lf 5838675991) (lf 12953575601) (lf 136904835916005) (lf 136349911810076)) (node (lf 6375612439) (lf 1679437) (lf 16712007896) (lf 15301640259)) (node (lf 127005338427527) (lf 118761551708308) (lf 3522871) (lf 127005338427527)))) (node (node (node (lf 4630585349) (lf 3288703013) (lf 999917878962077846) (lf 3260747)) (node (lf 12013723795) (lf 104465887019158) (lf 123709957996704) (lf 3383707)) (node (lf 963870385950048390) (lf 55531042021381) (lf 16107995340) (lf 15302197348)) (node (lf 53328528777241) (lf 16040730831) (lf 3547567) (lf 14362173526))) (node (node (lf 4764852231) (lf 11745419407) (lf 1117015867454554264) (lf 3195229)) (node (lf 46732801155093) (lf 1532061) (lf 15638241445) (lf 10200834072)) (node (lf 972865490711134356) (lf 56630687883271) (lf 1974385) (lf 136351522422836)) (node (lf 864779649611399312) (lf 132506252353743) (lf 3391773) (lf 16643981419))) (node (node (lf 9739988966106397196292) (lf 132503030800529) (lf 12839366271999406604316) (lf 3506533)) (node (lf 117108257235077) (lf 106115691372719) (lf 1908841) (lf 98966515908636)) (node (lf 10478164982626875818004) (lf 1477237857751449608) (lf 1728691) (lf 123158187999296)) (node (lf 1368103) (lf 14698586323) (lf 3309867) (lf 1368103))) (node (node (lf 96216999387271) (lf 169328347856932) (lf 14967038159) (lf 3539313)) (node (lf 3691175955) (lf 1597507) (lf 136904835915945) (lf 12885426211)) (node (lf 10551960966120767406094) (lf 14027432133) (lf 1949886) (lf 876611)) (node (lf 92919941079177) (lf 1761367) (lf 3440961) (lf 92919941079177))))) (node (node (node (node (lf 9518817198302440767492) (lf 1044931881915957412) (lf 1540282755446259734) (lf 3227975)) (node (lf 7674638247921714299016) (lf 99517749035156) (lf 1585320401457348688) (lf 3408249)) (node (lf 5838921751) (lf 1614019) (lf 1117024664621465828) (lf 15435874339)) (node (lf 2214830097) (lf 1695823) (lf 3187075) (lf 16644595832))) (node (node (lf 10000343173) (lf 3288719375) (lf 136904298930391) (lf 3391829)) (node (lf 15944596496403) (lf 1564859) (lf 106993846205060452603936802) (lf 105562780467216)) (node (lf 1261021641035644936) (lf 954875284410613892) (lf 13503516619794991923246) (lf 100067638165556)) (node (lf 53330676293649) (lf 1712209) (lf 3211535) (lf 15033262176))) (node (node (lf 11208302727) (lf 1450033) (lf 6241869851) (lf 3375457)) (node (lf 83417800140907063963435012) (lf 105565599989916) (lf 13208364209916567371846) (lf 10201096216)) (node (lf 3959660571) (lf 963883583311200390) (lf 16175194321) (lf 117659958689846)) (node (lf 811043) (lf 132506252353681) (lf 3522847) (lf 811043))) (node (node (lf 92919001391241) (lf 3557187603) (lf 53332690001999) (lf 3506535)) (node (lf 6641530511650192507012) (lf 864796144299327662) (lf 7584161895) (lf 116558702215196)) (node (lf 10537361549) (lf 1695949) (lf 3080313) (lf 136352327729216)) (node (lf 100617059377319) (lf 1744981) (lf 3473717) (lf 100617059377319)))) (node (node (node (lf 1204359) (lf 1044931881915941000) (lf 122610110881991) (lf 3424585)) (node (lf 1543675923) (lf 1396146124410372118) (lf 1585320401457250336) (lf 3506553)) (node (lf 100615582834823) (lf 1613893) (lf 909419) (lf 12215189558)) (node (lf 4362346521) (lf 5436465167) (lf 3260675) (lf 126458065109076))) (node (node (lf 13221666949) (lf 4228243471) (lf 123709622493337) (lf 3359063)) (node (lf 46731190509587) (lf 12819325083) (lf 55531981545509) (lf 117657408552976)) (node (lf 88520954929289) (lf 5839118407) (lf 16175194319) (lf 116560312827956)) (node (lf 106113677893777) (lf 6510223437) (lf 3326229) (lf 15301697636))) (node (node (lf 13355901063) (lf 62126769446929) (lf 53332555817045) (lf 3490145)) (node (lf 117108257235091) (lf 35738356211759) (lf 13208364209366475784230) (lf 123155503644696)) (node (lf 119857237680274) (lf 5436399625) (lf 1085498367650955440) (lf 12214689846)) (node (lf 10773132750418740527108) (lf 1728595) (lf 3326245) (lf 10773132750418740527108))) (node (node (lf 86321394720901) (lf 12282405043) (lf 6376054863) (lf 3285391)) (node (lf 47830433718291) (lf 1441187619047604256) (lf 8121032805) (lf 126454307012636)) (node (lf 4228128795) (lf 1794255) (lf 2040040) (lf 14362894422)) (node (lf 127005875314855) (lf 1531270608053633044) (lf 3408183) (lf 127005875314855)))) (node (node (node (lf 1089541) (lf 10994736881380318609442) (lf 999917878962176198) (lf 3162443)) (node (lf 10403094675) (lf 100617327796375) (lf 123709958062288) (lf 3277179)) (node (lf 118209782145159) (lf 5704818693) (lf 16175112397) (lf 14228455508)) (node (lf 6510092321) (lf 100949364644900102929432590) (lf 3416479) (lf 123159664394326))) (node (node (lf 1543577607) (lf 11879702671) (lf 1008925627905638552) (lf 3490135)) (node (lf 46731190542357) (lf 1581243) (lf 1603338648727093284) (lf 131951059927056)) (node (lf 119307817394313) (lf 6912794631) (lf 131407143362735) (lf 126455917625396)) (node (lf 123705863905425) (lf 6510223377) (lf 3473689) (lf 131956831289446))) (node (node (lf 1677795335) (lf 106114751783057) (lf 53332555767837) (lf 3375461)) (node (lf 99516339658901) (lf 4228309039) (lf 1044962122311188646) (lf 131951596797976)) (node (lf 51129237069845) (lf 1477237857751449668) (lf 679987) (lf 13087801408)) (node (lf 125905424130181) (lf 6107619411) (lf 3326247) (lf 125905424130181))) (node (node (lf 112159850864772) (lf 12282388627) (lf 15101321431) (lf 3457393)) (node (lf 30238247673863) (lf 12953575585) (lf 128108608659625) (lf 1376291)) (node (lf 6375858209) (lf 5436448837) (lf 1702428286225432634) (lf 15302418532)) (node (lf 127005875298439) (lf 972894631594852500) (lf 3350935) (lf 127005875298439)))) (node (node (node (lf 2483134469) (lf 3020201997) (lf 999917328870719638) (lf 3293515)) (node (lf 14161207443) (lf 100617260679318) (lf 1013431976446263456) (lf 85771570872336)) (node (lf 1253401) (lf 125908377247941) (lf 1957999) (lf 15436415078)) (node (lf 53328528777233) (lf 14966972615) (lf 3383707) (lf 131955757547606))) (node (node (lf 2617434119) (lf 16040452263) (lf 1794139) (lf 3244381)) (node (lf 29139004465157) (lf 12953493661) (lf 15369543845) (lf 11275534360)) (node (lf 972861642219094152) (lf 98531217821735768159698950) (lf 1657386792662138960) (lf 105565330604086)) (node (lf 1008894837687255184) (lf 123709085573265) (lf 3522845) (lf 136355548954736))) (node (node (lf 92918464454791) (lf 1080969475564880016) (lf 12839352759550854397980) (lf 3539301)) (node (lf 117110136316053) (lf 12953575607) (lf 62129454243941) (lf 100066027552796)) (node (lf 10478164982626875768844) (lf 1477237857751433224) (lf 15168323762) (lf 125357211287616)) (node (lf 56628540203047) (lf 14295916691) (lf 3326251) (lf 56628540203047))) (node (node (lf 113261375774854) (lf 169328347856916) (lf 1008928926708973774) (lf 3359091)) (node (lf 5838659603) (lf 565315) (lf 136905372803301) (lf 14227767331)) (node (lf 10551960982613844508694) (lf 1712333) (lf 1818814) (lf 1597547)) (node (lf 128104447402121) (lf 52232641372183) (lf 3473729) (lf 128104447402121))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbb22bbc5130aed 0x1f0e0c487c185a2 0x10023e2c3330801 0x192a3e3c33908ce) (w 0xa723e4c5b50d16 0xf4420147cb84de 0xb6c170821a8f9b 0x1f3e34d865885b7)) (q (w 0x18bc20346758cea 0x4a43e8c5b10b3e 0x101a3eac4690fa7 0x2f413f47d788d2) (w 0x11f420b47d984c6 0x1f7634e862e8fb7 0x155414747df8c16 0x1a742f647e18996))) (q (q (w 0xa343f2c5b10fc7 0x2f43f3c263024a 0x161c2e481d08fd3 0x13523f5c0070b0a) (w 0x3ec09247ed8ab6 0x145401783288fdf 0x1fc61ee83f307ea 0x5860b080970299)) (q (w 0x5ac0a9c2ab02a5 0x1fd63ee85b08fe7 0x155c20147f78806 0x1fee131828c8ff3) (w 0x41c20247fd820e 0x9fa400c3d10fff 0x20162ab8803816a 0x1cd23ebc0f50fad)))) (q (q (q (w 0x131a403c73b0a2a 0x1a6c2de4809894a 0x202e06f83f48b7b 0x2036317869d0c49) (w 0x19fe2cf867f0ab1 0x1d7a407c69b0bf5 0x1c72408c7650a2a 0x10bc38d48138a2a)) (q (w 0xb0436248158e2e 0x206634e8646902f 0x123240dc80d07dd 0x123a246c5970c92) (w 0x180440ec59b0c9e 0x199433c8634903f 0x208e3f185e29043 0x1924412c69b0c4d))) (q (q (w 0x1d9c281875e904f 0x1a242b348298e22 0x20ae32585998b32 0x1224416c8190c5d) (w 0x165c3248490905f 0x18bc20048318c4e 0x20b420048338b3e 0x193e328864e906b)) (q (w 0x203c2f248378c02 0x12362468626901f 0x18ac2cd85e90501 0x165c34385668b37) (w 0xfbc41dc6271073 0x17f241fc3d1107b 0x210617885998b32 0x17e2421c4e10f45))))) (q (q (q (q (w 0x20e42f248458fc6 0x211e13182811073 0xbc2424c2630501 0x37c3ca484b8592) (w 0x37c09f484d8e7a 0x1774322861e909f 0xa7a428c21706ca 0xb2414e485383da)) (q (w 0x85c2ca85de90ab 0x179434d86868bbf 0x21661ed83f490af 0xa8242dc2df0539) (w 0x9dc14e485d83da 0x21862aa84b490bf 0x52431c69b0bc9 0x19442f447878f0e))) (q (q (w 0x18a2433c62b10cb 0xfbc434c65b0cf2 0x13ac368486b896a 0x79c150486d8dae) (w 0x21c6171821a90df 0x18aa439c83107e1 0x6e4394462b8ca2 0x6e43ad48758e66)) (q (w 0x6ac3ae48778f2e 0x1a2c3444879835a 0x159443dc5fd0d13 0x1a1a43fc2f110fb) (w 0x1a743304881904a 0x220e2ae829e8cc3 0x85a442c55707dd 0x52c22645dd8bba)))) (q (q (q (w 0x22042b143e587ca 0xbb2444c3ef110f 0x17b41474845908a 0x29409f488b8b3e) (w 0x223e06a8142911b 0x1002448c55704fd 0x1a2c319489388d2 0x183e345860e912b)) (q (w 0x123c1ae88978c96 0x226e341858a9133 0x86a44ec0070bb6 0x226c30d489f8576) (w 0x17b244dc365000e 0x11a4149848f1032 0x9f22f6c19705a2 0x9bc143481984c6))) (q (q (w 0x228e268856e9143 0x86a452c2630515 0x8f403f48a7857a 0x164e2ca8592847b) (w 0xfac2cac5530961 0x165c31386591153 0x189e13a855e8b2f 0x18bc449465987c2)) (q (w 0x194431b48ab8b3e 0x1004457c5f3115b 0x22ce13a821a9163 0x22d622b80c307d9) (w 0xbb245bc3b5091d 0x20d424548b9906e 0x22ee18a875e906b 0x1002413c8270915)))))) (q (q (q (q (q (w 0x203c17648bd87a2 0xed4248480f84fe 0x2306211856c917f 0xa3a461c8af080d) (w 0x3d43ea48c5915e 0x184e32886128fab 0x4a22ddc59d0b75 0xc541f548c781d2)) (q (w 0x232e05b86dc9193 0x162e2c6858b000d 0x1cd22c6c3e10abd 0x3a409248cd862a) (w 0x234618a874a919f 0x234e0f988b30539 0x86a2fac59d0be9 0x16742f548d583d6))) (q (q (w 0x17ae44e82168b3b 0xd5a44ec8970921 0x176c10b48d7876a 0x236616485828bb7) (w 0x86a30dc61b06c9 0x236e37082b98572 0x193433bc6790ced 0x237e248854511bb)) (q (w 0x2386248889706ad 0x238e1da831509da 0x239618a84ed06ad 0x21ca473c0f30249) (w 0x1a6c2d948e9876a 0x1f3c30645e58bca 0x23b6309835691d7 0x1842477c0bd0501)))) (q (q (q (w 0x23c62db86118cf2 0x9e2465c0bd1195 0x23c409548f38142 0x4ac3e4849091e3) (w 0x23de079829091eb 0x23e60d2819d0dc1 0x16ca3f2c7e50251 0x23f61f788fb904a)) (q (w 0x16162c38585000d 0x3ec3f787f50809 0x115c245458787a2 0x231646284048feb) (w 0x49247fc2df0af9 0x23ba480c3ed11f6 0xa3a481c1c1038a 0x18bc202490581e6))) (q (q (w 0x241e1f686250b3e 0x16d23eac1910fa9 0x4942fe85b58d16 0xa42485c2f11213) (w 0x115c36f490d85a2 0x244622b86e8921f 0x1f5a489c0590255 0x13022cfc59f0c5e)) (q (w 0x155c2024915864a 0x246605c812a922f 0x123a1a3c309068d 0x219413f491b88d2) (w 0x123a432c1250b72 0xfea48ec407105a 0x9dc2af491f864a 0x10c42b9492187be))))) (q (q (q (q (w 0x22c03983c89247 0x2472492c1a90106 0x3a409c4927876a 0x24ae16888a49253) (w 0xf4422b88311169 0x24be1ed8418925b 0x1012498c82d090d 0x93c177493381d2)) (q (w 0xa4c457840485df 0x24de0cb848a926b 0x9fa49cc18311c5 0xe6424c48239046) (w 0x2dc0cd85869277 0x24fe48482f2927b 0x195a4a0c3db07ed 0xdfc2a749438d3a))) (q (q (w 0x1f963f288f6928b 0x101447bc553098d 0x252605b86de928f 0x15c24a5c42d0ae1) (w 0x524428494d884e 0x23ec0914147828e 0x254627c856e929f 0x254e00580090235)) (q (w 0xfba4aac5350435 0x253e0c280b7129e 0x15fa4abc1150f0d 0x256e16f895988ee) (w 0x25763e6880d07d9 0xa7a4afc8bb07dd 0x132a4b0c04f00a2 0x1f7c1ad49638aa6)))) (q (q (q (w 0x259e25484d492cb 0x241e1e88333120d 0x132a204c5570811 0x18dc2aa86510cce) (w 0x12c231bc405126a 0x19e4332486990d2 0x24d619684da8ccb 0x25a60ee80e9053d)) (q (w 0x101232dc6790cb5 0x1f74342467992c6 0x25b62b1840712d7 0x25ac201496f8666) (w 0xa6a4b8c3d10ac6 0x1084497497385be 0x158c44083ec92eb 0x25de199879e9103))) (q (q (w 0x101425a89430c5d 0x250e2528333062a 0x135a4bcc2350435 0x25ac2b1497b8092) (w 0x25fe06f83f692fb 0x25fa4c0c55b050d 0x8e42be498387b6 0x261e1bf84a0930b)) (q (w 0x51a2c9c593000d 0x61c0ae815f00d6 0x51e23b841c80d7 0x21c24c4c1070ea1) (w 0x764143487185ca 0x263628f857c9317 0xfbc1f5815702fd 0x1a7434586250b86))))))) (q (q (q (q (q (q (w 0xc54201862f0c66 0x8fc14d415787a2 0x18be172857d0b87 0x9bc3e5823b053d) (w 0x1a2e25284c88c67 0x158a4c7c4770831 0x147c2c149918d0e 0x181430149938592)) (q (w 0x265643887ca8c07 0xccc4cbc4a50995 0x9bc317889e9333 0x2676026829a9337) (w 0x26144cfc2b70435 0x268625484d2930b 0x171a4aec3d112b9 0xb242bf45c78c0a))) (q (q (w 0x2696083874c9347 0xd22025c04b0479 0xc34255423d8612 0xc9e18383268693) (w 0xcaa194c3070651 0xac4479432b860e 0x12ae21289828563 0x7920f1c1c303c5)) (q (w 0x71413641e58386 0xcfe180833e84db 0x14920e7c1c1039d 0x143c29345258a1e) (w 0x129e28884a68a4f 0x26620e8c1c103a1 0x41c48648f389c6 0x1fc61b887f09307)))) (q (q (q (w 0x1a3f5c1c10fd5 0x162400345918b22 0x1e2c780068b13 0x85a049c5a90125) (w 0x178413642178bb2 0x163e30b836484db 0xd922d4c61906c9 0x187c1b245d98c3a)) (q (w 0xd9631083648bc3 0x129a1cbc623072d 0x1a042ac44a78caa 0x185e34b85768ab3) (w 0x17022bbc6990aed 0x1a7404945c18d3a 0xe5e34e83968127 0x16e22acc69b0ab1))) (q (q (w 0x19442e245b98ca2 0x16fe30285be8b8b 0x163a10bc693042d 0x1a5431e458f8d26) (w 0x162634a85888c0b 0x172a2d4c6950b51 0x1a0c2e945cb8d06 0x181e34186068ba7)) (q (w 0x1762003c66f000d 0x19142d245d98cde 0x164632285908b4b 0x173a2f0c6450bc1) (w 0x17dc2eb45cf8bee 0x16be2fb85ae8baf 0x521b6c36d0029 0xc1c00a430b8616))))) (q (q (q (q (w 0x17de3bf8014860f 0x5217ec2fd0029 0xc3400a43098612 0xda61b48014861b) (w 0x521b8c3710029 0x1ddc00a46198e2a 0x187e3b580148c3b 0x52310c7570029)) (q (w 0x1dbc00a46238f06 0x19163a180148c7b 0x52328c77b0029 0x1dcc00a46558d92) (w 0x1a0639680148cdf 0x52341c6ab0029 0x4c1b940158dca 0x3600683728027))) (q (q (w 0x129a008c01106e5 0x234c1504373838e 0x1a4e1b587f0894f 0x261234ac4e912dd) (w 0x41c2f642f585ea 0x1a5e27189428bdb 0x1a66008800d0615 0x1a6e1ef857b0a5e)) (q (w 0x1a76087810b0c41 0x1a62355c87d05e5 0xf7428c869b08f2 0x17aa34dc3f507be) (w 0x1e1a2f5c26704ca 0x1b2600680110026 0x1b96087810b060d 0x1c56087810b0f0d)))) (q (q (q (w 0x1cb616881070519 0xa323a1c1ef09ad 0x11e400847578bea 0xe0c28e476b88e6) (w 0x9fa3b9c3fb0edf 0x98c3bbc56510ae 0x75413982868ef7 0x1e0e438829c8eff)) (q (w 0x15943f8c87b05d9 0x33c06e861890f7 0x250e199873691a7 0x15ec2bf824305cd) (w 0xf6419a858a930b 0x1cb24ccc403080e 0x1cec3a889a784c6 0x21fe127887e9353))) (q (q (w 0xa1a4d5c87d0f85 0x26be13789ad83a6 0x1e4a4d8c4ef0f19 0x1eda4d9c78d09d6) (w 0xc2a4dac4e109d6 0x125a4dbc88303da 0xc1a4dcc479077a 0x1dbc1f949bb87be)) (q (w 0x26fe2778734937b 0x83414d82e312f1 0x7bc29484fb0fda 0x98c41187fc9383) (w 0x42c340482385a2 0x14a42be49c3821e 0x14a40f784d4938b 0xbea4e3c5010952)))))) (q (q (q (q (q (w 0xbd64cf82f505c2 0x95c4e4c2dd05f5 0xc3c1fc4257933e 0x27360d288be9397) (w 0x226e1ea83d31135 0xd7a4e7c0b707e1 0x2dc43949d1876a 0x23c41af49d388ae)) (q (w 0x4ac47d83f091e3 0xd7a4eac457016e 0x221413f489d913a 0x15c24ebc863104a) (w 0x3b42c549d98846 0xeb41d9836493b7 0x277e232848a93bb 0x278628f84610af5))) (q (q (w 0x3b44f1c26b0519 0x279e05283ee93cb 0x277a4f4c44f07d5 0x3ac09249df889e) (w 0x11ec36449eb8156 0x15f42bf83a313db 0x27c62ab828c93df 0x16c441287e307da)) (q (w 0x27ce07981250b66 0xbf2003c0070b59 0xfd22d6c0d301ca 0x29c2c849f581ca) (w 0x44009862093ef 0x3a420c49f9801a 0x27f61d9849093f7 0x14fa4ffc0f10251)))) (q (q (q (w 0x3dc4ed4a018a1e 0x280e079828c93b7 0x255a502c5c702fd 0xbfc1f54957822e) (w 0x2940954a078606 0x282e07987449413 0xa42506c2df0afd 0x322507c2250446)) (q (w 0x1042654007800e 0x8a4111868a8193 0x12cc32d868c9423 0x131a509c4a50ad2) (w 0x32250ac391072a 0x16ec34840c9807e 0x28662b48129142f 0x12c250dc5290a9d))) (q (q (w 0x29c22f4a1d894a 0x17642c586410156 0xb043b14a1f8c36 0x89411381809443) (w 0x288e50b856a844f 0x322512c5290b01 0xf6c1fc4a27894a 0x4c008861c9453)) (q (w 0x184c3474a2b801a 0xf6c07183f8945b 0x28c61788754945f 0x15ea519c5110961) (w 0x19943464a358a5e 0x7741514a378ad2 0x34008863c9473 0x225c1af4a3b8026))))) (q (q (q (q (w 0x255c20c4897891e 0x28fe438857e947b 0x28a2520c3db083d 0x194c18785bb1412) (w 0xbb244bc48f112e 0x15fa504c5b50bfa 0x18441af4a4385b6 0xb6c2be4a458b6e)) (q (w 0x292629684d8948f 0x15ea525c00d0651 0x17d43344a4d8a52 0x294641283ee949f) (w 0xfd24f4c3d313d1 0x160a529c3db0846 0x2dc4f94a558742 0x295e12c821a93e7))) (q (q (w 0x107a4f9c45713e5 0x296e0748a59865a 0x297609587c9091d 0x297e2fc87e30519) (w 0x135c269823f03f1 0x15ec121853a94c3 0xf8c1854a638afe 0x299e298857c94cb)) (q (w 0x123a0aec5bf02b9 0x29a61d483570722 0x122a535c0570251 0x281c3b44a6d9056) (w 0x29be168828c940f 0xe0c1944a7181e6 0x285650a848e94e7 0x29d607982d10301)))) (q (q (q (w 0xa2a104c0550411 0xa3a0efc2cf03be 0x16444ed8a7783c2 0x131a53cc5dd0bb6) (w 0x28541c6c38d0712 0x29ee3358524942b 0xd5a53ec1c9050d 0x123a53fc30105fe)) (q (w 0x79c14d4a8188d6 0x2a1623d84169507 0x158a486c0f31219 0x1352543c64b0d12) (w 0x8f2451c4d31146 0x10541a34a898742 0x15c220ac04f073e 0x193c3474a8b8856))) (q (q (w 0x2a3e1db848e951b 0x2202548c0e90541 0x13a42b14a9387a2 0x1f742308400952b) (w 0x2a662198570952f 0xd1a4c8c7cf1321 0x14a45234a9b8732 0x2a7618a835a948f)) (q (w 0x1b6a4bdc04712f5 0x1f742014a9f8186 0x123a550c48b0c8e 0x44c20c4aa3950e) (w 0x1c742758722954b 0x15f4298899e954f 0x2aae27885629553 0x2a8e27883b51545)))))))) (q (q (q (q (q (q (q (w 0x1f32556c45712b9 0x220c20d4aaf8fba 0x2ace1dd85449563 0xed423483331239) (w 0x2ade1cf823c956b 0xcc42634ab98832 0x2a1c3fa4abb8a42 0x2afe0888140957b)) (q (w 0x1242560c4e90e3d 0x1140a14a87950e 0x27842634ac3827a 0x1c8a562c3330f8a) (w 0xb0c36d4ac789ca 0x258e4b187c49593 0x2572565c4f10e45 0x6844964acd820e))) (q (q (w 0x246e0cb891a925b 0x15ba567c6850ac5 0x90c2e144ff89fe 0x2b461ed841a8b87) (w 0x2676137899d0f95 0x273a569c2db1551 0xccc20349cf862a 0x2b5e29a857c95ab)) (q (w 0x228a56cc2470a81 0x15ba451c4f50952 0x20842634adb89ea 0x20842654add880e) (w 0x21ae18a886a95bf 0x251e3ee8661128d 0x16c2570c2390b01 0x21a41f74aaf955e)))) (q (q (q (w 0x95a571c31510d3 0x45c56842578376 0x2b9e18a83f095cb 0x2ba625284df0965) (w 0xa2a575c3d71541 0x1012145c1c3038a 0x25ac2b34aed81f6 0xc04578caed15df)) (q (w 0x2f441e4af38606 0x1b8a57ac2ff0606 0x1f8c3424af7857e 0xa3457dc56715f3) (w 0x2bfe254855e95fb 0xfd2580c26304fd 0x2752581c3f3005e 0x19444749d5833a))) (q (q (w 0x2c1e04d8118960b 0x15d4584c4fd0479 0x112c1b7842b082e 0x492585c7130892) (w 0x2c242b74b0d8b76 0x107a584c71306de 0x112c5858b09160e 0x10dc2b84b078892)) (q (w 0x120408f83e71613 0x2c3bf83289617 0xdac16282ab029a 0x1c4c1fc89a70e56) (w 0x112c0d28125014a 0x18e42dd85f501f6 0x1dfe180830315da 0x674587c0b50249))))) (q (q (q (q (w 0xb04161872b0dc6 0x16ec07d877f0eaa 0xc041818aed0c72 0x2c460d281248eff) (w 0x1db4585877f0ed1 0x10b42d683f48eff 0xd641d3849c8b5b 0x2c2e17f830106b3)) (q (w 0x60c585812107dd 0x1844318882505fe 0xc041818aed0c6a 0x98453887548243) (w 0xbf40e98287057e 0x49405b86e30296 0x112c2d687690e26 0x16b43b4812113ce))) (q (q (w 0x3ec224844b05fe 0x209431c85bb0bea 0xc041818aed0c62 0x10b41fa41218ee2) (w 0x52e05280bd0ed2 0x126c21683ef0ed1 0x1cac0a581250306 0x20943bf87710242)) (q (w 0x2bb431c86310b76 0x112c17f83030602 0x4863b680fb0892 0x52e05b845707e1) (w 0x1c4a2d6c09705f9 0xd5c1da87810a0a 0x184417f830109ba 0x1ffc31a856f0eff)))) (q (q (q (w 0x2c1c3b683030602 0x1b1c21987710e82 0x15c43a08b070242 0xc0c1808aec8243) (w 0x22d4433827e960f 0x14c42c048678186 0x10943ff876c9617 0x1f7413f80a507ea)) (q (w 0x159c34886850b3a 0x2c4e13183030602 0x1da22d6c0dd0b59 0xb0c37188671626) (w 0x219e22582630606 0x219c589c2c10e55 0x2c560c58aa090cf 0x2c660838b1788d2))) (q (q (w 0x200258dc6850acd 0x159c58ec6850fba 0x10bc3b687690602 0x1dc40dc849b0852) (w 0x1124090878510ce 0x10bc40548678e82 0x1084579876c9017 0xc0427888d695e7)) (q (w 0x2d43714b1f85fe 0x1a442ce82c304fe 0x1d04590c2630ace 0x4843c288670d8e) (w 0x184c58f48679626 0x12c2589c5670d1e 0x14543ba8b1f89de 0x1f3c591c30505fe)))))) (q (q (q (q (q (w 0x1e04592c5670d0e 0x180c3e04b279626 0x2cae2b386911653 0x2cb618183010ffd) (w 0x2cbe1d384f114fd 0x63c36384290932 0x184c596876d0306 0x159c342868f0fba)) (q (w 0xf1c24e4b318892 0x1aa459887811667 0x112459581830326 0x1e143a08b270ee2) (w 0x48643387550242 0x219e34287dd1659 0x3a4595caef0809 0x18e2598c3030602))) (q (q (w 0x2cb42348107140a 0x2cd630182ec940b 0x159a59bc6910acd 0xb440cb87f18fe2) (w 0x2ce63a087550ee2 0x10a41ed85ad07e9 0x24ee23a893a9677 0x3403ac0750fe5)) (q (w 0x24ec59ec2fd029e 0x11dc4c784170136 0xaac0a8493b8852 0x24ee49d81ad167f) (w 0x21fa5a0c1ad029d 0xef40c9878109e2 0x11d403784990d52 0x53c59e82d10fe6)))) (q (q (q (w 0x24ec1f1830b1682 0x29441e414f8852 0xbfc181814f1277 0x1c4a0a7cb3b0ed2) (w 0x28b41ad4b3b80ca 0x2cb43b64a2d8ace 0x1d5459c814f167b 0x53e57787410242)) (q (w 0xbf2577c4790b01 0xef459cc013001a 0x2d1627889aa9687 0x159a5a3c0c304fd) (w 0x2cec0a14b498d1e 0x4e402a83589697 0x10040dc80e908c2 0xc043b68435080a))) (q (q (w 0x1f742b082ff0606 0xd6634786130d0a 0x1dc422b82c30dc5 0xfbc05283590852) (w 0xbfc1818769140e 0x2cf21acc687104a 0x1a143ee8359084a 0x219c42c876c86b3)) (q (w 0x281a2d6c3590b5a 0x6ac3b886e308ae 0xbf2433c7690372 0x4f40a1809b1676) (w 0x1d042d6886706b2 0x279c0a78687104a 0x1a1c41285ad0ed2 0x53c3a082ff0606))))) (q (q (q (q (w 0xe6c59c414f8ace 0x128424d83fb06fa 0x2d0a1acc1b9085e 0x25f457645ad8782) (w 0x281e3e784b093cf 0xbfc18285650d0e 0x1a143ee8aec9677 0x172c0e84b3d8eda)) (q (w 0xb04590872a8b97 0x2c863a0814f0d8e 0x2d0e34885f514e1 0x2cfa3abc7570c71) (w 0x159a59fc121058a 0x2d3e1318b4d9686 0x53c3638b3f0e56 0x53e59087550e82))) (q (q (w 0x2dc590c2c50dc5 0x1f625a8c3ef167f 0xfbc3168b538b3a 0x2d5617f8303017a) (w 0x106a5abc12102a5 0x4f25acc419073e 0x280a5adc4330372 0xb0c0a84b5d84c6)) (q (w 0x2cb25b0c2ab16bf 0x98c39685f3115a 0xaac0a882c50e56 0x58c09e4b638eaa) (w 0x54404d842b012e 0xaac5b08b630eda 0x5fc2e285e896c3 0xb44079818f0fb2)))) (q (q (q (w 0x1da40a882c50e56 0x51420c846114a6 0xaac04d80a3012e 0xb145aa872a82a3) (w 0x115c0ae862c96ab 0x2d5437180b70296 0x108c3b88769032e 0x51417f8151084e)) (q (w 0xb1449e86e282a3 0x18e42ce87d90e56 0x1dc20aec301160e 0xb440c7842d140a) (w 0x1db40ae876907ea 0x28c04b814502a2 0x28c5af87548147 0x2d5c1558b610d8e))) (q (q (w 0x53c3c281210e82 0x48652f82ec8147 0x139c3ba84ff0f01 0xabc2bf414f89c6) (w 0x576219857482a3 0x1db416888b10ff9 0x1184181830108ee 0x22c627e8712855f)) (q (w 0x15b249ec4f90ad9 0x2f440d4a0589ea 0x10b43b68769160e 0x206e17f8303084e) (w 0x106252fc5030e25 0x54a5aac417009e 0x108c5aa81538892 0x1126051800f07b6))))))) (q (q (q (q (q (q (w 0x235e17f830111ad 0x2f405b8b210e55 0x18a417f830307de 0x2c8454586c69643) (w 0x235c23b87709643 0x1e0426e8b210c22 0x90c10d4b218a0a 0x2c842bf81510af6)) (q (w 0x54622487690e26 0x5fc224c5c50be5 0x17160798a7105a2 0x420a8c1510add) (w 0x109c2b64b578736 0x146c19384c096bf 0x12c433a853e96c3 0x206c5a8872a8ceb))) (q (q (w 0x18c441282ff0606 0x1dc421986c7160e 0xc0c05e83ee9037 0x22c42b74b0785fe) (w 0x206e40d87689163 0x2d462b88771085a 0x2d8e1fd84bb0ad9 0x1db25b2c05b0251)) (q (w 0x2d463a0815116a2 0x1aa43c0825d0a9d 0xe9c1db83b50a3e 0xbfc1808357098e) (w 0x19943bf814f060a 0x1c4c59686350c22 0x1de43a081510eda 0x8320a8cb511162)))) (q (q (q (w 0x154457e477f80c2 0x22c606c83f48aa3 0x1e0257ec3db084a 0x2c9c3c24b239646) (w 0xaac0a64b2782a2 0x2d46130855e965b 0x28c596c00f1659 0x2bd4162872a96cf)) (q (w 0x13c45914b698ed2 0x118424e83a714fe 0x1f3c3ee86130802 0x159c34386850d1e) (w 0x6b43b883030602 0x1e14593877116ce 0xe0c5ab4b2382a2 0x1b1a5abc4a10936))) (q (q (w 0xc0c1808b2315e2 0x2bc63a081510f0a 0x2cb4363842116d1 0x5443c28af10eda) (w 0x54659387710146 0x2cb40a881630935 0x11dc0518b270ee2 0x2bc43b68b270ee2)) (q (w 0x54e007815282a3 0x10a40078b410935 0x2cb60dc849a9647 0x54c591844b16a9) (w 0x2bc43b681510852 0x28e59387710146 0x4a40a8c5b91691 0x112e0c782ec82a7))))) (q (q (q (q (w 0x1a443018af185a2 0x2c9e3a085671647 0x2c1c05b8af70e55 0x1da417f830307de) (w 0x1d543a08af31076 0x2c742b4483b964e 0x1da4214876d0602 0x1d0441d86c7085e)) (q (w 0x2bce0ea82869077 0x2bde34885f50e59 0x14543c04b1d8ace 0x13bc3ba84f1164f) (w 0x23f4092483b9076 0x16b247ec2ff0606 0x3cc58645ad8022 0x1c4a586c5690d22))) (q (q (w 0x4459c4b418a02 0x16662cc82f29673 0x13022d6c3bd0b59 0x11c42264b498952) (w 0xbfc181888896cf 0x2c943c084f1167e 0xf6c59e856a967f 0xc0459f876907ea)) (q (w 0x1e04278883b0606 0x2ce259ec741164a 0x6dc0a14b3f88f2 0xd6c1dc80550d52) (w 0x158c347861314fe 0x20ec27882ff0602 0x2cf43638b250f02 0xbfc1808a2c967b)))) (q (q (q (w 0x239e0cd88e6945b 0x16ec47382c10ea9 0x1b1c371856b0d22 0x29427880df01c6) (w 0x38c444876881c7 0x1e042788b3d014a 0x1d0417f8303164a 0xbfc181893a81c7)) (q (w 0xf0425048898ed2 0xf1c5a5807691cf 0x6b40b588e70942 0x20941f780c30dc6) (w 0x2bd42b386c70d0e 0x1cac05182ff0606 0x20ec07188890ed2 0x11c423a8b3880ef))) (q (q (w 0x126423084010eda 0x24ee1818301165e 0x24ec1c082af0931 0x30c37181ad02d6) (w 0x20943ee861307de 0x1a1c342868f0d8e 0xbfc181856715ea 0x22243b4872b0146)) (q (w 0x1e043a0883b01c6 0xb0c3aa407780ee 0x30c41e407780ee 0x1b8a0b5c2ff0606) (w 0x1cac3b4816b00ee 0x11dc3b6407781c6 0x159c34287dd0802 0xc0c180849b08c2)))))) (q (q (q (q (q (w 0xb44420416b9076 0x6cc3548755049e 0x1d040b581830362 0x17bc2a8855882d7) (w 0x1d541688a7101e6 0xc0c0d681b30d8e 0x10043b642af860a 0x1f7423084710703)) (q (w 0xc042b38685089a 0x16b41ee80a30606 0x98c15788e70942 0x1d0441d80e30e56) (w 0x28e03b816b0f02 0x16020b5c4730899 0xd62157c39b073a 0x1b1c1ee81b916ae))) (q (q (w 0x29405a83fb07ea 0x1a442ce826304fe 0xd643e1875486b3 0x20ec2b386910c06) (w 0x1cac05186e300ee 0xc2203bc74101c6 0x15c43c240a396aa 0xf845aa40e380ee)) (q (w 0x10b440d876c86b3 0x1dc3c280e3084e 0x1dc203bc7410902 0x184426e807711ae) (w 0x2c844ec876881c7 0x1984263851f0af6 0xc141808a7f0c16 0x1dc3b883b509ba)))) (q (q (q (w 0x126638984fd0ef2 0x29fc30586611589 0x13f43bc84990eda 0x38c31a83b50e26) (w 0x1dc4182830309ba 0x29fa071c56f00ee 0xed43e284e70fbe 0x14142b744998606)) (q (w 0x38c3c087130aa3 0xf14039808c81c7 0x16b61318802878b 0xbf23a0c1a105d9) (w 0x122a401c06100ca 0x7c4105481b88d2 0x20f644383ea9077 0xc1417f84e10961))) (q (q (w 0xbfc3e78b1e910f 0x22260718785060a 0x159407184ef0f09 0x222434380e30f0a) (w 0x24ee0748a6e9113 0x29be06f842510b1 0x1dd258fc4ef0ac5 0x1e145898b271112)) (q (w 0x1de03b877101c6 0x1aa2071c3e10831 0x1fd41db86e30352 0x1a3c309864f06ae) (w 0x60c17f83010ac6 0x2c8613a89789113 0x7bc106829f0542 0x1dc27487790e26))))) (q (q (q (q (w 0x2c9e1ed83f2964b 0x2236412888d07dd 0xbfc18185630d0e 0x44c5928b270ed2) (w 0x2cbe03b85730f0a 0xbf259ec8030e25 0x9dc02384c10052 0x1dc14e82a10ab6)) (q (w 0x2d5e13b829e9697 0x1de438981ef1006 0x44c5168b6989d2 0x1da5b5c05500ee) (w 0x2dac5974b6996d2 0x1a12597c5730f0a 0xc0c18085671156 0x1dc4597876d16d7))) (q (q (w 0x2dbe0678b3c96db 0x1014200817b0fe1 0x6e43aa8b1b0fba 0xc0459881410306) (w 0x2db4597876d0606 0xb240ba82ec8fe3 0x2dbc3b44b319696 0x2d2e09e80a507de)) (q (w 0x101434886031661 0xc0434287dd0802 0x1fc41818b2f0eda 0x1d540dc8b4a965f) (w 0xc0c3438825165e 0x159c3f88b6d05fe 0x2cbc0858b3c965f 0x82a3f8c0770fe2)))) (q (q (q (w 0x15cc3c24b2f83de 0x2cc652f87f18fe2 0x28b434380551119 0x223617f83030ac6) (w 0x2cf603b811309ba 0x1da25a0cb410f01 0x1e143f88b27167a 0x1944db4b3d9662)) (q (w 0x1dc1fb813f07be 0x29fc1dc86a8936f 0x1a3c3b88613036e 0x200c0a085631626) (w 0x22343b489b7019e 0x2d043c284dd0e26 0x1012354cb310fe2 0x1aa4074888d92fa))) (q (q (w 0xc0c1808b3d0eda 0x2cc43c287f109ba 0x1db41818b2a8d53 0x1dc07483010226) (w 0x12a40eb84c08fe3 0x126426e87790e26 0x11a427f878111ae 0x1fc43c284330ee2)) (q (w 0xc0420286350c22 0x1db435480e90606 0x43c08582fd0226 0x21c425347f180ee) (w 0x2c924dbc7f100ee 0xb245184b2596d2 0x4e4150818310ce 0x1752433c3e700ee))))))))) (q (q (q (q (q (q (q (q (w 0x2040f1805d0b4a 0x1dc14480050002 0x2940ee822d10ce 0xfbc26584c714fe) (w 0x180c41286610c26 0x1a1c342868f00aa 0xc042b18a2d0d22 0x47c18282ff0606)) (q (w 0x8b4292400189d2 0xc044be8892800b 0x1dc43b684e90606 0x43b4842f084a) (w 0x26dc3bc87f10d52 0x1e0423484988003 0x10ac3b8876d09fe 0x1de400087850866))) (q (q (w 0x1832000c6a9136e 0xbfc27688d7140e 0x15c2040c775060a 0x404044998862) (w 0xc1417f84b08b4b 0xc0c18088ab0cae 0x25443bc46a989c6 0x1e045b587850d52)) (q (w 0x169600087750b4a 0x16943b68425164d 0x224e16f82a08fe3 0x7bc3bc8a37132d) (w 0x13bc03b83010e26 0x91c43348ab83ba 0x12d405281c9040a 0x180c41287cf07de)))) (q (q (q (w 0x200c2b186910d0e 0x22ac389829f04ee 0x1dc18282ff0606 0x44c3f884ef0ed2) (w 0x1dd42d2876d00ee 0x2a2c3c247f18002 0x16962d2876d0fe2 0x16943f8ca990ee1)) (q (w 0x427787748b4b 0x1e12401c5a50f0a 0x43ba85a51676 0x7bc14f40019006) (w 0xac017813e8b4b 0x219e130827e9007 0x2cfa455c4dd1649 0x21c42bf838308e6))) (q (q (w 0xe024bec00100ee 0xe8c1c18b3908f6 0xc042bf857d08c2 0x1a143ee80010606) (w 0xe0603b88710ad6 0xe044dbc4990f09 0x248c45587848703 0x22321c0c38109ba)) (q (w 0x3a4181830109de 0xc943ba81130eda 0x403b83810dca 0x1aa43bc4381936e) (w 0x13fc2b7877509f2 0x10cc3b888d70f02 0x1c4a446c6130ae2 0x1e0435487791382))))) (q (q (q (q (w 0x1dd419580810056 0x2061c0800100ee 0x15bc27a8ac50ef1 0x199c18283030102) (w 0x1e02040c7f1111a 0x2a643b888d712a2 0x1dd2446c6350c22 0x235c3c084ff0d52)) (q (w 0x184444687790fe2 0x15ca040c0810c6a 0x10ac401832b14be 0x4040876d0226) (w 0x1c4a040c0770702 0x1dc0158031165e 0xe0c193432b89ba 0x53c3bc832b0ae7))) (q (q (w 0x61c080010102 0x29424188890271 0x184c1f783eb14fe 0x1a1c3478055104a) (w 0xbfc1818563145a 0x1e1445583810ed2 0x10143b640818002 0x1f7404080e90226)) (q (w 0xc0c18085670d0a 0x6000878500ee 0x2060ea80cd050d 0x64be80010ee1) (w 0x28d20a7c4770af5 0x3d420242ff88f2 0xc0c2b386850fba 0xcae00086c70602)))) (q (q (q (w 0x22821c0c6270435 0x1fe4147448383aa 0x34009861e8d53 0x36c30f47f18022) (w 0xd145324803819a 0x187a444c41d0832 0x86a446c0cb01aa 0x95410648ab84a2)) (q (w 0x62c41348d783d6 0x1362413c457116a 0x10b42b6497d8a52 0x28b616286e0936f) (w 0x131c265822d03c5 0x28d625487429463 0x164a52fc4e71575 0x1952532c0b1018a))) (q (q (w 0x29fe00680110026 0x1eda55dc3e116cd 0x15f2562c4e909e2 0x1fe41464b2590e2) (w 0x1f743f180fb164f 0x2cbe153821a9657 0x9fa598c185161d 0xf8454245eb8bd6)) (q (w 0xedc0ca848e950b 0x28d627b8a349673 0x2cee12283a50a75 0x1f7414780430809) (w 0x42434886850bea 0x17cc45687cc967b 0x2d063fe8107167f 0x1a5a5a5ca230249)))))) (q (q (q (q (q (w 0x2084203469787a2 0x227a5b3c33311e6 0x9bc14d8b6983ce 0x13f45b3870696d7) (w 0xb9444f4b6d8386 0x2dbc5b586f696df 0x2826504812496d7 0x106a4bfc43112fd)) (q (w 0x3944d64b6f8226 0x2dc608b8852935b 0x71c0e083150969 0x4aa5bac70516e7) (w 0x49250bc567142e 0x6241764b7782a2 0x2dee230840296f3 0x22a4b3c1f312cd))) (q (q (w 0x26125bec3c7036e 0x14543824b7f8576 0x1f8c5674b8189de 0x15fc121889e9707) (w 0xa1a5c2c4770af6 0x2be41474b878aba 0x7140e181070ad2 0x1bec5c287011713)) (q (w 0x15c43858b8596d6 0x2e0427887089717 0x2e2c2b8870b1703 0x1bec5c08b889717) (w 0x1c04219870b16d6 0x2e125c4cb8b0852 0x13742b74b819702 0x2e042b7870a970b)))) (q (q (q (w 0xf444a586fe9717 0xccc33388ad15da 0x1c14383870111e6 0x1bdc28184fd129a) (w 0x1af45c0870b1716 0x2dac37d81c31712 0x17d416482929703 0x118447986690afe)) (q (w 0x15bc27e8b6d0e0e 0x15ba5b6c1c50386 0x2db43828b898a06 0x2e2e5b586fb01f6) (w 0x15f416480f30525 0x17d433084c90a3e 0x1c1c5b9865f0cae 0x1bfc28184fd0e0a))) (q (q (w 0x2e2c38089d90ade 0x1bec0e381c50386 0x213a0e3cb8516d6 0xd7437f80550862) (w 0x3a4333861311ca 0x2db44798333076a 0x141438287070e12 0x70c26e850309fa)) (q (w 0x2a2c3808b810e06 0x2dac37d81c70d7a 0xa2a0e3c6f70ade 0xb4437d428b95f6) (w 0xa2c16086fd16d6 0x2dac37d81c70e16 0xa2e2b3870a838f 0x1242149c24f1565))))) (q (q (q (q (w 0x7ac5244667876e 0x13541d083468df7 0x43c03081388dfb 0x1c260c8881a8e07) (w 0xa8413a81e70435 0x644247481b853a 0x292613a829a909f 0x1472559c32d1469)) (q (w 0x167413e4385870a 0x159c5b5c69115f7 0x4f25b6c1c1038a 0x11544fe4b73886a) (w 0x23cc57d866893fb 0x140c27e87050e0e 0x1be40e081c50386 0xbea0e1c56f038e))) (q (q (w 0x70c37b4669836a 0x7040e28b6b0516 0x12820e0c1c70df2 0x6e459681c38736) (w 0xa2e5b6870a838b 0x123a382c37908bd 0x27643804707874e 0x2a2c380470b8382)) (q (w 0x2dd20e0c6bd0382 0x1c2c37f84dd0a06 0x179c32d86f70ade 0x71c48186f88d7b) (w 0x70435e870b0dfe 0x1af603281428383 0xa2a37bc2c91389 0x7060e386f90382)))) (q (q (q (w 0x1b1a0e3c4611545 0xc141b940018002 0xc1658380008517 0x265a1b9c0df1005) (w 0x138434546c789c2 0x1bfe2708a268df3 0x235a380caf50001 0x13ec37d470b89f6)) (q (w 0x200e2708a128df7 0x246bc18f14e9 0x63c2e248fd91fa 0x240e0ce89d28b8b) (w 0xd92040c2730101 0x27da4cbc44f08aa 0xa024e9c1c10166 0x1f743544281839a))) (q (q (w 0x29944cb46a98fc6 0x27de0e088c907de 0xccc1ec80ef0809 0x289e21c849a9427) (w 0x241a53acaaf0249 0xccc2634aaf81f6 0x272a57dc4a515eb 0x1f742008357079e)) (q (w 0x272e34786130d0a 0x1012583c03903c5 0xc4c2584b6b8666 0xa3a5bac55316db) (w 0x31a5c0c10104d6 0x16ae0e085850b56 0x2e2e21781b90285 0x1ec25c6c32907f1))))))) (q (q (q (q (q (q (w 0x13625c7c4f109de 0xedc35b4b918a6a 0x20b42034b93876a 0x2e5625287a4905b) (w 0x136a5cbc55d07e9 0x70c24d4b9992aa 0x40408485aa8387 0x11dc20f4b9b81f6)) (q (w 0x88c1168542973b 0x2e8621083f2973f 0x2e8e02680510839 0x2e9602280490839) (w 0x2e9e07a846d0805 0x159c27788ed0d1d 0xf0c1df800c91db 0x2ea60c78128877f))) (q (q (w 0xde42454bab81ea 0x165c3434bad891e 0x1ae0e0806a975f 0x16222c2c1c10b09) (w 0x70444d45898382 0x164e0e085929137 0x16422c5c1c10b15 0x7042ee45918382)) (q (w 0x177e0e085de8bbb 0x85a2edc1c10bb5 0x7044cc42178382 0x21460e088509333) (w 0x1a50fc1c1143d 0x7044ed40078382 0x29e60e08a7893b7 0x29922f5c1c10bd5)))) (q (q (q (w 0x10943d041c18382 0x10c43664a658db2 0x1eb2532ca650846 0x1b2a5d8c4fd0a06) (w 0x7925d9c7890856 0x19025dac5910baa 0x2ee63828bb78bb2 0x78a5ddc5910bb9)) (q (w 0x3245dec5910baa 0x29945d94bbf811e 0x1fb414f4bb38ac2 0x7bc27b84d49783) (w 0x16142d04bc38952 0x17362c885cc978b 0x5025e3c3b50a85 0x2c1438a878700c2))) (q (q (w 0x21ae252886a9793 0x4c00680110cdd 0x2f362c983649797 0x2f3e1d4832f06ad) (w 0x1b0a5e8c2c30d75 0x2f4e16482df0ffa 0x2f561f181150831 0xa61068029040d)) (q (w 0x2f45ebc0b50dcd 0x6e421484a097b3 0x2f7646a84d897b7 0x1faa497c113125d) (w 0x1fae13e827f0042 0x63c5efc0f514e9 0x2f8e10c82c697c3 0x2f9623384630c35))))) (q (q (q (q (w 0x2f325f3c8710b05 0x3941fc4be98622 0x98c07d828c97d7 0x2fbe024834697db) (w 0x159434885f50ff9 0x2fce27984d497e3 0x2fd626a805109a5 0xa7a5fbc10712e1)) (q (w 0x2540a14bf98226 0x155457a4bfb8282 0x2e2e06e8b8a97fb 0xd5a5ffc0dd0285) (w 0xf6c2af4c018666 0x30160dd84a09807 0x301e147855715d9 0x100a604c0d50271))) (q (q (w 0x44c0a04c0b8202 0x114c22d861a981b 0x2bb22d5c58b0b56 0x17d407d8c0f93e2) (w 0x304634287dd0d22 0x2c0a5d0c3db1741 0x220c20c4c1387b6 0x305e0cb8aa2982b)) (q (w 0x2f8260cc1130541 0x3a41514c1b817a 0xccc4b14c1d8592 0xcf4084867892c7) (w 0x307e0d282f08cf3 0x258a548c2c91521 0x8f24b1c7dd0cc2 0x72413e4c2180a2)))) (q (q (q (w 0x309629188509847 0x2142613c84517d9 0x7241034c29849a 0x30b62c885d49857) (w 0x154c57a4c2f9462 0x2f44eb4c318f8a 0x15744d683289867 0x12c44758356935b)) (q (w 0x30de18a83ee986b 0xb245f64c39817a 0x29e60548a789877 0x275e05e831513ad) (w 0x30f607780f90b25 0x20fa61fc24d05d5 0xc4c1ab4c41861e 0x310e22a84908627))) (q (q (w 0x3ec01d8039180d 0x31160218592980f 0x812623c2c905d9 0xe441ab4c239846) (w 0x3126187838b8716 0x1ff248fc0e1123d 0x2bdc2b44c4b8592 0x312a626c26315ef)) (q (w 0x1946044b839706 0x41c3fc872c9813 0x17d4627c7dd08d2 0x314e348868518a3) (w 0xb2c2ed4c558ad6 0x19e60f0867898af 0x316611582310991 0x812193c02b064d)))))) (q (q (q (q (q (w 0x22d262dc1dd0392 0x162a62ecb470aae 0x68c43f4c5f818a 0x63c07a8b4a98c3) (w 0x319616286ee98c7 0x19fa633c31b0961 0x190422e4c69888a 0xd8c22e46418bb2)) (q (w 0x28b61608a2c86c7 0x119c5a58c3d132d 0x20941e883ed090a 0x25c2635c5690d0e) (w 0x6cc5134c6d81ea 0x31c629f87ba98df 0x49e202834d024d 0x12141a6c01d0255))) (q (q (w 0xfb434885bb18d6 0x1a1c41283d107de 0x49c1f74c6b8ad2 0x16ec07a812787a2) (w 0x1a1c4128c738d22 0x31d62b486850fba 0x1b6a63bc24f0a89 0x31d405b8c79858a)) (q (w 0x9b62c8826c98f7 0x31ca63ec1cb0505 0x1c3405e86850fba 0x31ec2b48687104a) (w 0x1b0416286ba98e7 0x31fe2398a7e98f7 0x320618b832f1799 0x135a641c2c10d81)))) (q (q (q (w 0xb7410d4c8583ee 0x116c5e642d985b2 0x1b7a643c0c108a6 0xe4c29f4c89858a) (w 0x14543a843938712 0x14a44d04c8b91a2 0xcbc2c74c8d89e6 0x163e1bd845d0c76)) (q (w 0x323e36f82c30e7d 0x324616682d30bb5 0x1cca1b1c36106c5 0x288439c4c938582) (w 0x325628a87ba9443 0xfbc640826704fd 0x113c22a89970382 0x1d4264bc32f07a2))) (q (q (w 0x127264cc515147e 0x1bb40d6857b0a8e 0x151e3d186d10f62 0x320618883351901) (w 0xd9420281050381 0x2c41e883111902 0x151a64dc46f08da 0x31bc35d45479932)) (q (w 0x1d2c506875e9933 0x327e0828404993b 0x2fca64ccc990d9d 0x327a5f9c4a90a52) (w 0x28343944c9f866a 0x2bc6434ca18e4e 0x328e5f987ba990f 0x227c652c5350af5))))) (q (q (q (q (w 0x278e08089e2994f 0x32a61608ca70ec1 0x328e3d78ca30f69 0x149a655c15905d9) (w 0x23c0634cad8452 0x41b285af16d6 0x6e437540c78046 0x3434045af8356)) (q (w 0x32c616785dc995f 0xfba659cc930eb9 0x4c3224cb5990e 0x2ccc3a84cb7801a) (w 0x443284cb98d4a 0x1afa65dc00d0026 0x20944644c7398e6 0x32fe05e8880997b))) (q (q (w 0x2a4a660c7290d8a 0x98c59e4cc3814a 0x2daa662c1c1167b 0xcb44994cc7901a) (w 0x4c0088cae9267 0x21d406185ae995f 0x1ccc63788ca8b5f 0x30c6414cc987ce)) (q (w 0x332264cc3e71932 0x220464c82c1017a 0x15841e883fd08d2 0x4c30c4c9988c2) (w 0x22ac17d4cc9801a 0x333615b8ccb85b6 0x6e4666487590ea 0x1c340618ac8999f)))) (q (q (q (w 0x1a1c41283ed0582 0x3332668c3d10ad2 0x334416088810b5e 0x16be64c83d108d2) (w 0xadc4cf88ab1391 0x272613889849103 0x32664cd846116fd 0x1b8415e8a3f1309)) (q (w 0x118464c87290186 0x1b0a2d7c5af1526 0x331264cc727017a 0x3245184cc587a2) (w 0x334e037803299a3 0x4a42c9803b0809 0xf440d280ab187a 0x278c622840499ab))) (q (q (w 0xd9416881071306 0x335e237846d188b 0x7925a4c4f71691 0x2f439944c5898a) (w 0x2acc39b4cd98d9e 0x2bc04780c7080a 0xf4430d8c9f0b16 0x2cba047c7350046)) (q (w 0x2be2bd857f0a6a 0xfaa063c531113d 0x15a434388251902 0x2dac3694ab387a2) (w 0x1f7423083ff015e 0x1ffc1e885690d0a 0x1b0c2b486850fba 0x11b455943ff87a2)))))))) (q (q (q (q (q (q (q (w 0x1f7403b8c8915da 0xfb405580b70d0a 0xf442b48687104a 0xffe2308a3f07fe) (w 0x335a3ffc3350809 0x1a4434285f50fba 0x16bc1e888d10ad2 0xc6c18e811f0002)) (q (w 0xf4441e83ff095a 0x7544e4828687ff 0x1c3c3a58cc3107b 0x147c29f4ab385d2) (w 0xb144d586da993f 0xb144d586ec99b7 0x118466d82e9107a 0x1a1c41283ed014a))) (q (q (w 0xf441ff8ab30ad2 0x28fa1ffc5af08c2 0xffe1ff8ab388c2 0x232c35d80c30d81) (w 0x1cd405e86d09197 0x2bc43fe86c099b7 0x326c3934cdd85a2 0xfac34287dd00ee)) (q (w 0x15a4343882507da 0x335a66fc3d107fe 0x1a442fa80770622 0xfac01186850fba) (w 0x15a4343882507da 0x16be66f83d10b5e 0x229a3ffc1090ffd 0x232c66bc57f05ca)))) (q (q (q (w 0xc440474cdf9526 0x11bc23688cd095a 0x337c08f80010e1a 0x2a4c23083ff0b5e) (w 0x20941f586850fba 0x23e1e885630d0e 0x1f7408f80011935 0xfac04785630d0a)) (q (w 0x158c5498687104a 0xffc23083d119be 0x301c50f408f8b5e 0x3352188c0bb0252) (w 0xf444f343ff8176 0x279e0c28b4a8b5f 0x2dfa5a4c1d51691 0x326e2308b7f8582))) (q (q (w 0x236c541c8711505 0x28fc64d48db84de 0xc446354c9b88c2 0x3ec220848508aa) (w 0x16ec2fa85af0722 0x15a434287dd0d22 0x155463388068623 0x1ca41688a7118c2)) (q (w 0x19040d881b30d46 0x60c3f780b71196 0x17d42d783910882 0x1a1c3e786910b76) (w 0x1b0418887330ad2 0x1ccc513808f0e56 0xff41f386c10622 0x1cac04784610ac2))))) (q (q (q (q (w 0xad466543119936 0x326c2348732856b 0x121643a87288723 0x16be65289431001) (w 0x3114643831707dd 0x116c1e887ff0882 0x17d439586dd08de 0x1f7434388250d22)) (q (w 0x120424285690d0a 0xe44188808f0e1a 0x1f742d788a71936 0x326c23085690d0a) (w 0xe4643882a08623 0x3544e1868103da 0x28fc39344858196 0xc462308c9b0622))) (q (q (w 0x21722d7c2cd10a1 0x95410d485d821e 0x1104237864090eb 0xf441f78c6186f6) (w 0x1dc42b48687104a 0x321e07a8b3098d7 0x15a434885bb18d6 0x23c23486cf19b2)) (q (w 0x2e52635c31104f6 0x1ea42a38c67149a 0x147c5f345478f9e 0x1a3433b85470a7e) (w 0x19041bc85630d0e 0x4220846108de 0x11a43a4808f023e 0xb4c428454798d6)))) (q (q (q (w 0x21ec132821d172b 0x16745a382830d56 0x62406185630d22 0x116c506875d17cf) (w 0x11843a4846f0a8e 0x4188808f0882 0x151e2348c6b023e 0x1cb43ae88791999)) (q (w 0x1a442fa82630dd6 0x98c348859d168e 0x11a438d85470ad2 0xad22a3c31118d6) (w 0x2f463a4c6b8366 0x335c3614c758622 0x31d62308c750d76 0x326e3618a0d0d89))) (q (q (w 0x326a4f3c0f513cd 0x11bc4f3800117ce 0x118463a80c308b6 0x31d6188808f0882) (w 0x1c3c36f82b50e7d 0x332e24086df10f2 0x33560dc81ad0dc1 0x1b7a66fca350ec1)) (q (w 0x11840d68ce1947e 0xe561ca853e99c7 0x11041bd8c8b0c82 0x229c652874c9917) (w 0xe9c64583570666 0x42408461093a 0x19dc3478613023e 0x31d467185690d1a)))))) (q (q (q (q (q (w 0x118466b808f0a8e 0x1cfa645c46119c2 0x151c0dc8461147e 0x11bc5f34ce198ea) (w 0x338e08f800117cf 0x42208be719c1 0x116c1888c75023e 0x1cfa5f3c08f1916)) (q (w 0x28343884ce1999a 0x28fc6704ce58e1e 0x338c5f3846119ca 0x110463a8c8b08b6) (w 0x19fa5f3c311011e 0x16242bb85d1098a 0xfbc06280b1198a 0x101416b82d506f6))) (q (q (w 0x41c3fe8641051e 0x1204047844108de 0x98c1e88b3d0a8e 0x1a442fa828900ee) (w 0x1a143ee8687104a 0x2d1c1888be70ad2 0x15a413186910b3a 0x28c2047c31117ce)) (q (w 0x3a44ae42d5894a 0x131664186c48623 0x193c49b454798da 0x151c2bbc5630d1e) (w 0x30f41a683ee9463 0x265a1a6c3d107fe 0x6941a6848f0712 0x193c200830118f6)))) (q (q (q (w 0x1a3c2dd88250fba 0x25c434886870d0a 0x28c422b85470ac6 0x206a1a6c08f07a2) (w 0xb7c16188cb0622 0xf446608cbf0d86 0x1b12188c27b18e6 0x115c63683ff97a2)) (q (w 0xc46047834d0622 0x265c0e0834b107d 0x1004380848f0712 0x193c2bb819707a2) (w 0x1f7420080410d1e 0x25c41e8856b0d0a 0x2fdc047834d0622 0x5241b24311811e))) (q (q (w 0xf601e833b02fa 0x1bcc0a4c2df1551 0x60c5b9433b8dbe 0x1a3c052864f0916) (w 0xff41f385631526 0x11fa1a6c4810ac2 0x151e2bf857d0746 0xd3241fc8711035)) (q (w 0xbd21a6c97101d2 0x28c638886db0356 0x123c19d83bb0d3d 0x33340c181ab036a) (w 0x28c42b1868f0c9e 0x1a7e074883e8677 0xcec39f8a9392e2 0x2fdc1a684571462))))) (q (q (q (q (w 0x1c3219dc08f0622 0x1c9a1a6c6db058a 0x2cf607482c5107e 0x2cf436f89950db9) (w 0x521a6c0e9069a 0x2cf600680130022 0x115c4b881070699 0xd36047833b0aee)) (q (w 0x86c34582751471 0x271428f85310e3e 0x145438e8871164a 0x1a1c4128c969473) (w 0x25c402086910b3a 0x158c34287dd0802 0xcec2bb834d07a2 0xc4408f8001011e))) (q (q (w 0x1ccc24187a28623 0xd364a486c28677 0x25c22bbc0f50d85 0x20fc2bb494981d2) (w 0x23c639897101d2 0x214a2bbc08f17ee 0x91c425485384de 0x169413b86809097)) (q (w 0x1c0c09c894300ca 0x6b43868727090a 0x2f9e0838748890b 0x1302636c99b0e1d) (w 0x7543a6898109ee 0x31ce18788d10666 0x1f741f58401132a 0x158c3438685104a)))) (q (q (q (w 0x31b466180e907a2 0x23c4b8810712e2 0x3a441f870c87d7 0xfac5fb872712e2) (w 0x3a44ca43eb811e 0x32d263ac70f12e2 0x1f74200832f18e6 0x1a1c3428105104a)) (q (w 0xf444cd8c890ac6 0x25c463a811f0002 0x31ce2bb808f07d6 0xcb42b1896b0801) (w 0x7a4102823700a6 0xa1444f864500c2 0x31cc06680db1336 0xf4463a897101d2))) (q (q (w 0x23c5fb808f0aee 0xcbc6408cb480a7 0x121436e845307a2 0x1a1441287dd0802) (w 0x41e885630d0e 0x1ccc08280ff023e 0xfac029897101d2 0x41c04783110aee)) (q (w 0x1c6a029c08f12e2 0x25c45f38949107e 0x9f21f5c311011e 0x11410244858396) (w 0x25ae13b85a49293 0x20fc08580750d39 0x28fc23c847313f2 0x28c466582f50dc2))))))) (q (q (q (q (q (q (w 0x32944534be799aa 0x30c5fb8be698e7 0xfac029808f014a 0x1a7441f4bf78aee) (w 0x28c417a86e101aa 0x28c666a8ccb17ce 0x1c445f3c1b905e9 0xcc28d807898eb)) (q (w 0xfbc187895f03ae 0x4b43e68631104a 0xf44074812f0d3a 0x1cfc41f81b70372) (w 0x3382019cc750372 0x55463a80331526 0x23c5fb877b1462 0xce2bb83eb00a6))) (q (q (w 0x1aac176824b1921 0x255438f40798326 0x9342ee8333054a 0x2c9428f85410492) (w 0x92e3878a390e46 0x25560d6883f0dbd 0x12a426b81eb114d 0x904045495f89ee)) (q (w 0x229c29a82530afa 0x1a94033835f074e 0x234403c811f00ba 0x1b7c199874d12be) (w 0x1a3c30986910c06 0x162c061832d0ad2 0x406285890b46 0x255441f80b1023e)))) (q (q (q (w 0x1a1433080e90496 0x30c2b4868d0cee 0x2c402080c50b22 0x1004083811f0002) (w 0xf442b486850fba 0x15dc019808f12e2 0x3202019c05307d6 0x1e65a3845304ce)) (q (w 0x32b2045c0111991 0x162429f85450cd6 0xe4c19983170696 0x47c0008a390e46) (w 0x1a3433b866101d2 0x209401983ef0082 0x1a143ee84010d0e 0x23c4b883d10ad2))) (q (q (w 0x25c438780ff0aee 0x4465b4241811e 0x23444af874c8497 0x19fc13087830dbe) (w 0x111407f85910516 0xcbc18a83170c82 0x3a408f80010666 0xfb41bd8041065a)) (q (w 0x90403c83d107de 0x1a442ce811f0002 0x25c434287dd0802 0xfb41888577011e) (w 0x20941e8803307de 0x2c0402985690d0e 0x15a4348859d0066 0x9bc2d2403380a6))))) (q (q (q (q (w 0xb3c12488408083 0x16942ad874280a7 0x23e11581e480f3 0x812120cb8113c6) (w 0x76a145c1e900c2 0xc46102820d0a02 0x164a1a5c31717d1 0x8121f5c0ab0176)) (q (w 0x82a222c89f046a 0x1d222bbc1f109ee 0x1294633433b8676 0x2594200467f8f9e) (w 0x13ec03c46a58666 0x232c16186c480f3 0x81a4aac27b017a 0x186a4b8c02903b6))) (q (q (w 0xde41ab4a318ba6 0x7bc26487b49473 0x2a4e288850f03ba 0x28d43d783150961) (w 0x14442878af50f6a 0x1eba5c0c0330e42 0x2bd43da83151692 0xcc39085110a1e)) (q (w 0x2945794be9861e 0x2fa451983ef0f5e 0x1444289855904c2 0x1c8434388250f9e) (w 0x158c342866107a2 0xa7a579c0330e72 0x1f743e78b811266 0x98c3a78a9304c2)))) (q (q (q (w 0xf4428986870ab2 0x1a143308af30a22 0xce01987210ac6 0x23ca499c01d1859) (w 0x135a579cb6b1042 0x2e0627e86fd8dfa 0x2fa637a80b70db1 0x250c404882116d5)) (q (w 0x258426b48218e6e 0x6b4219813c92c3 0x31d6438829a97ef 0xc2a640c3b51235) (w 0x7bc1a4855f013e 0x2654438899d0536 0x9bc24188a103a6 0x30b4583499d814a))) (q (q (w 0x1a9411680571907 0x1cac39b882115e6 0x1b0405580bb01ea 0x15c42b7843309fa) (w 0xf445c48735119a 0x2ae019873d0512 0x2472352c1971541 0x15bc1da84fd1286)) (q (w 0x3a40cb85510e76 0x1ccc019873d107e 0x2ae559899d0156 0x270a410c0e91629) (w 0x2d6c21981b90d7a 0x55415f88da8d7b 0x2dc34e86c491b7 0x236c16086e1132a)))))) (q (q (q (q (q (w 0x236e05288a103a6 0x216a4cec2c30e51 0x24e439a48219042 0x140c39d894305f6) (w 0x15bc2a888ab09fa 0x115c234882104ea 0x1b7446586bd0e66 0x1cf439482df133a)) (q (w 0xf4405280ab11b6 0xdec32040ab8066 0xa1614284448d7b 0x31d208dc9490235) (w 0x20865b4844584de 0x1f343188825186d 0xfbc5c488cc91b7 0x2fbc1064939904a))) (q (q (w 0x270e27e856e9293 0xf445b589390c61 0x1cdc019873d0d3e 0x1cf44e180ab1042) (w 0x1ae2055c0331042 0x14b426a493980b6 0xfbc47d87ee962b 0x69c33348fb87a2)) (q (w 0x2b7e56f8aec8ccf 0x1a9608384690d49 0x1ee434b8c5b15e5 0x2bce12a83d10e16) (w 0x2f7454dca9b0a9d 0x80c34b87b90a5a 0x9cc06682870392 0x2bcc03280610f0e)))) (q (q (q (w 0xff444f82bb04aa 0x23241da883095e7 0x115c16286f49063 0x2da60198af296b7) (w 0x1b641628be91411 0x2da436c818f18b7 0x2da616881070066 0x1ee409a8a7d0d2d)) (q (w 0x125c65289c9093a 0x29f63d58753020e 0xdfc53e846102ad 0x1d4c08384ad0a3a) (w 0xf4466388c882af 0x1bd40c4815694fb 0xb44174889f058a 0x55e019875316d2))) (q (q (w 0x2fa436c819b1411 0x41c16281570dea 0x55e019875305a2 0x11a40cb8b5b1541) (w 0x1d4c1e8810702ae 0xb043b341578066 0x2ac01981571543 0x11cc28d86c882af)) (q (w 0x2b8241ec83d08f2 0x7a43b58205050a 0x1840ea889f0a36 0xba441e80db0f0e) (w 0x2a8401987b30102 0xb4462d42858066 0x2a8436c86f50336 0xcc3a982c5050a))))) (q (q (q (q (w 0x1bd422b8b16850b 0xa143d583d1058a 0x1d4c0ab81070066 0x227a0abc0ab0066) (w 0xa16105820f0466 0x15d21a5c1010695 0x845cd483d8a0a 0x1f741f784b516d6)) (q (w 0x183430588250f9e 0xf44252833306ae 0x115c0d088309543 0x1edc37787611063) (w 0x1184419865695c3 0x14741b38a630962 0xc5425283331067 0x20ca58bc3d10f4a))) (q (q (w 0x196c2584b6987a2 0x12941998b689737 0x2c5c1e8831515c2 0xb04162850509fa) (w 0x1845c04b179532 0x15ba5b4c1eb0416 0x2b843d24b17962e 0x2bec4f088bc95c3)) (q (w 0xd5c231834a9703 0xccc3e287c716d6 0x1eb21a5c3d10ffe 0x183c1a58bb116d2) (w 0x1244323864b0fba 0x1ec422b81a1076a 0x1d7c54c85510f46 0xff44c082c1113e)))) (q (q (q (w 0x19f23e3c2c50dda 0x20ec3d6467d8c06 0x183c1a5483b9762 0x1244323864b0fba) (w 0x1ec43af83b50342 0x1e8c22b85510582 0x20ec16286ed1532 0x33406d861d00c2)) (q (w 0x1dc58b874b0f8e 0x12d447588e48697 0x1d323e3c4a50666 0xed43e3883b9386) (w 0x2a6446887490ea2 0xb1457047c78aa2 0x642d548eb87a2 0x22f41ad88c90716))) (q (q (w 0x19743ee86130c56 0x12d408081090cae 0x1294199886b0d2e 0x23aa080c31507a2) (w 0x2ac03b81010582 0x2c62080c1c9023e 0x2a64080410988ae 0xd2c0e487c70aa2)) (q (w 0x1512080c0ab02ae 0x270c080434b849a 0xf44084410182ae 0x12d616286ec8213) (w 0x1d2c54c87a30212 0x4060ab80ab0202 0x2d82084c1d50509 0x4240328061061a)))))))))) (q (q (q (q (w 0x40428181d50102 0xa32080c15707ce 0xb141a642858bde 0x270c3a684a510d2) (w 0x23ea1a6c31507a2 0x1d842d5c0b70336 0xc543698c650582 0x154441947c79386)) (q (w 0x12944e1831507a2 0x55c08087c70666 0x20ce50386308f8f 0x55c05587c70699) (w 0x1f74622434d8202 0x16c419c84530fc6 0x66c3f785871202 0x15023e3c0fb07a2))) (q (q (w 0x2dc25a4541843a 0x1d7c3e386ec896b 0xdec18b82c1058a 0x18c44128aaf07de) (w 0x3ec4e187ad16d6 0x1d2c36884b507a2 0x55c0558077069a 0xbc2b941018202)) (q (w 0x2e24080402f8982 0x78431b410182ae 0x301c0944157867a 0xbc633e82f0869b) (w 0x1cdc39a88cd1439 0x2bb431887cf1712 0x270c4a18a990d82 0x1cf4055872707a2)))) (w 0x25ac0330202 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,548888),(2,1648379043718479911),(3,207993875794555023565875363844),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(20,1044931881915957381),(23,8560320698774942154901),(25,66527433515093),(30,4549741321142182380552906247130221703451557895),(32,1040432131384615062),(37,13825794191),(41,4464621008333423632416),(53,47189744013587044651344906968906235921),(58,65894021054729772913016965),(59,1491011),(60,8892371083905859920022),(64,1031423831812808851),(69,119860593524904),(71,1324114369768120326),(73,124824616366432827151122451),(81,67103352950441143683924100),(85,6752269496495165317172),(87,1892574),(99,16175194293),(100,13208337187768711176199),(113,999919528296767638),(128,54710128814497624928985140),(132,1044961019779424392),(141,529891535785952985962639450258),(144,2398355982999064150038),(147,846853755896435892686703214612),(163,1013428677844189334),(164,16174817463),(165,12544222866020157857817),(167,15973753047),(168,2302073),(169,544953148775776264),(171,257522661221316971963724513287),(174,136904768757913),(176,102265387180181),(181,123709756686490),(224,15089819494550180372486),(225,123709555335328),(226,1013428677307277465),(227,1004369244941197344),(231,1315079681447600132),(232,1315106069726666756),(239,11437445232199360462895),(241,1324087980348203014),(242,1324114368627269638),(260,8560081976655523119113),(267,1751958533056086060),(275,10551960975468025610262),(286,126457663250566),(288,93702598165064096694820870),(293,981897982156128310),(299,123708011634833),(310,163425616602537183589726994436),(320,11363649242107861958661),(322,1873531533537984534),(325,6494042136800291659911),(329,13577312602189237592081),(343,14027448510),(344,100067639189659),(346,106114214789277),(348,12148129949),(362,886453928013460645695355011078),(364,12953575607),(365,1581247),(375,11806425149670294814737),(376,1661864000788758560),(378,1581216),(382,80273342496835),(383,16175079631),(386,186922681524277),(387,108311694327940),(388,109411205955716),(389,116008275722372),(390,124804368744580),(392,72844422252374397505568900),(393,12101532542245418934342),(403,116561924366473),(404,125358017388676),(405,8120885315),(413,67706081564503874487107636),(415,12027736550504854511622),(419,117661570228358),(420,15436906723),(421,13577312602188096741421),(422,6937351691901245574968838457573383),(428,999919528296767623),(433,1567305453124837404),(434,15053020595190753755202),(436,112709740839044),(438,113809252466820),(440,120406322233476),(441,815235655193903188),(448,124258908299438),(450,16107995277),(453,1477237858758156356),(454,13208337187768711651407),(456,12282282134),(457,1657386792259280967),(458,13577312602189103497295),(459,124825649582289029129879566),(479,1013429776952729733),(482,72845344589573134576918664),(498,122060488810643),(501,15089819494548301324294),(511,83567178907672),(516,12617996332615759978518),(522,14966907031),(546,12282405030),(548,2547999),(549,175926223028249),(577,1031424932129874068),(578,1387164214124494893),(582,12581116359116990316576),(588,16711852185),(595,127006345191574),(597,968391031027835033),(602,68008312830258545850753076),(610,83567179104280),(639,16712081637),(658,1648379043718479918),(659,1648378493358686254),(672,13577312605488242073637),(675,123159933796542),(680,16712081577),(684,1878068121400131634),(699,8523427179288220205191),(706,1751936540138848260),(707,26297272838392927807021076),(708,1769950938648330244),(709,1787965337157812228),(710,124259512541362),(711,2150173130585465969776790174449692),(712,1823994134176776196),(713,1842008532686258180),(714,1603338648727216196),(715,15385052987366524493892),(716,66524815949856),(717,1535756613347213332),(718,3547445),(719,1860039978257006617),(722,1040432131183288470),(724,14499618272979467206722),(725,26297272829391227653955609),(726,1387138925356883993),(727,2150158270771006118245676999884844),(730,3449113),(732,3514649),(733,3547417),(734,3416349),(735,3547421),(736,3383583),(737,131403921899695),(738,3468280650073100206105),(739,3547423),(741,1787984030600568836),(742,1319590975911280644),(743,3350821),(745,3252519),(747,3350823),(748,14794766178158820032578),(749,1783483730447679532),(750,1819512527466643500),(751,1842030525603495980),(752,14942340130748496445506),(754,2531609),(757,6247244621162274576897000062631940),(758,29319661219447290957545510),(762,3547447),(763,80273342496875),(769,3547457),(770,3219805),(771,3252551),(775,3449161),(776,3481929),(777,3514697),(779,219910580682810),(780,92368775725188),(781,14610298737421724516418),(782,1026900988382969956),(783,954843394345042004),(784,864771401797632064),(785,1080944183911415920),(787,124258908332215),(789,3514709),(791,12282380463),(793,100617462079638),(798,963850593599782998),(800,262472305979671133941301526556),(802,819735405523927094),(807,3514721),(808,1035908187637710950),(810,684627416702812184),(812,1017933926738911415),(813,3481957),(816,3383655),(818,3481959),(819,1585320401322909713),(820,869299193499558033),(823,1008886589873487968),(826,34156213156239383447863364),(827,3481969),(828,108211478896886720403791879),(831,15385052988466640101453),(832,810728206269186100),(833,657604719426961424),(836,3449209),(837,13208364209916567396390),(841,132505849757909),(842,544992186069606422),(843,3800484190580992409622),(844,981900731069595794),(845,1085491219751674004),(846,7084373967159050666048),(847,12282306583),(850,3579082729299630366775),(852,15237433991081509568534),(853,544992733878943776),(862,262472305979671133940831764508),(867,13208413748962578186278),(868,1117012568181407864),(882,887309742174822532),(891,16175128639),(892,13208413752811003355174),(893,1085494517078286505),(894,8560329705974331129990),(895,13208413748962577801223),(896,66526158282805),(897,6752269527285920596103),(898,12839352759550854438940),(899,1585381974309847072),(900,1585320401323089945),(901,1085494515534733448),(906,9150409303414520447096),(918,1396163717603188786),(928,1441205211435089949),(929,8560329705973257527465),(939,1544768760739938326),(949,123710025072775),(951,16107995333),(953,1080989269391745172),(955,544992733073653780),(957,544992733207896084),(959,8560081976655523029127),(961,12282380438),(963,1116972980930379896),(992,175926222970912),(993,175926222970909),(994,1540287703718486098),(996,2892057),(997,104465887043734),(998,1540282755446382614),(999,3416421),(1000,1265563178176659478),(1001,28412966809682178847457288),(1002,436896997308571656),(1003,1540284404713701401),(1004,1387155418165714969),(1005,972895731106570438),(1006,3383639),(1007,2810185),(1008,886458763716739087168616841238),(1009,3383607),(1010,18740379517029239962648584),(1011,18740379584583234373206036),(1012,25691961310803128658108438),(1013,762601289780493551067883257862),(1014,1071984270166614182),(1016,981901280825409620),(1017,8043501078399339872396),(1018,12986944728738130296861),(1019,1265563178176757782),(1020,1540282755446104086),(1021,1396149973036736534),(1022,1396163717401862197),(1023,1540278906819895303),(1024,1540278907021344823),(1025,66527366520868),(1026,1387154318519672857),(1027,98963563511860),(1028,13208364209916567396422),(1029,1013427028241064089),(1030,2810197),(1031,2398355981899552522260),(1032,105560633278528),(1033,16174612580),(1034,977373488384573524),(1035,99516003385368),(1036,169328482099236),(1037,104465886945430),(1038,1932097572764778528),(1039,1445708813008764960),(1040,12282405033),(1041,391848905400557588),(1042,3416405),(1043,3579091735399373381661),(1044,1049444274347475008),(1045,2891897),(1046,1589822351347335190),(1047,12654903335411828523040),(1048,34155881083312062117453853),(1049,1544791853571522628),(1050,29319919527919614859722784),(1051,2892097),(1052,2531449),(1053,1121496374115614774),(1054,136905372663977),(1055,12282306710),(1056,544971293200875552),(1057,8412724170455587283040),(1058,170978420703264),(1059,544965795038658580),(1060,1387138925356941332),(1061,1441256895997812768),(1062,9150274193224595308596),(1063,1585320401457250329),(1064,262470492037476332793191841836),(1065,824258248953741447),(1066,100617260548159),(1067,3088693),(1068,118761685950612),(1069,106115154460822),(1070,855784545856987271),(1071,104465886789779),(1072,13134550210372348305444),(1073,3416373),(1074,1955580069388444942356),(1075,169336803598356),(1076,31435797993682746101760020),(1077,31435871794169839821815828),(1078,8855464059666629992472),(1079,855784546259771542),(1080,1564855),(1081,29319845709414273399390228),(1082,132503634845865),(1083,7895931627206777421888),(1084,725165861937872960),(1085,544992733879058464),(1086,21542936680),(1087,36574175475913290428973073),(1088,106115154387104),(1089,116010759012502),(1090,1531270607113969684),(1091,1603347994710417475),(1092,8523395679932774531204),(1093,1860016886029533206),(1094,7822126636516986896468),(1095,7969714102104837128325),(1096,169330361147412),(1097,106115154362518),(1098,3449175),(1099,4361245458677495114858771834413064),(1100,31435650401713008331194376),(1101,262468981064678267941168398340),(1102,31435650392705808942235656),(1103,1482926),(1104,100617461989524),(1105,136905171460325),(1106,1396149973036736550),(1107,1425565),(1108,107606942200102011802394692),(1109,106115355779241),(1110,3514711),(1111,2810167),(1112,972894631594533017),(1113,12282388654),(1114,12544222866021097578525),(1115,1585329197751713824),(1116,194068164886560),(1117,1026926273861558336),(1119,1585329197751697440),(1120,136904768676053),(1121,1400671166997774358),(1122,26297162157928486757777430),(1123,1261090910939324424),(1124,1531279404817883218),(1125,810733705034899477),(1126,1026919676791791668),(1127,1261090910939324436),(1128,1026920776303419446),(1129,959359089875525766),(1130,127006076641447),(1131,10551960984264655446030),(1132,15973728319),(1133,30528845325015146385555476),(1134,3023201),(1135,34155991763780352531103776),(1136,31435650392705809076748320),(1137,34155881083315910609518624),(1138,12101573074642400837702),(1139,1085491219751608480),(1140,34155733486841473364394004),(1142,544991085618315332),(1143,11363577184513824161817),(1144,31435023095294520595742728),(1145,1612345298226176038),(1146,29319845686869884097691656),(1147,13208364209916567248966),(1148,864776896871931929),(1150,382842804113686548),(1151,15973490871),(1152,27808430166941764950343700),(1153,3579051200253008257049),(1154,1396146124410372121),(1155,3800443658184345960468),(1156,1445673074249875476),(1157,19647332181193240051105812),(1158,1396151622304055321),(1159,6715317457704702353462),(1160,7895909078422113665109),(1161,1261025489527668741),(1162,8560320698775009263749),(1163,1540278906014556182),(1164,10330415389651463372805),(1165,1585320400987488321),(1166,29319919505397767626555414),(1167,1031443076219117701),(1168,124259109626003),(1169,136904768659609),(1170,4868332964280174423327107244474504),(1171,34155733495849772264980502),(1172,720660062952030231),(1173,1396151622304178214),(1174,29319661241973536102719517),(1175,8191327264458348617881),(1176,1544788004811014224),(1177,10883889788148015767558),(1178,1071983720075149383),(1179,1585320401457348673),(1180,1116971880478351369),(1181,1396198901975277618),(1182,136905372786904),(1183,2398292919958219440148),(1184,972895731307806868),(1185,1035926876180766772),(1186,1085498367650930864),(1187,124825649627337670324174870),(1188,70125593671962976278880422),(1189,16711950549),(1190,16711950551),(1191,25692699239099677586669576),(1192,16712081639),(1193,117657945956485),(1194,684593876899897365),(1195,9150553435095270719608),(1196,15101255870),(1197,123709488111799),(1198,3468402264857574031380),(1199,1040457421292904605),(1200,70126220951324678992216199),(1201,15237479035876493942822),(1202,1544791851490902024),(1203,8781695141208258961583),(1204,100617259638807),(1205,1040432130579153043),(1206,4464580491881843572758),(1207,4464580496830115799062),(1208,8560316169884131467430),(1209,106115154460838),(1210,1013431976379195542),(1211,1080981565830127687),(1212,12819316913),(1213,1044962122310688903),(1214,1085495069048881318),(1215,9187437930889862357145),(1216,124806717800596),(1217,1396163717603188774),(1218,122058677108918),(1219,123709555318944),(1220,1080963973643952151),(1221,1031423832416747653),(1222,1556591),(1223,1013428677844287638),(1224,23958855784),(1225,14899077183),(1226,12282405014),(1227,123314344747336099095494722),(1228,119998505593084561080893444),(1229,1499317),(1230,98966583115828),(1231,1581230),(1232,1071984270167023814),(1233,1818687),(1234,1035927976699158551),(1235,1396163717603188789),(1236,93700606277043237369339969),(1237,544992733879001117),(1238,68916630981380948010377385),(1239,824258248953725061),(1240,1026937271394050132),(1241,8855464092651978825812),(1242,1080990362527146085),(1243,136904768757973),(1244,132506252411087),(1245,959382732328190084),(1246,1080989269391745234),(1247,1026919679208005684),(1248,1085494516071604360),(1249,16711999657),(1250,16175128766),(1251,1085494519158726825),(1252,999904682607812787),(1253,933471170381775878139652210758),(1254,12987016787981905698841),(1255,12544240884268098887705),(1256,12101573076292473487368),(1257,14942159953224739758086),(1258,3579051193653321211912),(1259,1878056575655387161),(1260,16711868629),(1261,14647012062339038109700),(1262,123314603042287727034376258),(1263,1585320401255964704),(1264,909407),(1265,1396163717401862163),(1266,1396149973036507155),(1267,4464580488029660192788),(1268,1531277205727518788),(1269,1261054627055607827),(1270,9150589481488167305336),(1271,1117010918779633784),(1272,1396161518378606614),(1273,29319587351400703724855321),(1274,972894631594729605),(1275,462801633332184016474644802299873380966406),(1276,981897982156210240),(1277,999917878962176023),(1278,12987016787981436035104),(1279,1261025489527570439),(1280,1657386792460812368),(1281,1396149973036711961),(1282,136904701681880),(1283,1878058225996939332),(1284,2398355970353002627092),(1285,954863182198022167),(1286,14899749047),(1287,1396146124343336982),(1288,13208337187768912715823),(1289,1540287703248216083),(1290,886471457437845056170932953120),(1291,544953148775759880),(1292,4464580457792821968904),(1293,1085495069048963248),(1294,1603338648861581380),(1295,17614157431096058850378155918396276740),(1296,7181172788),(1297,18858582120),(1298,132506655113406),(1299,74961702850856957378822296),(1300,118211795779732),(1301,1026940575633997924),(1302,12147228700),(1303,968391031027835037),(1304,10884056434532395089986),(1305,1603340298196131908),(1306,1040457421293019305),(1307,24093073512),(1308,12101532537847171039300),(1309,981902380337037398),(1310,614085362838499057492575682680),(1311,1818807),(1312,999917329072046230),(1313,1818817),(1314,1265568675265019912),(1315,16175128769),(1316,104466155495590),(1317,1026940575633998021),(1318,16175128798),(1319,2941239),(1320,1878047779361161236),(1321,136903627808916),(1322,122059683848382),(1323,132504104681649),(1324,999917328870326343),(1325,999917328869679127),(1326,29319919473846178935898120),(1327,1612350795918622799),(1328,70126220951332925597876358),(1329,131956832190670),(1330,977398225181523992),(1331,16174792879),(1332,106397573658627413702639648),(1333,1261025489527685127),(1334,544988887534764064),(1335,118211795656857),(1336,1396151622304153625),(1337,15302434948),(1338,28412966877236173258014740),(1339,11437445226701466550279),(1340,28317776302989068642130713966038496449290116964356),(1341,1765472634030112814),(1342,3800484193329906098198),(1343,981897982155882520),(1344,1585320400517718048),(1345,100617260753065),(1346,120411020517574),(1347,4464580493531446640672),(1348,131407076188294),(1349,16711868569),(1350,3088737),(1351,1585320401456857105),(1352,100616454529047),(1353,13208693008427788361832),(1354,25233924199),(1355,1860109247489654854),(1356,16711950489),(1357,72846562326913268172849286),(1358,12101532542245754421256),(1359,756690505009897493),(1360,141574580498294928820907294337747239993372),(1361,544997683829129248),(1362,8191327264458147291289),(1363,1080989266169765993),(1364,16174817470),(1365,25233924209),(1366,29319919505400513654079508),(1368,7969961822626344386710),(1369,1499231),(1370,4169428084752130506774),(1371,126458804101254),(1372,69521204589670402033369222),(1373,123709756727450),(1374,36573843403010710727557149),(1375,7969961801733609947271),(1376,126455112474729),(1377,972865490711117959),(1378,131956831363177),(1379,1080956277666685031),(1380,12953387036),(1381,131952670613609),(1382,3468402264857574301716),(1383,27649843304),(1384,972895731307823254),(1385,1974465),(1386,1540287703718486038),(1387,15503704239),(1388,1657421977235603560),(1389,16711999717),(1390,272378244514564324466885181462),(1391,2109625644049759195788039638269977),(1393,3837377684775725842452),(1394,7969961830873688367239),(1395,1531279404817883156),(1396,1603343596663906340),(1397,29319919527921814218211350),(1398,12617964804669589348377),(1399,130856984895678),(1400,175926222970905),(1401,41210956378232249095020741793948540950),(1402,13208364209916567371863),(1403,4464580488032076357682),(1404,3088695),(1405,13208364209916567396439),(1406,118211795460249),(1407,127008962658482),(1408,169328482099220),(1409,118761551708293),(1410,7969754636151019479173),(1411,1324087980348203017),(1412,1121519466880598168),(1413,132506050871471),(1414,4464580470437675474964),(1415,10330415389651731947542),(1416,10330613566177009647636),(1417,66528037576771),(1418,8892375605650314879142),(1421,3375225),(1422,544983388030165042),(1423,25233924197),(1424,105015642841265),(1425,207262304362521),(1426,1949879),(1427,103374594981762692249214998),(1428,238048629940256),(1429,15237433991081979469849),(1430,1013431976446140569),(1431,1564846),(1432,1261037034668236822),(1433,1085491220153893009),(1434,238048629997600),(1435,3539065),(1436,193520556818449),(1437,131957436235919),(1438,981897982155915292),(1439,1400671166997897238),(1440,3468379745758382317621),(1441,1697892797337976857),(1442,544997681681326109),(1443,1387155418031472669),(1444,1040457421158785193),(1445,4464580457792821968916),(1446,544971292731129881),(1447,544971292731154457),(1448,15168323635),(1449,1950105371587026969),(1450,999917878962176135),(1451,100616455241875),(1452,972895731106570390),(1453,9150400278069699649621),(1454,1396149973036736537),(1455,136904768757975),(1457,1121522215793893524),(1458,1261025489527685137),(1459,3800484194429417340950),(1461,1540287703248683030),(1462,1603338648727339085),(1463,7969961829224420925593),(1464,968374537145360519),(1465,614085967227608350223638904980),(1466,1603338648727216205),(1467,544953148775776276),(1468,175926223028253),(1469,1540353673946349590),(1470,72846082459332233862955144),(1471,14899658933),(1472,886468435123296021246592589894),(1473,7047201228892404113461),(1474,2039913),(1475,116010624778388),(1476,16711983273),(1477,8301994206003068993669),(1478,8412674679794597789828),(1479,131956697145449),(1480,1044962120431952038),(1481,131951059804241),(1482,2150158270771006118245676999983148),(1483,118761551454356),(1484,1040455772025602214),(1485,1914087023015903300),(1486,1013428127752831126),(1487,13577312602188096593959),(1488,123709488275652),(1489,999917878961823879),(1490,999917878961578119),(1491,1540281106178916377),(1492,1261043631469543432),(1493,1261055728781828104),(1494,1585320401457225760),(1495,13909313461469760364612),(1496,1121524411662123108),(1497,1121515609998917656),(1498,30830043577577798159613956),(1499,12876304794493026664514),(1500,2150165702038314504837535380291612),(1501,262463237744553761983627837444),(1502,19949268479188366558019588),(1503,487301631484059928958990654722889727778820),(1504,8781695141205171814550),(1505,1071983720276615337),(1506,1193490186344906756),(1507,13577312605488242499632),(1508,5030572427117177516946135622762616),(1509,1008926177124515936),(1510,262470492037476332790507159556),(1511,12101532540046865457220),(1512,106113072857112),(1513,93698872323617310477033496),(1514,999917878961954963),(1515,7822122094977765023765),(1516,954848886466486293),(1517,1013428127618572441),(1518,8781695141206178611369),(1519,3468379745756368805908),(1520,3468379745758583398420),(1521,105565197295772),(1522,119687567288493311217205314),(1523,15101075609),(1524,9150287705672744869909),(1525,959382182505652357),(1526,11437373172956055117849),(1527,117661570228361),(1528,4464580488031875031093),(1529,132506655170726),(1530,1071984270166999175),(1531,9187491944945446731924),(1532,968374537145335961),(1533,972865490711109768),(1534,13208364209916567281715),(1535,7969952794534355206277),(1536,12101532543345400348740),(1537,124259244089522),(1538,1013428677374386321),(1539,103374594950219900188172295),(1540,6235720159176139391109),(1541,12617996332616565317651),(1542,7969961814378463568008),(1543,846844681832268996679970267158),(1544,13909236883231651323929),(1545,118761685950597),(1546,8191327264456335212694),(1547,544997683829129281),(1548,968378385771577497),(1549,3468379745758583627801),(1550,824256599484260375),(1551,11806353092076257017881),(1552,126457663250599),(1553,93093782125439997832503346),(1554,18777597050402363529304283675741339692),(1555,26296534932601183815335961),(1556,18777495598732707710884520403124232238),(1557,1044931881915957285),(1558,1328598175166021636),(1559,59485062437019034444379789088444694532),(1560,108211478923908868997890135),(1561,1878047778421514265),(1562,3837377684775390199876),(1563,1531279404348096532),(1564,12544240880419607060505),(1565,11437841561061196996633),(1566,15089828501747556081668),(1567,1441214007528112173),(1568,887275652884635668),(1569,12986944723789992796192),(1571,175934678769696),(1572,1477288986652958799),(1573,1396220893684228149),(1574,4464580488032076357685),(1575,15238406774100727439415),(1576,15976740407810728665143),(1577,1697910391671627831),(1578,4464580493531110973495),(1579,119687567144360528807575596),(1580,13208337187768711503919),(1582,12545173132139743846429),(1583,119989023840511190087385094),(1584,262472306053471625982354407452),(1585,4464580488032076111892),(1586,126455984734236),(1587,13134550210374361849933),(1588,15237452008780970213426),(1589,123708011520157),(1590,12148080694),(1591,614086269754220194849526882456),(1592,13577884562641119936592),(1593,15503966365),(1594,12282380454),(1595,13577312602188096741393),(1596,12148080668),(1597,83566373601304),(1598,1387164214124453908),(1599,8302039249149590962200),(1600,1585329197751656513),(1601,163424407381511098843497807876),(1602,8560329705973257527431),(1603,1261055727976554521),(1604,100067705274396),(1606,132506655170758),(1607,100059853537308),(1608,1783483730917580844),(1609,123158255108148),(1610,15368847467),(1612,6715425574331791884309),(1613,999882684455370776),(1614,1026942767542566966),(1615,1657456062096015440),(1616,999898077618159668),(1617,747659117976141924),(1618,15503966383),(1619,15503966389),(1620,122057938223168),(1621,11806335077677747380245),(1623,981897982156111924),(1624,122105418783589787358388268),(1625,123151745286196),(1628,68010268527434718746427408),(1629,1035947774888738918),(1630,1878056576125411410),(1635,1535784103621312534),(1638,12953395360),(1639,123708011520153),(1640,886453928013460644046087569431),(1641,59243416400319521383055493),(1643,14899667101),(1644,8264952076524132671509),(1645,8412526029114077519893),(1646,96725503361227535547899959),(1647,69218308948382454345678912),(1650,122057065496630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721270,get4 s2721270 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721270 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a8430684571979 0x1cdc4a183b511ca 0x23342a889c30e76 0x2ac393807707a2) (w 0x12d439980330e7a 0x228a055c1010e6a 0x2e2405544b5993e 0x2ae08080330e7a)) (q (w 0x2ed2080c99d0db9 0xcd44b24573973e 0xe45da46378ffe 0x1f1e52281288cfb) (w 0x1fbe2a88a990f51 0x118445eca4d0f71 0x145457987b2919b 0x23ee299857a91d7))) (q (q (w 0x259623984790d91 0x1f7453e88cd0f99 0x23361e888c90c4a 0xd724a7c05b129d) (w 0x2ccc1d386a300b6 0x21d44a446a3893a 0x1e413a87ed0742 0x49203cc1ef0b4a)) (q (w 0x9345dd4875831e 0x2b0c085861c9293 0x10cc0d68b0517ee 0x2940618cdb0dda) (w 0x294411499d84f6 0x16e43158126948b 0x49e2f185e90fba 0x178e05e80fb0fb2)))) (q (q (q (w 0x1f1249bc469126d 0xe4462480d901a 0x1f3231bc3350c6e 0x265c5f28bcf0fbe) (w 0x2c406281c10b16 0x11a45f04a7d88aa 0xd5a557c0bd1543 0x8cc0fd47df8fbe)) (q (w 0x246c4b186468467 0xb445a04ae188d2 0x812582c46915e7 0x12bc1f74b1783ae) (w 0x2c6613b8786895f 0x24c61da89310f89 0x32422e5c5cb1921 0xef45f74b418b16))) (q (q (w 0x2004457872c96c3 0x63c16887e89003 0x1eda457c0fb0fd3 0x2f925b4c50509fa) (w 0xb0c3774bef8ba6 0x76a622c9c317ef 0xb0c3764c5b8052 0x325e28185749917)) (q (w 0x2f3215ac1ab0569 0x1692656c33d0672 0x27da2d2cc091632 0x27de5e788e5066a) (w 0x1bd258cc03906b9 0x70413f4bcf904e 0x176430b82cb02ae 0x218c33f855906ca))))) (q (q (q (q (w 0x1294055826307a2 0x176659f872c82af 0x55c142461788d2 0x185a0abc0ab04c6) (w 0x2c143a94285820e 0x23143088b188c2f 0x19fe3ff83350c6a 0xfbc1f6858f0809)) (q (w 0x218c41288ad168e 0xf4414685ef0be6 0x94c10d440584c6 0x163e3ab87cc84a7) (w 0x55a2f7c24d05e5 0x2324220836305a2 0x31cc3dc8cc707a2 0x1bd4230878507a2))) (q (q (w 0x19fc0e086430066 0xe9c559875304c6 0x30c37a81ad093a 0x1b643c280ab07a2) (w 0x55e01987ab08c2 0x1e438a80651381 0x17d44d1828c86c7 0xf4418a83ef0c5a)) (q (w 0x55c559875304c6 0x55e01984610156 0x190e36c8ccf0ecd 0x2acc33fc1070ea5) (w 0x1eac32181570066 0x315a0abc4690066 0x1a5c2c7858b0396 0x8843dc82630c6e)))) (q (q (q (w 0x335c4538c730ea6 0x55c3c283d1062a 0x30c37a80c50162 0x13620e5c0330156) (w 0x1c5420a80290a92 0x1c522a4c5a509f6 0x6b441f810b00ea 0x1d4c13185d880eb)) (q (w 0x11e423986c900ea 0x29406186f50396 0x1eac0ab86d90156 0xf4446d40758066) (w 0x1d60ab80750397 0x30c2c7c2c30de9 0x1f343188825186e 0x2ac1e880750ece))) (q (q (w 0x1a7c03ac03302ae 0x1d603a80330cfe 0x169608584351791 0x12041fe83e716e6) (w 0x2ac06186f5014a 0xec1ab45d98066 0x23241db8a7d06be 0x209430883d1062a)) (q (w 0x1e143e686310c6a 0x30c37a81a90d72 0x17662ec80330156 0x12041fe83e70b49) (w 0x185c2ec81ca8b4b 0x163a0e5c0ab0066 0x1f343188825116a 0x2ac0e5876707a2)))))) (q (q (q (q (q (w 0x1d40ab80330db2 0x55e1658cb080eb 0xcc083883f0ea5 0x1d603a81cb81d2) (w 0x1ee42ecc3331001 0x2acc3a9826318e6 0xcc05580c30dea 0x28fc3a9463788c2)) (q (w 0xb44202469788c2 0x1e1434b840588da 0x72c01980ab0c6e 0x18de4b2857e8397) (w 0x1d4c3d5851b10e2 0x2ac0e58af30066 0x190c01980750f66 0x11a40e5c0330f56))) (q (q (w 0x8e40328b168c87 0x20fc59281e70e2a 0x21c42a34697914e 0x1d4c34b8bce8eaf) (w 0x1ecc36c80ab07a2 0x190c0e5803300ea 0x190e0e580ab160a 0xeec34bc5150f7d)) (q (w 0x209423486490912 0x6d445a84570d72 0xb0c44086f50306 0x11a456647ff87a2) (w 0x1bd446dc0c308ae 0x1d9c3ff8753056a 0x1d43d981cb0c86 0x1d601980ab0db2)))) (q (q (q (w 0x20941f78c6117c1 0x63c09289010b66 0x1e141e8815501ea 0xcc0558075017a) (w 0x2d1c55987f88397 0x16cc2d888630fba 0x72c37a80f51662 0x2a8405580750066)) (q (w 0x1d4c0558075017a 0x6c14141cb8066 0x1d445781ca8c87 0x118450641cb8156) (w 0x60c07a8a750fff 0x2ac03a80bd1102 0x29d601981cb0ece 0x47c1fe83e718dd))) (q (q (w 0x1f6253ec4610f56 0x1bd459885b310c6 0x18e253ec0fb14fa 0x29f43e6c7cd16a6) (w 0x1d453a875301f6 0xcc0e587670156 0xb0c55686f494eb 0x29d405e846901ea)) (q (w 0xcc03a81cb0ece 0x1af452840758156 0x240609289010b66 0x1f74528c6471235) (w 0x1fbc36b4a758f8a 0x2a643d247ef8aa2 0x2ab61d886409543 0x1b4a550c9c31541))))) (q (q (q (q (w 0x15ba559caa11386 0x66c35e4acd96d2 0x2094092830507de 0x241c31c86310b76) (w 0x1ec235ec3d116d6 0x2daa483c5511712 0x129418a83d11066 0x20242918bbe9067)) (q (w 0x20cc503866311e6 0x3141998315094a 0x2e244ce87a28a47 0x326454c8748933b) (w 0x2acc0008523133a 0x21a2582c7ef04f6 0x1b42434c315094a 0x21a45c487a31532))) (q (q (w 0x2c161e88ab3160a 0x63c2368b311201 0xf444e1877901ea 0xe1c31685bb017a) (w 0x1eb418a8a6307de 0x2b3429e8b891386 0x240623080bd07a2 0x164433185d519a1)) (q (w 0x73450380ef01f2 0x21ac18a84a51066 0x21ae19980bd07a2 0x3d4236846f0d79) (w 0x2c14480846d817a 0x21d235ec0ab00ea 0x1af460d487581ea 0x1af603a80ab160a)))) (q (q (q (w 0x2e2428e836b0ead 0x20ec24083fd0aa2 0x18c423487c49077 0xf4418a84a5140e) (w 0xed42348a749203 0x20ec1e88901120e 0x232a35ec0750d7a 0x1184579483b914e)) (q (w 0x208c13d883b194a 0x2e02411caa10da6 0xc5450386310cc6 0x1e8a41dc333094a) (w 0x208a480ca991712 0x123a411c2630bb2 0x208a46ec53f11ba 0x1af41318075050a))) (q (q (w 0x2ac35e88af0156 0x1d24281815c850b 0x148e291899d0e96 0xf4429188691201) (w 0x148e55987ef0002 0x2e244aa88690da1 0x148e1e88ab30a46 0x281a35ecc8b0ebd)) (q (w 0x2fba3f7c4a5062a 0xd5c3e28cd1075e 0x1fbc30686310cc6 0x129441983150cc7) (w 0x20323f7c33307a2 0x1af464e88b508c2 0x1af605583d10fde 0x4c41d1886f0a75))))))) (q (q (q (q (q (q (w 0x15c417a8a0d0afa 0x1af43a6876105be 0x2c242b785030a0a 0x270c00083fd07ce) (w 0x148e05585230902 0x20ca35ec2b50ebd 0x236c37647ef820e 0x2ac5c487ef0d7a)) (q (w 0x22d45fb46bd8a46 0x11a42018631104a 0xf4435e8761134a 0x148c14489c30156) (w 0x12041fe83e71612 0x2e2441d86d08c63 0x240235ec9c30da6 0x18c435e8aa10fde))) (q (q (w 0x2ac2f185238a46 0x1af643588288c63 0x1ad407a8315129d 0x31142b782571762) (w 0x270c1e887610e9a 0xf9c1fe811f1612 0xbd424a8c9c8d6b 0x21a42b785030ae2)) (q (w 0x47c58480bd07a2 0x1fbe35a83e707fa 0x15bc3f787550d79 0x148c2b086310d6a) (w 0x2a6438d40ab8156 0x2ac35f45238d7e 0x267c16d8ad68c63 0x1af616186ef0d6b)))) (q (q (q (w 0x18923f7c6b50e3d 0xb6c45a857f152e 0xccc161871b0db6 0x2ac1e88a990fde) (w 0xe8c2bf46318c62 0xab42af480d8afa 0x2ac3188710855b 0x1f140c1882e8c63)) (q (w 0x1cec39b82fb076a 0x15f455485350472 0x267c16d846908ae 0xb0c16087330dba) (w 0xf4426285710866 0x18c605587110c62 0x166e061859b1169 0x9fc38782610c5d))) (q (q (w 0x16cc431899f0fb2 0x1b6c05b8185024a 0x1c32411c0f50586 0x18c405588230582) (w 0x208e2ce82828c63 0x2ae05586310e21 0x1fba318c2c10e71 0x2b8c3d78b8915ea)) (q (w 0x30c45a86250cc2 0x143c1e882c30de2 0x1fbe05587630a22 0x18c2414c23f0a75) (w 0x18c605587630fde 0x2b8c3d78b890e41 0x1b5405e851107a2 0x1e9c16087391532))))) (q (q (q (q (w 0x2e1405587630c62 0x18c643889c48157 0x1c923f7c4570de9 0x20be055803300ea) (w 0x1ecc434c4ed0f7d 0x22be35a87b890d7 0x13426b48db8156 0x241e455820c9203)) (q (w 0x253e3d484eb0f45 0x13524aacccf0f51 0x2354103499d8a6a 0xace15981d51156) (w 0xd1a4d2c8130e45 0x14541cc86d10efe 0x267c296854f17ba 0xe6615b88d504b6))) (q (q (w 0x281e16c810b094d 0x1d44131859b12a9 0x1dfc31181c9140e 0x1cec4558029040e) (w 0x23541cc86d70de6 0xb0c15b83d107fa 0x14543d643998582 0x13bc4d28399158a)) (q (w 0x236c41784dd09e2 0x1dfe46a89068b37 0x13c427783990e41 0x1ef43da803309ba) (w 0x1aa1ccc0ab0b36 0x1eca035c15f00da 0x1d427184e70d2e 0x2ac3de83990e4a)))) (q (q (q (w 0x1b4274803280db 0x11a453e406d8732 0x9bc0f7897282bf 0x57c07d87cc8733) (w 0x1a6022806882bf 0x1a422cdc4e10e3d 0x79c4b847cd9046 0x3a40938282905f)) (q (w 0x1eb2093c2d910de 0x1d2a46dc7b109ca 0x57c3a949078a2a 0x1ee427387be82bf) (w 0x57c16f86b51552 0x1ef439e872500ea 0x57e03680ab0582 0x30aa483c9070ea1))) (q (q (w 0x178c483812703ce 0x2f415b899f1156 0x269426e806d100e 0x57c01984f109de) (w 0x13bc408406d8582 0x23544ce412789e2 0x49c019415f8436 0x1b6055806d0ece)) (q (w 0x1d92055c4ef0065 0x14c4592412789e2 0x66c3754807914e 0xe9c1968c3491ab) (w 0x20cc2528662920f 0x137427c871f0666 0x1c4c39083d10ade 0x21d2331c289062a)))))) (q (q (q (q (q (w 0x1b431688338b76 0xf4418a80bd07de 0x198c38d8a990d7e 0x25442ec871e8cc7) (w 0x1b4331870f04c6 0x13fc38e45d98e1a 0x229a2ecc7250bb2 0x255659286638a6a)) (q (w 0x15f24cec5351649 0x261c28e49a58a76 0x281e54c86be930f 0xccc3e283e90fbd) (w 0x1f7e1da83d11262 0xf44276831513ed 0x183c3248825076a 0x198c45149f78c96))) (q (q (w 0x1c8448d89f70e3a 0xed449686db0e26 0x99442848a380da 0x884126852113ef) (w 0x229c2a2853f04fe 0x18e431a859d0cee 0x139c3ef8455089e 0x228c38f89310f8a)) (q (w 0x1b6c389872107a2 0x11a403683b5125a 0xdfc28e48a38e46 0x24c640689a4925b) (w 0x31fa4d2c2a7058d 0x11840574a75901a 0x1c6c503806d1836 0x1afc2368c1a940f)))) (q (q (q (w 0x1c7c390806d1532 0x11b6451871b140e 0xd1a451c263168d 0x2cac2d84a078ed6) (w 0x1764236870c94fb 0x176629a896688db 0x14846124967914e 0x2a862368724952f)) (q (w 0x2f8c28d8b2f0c6d 0x223606c888c8c6f 0x304a497c425125d 0x13b45ba4ab38842) (w 0x226e181889a959b 0x2722571c3d7174d 0xc0465649c984de 0x1fa607987e895eb))) (q (q (w 0x2a5a159c4f70565 0x2d44f34a978a1e 0xe0018240960b 0x2bea03cc4fb00f1) (w 0x266c236424189c6 0x1b42d58c7895f7 0x148c41886da8b57 0x254439185ab058a)) (q (w 0x148e03683d1062a 0x1c3c2918adb0e39 0x31e2291c46d15f6 0x161e03685870336) (w 0xb1436d84570d49 0x161c35f8a990e36 0x2bec38f870f0666 0x11b403683d10a46))))) (q (q (q (q (w 0x73e2e681ce8a47 0x15bc26e8a330509 0xc5461b86290cb6 0xa122c3c06d07a2) (w 0x15bc5c484dd0f5e 0x148e291806d0b0e 0x68e0d1805b0255 0x161e39b89510e75)) (q (w 0x17643d588a70c6d 0x2dac3d987b9155e 0x16c441287dd186e 0xf4407a88750b66) (w 0x2a840e584dd05d2 0x178c3a987bd00da 0x16ae291873d0db2 0x1bd422b869f12b9))) (q (q (w 0x1d4c3d58469100e 0x21a42e6caa10a46 0x1ef40368aa10396 0x2bcc2e645e38a46) (w 0x1b439e87ab08d2 0x259c3dc45cd8a46 0x1efc41386f509ce 0x1d4c2f187b30b9a)) (q (w 0xf443d5846915e6 0x2a840e584dd0e7a 0x173629187bd00da 0x1ee22f1c04f107d) (w 0x14543d984e306c6 0xd1a1b1c75309ba 0x2f0c51a85330bc6 0x13b43dc87b30bc7)))) (q (q (q (w 0x1d4c1b187bf09ce 0x41c2028af286c7 0x72c2e6848106c6 0xff439e8aa10b56) (w 0x1b429187850f7a 0x1016291872486c7 0x2d24084851b064d 0x16ae52784ca864f)) (q (w 0x173633f80c71649 0x17345f088eb0db1 0xd8c3df872500da 0x14543d946378a46) (w 0x1a7e3dc84e30cff 0x72c31b8461149a 0x148c3de87bf0e4a 0x267444f463780da))) (q (q (w 0x209e0cd81248d4b 0x1ee2434c88b0b61 0x13b427387b3064e 0x10140e5832789ba) (w 0x148c3de83e70c6e 0x1b6a0e5c36300da 0x69435d4363816e 0x155446244058342)) (q (w 0x1892291c0fb15be 0x115c464862d18a2 0x1c7438782c50db6 0x189603683d11336) (w 0x1c7c4c284610fbd 0x13d439182bb1336 0x15bc26e862509fe 0x2a8403682e90396)))))))) (q (q (q (q (q (q (q (w 0x271411d8bf28c4b 0x1c6c31287248c6f 0xd8e1b186be8c4b 0x72c2368a99058a) (w 0xa9c173446d8c4a 0x1f7e5f189310c4b 0x17e2236c46d0e49 0x20ec3d7488b9656)) (q (w 0x2e2426e82850f6a 0x11b403689c30ade 0x93412485de850b 0x270409785a49077) (w 0x1b643d583fd00f2 0x1ecc27187b9017a 0x72c06186f50a2a 0xa143de846d00ea))) (q (q (w 0xa143d5806d0c2e 0x2d6c466867e825f 0x1eac097873d0b9a 0xaf40af412f850a) (w 0x72c39e80c30dea 0x1ecc27387b90952 0x137409787bf09da 0xa143de846d00ea)) (q (w 0xf9c09787bf064e 0xa143de846d00ea 0xa42a6849c825f 0x1e40f787150a92) (w 0x1374381869f035a 0xccc45e4029835a 0x98c579880108c2 0x1b41fe80290ea6)))) (q (q (q (w 0x30c37a87bd00ea 0x1b64052846d025e 0xa614281cb017a 0x257c28d8479140d) (w 0x139c3d987b918e6 0x1bd401487bf09da 0x72c1fe873d0186 0xa143de846d00ea)) (q (w 0x1e61628029825e 0xa423685cd11d5 0x72c142807917d2 0x1e419387be80f3) (w 0x11b41f380750052 0x1c72014c2850f7a 0x13bc38e40758b36 0xa4565803280f3))) (q (q (w 0xa403c8032825f 0x2cba097c12f0a2a 0x1184200832d0df6 0x4bc1e889c5149a) (w 0xa42b386850fba 0xa1642187a48397 0x1eb2055c0ab0051 0xcc055832789d2)) (q (w 0x2ae28a81cb0052 0x72e36884e10da5 0xc9a236cc530acd 0x2d842a7432789de) (w 0x954296870b17ba 0x236a2a4c89f0432 0x9d40af454d936a 0x7bc438829b0ab6))))) (q (q (q (q (w 0x16961318b1c8b37 0x2ac0148b8f0065 0xcc26e859a8b9b 0xcc562812f0052) (w 0x1d4230bc0290156 0x20cc348467f89e2 0x2ac4d4469f8ace 0x185c2b386910bea)) (q (w 0xcc278802900da 0x31045a4406d8052 0x4bc2e6806d0052 0x294241867e8c2f) (w 0x1bcc196895e8df7 0xf4436b80b715da 0x2ac2e6806d0df6 0x13c40148033025e))) (q (q (w 0x185c2b386850fba 0xc1a1e8c0290066 0x204084806500c2 0xcc26e8b4907a2) (w 0x1b42e6812f0052 0xa40558033158a 0x21d407a87f68053 0x2ae014871680db)) (q (w 0x17aa097c7d10249 0xf4663e8283039a 0x3442e6c3df07e9 0x1bee16f880c8c2f) (w 0x1c0e397894b0e65 0x123c385c7c90249 0xed40c8846901ea 0x25444a587230e36)))) (q (q (q (w 0x1f2635f80290e2e 0x1c923e8c02d07f5 0x288c09547c98f92 0x200613082a28fef) (w 0x1a442dd88750e21 0x1afc35a87c90ace 0x9fc2ab806c8f93 0x210e4e1873c9067)) (q (w 0x20ca45ecb2f1389 0x118409285b310c6 0x63c50482c90afe 0x270c39e876701ea) (w 0x233627e89b69067 0x20ce35a88330f91 0x66c4138c1d05d9 0xc243a148db90ce))) (q (q (w 0x25543704743861a 0x1a442dd8c8711d7 0x20cc34f87290ace 0x257e1c183f292bb) (w 0x21824b3c55d1379 0x21860e682810632 0x26641eb8acd0c35 0x60c666499d8806)) (q (w 0x26de0c88aa2936b 0x1cfa4aec6b512b9 0x159c34885bb10ea 0x20ce35a883312ba) (w 0x1b0c4aa81890d75 0xf4401e840892bb 0x16743ee85df04fe 0x1a1412682490b8e)))))) (q (q (q (q (q (w 0x21b42b286ab0d22 0xa941ba851b0da2 0x11cc35d82c714fe 0x255436b846108f2) (w 0x44ae8631015e 0x1b1436086d50d86 0x9d4151403d9066 0x3a44aa82c710e2)) (q (w 0x1f2436181ef007a 0x193c640403d9066 0x1b3c2b384098d1e 0xf436186310dae) (w 0xf635a88330d8a 0x20cc01e89c30db1 0x1674580403d8f92 0x1ca23e4c5670d22))) (q (q (w 0x1ad401e87c90d3e 0x1d9c46687588d3f 0x16c43f1872c8f93 0x98c01487c910ea) (w 0xa0c10e82f28f93 0x16c43f189a69067 0x1d92466c03d10ea 0x15fc4e28461116e)) (q (w 0x1f8c3298bed0592 0x64409285b10b76 0x3ec3e488cd0eba 0x1f2635a803d0d3e) (w 0x22de168818f184d 0x1a7e34f87c91085 0x1ad434f88cd0e21 0x1b6234fc69f0e1a)))) (q (q (q (w 0x1b0401e86c50b4a 0x1afa01ec6b50d3e 0x1a7c01e87c99386 0x1a7e05a86da807b) (w 0xc1a421c1b11665 0xc9418f80110026 0x4c18583f8863f 0x2336008800d1496)) (q (w 0x16424aec1a510f5 0xec20349c180ae 0xc041818400940f 0x15c19a87d28603) (w 0x288e1e78402866b 0xcd21bbc37706b5 0x28143b94a4f81f2 0x24f6216893d085a))) (q (q (w 0x93412480571775 0xb1c1798129054a 0x159c34886030b76 0xa9637a86f10dc6) (w 0xa92371c2c910f5 0x2e405a818f12aa 0x1b8a550c03d0152 0x14d42be8aaf831e)) (q (w 0x1d4c36f84f1114e 0x2a8601e80b51542 0x2d455088eb0e7d 0x25543a848eb807a) (w 0x3d44754aa18de6 0xf405a86b51542 0x1b840c782a491d7 0x17d4625857c854b))))) (q (q (q (q (w 0x2aac45386910a6a 0x2d415288b70ece 0x3ec01e80a90172 0x1a442fa89a8854b) (w 0xa943df87650ace 0xa9647582890d6a 0x17d4475c26314e1 0x14642398b3c9353)) (q (w 0x2a863758a4d05fe 0x145428c84731199 0x29456fca4d05fe 0x1d72579c03d054a) (w 0xb0c34887491352 0x2bcc3d5856712aa 0xa9401e80b51542 0x2cac40387449353))) (q (q (w 0x293434282c908c2 0x1e543738567138a 0x2d401482a51352 0x18c415249a9807a) (w 0x644176873e9543 0xb245f686df0586 0x180c2fa8aa1138a 0xf405a85670d22)) (q (w 0x2bc24d4c2a51352 0x1d4c5958aa18bf2 0x255416484610ece 0x1bd44e28a4d0586) (w 0xa9401e80b51352 0x270c4aa869e854b 0x2bce4aa86ea9353 0x11fa57dc9c30db5)))) (q (q (q (w 0x1472584c36706d6 0x26145848adb12a2 0x26a457d82c3057a 0x2d405283fd127a) (w 0x1c5a49ec2a5007a 0xa415289a99386 0x2a344e642a5927a 0x281c4e9493d9556)) (q (w 0x15fc2ee86dd08c2 0xb34169824d12aa 0xbcc5d587270592 0x16ec3ee8af105da) (w 0x159c34886850c06 0x63c07a872b0e72 0x1cea395c6b50e52 0xf4052872b15be))) (q (q (w 0xa9439e80290e5e 0x644551873c8e57 0x1cec395873308d2 0x222c1764a07854a) (w 0x1ad43948b250e4e 0x1cac39984690322 0x281c4e282c90a52 0x270c386472b854a)) (q (w 0xb1a395c2a50e56 0x4144cc488b8556 0x8413e4a078b16 0x2b7e1ec8c0a951b) (w 0x21c435f81ef0545 0x337420186c301d2 0x17d43ee855d079e 0x1a4434283f90c06))))))) (q (q (q (q (q (q (w 0x1b1453f85670706 0x1ad4230847908e6 0x1b2c01e80a5015e 0x1b1201ec0290e56) (w 0x1a3c32786b51236 0xf436783b50ace 0x1cac36b872b0db2 0x1694361403d8c62)) (q (w 0x1cac36086d9007a 0xf639586b50d8a 0xf22d2cb091309 0x1a8201ec72b0f92) (w 0x42c4b5424f849e 0x33c06e866e8e57 0x1f603e80828f93 0x4c185830707e5))) (q (q (w 0x1a4c1e08011001a 0x20e21784a10386 0xfca194c32907e5 0x26244b643c187ba) (w 0x2c0c372496b88d2 0x24c41ee83c110de 0xccc4b582df0a8e 0x12041fe8ac50f6e)) (q (w 0x1b5c2748b0495f7 0x1d9416186f30f6e 0x2c661e783f4962f 0x1b42d988631009) (w 0x2c02036c0b5190e 0x25ba58ec1250bca 0x288c1fa4b33820e 0x2d2c34280a50fba)))) (q (q (q (w 0x11a44b74a238ad2 0x2b4c3b084e9020e 0x2cfe58286de92df 0x1c3c66682f71551) (w 0x288a554c96f0292 0x288e23480f50322 0xf0458186e5107d 0x2cbc2a346e587ba)) (q (w 0x1d5c37287109693 0xff42748a230d8a 0x2aa439f87610902 0xe7c1a346e592de) (w 0x25be277875e8eaf 0x101c2b4832d191a 0x17cc3f188ad0d0a 0x271416487fd020e))) (q (q (w 0x1b9452686b508c2 0x1ff60528b188dcb 0x3ec0ce80b510c9 0x157414d48ad84c6) (w 0x12041fe843a9447 0x25dc562896a9633 0x4c441f8ad30f6e 0x25ae58c83fd199a)) (q (w 0x153c15786690795 0x295c29885150a16 0x120415b899f05b6 0x25ac58c87230a32) (w 0x41c4b642af8d6a 0x9fc0108bbe8797 0x155c2a9810704fa 0x19844b187c5080e))))) (q (q (q (q (w 0x1a44342859d0fba 0xebc18946698666 0xb1c154855e8627 0x25ae1ee85150692) (w 0x1cfc4038be31692 0x1d8419984e90796 0x2fc24b6c27b07fa 0xb243af873f09de)) (q (w 0x25b44e285150c62 0x25b623487650902 0xb2419989c50ec1 0x295e2778bf10796) (w 0x98c08388c30e59 0x2c662708b329187 0x1a142fa87dd164d 0x2c62593c5690d22))) (q (q (w 0x2c7a58cc81108d2 0xcb420387dd0d0a 0x1d7c38884fb17ba 0x14c458c87610c6e) (w 0x11a43b282bb113e 0x313a31bc1070e52 0x10ec1fa4b198fc6 0x2d261ee855e963f)) (q (w 0x444c2830b0559 0x151c23f8013001a 0x2d6e19988c2855b 0x3445b0ca7307f1) (w 0xaa413c82c70016 0xd2415683dd0abe 0xaa628c895109fe 0xab64e2896b0a8d)))) (q (q (q (w 0x13fe4038be3165e 0xaa624083fd0552 0x141438f8b5b0e21 0x153c282870f09f2) (w 0xb1c40382e7046a 0xe6c230880d054e 0xaa6154852f0af6 0x15f429888a70559)) (q (w 0x9ac04885c4855b 0x9ae5c4870c8123 0x4418580e707f1 0x146c18f8013001a) (w 0xfe404c827885cf 0x10c441e40998abe 0xe6e2f28b1084f3 0x231414785530b55))) (q (q (w 0x16ae24c86be8a8f 0xe1c1308b490115 0x19c41648525051a 0x8b44e985f50afa) (w 0x4bc5b386390a3e 0x3ec19a840715ba 0xd24199828900ee 0x1c7425284e30986)) (q (w 0x14f436d84690a2a 0x2b4c16288f90a32 0x254438f43358b56 0x151a19acc6d066a) (w 0x14721c3c5230aae 0x6e404145239612 0x17162978b248a8f 0xb1c4038c4d0e1d)))))) (q (q (q (q (q (w 0xf74388816b0556 0x19c62398a4c8bcb 0x22a2f2c5e500ea 0x179628c85e505fe) (w 0x53400580d316c1 0xbfc04583dd02d6 0x20f615d82c50a32 0x2cca409c4ad1025)) (q (w 0xa143a4858108c2 0x52429882db0f4a 0x23ca462c99f0d6a 0x1f74330840712d2) (w 0x2d0c2b449698666 0x1ccc13187ab0d9e 0x8d411d897092d7 0x137414289c5165e))) (q (q (w 0x1eac27f874912d6 0x2dec2bd42358eba 0x2943ee8b1f079e 0xff42b48b4b0d0a) (w 0x2c943a480fb09de 0x227c37585310336 0x1e8c1fe8235058a 0x8d63d5875d0d9e)) (q (w 0x2bba4b5c0fb1639 0x904369497185c2 0x6660cc8b6495df 0xba43618b05191d) (w 0x1a41884b098a8e 0xb640f3886f12a6 0x2332034c25b04ae 0xc9a16cc6930a32)))) (q (q (q (w 0x218c3438569117a 0x2f8c16c80a51602 0xc462178083035a 0x1b1436884ef15ed) (w 0x5aa188c2630622 0x32bc16383dd0556 0x1b0404181ad0a32 0x92a188c311117b)) (q (w 0xb640968519107e 0x2bde21780830d26 0x29fc58ec4730afd 0x2bdc361851910e2) (w 0x17d461d43118622 0x15a429886910b02 0x293415583270436 0x2bde1ee847302d6))) (q (q (w 0x28ac05284ef0eed 0x2bde1318af7119a 0x250c16381630d45 0x1a3c52682ab0c26) (w 0x15a41ee847302d6 0x146457b89bf195e 0x16ec02d8baa8d47 0x58c3488c8f1972)) (q (w 0xb1c2b48155100e 0x5ac52682ab064e 0x26fe29e83dd08e6 0x2334009880701cd) (w 0x14644df824b001a 0x2e32125c311023e 0x5ac0a6800b01a6 0x318c32a49bf87ba))))) (q (q (q (q (w 0x4c06f84ef014a 0x28ac00688cd0022 0xb1428c89bf13f2 0xb62466c89f0432) (w 0x19b216cc42f01be 0x2e0c36149bf8ba6 0x171423c84ef0b02 0x2bde36086d10a5e)) (q (w 0x202c06f89ad07f5 0x2c0c19449ad885e 0x19844c688088653 0x2c7e19985690d0a) (w 0x1e943d587a3129e 0x1dea599c2db0d6a 0x2ccc3ae4b43816a 0xe1e07d83869667))) (q (q (w 0xf741e0813507f1 0x1f2409b83f4826b 0x12ec25f828b041e 0x2c143678ccd026a) (w 0x13945e5825107ba 0x1ad43d2851b133e 0xb0c37587a91966 0x203209ac71b0eba)) (q (w 0xa2e3ae813785b6 0xf0621781b90941 0xb0c35f8b050db5 0xb043868aa71693) (w 0x1dca5adc92d0782 0xfca5b0c42f01be 0x340098b658616 0x2cb4239876b063e)))) (q (q (q (w 0x1c323b5c51b085e 0xb043b58acb1692 0x202c458888a96cf 0x5ae21783dd02d6) (w 0x25c20e2c42f0389 0x15ea29cc99f0a72 0x10bc24b888b873a 0xd0c26d48b188f2)) (q (w 0x24b20fac53703ea 0x20ba1a1c3c10ed6 0x2c7c36943c18a0e 0x1b4443686b505b6) (w 0x1bcc2d6873a8ed7 0x1bbc1e78b6a8b5b 0x29405a83f90d6a 0x2f32417c0fb1602))) (q (q (w 0x2dac5098a5f07ae 0x200c33c84b1004a 0x288435a8737094a 0x19842d6882f0e6a) (w 0x1a142ce87cf0fba 0x1dc2b486910d0e 0xb0c174828901f6 0x14741c183750582)) (q (w 0x267c16083c08b5b 0xf0635a82b71156 0x1dac2d682c3167e 0xb042d683c10e4e) (w 0x1ad42a643c18ed6 0x41c4a343c18782 0x16042b4851f0d0a 0xb8436984f10666))))))))) (q (q (q (q (q (q (q (q (w 0x267c36b80af1936 0x8241ad40af85d2 0x12fc19988ab03ba 0x1bbc147830f0976) (w 0x17d430983f90d6a 0x1a4434780a5016a 0x3ec13185690eee 0x147c4a38ace8413)) (q (w 0xb6c39b89430b02 0xb0c07d82090d6a 0x19845fe42098582 0x160434287770a3e) (w 0xb6c2b480b50e9a 0x82465086df0d6a 0x283416082c305d2 0x82435a8ac48413))) (q (q (w 0xb9c1ee8473015e 0xb0415b83430782 0x97c10240af8586 0x2f8c0ed87df03e2) (w 0x33c099830b036e 0x26f425080d901ba 0xa74496842f0ee6 0x128406c812d134a)) (q (w 0x10bc5b089670ee6 0x2dec2bf4133925a 0xb2405283f9079e 0x17d407d8bed1602) (w 0x1a143ee86910b3a 0x2dac2308ca88413 0xe0c1fc83cf0806 0x2944f3425f8a3a)))) (q (q (q (w 0x15a434287dd04be 0x1ca212fc2c50dc2 0xf3c1fc80a50eee 0x3d423084030ff2) (w 0x251a1a1c73f147e 0x1a1460885ad9326 0x254073476b81f6 0x20be28f89468fbf)) (q (w 0x2d8a436cad30a39 0x4418548ab885a 0xfcc30b891f0a36 0x21d2173c31f05ce) (w 0x1c7a30bc2d114fa 0x24c248fc72309ce 0x25c60b489a517c6 0x14643f888711639))) (q (q (w 0x11e447d499385fe 0x1cb42ab8b6a91f7 0x303a53ec10713cf 0x13643f187dd065a) (w 0x1f9409481dd0b62 0xd9c43647e581f6 0x15c4666849514c6 0x20bc2bd4acf9386)) (q (w 0x1b464384610b62 0x118456e4b1d81ea 0x146c3f84b3f8a3e 0x1f74230840696c7) (w 0x1dae07d86850ed6 0x269c5b4cad30e21 0x2b042b286910bea 0x147c5924b738986))))) (q (q (q (q (w 0x1a14330870f0482 0x2dd62618ac10aca 0x2dd43a583fd09fd 0x2dce13d8ad316e6) (w 0x269c38f86310e1d 0x159c34885f516e6 0x11b45ba4b7396d2 0x153a5bacb690e36)) (q (w 0x27142858737018e 0xbb42cc82c9048e 0x15840cb891b074e 0x1a3c301864f16ea) (w 0x2dcc38d85670d22 0x266c39a40c796d2 0x2da423680c70e96 0x1aea063cb730e36))) (q (q (w 0x142e24587090316 0xebc5b4c4590921 0x2dd6187820896e7 0x29b25bdc4ff0e4d) (w 0x15841574a6d8316 0x204c0634b818a7a 0x1ad458f871e818f 0x2a9c38e871105b6)) (q (w 0xb0c0c586da9027 0x31c4094b1f8e22 0x2e0e55187229027 0x2e0c5c6c4610afd) (w 0x1a4430182ed0592 0x31c4098aa70ad6 0x1faa409c813032e 0x147c13e80ad0a82)))) (q (q (q (w 0x1604131877b0cf2 0x19dc551846119ca 0x1a342ce87dd0cc2 0x159c56386910d0a) (w 0x1ad436d870d0e3e 0x1c4416182c105b6 0x150625687130e46 0x1fae59e82c313f1)) (q (w 0x402553c8711019 0x31c2a04101945a 0x1c8a2a0cb1f1026 0x11a45514813818e) (w 0x1c6c2a081971026 0x55a409c4810a83 0x28b617982ed049a 0x2ee2563c3b316d1))) (q (q (w 0x3fc5034b1f95c6 0x2edc22f49999332 0x148419c8808940f 0x24a6494840296d3) (w 0xccc2a98cd1080d 0x11442454b838f8a 0xba45544ba788c6 0x15841578afa9553)) (q (w 0xabe55186b51026 0x26d64098ad3136a 0x123c245845113b9 0x218605f886095f7) (w 0x26d458c8a570ebd 0x18da52bc56b0d0a 0x26d43428a571632 0x1ca231bc56b0a7a)))))) (q (q (q (q (q (w 0x904137822d0cd2 0x18c43b0896312d2 0x47c000875f0e7e 0x26d42b586850cc2) (w 0x266430d46698c6e 0xb24156486190c2 0x1744302870492c7 0x1f743e28b8307ae)) (q (w 0x1b8c15646058cc2 0x19a44da848107fa 0xab6334819704f6 0x27142e98b830e99) (w 0xbb43a782c90c36 0x41fe8b7b1336 0x20fc64446e3823e 0x114420180e916f6))) (q (q (w 0x12041fe86e307ae 0x246c49b8bad0752 0x204c33482ad032e 0x19843ee86910c06) (w 0x15ac347864f0d0a 0x1cea156c637136a 0x2c643b24637913e 0xab44da86851546)) (q (w 0x178451646698ad6 0x1c165d388608dc7 0x3640d483d71251 0x47c00086f3140e) (w 0x9bc541483f8f76 0x1c1431bc73b0c6e 0x1a1c3e786910b3a 0x45d686850fba)))) (q (q (q (w 0xea455187bb023e 0x15ac347864f091e 0x1d4435b8067107e 0x2a8c1d483b70f62) (w 0x1a143ee88130052 0x122c2478bad055a 0x19a42b5868f0c9e 0x98c546899c8cd3)) (q (w 0x1a442ce81070ef6 0x1a143ee86870f9e 0x5c4ce47058ad6 0x1cfc09c80e90d3a) (w 0x272c080832f0e0a 0x1a9c1da80d900ce 0x1d8c3af87650dc2 0x204c0cb818b032a))) (q (q (w 0x1a1c3e7811f0002 0x26d42b586850fba 0xab63348183055a 0xaba334c32f1339) (w 0x2a8c58c881115a6 0x1a7605f877a855f 0x12b42b582af0d09 0x1c160c582af855a)) (q (w 0x14f40cb8ad31021 0x204615782ad095a 0x218637982c30ec9 0x149c43083b50a7d) (w 0xcbc0f285d70ce6 0xa34021822b0666 0x41c35487f9080e 0xabc40887dd032e))))) (q (q (q (q (w 0x1a442fa86850e0a 0x7962b5868d0cee 0x1eda157c5150559 0xd942eb8b830bc6) (w 0xea422887510f76 0x123c2458bad1546 0x1f7408f800107fa 0x1a3c32786850cc2)) (q (w 0x204c157818b0ad6 0x20fa293c1e5055a 0xea41db86b700ce 0x123c2458bad1546) (w 0xabc29388608baf 0x19ce17a86e08bc7 0xccc1618cdf0e7d 0x19cc06c89cb065a))) (q (q (w 0x60c15685e3076a 0x79429382af0bae 0x1a143ee868f0c9e 0x65c01488130ad6) (w 0xa429382af0bae 0x193c34287dd1026 0x1d920f2c56b0d1e 0x9043da42ad9546)) (q (w 0x143c63842af8a1e 0x16a41168a7a8a4f 0xabe157824111e6 0x1dea0f2c46903c9) (w 0x75c66940ad815a 0x2b1c37145d7864a 0xf43728b168bc7 0x2e044b6467384f6)))) (q (q (q (w 0x9ec01e8673162e 0x114434e8af48ce7 0x142c56f86d50da6 0x16ec23483cb190e) (w 0x193c34287dd0d22 0x142e0aa85690d1e 0x142a34ec0fb161d 0x193c13d803d158e)) (q (w 0x7942b486730d1e 0x1d8c16186f08a17 0xe241eb8a068ce7 0x123c2458bad0806) (w 0x1dc23481070796 0x193c34287dd0512 0x142c33985690d1e 0x6441ff450b8052))) (q (q (w 0xffe0f2850b0316 0x2f94247834f080d 0x64053858b16e6 0x1c2348ade8a17) (w 0x646038a210a16 0x1dc01481250252 0x193c0c880fb0512 0x1a3c2fa85bb0fba)) (q (w 0x13142b586910d0a 0xffe62a81e507fe 0x2aa4262caa30dad 0x1ffc17a86b50306) (w 0xffc0f286c30d8a 0xff427f84c48ce7 0xba41ff86c30902 0x131633981e504f6))))))) (q (q (q (q (q (q (w 0x79436188211025 0x79426286c107fe 0x1316339819708d2 0xf458b8aa912d9) (w 0x1cea27fc1e51546 0x1c9c39481491546 0x2c7a27fc3ff09fe 0x15a434287dd160a)) (q (w 0xff44b1895c8ce7 0x1aa626282e90902 0x1f743e288050c09 0x1a442ce83ff0052) (w 0x193c245848f0d0a 0x1816262856b0d1e 0xec28583d9000d 0x49420184070032))) (q (q (w 0x142e07a83010252 0x1f74347864f0e72 0x15ac34885bb0d0a 0x181626286050052) (w 0x1aa43db83ad0ce5 0x1a143ee83010052 0x193c245848f175a 0x131427f856b0d1e)) (q (w 0xf430287370f6a 0x28343a741e583ca 0x11a40f244ff8ec6 0x2084160873e83cb) (w 0x1a143ee850a8c0b 0x9ec34885bb0e9e 0x1a3c32781e50052 0x11a426283ff0ad6)))) (q (q (q (w 0x64440981e51042 0xffe27481e5898a 0x1b4a262c6b50f6d 0x13c4262450b807a) (w 0x131656983ff03ca 0x1d940f2851512dd 0x13160f284c509e2 0x19ce262846d0e99)) (q (w 0x91c32787070a9d 0x11842b388410d1e 0x14a44e28a4d0592 0x13140f284dd0ce6) (w 0x1aa656281e48ce7 0x79433f846d0989 0x7921ffc3ff0ce6 0x2e3c0f244c5864e))) (q (q (w 0x57e15d815e8ce7 0x1ade3b084e10ebd 0x14540f28ad312dd 0x49a372c3ff032e) (w 0xffc0c18813199a 0xffc0cb81e50dca 0x79628a84c4824f 0x7921ffc0b511b5)) (q (w 0x39a0f2c1270c62 0x1df410b44c5812e 0x3e40e885c90b0a 0xa0c112826504ce) (w 0xbb413f81251066 0x16ec30180b50b32 0x1b962b386910b3a 0x2d437286430255))))) (q (q (q (q (w 0x159c348859d0b76 0x1aa60f286a88c87 0x21720f2c1e50ce5 0x13c020803d10e2) (w 0x2f0c51a83a1068e 0x204c09386a903ca 0x151c388412787fa 0x31e06381e58d7e)) (q (w 0x19ce0c1869f1695 0x3d433982db05f5 0x267c12c82c30e1a 0x1d63888075018e) (w 0x1d4063c2c10e21 0x1c3417485e480eb 0x150212cc1270e36 0x1d603a8259107a))) (q (q (w 0x21ea12cc0df0d35 0x145403a46738306 0x5cc0bb869480eb 0x2d9a0b9c2f305d6) (w 0x1c345a48b5b038a 0x150403a8acb0e22 0x1a7e29c8b66838b 0x146c458816b13f1)) (q (w 0x1c4416081c48d53 0x2c944d3870e838b 0x1c3438e82410a3e 0x198434885f5038a) (w 0x1d456585650d0a 0x1afc3b5870e8dcb 0x90428f8b61164a 0xccc2b386850cc2)))) (q (q (q (w 0x1d43728acb0e3a 0x5ac04546e58a82 0x2c92382c51b1162 0x1dac38780f5105e) (w 0x1c1435f47078d0a 0xccc383470585d2 0x2b2c372856b0e0a 0x1c7c0e2854100ea)) (q (w 0x24b44b884a080eb 0x1b120e2c77316c2 0x1a7e34f86a98d52 0x1b9609388c50eb9) (w 0x1b9409385611665 0xc4617f83108e0b 0xc444d6836705b1 0x31fc2c042d98a8e))) (q (q (w 0x1b0457b851917a6 0x205c2b186910bea 0x1a1433082410a3e 0xb6436886c50ac6) (w 0x1c1403a82d90396 0x10bc0dc89868397 0x10bc0e581c506cf 0x28dc57747078e0a)) (q (w 0x1c1c1e086c49023 0x72e03a85610396 0x1a1c3e78b751439 0x52458447078ad2) (w 0x1d2a383c7071027 0x1c1c19981490ed6 0x250c3b547078ad2 0xc9c2b187070582)))))) (q (q (q (q (q (w 0x18140a48726907b 0x72c1938707107a 0x92a0a4c6e500ea 0x158a351c2ff0d46) (w 0x1dae19987078ed6 0x1b9403a86a30c0a 0x5260a481cb0d6e 0x181608f85610781)) (q (w 0x49c1618b050dd5 0x72c30280748d47 0x8241a146058292 0xd0e34287dd04f6) (w 0x208439f80fb04bd 0x14741c183430e52 0x2d45a5425f8ac6 0x1534302825e8687))) (q (q (w 0x52603a81cb0292 0x29f20e5c9f116d5 0x1a143ee86910bea 0x118434a46058ac6) (w 0x21c4150858301d2 0x904479851f03ba 0x18143a481270f46 0xa142b186850cc2)) (q (w 0x1f02120c149024e 0x1a4430180830306 0x52417481c50ad6 0x2332142c241085e) (w 0x269c360860585fe 0x940e7469585d2 0x2ba450e82eb043a 0x1b5c4d382d113c6)))) (q (q (q (w 0x19e414286d10d2a 0x17d43e787dd0cc2 0x1a4434386850c06 0x52412080010ad6) (w 0xa163028310839f 0x9040a482e900ea 0xba421781c48623 0x71618882410292)) (q (w 0x1b0c592851f1021 0xc9c0e781c50da2 0xba42b08234838b 0x21ea0e7c127023e) (w 0x1dac0e242358336 0xbfc13d824a8483 0x904302824a8623 0x7140e782e905fe))) (q (q (w 0x73e19380750292 0x1a2c404833d1779 0x92e05c83d08483 0x99e13380a904fd) (w 0xcf4133824b0481 0x92e2528c591012 0x66c41389d31459 0x19e607d867904cf)) (q (w 0x1ccc345c2c50dd5 0x16242e88b828d2b 0xccc5098c2e8d6f 0x204616881488dcb) (w 0xb243dd898d0495 0x118407a899c907b 0x1674125851f0b02 0x1f7434387cf0d22))))) (q (q (q (q (w 0x1a143308b690592 0x2a4631424b8ad6 0x734125850f0482 0x316434387cf15d2) (w 0x15ac3428661094a 0x73c2a68149038a 0x1a442ce883d1022 0x15342b586850cc2)) (q (w 0x90640881c5039e 0x1aaa125c6370ea1 0x63c57182cd1852 0x18de2b586850fba) (w 0x18dc39c899b0e9d 0x14741ba824b16d2 0x316434387cf110e 0x15ac3428661094a))) (q (q (w 0x1d444388110482 0x15342b586870f9e 0x9060a481c5039e 0x92e2a6818f10f5) (w 0x9040a481c5039e 0x147c57a89468483 0x2b8c59280a90172 0x8243a580f518c6)) (q (w 0x1ebc2b586850fba 0x1bb433c874a8413 0x82439a82c51336 0x1ec428e83750706) (w 0x180c12087750f5e 0x19843ee86910b76 0x73c2a6856b0d0a 0x190a0a4c149038a)))) (q (q (q (w 0xa2c09a41c58336 0x2ba09ac1270a2a 0x158435480af8a72 0x4d628a8135039f) (w 0x11840bd882f0b05 0x93464885d31706 0x1f74348860302e6 0xccc2b286850cc2)) (q (w 0x49c3d382d10592 0x42c2eb866e82e7 0x64c35880670272 0x1bac43d87c90306) (w 0x1a44301885d16f2 0x2fc43a488710aca 0x145436787a902e6 0x1d40a48135024e))) (q (q (w 0x5ac18f83fa82e7 0x2d92104c42f1162 0x33c06e8011063e 0x10bc10488b102d6) (w 0x29d42bf416b8a36 0xb24104c51b02d6 0x1d40a4813505d2 0x21c4361424182e6)) (q (w 0xba40b58bf10412 0x52409a81730482 0x52428a8ac500ea 0xb144d586ea82e7) (w 0xb0406f875d0676 0x5cc25686cf0e66 0x49c03a814909d2 0x82428a81ce8413)))))))) (q (q (q (q (q (q (w 0x5aa0e7c0750292 0x52410481cf05d2 0x31ec5a286d6839f 0x82441086c28413) (w 0x1b0416086c50413 0x1d40b98515039e 0x1a8c3ae41738292 0x49c3ae8c93024e)) (q (w 0x318c3fe8b6a839f 0x15ac34287dd01ea 0x47c2b083fd0876 0x1faa0e7c4e9039e) (w 0x2a9c51f8b0508e6 0x1584057851b0e7e 0xccc0e787070a2a 0x14542b080ae8483))) (q (q (w 0x20843b5873e8517 0x9040e7828b0e52 0x2b1403a814902e6 0x1b920e7c1490a2a) (w 0x3ec4f342418aa6 0xc0c120433b8fba 0x2eac5b5805700b2 0x274c489424181ea)) (q (w 0xc0e2e885d50b12 0x16ec2fa833b0481 0x1a1433087dd0d22 0x2b140b981cf0ad6) (w 0x1d820a4c1490a2a 0x49c3d28075199e 0x4ca0b9c1490da6 0x1e9403a81cf850a)))) (q (q (q (w 0xba40a486d3024e 0x5ac3d2424182e6 0x9040b982e9024e 0x204a0b9c1490da6) (w 0xf0439b86bd1686 0x47c03a85610582 0x49c0a487a502e6 0x1d8408f8cdc8483)) (q (w 0x101a142c27b0292 0x118407a86370712 0x15fc1ba82d30a7e 0x1edc28e824b0a3e) (w 0x1d341888b2510e2 0x1ed43bc8075050a 0x1f7434885f50c06 0x158c34686770d0a))) (q (q (w 0x1e940b982410ec2 0x1d32125c1270292 0x1cdc632899b1356 0x52412087610496) (w 0x5243d2828b0483 0x252203ac075024e 0x15c02c80a9059a 0x2eac43a887b0b32)) (q (w 0x15ac34885bb031e 0x71437788a70442 0x1edc25687b50ef2 0x5cc03a87610a2a) (w 0x99a0e2c1490482 0x66c3a680fb069a 0x71439b8c651336 0x14543db87b50ef2))))) (q (q (q (q (w 0x16ec2fa86030482 0x15ac34287dd0d22 0x5cc0a480750ec2 0x52628a832680eb) (w 0x1c1203ac075158a 0x19461141739356 0xa6c123866f04c2 0x62416486ab10ba)) (q (w 0x1d240f7872b16f2 0x180c2a0870502e6 0xf42b286910b3a 0x716093873300ea) (w 0x1a442fa89a70e09 0x90609387330aca 0x1d22125c669080d 0x49c0e2824115e6))) (q (q (w 0x20843a441c580ea 0x7142a0812702e6 0x13bc09381c50d16 0x1c420b9c1270f46) (w 0xf408f81e506ce 0x22f20e2c17300ea 0x23ec01e811f0bca 0x26220f2c07502e6)) (q (w 0x1664201829d049e 0x60c0db8461134a 0x128424b80d9025a 0x24b43b98967079e) (w 0xf421781e5137a 0x1f74174817300ea 0x7162b281c50d0a 0x47c16c83670265)))) (q (q (q (w 0x7140b98075007a 0x5cc08f81ce838b 0x79606381c4839f 0x5cc0e2842f04b1) (w 0x1afc0b981c516c2 0x93e591856a8483 0x1c3a0f2c1e50482 0x714120c0750d4a)) (q (w 0x244c2c841e583ca 0xb04099425993a6 0x7940e2817305b2 0x1812099c1c5102e) (w 0xa160b981c50582 0xa14099825f03c9 0x1522099c1c50582 0x9ec104425f89f6))) (q (q (w 0xba40f281c5039e 0x227a0f2c2850266 0x71403a8aaf15ae 0x73a099c1e50266) (w 0x5cc03a803d0a8e 0x97c0998079171e 0x2e3c0b9807507fa 0x4d2099c13300f2)) (q (w 0x1d74159803d023e 0x4d6093813300ea 0x17d44d3859b0e91 0x49c39985670d22) (w 0x57c03a813309ee 0x12a42a084f7026a 0x1a7a093c0750266 0x1d428a803d023e)))))) (q (q (q (q (q (w 0x4d609380c70266 0x4cc03a816b0079 0xc1c0fa889e82d7 0xf7c1ee8325063e) (w 0x10bc06f880b07f6 0x2b2c12741738952 0x1d409981730d7e 0x49c09a82e902d6)) (q (w 0x5ac12081330a2a 0x4d6093813505d2 0x14542b080af02d5 0x2be0938133026a) (w 0xf3415b80670efd 0x57a093c4a106fe 0x4d405784f70952 0x1c9403ac0750266))) (q (q (w 0x15bc5698508815f 0x4ce03a87250e22 0x142438d82e90551 0x1c3409980af0ade) (w 0x1d44a587248267 0x57e4a586d8826b 0x1c6a099c1350265 0x4cc057816b866a)) (q (w 0x14242b780ae8267 0xf2099c1350266 0x2bc27c892302d6 0xaec2d241358266) (w 0xba41fe899b0a3a 0x4d60998135007a 0x4d609a8499015d 0x4cc09a80c70079)))) (q (q (q (w 0x31e4a580af0932 0x2712099c0750e4a 0x13c43dd413585be 0x5ac4e3872082d7) (w 0x5ce23b8a3e82d7 0x49409480a91381 0x1df42b586910b76 0xed429341c5831e)) (q (w 0x13f439041cf8f76 0x5cc3d341e58ade 0x19dc6518a01076a 0x15a4390868d03de) (w 0x7943de87af02d6 0x5ae3a7879d0f6a 0xc3c5d083150f21 0x18c40e741f59466))) (q (q (w 0x1f3c33b81f50f4e 0x1e742b486870d1a 0x7943de816b0e9e 0x13bc3de41f58f6a) (w 0x7d40b587b503ca 0x79661082a082d7 0x198426781dd18e9 0x7d6288850f0d0a)) (q (w 0xcb42bf82950ace 0x8264c78477082e 0x133c120c6611635 0xcb42098c1503ba) (w 0x93e23b85110a1e 0x4a405e803b04d9 0x16ec2ac89eb024a 0x159c348868703ea))))) (q (q (w 0x3a408b85f7002e 0x1d8c0c7824f028e 0xf3c1ed895b0f22 0x144c5ea82090aba) (w 0x1d3c3be8511042a 0x1034441414788ee 0x4a405d8c8283eb 0x7d420f80e91696)) (q (w 0xcdc0ee818f13d6 0x198426384c9065a 0x15a434886850b76 0x1df4288850f0426) (w 0xfac4e90e9e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,548888),(1,11438305440071300866067),(2,1648379043718479911),(3,207993875794555023565875363844),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(20,712789),(23,8560320698774942154901),(25,66527433515093),(30,127005673848919),(32,1040432131384615062),(37,13825794191),(41,4464621008333423632416),(52,4888617852182383610147804500271256),(53,47189744013587044282319945805586399249),(54,3468379734762661847065),(58,14295179351),(59,1491011),(60,125355600846953),(62,53199193144125146398785671),(64,1031423831812808851),(65,1085491219549913241),(69,119860593524904),(71,1324114369768120326),(72,3468280650071422443539),(73,124824616366432827151122451),(76,68312168067065635010953396),(81,67103352950441143683924100),(85,14228455511),(86,4464580470439084793875),(87,136353737408599),(99,1121521665836384343),(100,13208337187768711176199),(113,999919528296767638),(128,4295393308),(132,1044961019779424392),(141,529891535785952985962639450258),(144,2398355982999064150038),(147,39881545964571831571772864945160716441),(151,28412966809682178847457300),(153,125358621130839),(154,132506654875831),(155,1695937),(163,557138307605325259760843800601),(164,132506587177065),(165,12544222866020157857817),(167,15973753047),(168,2302073),(169,544953148775776264),(171,14905446628856175190060),(174,136904768757913),(175,1013427024348250136),(176,102265387180181),(181,58830717894710),(185,15101255863),(204,1261023840260243473),(209,1261043631469527057),(224,15089819494550180372486),(225,123709555335328),(226,8214675503311036473946938884145156),(227,1004369244941197344),(229,103374595022295088895549462),(231,1657456611449176161),(232,1315106069726666756),(239,11437445232199360462895),(241,1324087980348203014),(242,8486430124843791212694),(250,36890478698266198732386652484536811545),(267,1751958533056086060),(275,10551960975468025610262),(281,1035927981732978822),(282,4464580475937246912537),(286,126457663250566),(288,2941049),(293,59157582676319694354885823030234365956),(297,102266461036689),(299,123708011634833),(300,1002816059063645395572853194758),(307,435607954930828453739312737368978858622982),(309,136904567062580),(316,1121528812661973145),(320,11363649242107861958661),(329,13577312602189237592081),(338,8523206493555462152217),(342,72542633271590942484725792),(343,59487618042913527563070806783777407042),(344,100067639189659),(346,106114214764697),(348,12148129949),(362,886453928013460645695355011078),(365,1581247),(371,69219046926248288942719128),(375,11806425149670294814737),(376,1661864000788758560),(378,1581216),(382,80273342496835),(383,16175079631),(384,188022797295683),(385,730469250420861735095045865478),(386,186922681524277),(387,108311694327940),(388,109411205955716),(389,116008275722372),(390,124804368744580),(393,12101532542246559785030),(399,1031444175731146949),(404,1026939476592181452),(405,8120885315),(413,124833028320454756947910681),(415,12027736550504854511622),(417,36573843204818238504640534),(419,117661570228358),(420,15436906723),(421,13577312602188096741421),(428,999919528296767623),(433,756690509506453525),(434,15053020595190753755202),(436,112709740839044),(438,113809252466820),(440,120406322233476),(441,815235655193903188),(443,12101532531250101272584),(448,124258908299438),(450,16107995277),(451,31435871731111196889497625),(453,1477237858758156356),(454,13208337187768711651407),(456,12282282134),(457,1657386792259280967),(458,13577312602189103497295),(459,124825649582289029129879566),(460,1040437629077069993),(461,11400524722452163641364),(479,1013429776952729733),(482,72845344589573134576918664),(485,4464580491881843572791),(488,762603104460553606615871422470),(498,122060488810643),(501,15089819494548301324294),(511,6491133728864293958900754025783321),(514,702645111263600673),(516,1697919188435918913),(522,14966907031),(546,12282405030),(548,2547999),(549,175926223028249),(566,544988887064780855),(577,1031424932129874068),(578,1387164214124494893),(582,12581116359116990316576),(588,16711852185),(595,127006345191574),(597,968391031027835033),(599,102762421355449467036540948),(602,111230362923552007017791568),(610,6641530513299661299844),(639,122052971855926),(645,810731502656217112),(657,1080989269928698070),(658,1648379043718479918),(668,15101190337),(675,1085491219550183577),(680,16712081577),(697,61146779975913701523868611845883478020),(699,8523427179288220205191),(706,1751936540138848260),(707,1121495270778781748),(708,1769950938648330244),(709,1787965337157812228),(710,124259512541362),(711,136352394838044),(712,1823994134176776196),(713,1842008532686258180),(714,1603338648727216196),(715,15385052987366524493892),(716,66524815949856),(718,3547445),(719,1860039978257006617),(724,14499618272979467206722),(725,136903493222424),(726,1022605571670099404912532643862),(727,2150158270771006118245676999884844),(730,3449113),(732,3514649),(733,3547417),(734,3416349),(735,3547421),(736,3383583),(737,131403921899695),(738,16174932151),(739,3547423),(741,32040223861371028388487172),(742,118761551200403),(743,3350821),(745,3252519),(748,1044962122512392367),(749,1783483730447679532),(750,1819512527466643500),(751,1842030525603495980),(752,14942340130748496445506),(753,3925366735148544090211014647609288722236047389),(757,6247244621162274576897000062631940),(758,29319661219447290957545510),(759,1441214007527972896),(762,3547447),(763,80273342496875),(769,3547457),(771,3252551),(775,3449161),(776,3481929),(777,3514697),(779,3468379734762796032020),(780,92368775725188),(781,14610298737421724516418),(782,1026900988382969956),(783,954843394345042004),(784,864771401797632064),(785,1080944183911415920),(786,105565935550638),(787,124258908332215),(789,3514709),(791,12282380463),(792,16175128759),(793,100617462079638),(798,963850593599782998),(800,262472305979671133941301526556),(802,819735405523927094),(807,3514721),(808,1035908187637710950),(810,684627416702812184),(812,1017933926738911415),(813,3481957),(816,3383655),(817,16040911005),(818,3481959),(819,1585320401322909713),(823,1008886589873487968),(824,132506655138011),(825,725146067439984702),(826,34156213156239383447863364),(827,3481969),(830,30830043577577798159638532),(831,1080963974248079414),(832,810728206269186100),(833,657604719426961424),(836,3449209),(841,132505849757909),(842,123151745187868),(843,136354810757232),(844,981900731069595794),(845,1085491219751674004),(846,84628017354219986402648089),(853,544992733878943776),(858,1892545),(859,487341176037229327673952379701136912859140),(867,13208413748962578186278),(868,1117012568181407864),(881,53171412006152339592386521244270780448),(891,16175128639),(892,13208413752811003355174),(893,13893116087),(894,8560329705974331129990),(895,13208413748962577801223),(896,66526158282805),(897,1121495269704892468),(900,1585320401323089945),(901,1589788262325731348),(906,9150409303414520447096),(918,1396163717603188786),(928,1441205211435089949),(929,70126220757662196286144644),(939,122609909424262),(951,16107995333),(953,1080989269391745172),(955,544992733073653780),(957,544992733207896084),(961,12282380438),(963,1116972980930379896),(992,175926222970912),(993,175926222970909),(994,1540287703718486098),(995,31435023095294520595759112),(997,104465887043734),(998,207261498900500),(999,3416421),(1000,972894630655074437),(1001,28412966809682178847457288),(1002,436896997308571656),(1003,1540284404713701401),(1004,1387155418165714969),(1005,972895731106570438),(1006,3383639),(1007,6641530511650326749316),(1008,886458763716739087168616841238),(1009,3383607),(1010,4827787959666002072814074915397640),(1011,18740379584583234373206036),(1012,382841706145816601),(1014,1071984270166614182),(1015,9150287688079015387221),(1016,981901280825409620),(1017,8043501078399339872396),(1018,12986944728738130296861),(1019,4464580457792821952520),(1020,1540282755446104086),(1021,1396149973036736534),(1023,12953509983),(1024,855784545655636019),(1025,66527366520868),(1026,1387154318519672857),(1027,16174735517),(1028,13208364209916567396422),(1029,1013427028241064089),(1030,1695934),(1031,2398355981899552522260),(1034,977373488384573524),(1036,169328482099236),(1037,104465886945430),(1038,1932097572764778528),(1039,1445708813008764960),(1040,12282405033),(1041,238047824478228),(1042,3416405),(1043,10330469431197724491796),(1044,1080995317645164711),(1045,2891897),(1046,1589822351347335190),(1048,34155881083312062117453853),(1049,96725429056282854917668884),(1050,29319919527919614859722784),(1051,2892097),(1052,2531449),(1053,15089945617330784911409),(1056,544971293200875552),(1057,1085491220153868433),(1058,170978420703264),(1059,544965795038658580),(1060,1387138925356941332),(1061,1441256895997812768),(1062,9150274193224595308596),(1063,1585320401457250329),(1064,262470492037476332793191841836),(1065,824258248953741447),(1066,100617260548159),(1067,3088693),(1068,118761685950612),(1069,106115154460822),(1071,104465886789779),(1073,3416373),(1074,1955580069388444942356),(1075,169336803598356),(1076,1265541735216627734),(1077,1117024664285020265),(1078,15302492353),(1079,855784546259771542),(1080,1564855),(1081,29319845709414273399390228),(1083,7895931627206777421888),(1084,725165861937872960),(1085,544992733879058464),(1086,21542936680),(1087,36574175475913290428973073),(1088,106115154387104),(1089,116010759012502),(1090,1531270607113969684),(1092,8523395679932774531204),(1093,14899880143),(1094,707149264137011284),(1095,7969714102104837128325),(1096,169330361147412),(1097,106115154362518),(1098,3449175),(1099,4361245458677495114858771834413064),(1100,31435650401713008331194376),(1101,32039670540121858879045636),(1102,31435650392705808942235656),(1103,1482926),(1104,100617461989524),(1105,1387155418165714973),(1106,1396149973036736550),(1107,1425565),(1108,107606942200102011802394692),(1109,1121522216397873300),(1110,3579060193707361017881),(1111,136352394838118),(1113,12282388654),(1114,12544222866021097578525),(1115,391848905400557593),(1116,194068164886560),(1117,1026926273861558336),(1119,1585329197751697440),(1120,136904768676053),(1121,3468379737512246435893),(1123,1261090910939324424),(1124,1531279404817883218),(1125,810733705034899477),(1127,1261090910939324436),(1128,1026920776303419446),(1129,959359089875525766),(1130,8264843959344669401113),(1131,10551960984264655446030),(1132,15973728319),(1134,34156213156237184156172320),(1135,34155991763780352531103776),(1136,31435650392705809076748320),(1137,34155881083315910609518624),(1138,12101573074642400837702),(1139,1085491219751608480),(1140,34155733486841473364394004),(1141,1396151622304178201),(1142,544991085618315332),(1143,11363577184513824161817),(1144,31435023095294520595742728),(1145,1612345298226176038),(1146,29319845686869884097691656),(1147,13208364209916567248966),(1148,864776896871931929),(1149,15503990991),(1150,382842804113686548),(1151,15973490871),(1152,8560329705973257265287),(1153,3579051200253008257049),(1154,1396146124410372121),(1155,7711635296317822746692),(1156,1445673074249875476),(1157,19647332181193240051105812),(1158,1396151622304055321),(1159,6715317457704702353462),(1160,7895909078422113665109),(1162,8560320698775009263749),(1163,1540278906014556182),(1164,10330415389651463372805),(1165,1585320400987488321),(1166,29319919505397767626555414),(1167,131956831748201),(1168,124259109626003),(1169,136904768659609),(1170,4868332964280174423327107244474504),(1171,34155733495849772264980502),(1173,1396151622304178214),(1174,16107995345),(1175,999917329071923353),(1176,131956831928494),(1177,10883889788148015767558),(1178,1071983720075149383),(1179,1585320401323089985),(1180,1116971880478351369),(1181,1396198901975277618),(1182,4464621025928092852249),(1183,2398292919958219440148),(1184,972895731307806868),(1185,1035926876180766772),(1186,1085498367650930864),(1187,124825649627337670324174870),(1189,16711950549),(1190,16711950551),(1191,8855464099249048592480),(1192,16712081639),(1193,117657945956485),(1194,15503646877),(1195,9150553435095270719608),(1196,15101255870),(1197,123709488111799),(1198,4464580493529634553881),(1199,118761551708365),(1200,70126220951324678992216199),(1202,1117016417612955768),(1205,3209981195944173182996),(1209,106115154460838),(1210,1013431976379195542),(1211,1080981565830127687),(1212,12819316913),(1213,1044962122310688903),(1214,1085495069048881318),(1215,9187437930889862357145),(1216,124806717800596),(1217,1396163717603188774),(1218,122058677108918),(1219,1080989269995749536),(1221,1031423832416747653),(1223,1013428677844287638),(1224,23958855784),(1225,1085491219482992724),(1226,12282405014),(1227,123314344747336099095494722),(1228,14648255077280830210052),(1229,1499317),(1231,1581230),(1232,1071984270167023814),(1233,1818687),(1234,105565935534236),(1235,1396163717603188789),(1236,136904701542484),(1237,544992733879001117),(1239,824258248953725061),(1240,1026937271394050132),(1241,8855464092651978825812),(1243,544997683829129241),(1244,132506252411087),(1245,959382732328190084),(1246,1080989269391745234),(1247,3006759),(1249,16711999657),(1250,16175128766),(1252,122058677067955),(1254,12987016787981905698841),(1255,12544240884268098887705),(1256,12101573076292473487368),(1258,3579051193653321211912),(1259,1878056575655387161),(1260,16711868629),(1261,14647012062339038109700),(1262,123314603042287727034376258),(1263,1585320401255964704),(1264,909407),(1265,1396163717401862163),(1266,1396149973036507155),(1268,1531277205727518788),(1269,1261054627055607827),(1270,9150589481488167305336),(1271,1117010918779633784),(1273,29319587351400703724855321),(1274,972894631594729605),(1275,2150158270771006118239079124811820),(1276,981897982156210240),(1277,999917878962176023),(1278,12987016787981436035104),(1279,1261025489527570439),(1281,1396149973036711961),(1282,136904701681880),(1283,262471399174598936929398964252),(1284,2398355970353002627092),(1285,954863182198022167),(1286,14899749047),(1287,1396146124343336982),(1288,13208337187768912715823),(1289,1540287703248216083),(1290,886471457437845056170932953120),(1291,544953148775759880),(1292,4464580457792821968904),(1293,1085495069048963248),(1294,1603338648861581380),(1295,17614157431096058850378155918396276740),(1297,116011228913830),(1298,132506655113406),(1299,74961702850856957378822296),(1300,118211795779732),(1301,1026940575633997924),(1302,122113314206249757130022944),(1303,968391031027835037),(1304,10884056434532395089986),(1305,1603340298196131908),(1306,1040457421293019305),(1308,12101532537847171039300),(1309,981902380337037398),(1310,614085362838499057492575682680),(1311,1818807),(1312,999917329072046230),(1313,1818817),(1314,671084177596538933),(1315,16175128769),(1316,104466155495590),(1317,1026940575633998021),(1318,16175128798),(1319,423386195876323335),(1320,1855536378629718081),(1321,136903627808916),(1322,122059683848382),(1324,999917328870326343),(1325,999917328869679127),(1326,29319919473846178935898120),(1327,1612350795918622799),(1328,70126220951332925597876358),(1329,131956832190670),(1330,977398225181523992),(1331,16174792879),(1332,106397573658627413702639648),(1333,1261025489527685127),(1334,544988887534764061),(1335,118211795656857),(1336,1396151622304153625),(1337,15302434948),(1339,11437445226701466550279),(1340,28317776302989068642130713966038496449290116964356),(1342,12618969118932505993271),(1343,981897982155882520),(1344,1585320400517718048),(1346,120411020517574),(1347,4464580493531446640672),(1348,131407076188294),(1349,16711868569),(1351,1585320401456857105),(1352,100616454529047),(1353,13208693008427788361832),(1354,25233924199),(1355,279808000370424893023302664236),(1356,16711950489),(1357,72846562326913268172849286),(1358,12101532542245754421256),(1359,756690505009897493),(1360,226503757848601),(1361,544997683829129248),(1362,8191327264458147291289),(1365,25233924209),(1366,2292174757518618429041630098505756),(1368,7969961822626344386710),(1369,123709488275589),(1370,4169428084752130506774),(1371,126458804101254),(1372,69521204589670402033369222),(1373,123709756727450),(1374,36573843403010710727557149),(1375,7969961801733609947271),(1376,126455112474729),(1377,972865490711117959),(1378,131956831363177),(1379,12987016787980898795549),(1380,12953387036),(1381,131952670613609),(1382,1603343596529541197),(1383,9187559537977352265897),(1384,972895731307823254),(1385,1974465),(1386,1540287703718486038),(1388,1657421977235603560),(1389,16711999717),(1390,272378244514564324466885181462),(1392,31435871776156540689981478),(1393,188022595969049),(1394,7969961830873688367239),(1395,1531279404817883156),(1397,29319919527921814218211350),(1398,12617964804669589348377),(1400,175926222970905),(1404,3088695),(1405,8276094662233603991441753449431069),(1406,118211795460249),(1407,127008962658482),(1408,169328482099220),(1409,118761551708293),(1410,4464580488031270838297),(1411,1324087980348203017),(1413,132506050871471),(1414,4464580470437675474964),(1416,10330613566177009647636),(1417,66528037576771),(1418,8892375605650314879142),(1420,1860039978256965687),(1422,257522661221262930417329348633),(1424,105015642841265),(1425,207262304362521),(1426,1949879),(1427,36573843389496062011432982),(1428,238048629940256),(1429,15237433991081979469849),(1430,1013431976446140569),(1431,1564846),(1432,1261037034668236822),(1434,238048629997600),(1435,3539065),(1436,193520556818449),(1437,131957436235919),(1438,981897982155915292),(1439,591802740230241978953385951254),(1440,262463238002884740209226858500),(1443,1387155418031472669),(1445,4464580457792821968916),(1446,544971292731129881),(1447,544971292731154457),(1448,15168323635),(1449,1950105371587026969),(1450,999917878962176135),(1451,100616455241875),(1452,972895731106570390),(1454,1396149973036736537),(1455,136904768757975),(1457,1031444175664037972),(1461,1540287703248683030),(1462,1603338648727339085),(1463,7969961829224420925593),(1464,968374537145360519),(1465,1585320400316006429),(1467,544953148775776276),(1468,175926223028253),(1470,72846082459332233862955144),(1471,14899658933),(1474,2039913),(1475,116010624778388),(1476,16711983273),(1477,8301994206003068993669),(1478,1556575),(1479,131956697145449),(1480,1044962120431952038),(1481,131951059804241),(1482,2150158270771006118245676999983148),(1483,118761551454356),(1484,1040455772025602214),(1485,1914087023015903300),(1486,1013428127752831126),(1487,13577312602188096593959),(1488,123709488275652),(1489,999917878961823879),(1490,999917878961578119),(1492,1261043631469543432),(1494,1585320401457225760),(1495,13909313461469760364612),(1497,1121515609998917656),(1498,30830043577577798159613956),(1500,2150165702038314504837535380291612),(1501,262463237744553761983627837444),(1504,8781695141205171814550),(1506,1193490186344906756),(1507,13577312605488242499632),(1509,1008926177124515936),(1512,106113072857112),(1514,999917878961954963),(1515,7822122094977765023765),(1516,954848886466486293),(1517,1013428127618572441),(1518,8781695141206178611369),(1519,3468379745756368805908),(1521,105565197295772),(1522,119687567288493311217205314),(1523,15101075609),(1524,9150287705672744869909),(1525,959382182505652357),(1528,4464580488031875031093),(1529,132506655170726),(1530,1071984270166999175),(1532,968374537145335961),(1533,972865490711109768),(1535,7969952794534355206277),(1536,12101532543345400348740),(1537,124259244089522),(1538,1013428677374386321),(1542,7969961814378463568008),(1546,8191327264456335212694),(1547,544997683829129281),(1548,968378385771577497),(1551,11806353092076257017881),(1558,1328598175166021636),(1560,108211478923908868997890135),(1561,1878047778421514265),(1562,3837377684775390199876),(1563,1531279404348096532),(1564,12544240880419607060505),(1566,15089828501747556081668),(1567,1441214007528112173),(1569,12986944723789992796192),(1571,175934678769696),(1572,1477288986652958799),(1581,70126110063690804981186725),(1582,12545173132139743846429),(1583,119989023840511190087385094),(1587,13134550210374361849933),(1588,15237452008780970213426),(1589,123708011520157),(1593,15503966365),(1594,12282380454),(1595,13577312602188096741393),(1602,8560329705973257527431),(1603,1261055727976554521),(1605,125357278396444),(1606,132506655170758),(1608,1783483730917580844),(1610,15368847467),(1611,136904567357609),(1615,1657456062096015440),(1618,15503966383),(1619,15503966389),(1621,11806335077677747380245),(1623,981897982156111924),(1625,123151745286196),(1629,1035947774888738918),(1638,12953395360),(1639,123708011520153),(1640,886453928013460644046087569431),(1644,8264952076524132671509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721270 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e440fa895b0ec5 0x1d3c23b81470842 0x7d620884fe828f 0x84c0e285d5160d) (w 0x1ce20e2c1910252 0x13240ee81c5088a 0x17dc00b85110a1e 0x1a143308115022e)) (q (w 0x3a42b386910b76 0x7d40a387a70e9e 0x1eba0fac79d02d6 0x1384104c7bb0a2a) (w 0x7d60b581f509ca 0x325210ac0e51315 0x7741c8424f89ca 0x1a14330824f0992))) (q (q (w 0x97e288850f0ace 0x17440e280eb0b11 0x10c44981e30ec6 0x1c8440486f91526) (w 0x1a140e685bb0cc2 0x84c2b488030d22 0x1e9c3a7877d0a1e 0x1be20e2c4e1028e)) (q (w 0x9bc14f81dd0482 0x97c3d781c50e72 0x5ac3a7850f03ea 0xcb455841c58f3a) (w 0x198439088091526 0x143c27085690d0a 0xcb40ee8ab0839b 0x93c33084c70992)))) (q (q (q (w 0x7343d785670d0a 0x1e420e6c5110a1e 0x49405280bd10b2 0x159c0c886910b76) (w 0x1ce4410872083eb 0x73407481f50483 0x1d3c0a387a7038a 0x30b20a3c16b0f3a)) (q (w 0x30dc0f1805907aa 0x184c31584c913a2 0xcdc32b865d0cc2 0xed418a8c35143a) (w 0x154428187bb0f5e 0x144428782130ade 0x1e4439080bd0efa 0x1e9c1208b8513b2))) (q (q (w 0x1d3c0a387bd129a 0x15fa0a3c16b0f3a 0x108420b41c5965e 0x51c36a41cd87b6) (w 0x1be42728208828f 0x143c1c881dd0992 0x159c3de41f58a22 0x19840fa42099516)) (q (w 0x2a2c3de82090d0a 0x5ac0a3874f0226 0xc5451941478f3a 0x7d629589a082d7) (w 0xfb2104c23d083d 0x2f409242139122 0x93e3e685688483 0x1354269805103f1))))) (q (q (q (q (w 0xaac0b1814c83f3 0x1a4c1e6425f8136 0x1472136c36b06de 0x2c343a3428586d6) (w 0xaa643787188517 0x53420e800f0479 0x2aec52682ab04be 0x126c0db83cd035a)) (q (w 0xace1b5836f092e 0x1e6c16cc9911439 0xc5428a8799149a 0x1454159879909de) (w 0xdac1b781b7079a 0xace014849b092e 0x16c27780bd0fed 0x1abc36687990e62))) (q (q (w 0x126c0b18aba8623 0xc9c0148310864f 0x126c0c181bd058a 0x125c1e385150566) (w 0x2aec12f80e2837b 0x126c01486cd04bf 0x97c24d43118566 0x13bc18a88f0864f)) (q (w 0xc9c357879900b6 0xb040d988cb0622 0x60c28a83c7037a 0xa424b83a70936) (w 0x20cc64841bd8566 0x26543984235846a 0x15c074858b046a 0x4ac09289eb00b2)))) (q (q (q (w 0x1a4430185bb0b3a 0x13c455580b70516 0x1db43ce879f0dd2 0x97c014875b0d9a) (w 0x6f41e681bb0362 0x125c1b5836f0566 0x15d20dec49b0306 0x281453142358a96)) (q (w 0xc9c3d082350a3a 0xa424b836b06de 0x264c3a241bd837a 0x1d6428a89b11356) (w 0x6dc13683cd0dce 0xdac1b78b2d035a 0x8d60de84970936 0x3d402d89b11431))) (q (q (w 0x1b2c35687890a2a 0xdac1b7826d079a 0x1d6403a875a84bf 0x113415d816084db) (w 0x1d41ee83f50e62 0xc464d1887a8567 0xf1c159879309e2 0x8d412f81bb04da)) (q (w 0xc9c24d84970306 0x13c41a142b3837a 0x1e4c37380f5066b 0x11321a6c6cb0f12) (w 0xf741fa8b03098a 0x6c4159827b069a 0x125c11a825f078e 0xc9c0de849b0306)))))) (q (q (q (q (q (w 0x11341558160846b 0x1c5a0b0c3dd07ea 0x15b42a5892d0a06 0x8d40b08795092e) (w 0xd720b0c1bd0936 0x16ec309812914b6 0x1d620dec6910d1e 0x1ab40c682c30622)) (q (w 0x31cc53142358d96 0x8d61b782351086 0x13843c985150f19 0x14543c9425f89ca) (w 0x8d4159c9b109e2 0x94c03e8370846b 0x16c38c83250d5e 0x28741af879900aa))) (q (q (w 0x1a1c34787cf0c26 0x31cc3cd84e90ad2 0x12741fc83a7061e 0xaac0b1816502ce) (w 0x1084366844d114e 0xf9411a807507ba 0xb74154405582c2 0x14543cf84f10516)) (q (w 0x26c04b83f914e6 0x1ba40a681850016 0xaac16382ab0436 0x1cc41ee80b5089a) (w 0x1543c486e90d9a 0x25e0c18a2680fb 0x1b9c3c7825f1609 0x1d401e86cb0e5e)))) (q (q (q (w 0xc4203ec05500fa 0x1d4652878f04be 0x158403a889f012e 0x25e03e82c104da) (w 0xfe453984b90abd 0x53400580d30142 0x25c3c483dd089a 0x1f602a807d0576)) (q (w 0x56a04bc2b30621 0x16fc2f58283043e 0x1a4401b80590b3a 0x2d42b483430fee) (w 0xb04397899f0442 0x1da43c880970eb2 0x1b2c37381850566 0x1f455d8421028a))) (q (q (w 0x205202ac16100aa 0x10bc3ac8481199e 0x1cba03ec16100aa 0x72c5f8878f194e) (w 0x17d43ee810705a2 0xacc2b586910d0a 0x154214842f0f12 0x1d1203ec07d02c2)) (q (w 0x154217807d147e 0xa4398405582c2 0x12f40ed407d8e5e 0x1c5a04bc20d040a) (w 0x286014809b80ea 0x1ab20a2c4731419 0xa430f414d80b6 0x2204392416380ea))))) (q (q (q (q (w 0x59e440871682cb 0x5960b28571085a 0x1cbc38180750e79 0x59c03a8164843f) (w 0xb04034899e82cb 0x16c19987d280d3 0x1b64160803d0f72 0x3d43ff80751296)) (q (w 0x60c0dd86b90db2 0x59e4a5807502ca 0x154456742358e2e 0x1e54270834284a7) (w 0x87c3c7823504a6 0x12043c682c1007a 0x3d40d986e70306 0x8d60b386cb02ca))) (q (q (w 0x87a129c3990079 0x1e3c27282c1160a 0x14543ca879304a6 0x1b9c36584811712) (w 0x8d40b281b302ce 0x216a0b2c1670e2e 0x59438c8277022a 0x2acc07383f482cf)) (q (w 0x1c6410fc3db0842 0x5940b387170586 0x2f5c3fb41678582 0xb9a11ac1830366) (w 0x10845598a3d08ea 0x28a129c7a107b6 0xb9c23a81cd17aa 0x28e1ed84211566)))) (q (q (q (w 0x267c43780e90669 0x60c16186e905ee 0x1cc428a879f1102 0x94c05186cd0582) (w 0x59c0b281450582 0x3a41a140a39296 0x1cc417b899f10de 0x60c16186e90d9a)) (q (w 0x1a43cf84eb1102 0x1e644a587a102ce 0x1a616080a302ca 0x9dc08a82f70539) (w 0xb041618881043e 0x8d2034c16700d2 0x95c440814d1362 0x28e4a687950e5e))) (q (q (w 0x1e4c0a684f10fed 0x60c12b80a30a2a 0x2d44a687951102 0xb0416186e70e5e) (w 0x59c03487890d96 0x21bc4cf406982ca 0xc5450e40a385ee 0xd0c26e8206828b)) (q (w 0x16cc43182830392 0x9dc08d414d824a 0x1e845c4829b03b6 0x79c0748953029a) (w 0xbdc17c899f0146 0x60c05b82c10e62 0x1b3416188810dd2 0x28e034802912b6))))))) (q (q (q (q (q (q (w 0x1a408dc0290e31 0x2b2a034c95b0146 0x46c38b40a38a2a 0x1a65f38068829b) (w 0x59651d80290fe1 0x2c020b3caf91149 0x1a442ce82c3153e 0x28c03c41c98aca)) (q (w 0x1c5c54587250392 0xf9c38680690e1e 0x4c1838ba08147 0xf0c1df87f10022) (w 0x20c1bf83cc8393 0x70c23881c90e2e 0x6e40518bdb0936 0x582051c2c10852))) (q (q (w 0x333c05141c988e2 0x11d4445849e8147 0x76e0048118839b 0x134a10fc4e71801) (w 0xc1a11ac5330682 0x492129c117022a 0xe1a12bc1290032 0x260a12fc1e1067a)) (q (w 0xd401c88d70892 0xa2e156875c806b 0x146646805117e5 0x4a401c803b0995) (w 0x2be450742a98dfe 0x2eea155c8410ace 0x95c09482690072 0x16ec155828d0522)))) (q (q (q (w 0x159c34885f513ca 0xc2418584168557 0xb761648958855b 0xbde3a380290e89) (w 0x9b417cc0330eb5 0xcd61d9853e864f 0x1c5a19eca990f15 0x7435b434d8aa2)) (q (w 0x183c01c80ff043e 0x226448e87dd0cc2 0x65c57086470c96 0xa243b4891b08d2) (w 0x2ecc1da833309ce 0xd343c989a90f1e 0x15c4219878b023e 0x15f41d1882881ff))) (q (q (w 0x1d6416f82a10afe 0x3fe1a689a901fe 0x3fc2b8813105e9 0xccc49343678eb2) (w 0x65c23480e9070f 0xd343c989a90f1e 0xd9c07f81130f12 0x2cfc2bf40ff867a)) (q (w 0x1b9c45382e5164a 0xccc27184a5163a 0x1cba172c0ff0d96 0xb963c682e51336) (w 0xb7c2bf8b3f0af9 0x138c25282e50eb2 0x101a172c3330f1a 0xcf63ee894713c2))))) (q (q (q (q (w 0x3fc36580f505c9 0xd364d4878e85cb 0x20145b542e585ca 0x16cc2d888630fba) (w 0x1e2a1b3c0b5104e 0x32ba1c8c02900ea 0x1f21ccc47d08f6 0x19121d1c73100ea)) (q (w 0x110420043bf85a2 0xdec51c43c187ae 0xf9623b892e879b 0x106a206c19710f5) (w 0xf6c089892f156e 0xcc41ab443b884a 0x64c341438d871a 0x11260588c5e888b))) (q (q (w 0x5de2438177150d 0x2f1a0b1c1630f0d 0x13c401942f185e2 0x125e23b897488eb) (w 0x105a225c2c90895 0x229c59e449f884e 0xab421486550336 0x14f423b8a63194a)) (q (w 0x12e61b4836d06e2 0xdc425c81971795 0xbb225cc36906da 0x2aac348860305ba) (w 0xc2423b849f0f0e 0x1b2216ec4b90616 0x12e4176449f93b2 0x298c4aa8118897b)))) (q (q (q (w 0x115c2308b3d083e 0x19541da89cd091e 0x2f2c25c83090856 0xdc41b4836d05ba) (w 0x1804327830b0a7a 0x1e1a262c4bd0ae2 0x1a2426284c78ace 0x107a262c4bd0bfa)) (q (w 0xc2c18484cb838e 0x187c555849e899f 0x12f42fe8689098a 0x127e1b4836d06e2) (w 0xc2c18481130995 0x1316168849e897b 0x1914265c26f0abd 0x1316185830d098a))) (q (q (w 0x2d2a27fc9a3093d 0x135c3284511817a 0xc2418684dd09ca 0x2f41fb861e8a27) (w 0x1e1c2898b4b014a 0x4642af82970ae2 0xc3407484ff0822 0x47c25c830b060e)) (q (w 0x133a08cc4c50d02 0xdb416e8bcb0972 0xa5e08c837106d2 0x18644e1886f1261) (w 0xb4432282970d92 0xdc41b4836d0232 0x46624f82c90a7a 0x2a2c3c384bd077d)))))) (q (q (q (q (q (w 0xdb416e8bcb0972 0xa5e24f837106d2 0x46614b81190ca9 0x2cf214bc42107ed) (w 0x2f405b8681057e 0xa5e05282970c3e 0x21b216ecb890c31 0xdb408c89f9095a)) (q (w 0x28aa1dfc36906e2 0xdc41b683bf05ba 0xad430c42dd86d2 0x193c2438457167a) (w 0x118408c89f90d1e 0xdb423b8bcb076a 0x1e1c2b3837106d2 0x223459e43bf85ba))) (q (q (w 0x193c247818b07f6 0x11841838aab0d1e 0x2f2c1da82dd0f0e 0xdc41b4836d08ee) (w 0xefe1df861f084a 0xefc32a8461136d 0x11dc5e582dd0f0e 0xefe1b4836d06e2)) (q (w 0x10f4185830707f1 0x105c16e8125014a 0xc241df841f01d2 0x120434885bb0616) (w 0x1a021fbc191023e 0x268c14682630582 0xfdc53f81130c8a 0xdc41b6811913f2)))) (q (q (q (w 0xefc20f80e906d2 0x1a442fa830b0612 0x2cf4635861887ef 0x3a414b8b4b030a) (w 0x2f2c21484f10caa 0x4644fc830707ee 0x1e1c1b4837106da 0xefc20b841f05ba)) (q (w 0x1e1c2b3830b0612 0x2e2428e411985ba 0xa5e30c83690a7a 0x136c26981ef0a19) (w 0xefe21783fa85bb 0x46451d829702c5 0x58e1b8836d06d2 0x280a14bc47116a9))) (q (q (w 0x101c2ab846111b2 0x3d43f187dd15da 0xf1e1e38c0487ef 0x9f413f80c503a1) (w 0x36c31e41d184ca 0x43c429427d819a 0x42c087863c893f 0x10bc18a87888973)) (q (w 0x184032863c897b 0x2d1c0618884898b 0x1622267c82510c6 0x22ac3b944ff8152) (w 0x964516450d885a 0xd040fa451381da 0xc601887d083eb 0x149e23383a91239))))) (q (q (q (q (w 0x15c0f088690251 0x150640e865c8a67 0x4a22a4c05713fd 0x29822a5c057007e) (w 0x62c543454d9202 0x15c07b8a188ab3 0x169616487fa8b37 0x2ab22ebc4a909ad)) (q (w 0x11c407145e58756 0xefe06c83be8c0b 0x50c1fa802b1375 0xae0d683bf1586) (w 0x1fa31bc4eb0ad5 0x206c3934245848a 0x138c56e80e901f6 0xf439b8943094a))) (q (q (w 0x15c421880c70d82 0x15fc2be84610a3e 0x31e39a89d90e62 0x1c9c39483f71541) (w 0x2cbc43882db0486 0x10c4360803d1286 0x31e06389d90e62 0xfde59586470e11)) (q (w 0x31e13580c70ae1 0x190e063894d00f9 0x1184328c81f05d9 0xed45978219130a) (w 0x69416485050e76 0x1b0432187330e52 0x19a6063807d1516 0xd242af82610241)))) (q (q (q (w 0x3cc207840b17ba 0x9ac10c8243130a 0x1ccc39481a50592 0x2a2c36087270c86) (w 0x19a42b680c700fa 0xb6c3868871165e 0xed424689ce8adb 0x1b0439d8457030a)) (q (w 0xba45458ad30202 0x118413587350e5e 0x15b42bf89590e66 0x2bc2321c0c700fa) (w 0xed4334c48f106e 0x14c4150873b0e4e 0x19e63948197047e 0x19244e681450b0d))) (q (q (w 0x273c31488250cb6 0x19e445386dd08ae 0x15bc360841109ba 0x9ac39a8a8b0ae2) (w 0x15fc230857d0e5e 0x256439986430e52 0x1f6063807d0ada 0x137c1da85410289)) (q (w 0x9ae1a984b4818f 0x1f1a1a9c00901cd 0xd6a25ac3b9031a 0xd145724541866e) (w 0x161e03e873c8adb 0x8f2321c70b0921 0x91211eca8506b2 0x15c2c54245874a)))))))) (q (q (q (q (q (q (q (w 0x109420b435980b2 0x68454343a587b6 0x323402883468cf3 0x1a2e0cb87288d03) (w 0x19e234fcbc500b9 0x32453b4679876a 0x1a8e23b8a628193 0x15ea352c2d110f5)) (q (w 0x7d2297c52f08fa 0x20ac3fa41f589e6 0x1036168840c8d53 0x7162bd85310389) (w 0xe8c0e285190731 0x105a0e2c07d0e7a 0x158a098c41f0262 0x6943554399975e))) (q (q (w 0xd7c01d833e882f 0xe8c2c346b786ae 0x106e1a2841a8747 0x161e13b8115053d) (w 0x28a21a9c00f06a5 0xe3c42846bd864a 0x2cbc121857a871f 0xea454046c18afe)) (q (w 0x1b961e68a068dbb 0xd6430d46f9865a 0x167462e4703814e 0x1c1632488250ca6) (w 0x2eea383ca6507e9 0xaa62528a110552 0x187a27fc0b909fd 0x1c2604a8027008a)))) (q (q (q (w 0x1c2e087810b0c3d 0x211a393c2a712f1 0x1ca648c80b90036 0x1cae36680b50dd1) (w 0x130c157472f8e62 0x10042a98cd0855f 0x1cc633087dd080e 0x1cd61a3839f14a9)) (q (w 0x1cde07580f11681 0x1ce607580f10b15 0x85e16982cd042d 0x157c153809f0f95) (w 0x86a04fc26f0952 0x86a153c09f03e6 0x27c15384d50b86 0x262a04fc26f0952))) (q (q (w 0x2582017c1d9005e 0x9bc25482a783ee 0x1dac3a186188ed7 0x9bc254802f013e) (w 0xf7428b8010805f 0x12a413783470abe 0xc1a1a3c52b005e 0x1862295c4c1122a)) (q (w 0x7dc29581d9146a 0x12a404f834709ae 0x7642954347805e 0x135426981f70612) (w 0x7de017809f0952 0x7640b1c1630c45 0x9bc25482a70a56 0x7dc1a3802f013e))))) (q (q (q (q (w 0x7de1a28c84805f 0x135c0f9c1f3113d 0x163400642a78952 0xc240ec84c10646) (w 0x12a40fb809f04de 0xbe01782a70682 0xbc27984f70e45 0x76628d800c813f)) (q (w 0x16340ec85870231 0xbc268826f0952 0x27e04f8341068a 0x46601784f70e2d) (w 0x1c92153c0330e31 0x137415384f709ea 0x46404f802f09ee 0x13dc27a80ae813f))) (q (q (w 0x13dc38c809f005e 0x12a404f8c03005e 0x12a4601409f84de 0x1d438c40af84de) (w 0x2bc01784f70233 0xbc27b84f50e4a 0x136c29b889e815f 0x45c0b181d903e6)) (q (w 0x13cc13784a90b1a 0x1b3204fc09f005e 0x5320f9c6cb0052 0x2bc01784f7013e) (w 0x27c08a814c813f 0x2654057802f09ee 0x27e0c986b0805f 0x1c92057c8711491)))) (q (q (q (w 0xa43d042a79596 0xc541cc43238f2a 0x1b1c00288088683 0xa34047828e800b) (w 0xa3e0f184cc811f 0x12e21a3c4a31269 0x11cc0b044b98226 0xa5e1f0829682c3)) (q (w 0x2a721f0c4290979 0xcbc29344bd89de 0x13061808998865f 0xfda1bcc3791771) (w 0x16c25a43f788d2 0x3de07b8532896b 0x92a035c18700d5 0x6842f141878602))) (q (q (w 0xaa627082a88497 0x234042823700fd 0x216006816280ff 0xc241858b6f0c89) (w 0x8de014878c811b 0xebc62143018f32 0x3c08a820889a3 0x1d64014875a801f)) (q (w 0xa403a878e8413 0x13d661985b289b7 0x8c611582310999 0x1502293c2631275) (w 0xe3430d889b06b2 0x203a1c6c3d307aa 0x19843f0452b84c6 0x14ce34886850bea)))))) (q (q (q (q (q (w 0x2f7a1a1c19d0685 0x2f9457d4537817a 0x4341f1898e8a83 0x138416c45e38852) (w 0x2a542cf868485b3 0xddc1ae459f8666 0x19ac33685a906b2 0x245c14643778a4a)) (q (w 0x24da2d4c7e30fba 0x238230cc469105a 0x20d2311c3a90662 0x2ad2335c46307ae) (w 0x118452646c781ea 0x4a407883ea8e87 0xd9430d83590256 0xea424743eb93d6))) (q (q (w 0x134436e83ea8ed7 0x11dc36043eb93be 0x1de60d38a8e8eeb 0x13323bec4610d81) (w 0x8c442082230452 0x8c62b586850cc2 0xfaa203c0f5080d 0x333434543eb8322)) (q (w 0x71439d8aa30306 0x1f439e87330e1a 0x63450c407d8efa 0x64c43f418d80b6) (w 0xdbc531419385a2 0x1f43ba83a2838b 0xe8e666871880fb 0x323402887571449)))) (q (q (q (w 0x12a427981f880a3 0xb0403e41f98a52 0x59e0b38568899b 0x1cbc06180830f11) (w 0x1e62041c6e904f6 0x15a428a84f389de 0x2c04431868b8d0e 0x1a43a382c30106)) (q (w 0x13ae27587988107 0x133202ac47300a9 0x11e451d40838106 0x1d411b470d88e6) (w 0x1cce41c87d8846f 0x273239dc1a50b31 0x21a39ec1a51172 0x11f44f6475780de))) (q (q (w 0x1f1e28b89f88eff 0x106a16bc2d70cf9 0xa43c9467d8222 0x1f36014879e8f93) (w 0x58a3e8c47b0389 0x7ea068c0e101a2 0x1d43e441fb8476 0x38e23d80e28f93)) (q (w 0x2af23e9c7c90f3d 0x4540b147e188c2 0xa437347eb822e 0x11415047f58dd2) (w 0xa43c74047808e 0xcc3c547fd8f36 0x136c3cd48038f2e 0x20161c8879689b7))))) (q (q (q (q (w 0x106a404c2370f31 0xe0220dc3450a9a 0x109c38d454d8bb2 0x204e21381c89023) (w 0x307a40bc42d0e35 0x7ac5c8481f9212 0xf0e1e184a09043 0x532414c9c30e1d)) (q (w 0x20b64e1882b929a 0x20b4099894d0e31 0x1c8a416c9c315b6 0x240c36d482f9386) (w 0x1c5c18a83b512aa 0x1afa41ac71d13b2 0x270c56d88351516 0x1cba414c82f1052))) (q (q (w 0x1c62397c75b0586 0x2b6c414814d0266 0x270c416871b1386 0xb9617287889053) (w 0xfaa414c9511051 0x3cc588482d8c9e 0xf2417c9d70b66 0x944103483584f6)) (q (w 0x108c1f9483783d6 0xafc03e483987b6 0x20f607d8826857f 0x20fe1da8b1914a1) (w 0x210e08382d10241 0x42608480810989 0xf5400c803b0d3d 0x20c4471889d10e6)))) (q (q (q (w 0x103c41088a68d3f 0x13f627e85750d82 0xbaa0edc00b03b5 0x10c40a648218446) (w 0x216618a871690a7 0x21762478441140d 0x270c2b8842b10a5 0x2e1a429c9c30d7e)) (q (w 0xc64fa80e50062 0x21600980110109 0x2ea21e1c1b10785 0x20442b8486181e6) (w 0x270c38c48119386 0x26a4408802910d3 0x20464e18571102e 0x17ec2d98a6b04cd))) (q (q (w 0x205e0cd828900ee 0x1f92162c2c500f9 0x13e442988290a52 0x1dc125872289f3) (w 0x180439087110512 0x92e2dd86530b72 0x4a412586f709f1 0x130c3f1800306b2)) (q (w 0x204447c828900ee 0x1334414885301f6 0xe2e982c50db6 0x20f409480a706b1) (w 0x1dc30d80030b62 0x3ec40888f90512 0x1334388882910a6 0xe16286db0e42))))))) (q (q (q (q (q (q (w 0x92e231845115d5 0xc0c047877d0ff1 0x20f409480a700ae 0x191c2fa85bb0fba) (w 0x92c0018b730ca6 0x3ec38886db065e 0x20a414480770986 0x214c26682c511f2)) (q (w 0x122a001c7191022 0x273c41286490e86 0x133447c85150e3a 0xb1436d845710a6) (w 0xc21187171022 0x9ac38e408f8ae2 0x19dc0958ae707e2 0x192432685bb104a))) (q (q (w 0x1c8c1da88bf0ca6 0x115c26688f9011e 0xb1436d80b71022 0xc211871710a6) (w 0x311a001c9c30ae2 0x8b4178408f8c06 0xa94434422d8446 0x214c08f800304f6)) (q (w 0x1b0428d870c84d7 0xbc6566889a854b 0x9ac21389c30e35 0xc0c05e882e8607) (w 0x13e642988290006 0x18ac0a584fd0dc1 0x1ad43ec87110bd2 0x9ac414831509f2)))) (q (q (q (w 0x52e181800310a6 0x1d7c3ec80f30735 0xc0c0a580bd0d6a 0x2b6c42988290006) (w 0x15c413584231352 0x52e03b83ea8007 0x7ac1288c5b106d 0x70c239808484d7)) (q (w 0x1c420e1c3c30936 0x11ec0454303831e 0xc23981c48737 0xf0e4a5882a838b) (w 0x1c6419988950fad 0x1c5c21886bf0846 0xc38f83c30e36 0xed4234884e89f3))) (q (q (w 0x10c435f84230e32 0x1c8c1e1871b0e2e 0xa427c864b15a6 0x13f628d808a89f3) (w 0x1f442b78509026e 0x13e438c8ad30006 0x174e18f883889f3 0x15ea27cc4f90ae1)) (q (w 0x1bde23e87db0742 0x2b4c23d831f0edd 0xf6c37b86c107e6 0x13e439280750e32) (w 0xf3c4fd87fa8e87 0x20942bf88b50592 0x1a4434384610bea 0x1f40c585670d52))))) (q (q (q (q (w 0x1c5c01487190582 0xf3e27c87250e86 0x1aa627c85670e49 0x11843b7c45714d9) (w 0x1f4652184f90e4a 0x13e4392809b0e31 0x2cc426647db8fa2 0x1f6c21286bf01e6)) (q (w 0x1c5c35486910b76 0xe5a1e7c3cf0fa2 0xf3c56443978662 0xa9c09a8ac0879f) (w 0x1aa63ff870e826b 0x1c8a3e8c18305e9 0x1aa43e88aa315a6 0x216a354c4f90e4a))) (q (q (w 0xf3c35447d184ee 0xf3c4ac871a879f 0x1f6e05087188d53 0x1aa627c87250d52) (w 0x1c640838acb164d 0x13e4392846108ee 0x1c6c24e83cf0e36 0x1c3c164853d079e)) (q (w 0x1c3a24ec6a905be 0x1c940c28b0d141a 0x11dc16186db09f2 0xd8c354c3cf0e36) (w 0x126c2148acb0d7e 0x1c94014871908ee 0x14f41e7871b09f2 0x91c17d47e58586)))) (q (q (q (w 0xe9c2c0851f0a86 0x14f4565849d0926 0x1c94555868d0cee 0x124e1e7871b09f2) (w 0x72c4f1859b0ae5 0x1c3c0c282570522 0x124c16482df01ea 0x17d42dd87dd0cee)) (q (w 0x2aac34886850d1a 0x205438c86bf1596 0x13e439287130842 0x1b6c29e83cf0e36) (w 0x1c5c24e83a70586 0x1f9438b87430fca 0x1c6415386a88397 0x14f427c802906c6))) (q (q (w 0x72c0dc86bf0586 0x1c5a148c3cf0e36 0x632249c2910e86 0x1c64565818d81ea) (w 0xa4438b84930842 0x6e40dd86bf0d42 0x13e4392853d0396 0x1420e5c3cf0e36)) (q (w 0x4d45f981f90476 0x462028cac100f2 0x1c941e7871b0842 0xf1c38d411989f2) (w 0x4d60e58723079e 0xef404584730935 0x6320fcc8e70942 0x4d4350871900a2)))))) (q (q (q (q (q (w 0x4640fc81b90d7e 0xf3c38d81cb0e46 0x290a028c4f90e4a 0x1c6c028811988ee) (w 0x46438c4051879e 0x1c6c02887170052 0x12bc4774051879e 0x1a442ce85550aa6)) (q (w 0x4d605e8687104a 0x63656081f500f1 0x1b040e5c5190735 0x2a8c39181f58a5e) (w 0xcb43eb8719034a 0x1c442b586850fba 0x26a11dc77d00a2 0xc392409b8066))) (q (q (w 0xccc39842918e3e 0xf1e46983f48737 0x2b0403c84a90836 0xf3e21283db09ba) (w 0xf1e21283db078d 0x106e2d9864907d5 0x1f2239c4670ed5 0x11ec11e40d781ae)) (q (w 0x9cc03e423d86de 0x20cc4fb827e84e7 0x124e17682f3044a 0xf224ec5a90bf1) (w 0xff44028ccf0582 0x1ab42348b38895f 0xb0401e8ccd036a 0x12bc347864f00ea)))) (q (q (q (w 0xf601985630136 0x26e0cd80b51065 0x1f2160c8f91695 0x1f2c03e4287850e) (w 0x37e06f807c895f 0x1f2073c27b01cd 0x34c03e40cd819a 0x36e06d807c81a7)) (q (w 0x1f2072c0e500f9 0x9bc03e41d383a6 0xb1e13d82c684df 0x1f2138c27100f9) (w 0x75403e42bb8576 0xae615c807c83ab 0xac22a1c8a100f9 0x12ac03e42b184f6))) (q (q (w 0x160644f807c8957 0x1f2354c99b00f9 0x18cc03e4743932a 0x1dae4c0807c8c67) (w 0x1f23e5c9af00f9 0x29bc03e47e59016 0xdce1b9807c8ff3 0x1f2241c48300f9)) (q (w 0x2fac03e40818102 0x202e13d8be28fff 0x1f2408c27b19b1 0x10403e48159392) (w 0x20a65bf807c8083 0x269204cc27b0131 0x9ec285482b84f6 0xb9e13d82e68a17))))) (q (q (q (q (w 0x1f7a04bc27b012d 0x25fc03e47df84f6 0x127e24f807c905f 0xd4a265c4cb00f9) (w 0x85403e435384f6 0xbe017807c842b 0x1f241bca2f00f9 0x9ec3974839970e)) (q (w 0x9f613e807c8e5f 0x1f2084c10900f9 0x9ec13540318062 0xc74442828080fb) (w 0xfbc2ab88ee84d7 0x4e200ec01d0036 0xd343ca427b8972 0xb0c45187f48503))) (q (q (w 0x159c348859d099a 0xc7603482f70f12 0x1ba407981510331 0x1d1c0dd81b30d5e) (w 0x20e3cf808300d2 0x6663cf85470639 0x20e0cc80830d99 0x666161872b04fd)) (q (w 0x179a0d9c2e90e5d 0xc5425281991736 0x6662738263023e 0x6640ddc2a50f31) (w 0xc3cd8ad30f3e 0x1e5a0ccc94b0f12 0xa43cd42a580d2 0x9c42af434d8502)))) (q (q (q (w 0xae217802a8aaf 0xa022f3c08d0ca9 0x1e3c3c4803d0566 0x11ec2bd403d8502) (w 0x1d7c3e387648567 0xc3b384ef09e2 0x1cbe569879e8af7 0x84e43188250425)) (q (w 0x5b60b6816f0519 0x1d6a0b7c2630241 0xedc357428d899a 0x1f1e0c181b50922) (w 0x1e8241eca990f41 0x140c291484f8aa2 0x213c3d0856f0d82 0xcdc178483d907a))) (q (q (w 0xc5447188c90c46 0xdac1e4807e85e3 0x35403787f306de 0x1be0d4800b0012) (w 0x51203fc2c30dd1 0x1c621b5c6290cb6 0x65c090436f907a 0x4e421780e90f2e)) (q (w 0x131416882610286 0x7540408747050e 0x1c6414680df0906 0x20e419287fe8793) (w 0x13a443d432583aa 0xb4431e85770f36 0x2043a38325098a 0xa3406f848303aa))))))))) (q (q (q (q (q (q (q (q (w 0x1c641e4818306de 0x4e406b86e8851b 0xdba06bc1830312 0x20426280d70b32) (w 0xb442578746864b 0x83c26e887b0592 0xdbc06b8325048e 0x35e04084c503aa)) (q (w 0x47613e85430239 0x1374168887d05d5 0x8141058747048e 0x35c08e804d021e) (w 0xdbc0ea8081098a 0x42438c404d8e32 0xe8a040c56309ba 0x35e026875b036a))) (q (q (w 0x67c24883bb0e5d 0x193c3cb86e908ae 0xc743c482bf0d1e 0x35c357836f051a) (w 0xdbc040804d0eb6 0x20644d8c38809b 0x35e3cf8ad30eb5 0x42607a80f30e8d)) (q (w 0x4761ef83dd0d31 0x1f7433088f70801 0x67e23385210672 0x218c0ad801f0505) (w 0x145c045401f8b7a 0x1a6a045c079031a 0x10840fc8497025a 0xf1c5d28abe82b7)))) (q (q (q (w 0x1c3a0c6c4770842 0x1a84388819307ca 0x1c8c0c681b70372 0x44c302415b82b6) (w 0x56c56583cf0116 0x254156415b8842 0xa5c2388b0307ea 0xf6c565808b0c0a)) (q (w 0xc0c46740958842 0x16ec0528051092e 0x1afc04a856b0d22 0x10841ed83f502b6) (w 0xec2c940958fb6 0x1c640458aca82b7 0x128c5b6408b8142 0xa5435e855f0e3a))) (q (q (w 0xb24155870f0fd6 0x14fc126851f0b06 0xc3c1c58a070a8a 0x3a45a580a507f2) (w 0x107c3e786130cee 0x1a1c347868d0882 0x2aac49e823b08c2 0x2b2c0d28aa3076a)) (q (w 0xb0c0fa87110e46 0xf6c1f387130e42 0x1afc0aa80950e36 0x636050871915fa) (w 0x29450f8c4907f1 0x3a402c8057104e 0x16ec3098a41037a 0x1a3c22c845108c2))))) (q (q (q (q (w 0x24f4551823b0d22 0x1c8c56583b51556 0xf6c389872103ea 0x1b6c0ce80a10e32) (w 0x1c4404a871b031a 0x24bc38741f980a2 0x11ac23084650dc6 0x2dcc0fa87231546)) (q (w 0x1a4434786030c9e 0x1c6438987210ad6 0x6840fc86bf0142 0x63436d80950e36) (w 0x2b2c349808a812b 0x1c640fc86bf084a 0x144388408b8142 0x174a045c08b012a))) (q (q (w 0x8f446085090dee 0x108c1ed800303ea 0x5ba04ac08b0e4a 0x1432050c2d1020e) (w 0xe1c097871b014a 0x118427c830301ea 0x1c7c199853d0d82 0x1c6404587250006)) (q (w 0x22c39285ab012a 0x22c28a87228117 0x22e04a87190266 0x53423e847b09f9) (w 0x8c204ac08b0d82 0x2f40d1414d869e 0x6362148aa482df 0x4561f18115083d)))) (q (q (q (w 0xfe452803f0ff5 0x1a4434785bb1059 0x2ae04580aa8347 0x2574355822507a1) (w 0xed42f241f5834a 0xe2c3bc805c83f3 0x11242c4861b0b46 0x314135423b8162)) (q (w 0xd5c01d823a84d7 0xed44f489d108aa 0x1c6c23b8c728477 0x1c4c39081350476) (w 0x1c44347864f0c26 0x51438f834100a2 0x12c42a98c370042 0x1f3c42c84b7104a))) (q (q (w 0x22c38b856b0d0e 0xb1404a871d09da 0xc2848b5e8043 0x8439280950a7a) (w 0x1afc4eb841a8477 0x8ec38d85750856 0x1c940018509058a 0x1c4c390853d0042)) (q (w 0x25438e808b0e2e 0x201c0e589848043 0x84391852f057a 0x138c148402180a2) (w 0x14604a871d00f2 0x12f203cc33f0979 0x46a0e5c35f0712 0x8604587170042)))))) (q (q (q (q (q (w 0x46e22b81a111d1 0x22c38b8a8b06c5 0x8ee05587190042 0x115c11d836b15cd) (w 0x1c5c02883c30e36 0x1c7c01086db0116 0x8ee04a871d0006 0x2ae05587750e31)) (q (w 0x1c7442c80510731 0x8ec3928457012a 0x8436d808b0e2e 0x19e2010c0ab0e36) (w 0x215c424405188ae 0xa418e408b8ad2 0x1dea055c3e7012b 0x1ad439584db09ca))) (q (q (w 0xba406b82c3099a 0x94612880208477 0x2d439580750de9 0xa3656a87a084fb) (w 0x82148c8a30d75 0x2e240104297992e 0xa44a681988557 0xafe28c8b8e857b)) (q (w 0xbae55d82b10b19 0xbac181c51b0109 0xa245c78ac50952 0x1f44cf42eb8a72) (w 0x145426e802100fb 0xbae175814905d6 0x13a417580ab0079 0x202428a879e85d7)))) (q (q (q (w 0xafc525432580ea 0x2e8421081c905ce 0x13c417583250146 0x32ea15fc53909de) (w 0x1ee2175c6c90006 0x138c175881300fa 0x137428c8539057e 0xbae5af87b280fb)) (q (w 0x1374175807d0041 0x22ba03ec515057e 0x1f415f87bf09ce 0xaf43c9407d929a) (w 0x252c18081f309da 0xafc26e886b02ba 0x2e2448f415d80fa 0x49a0aec15d0006))) (q (q (w 0x1ee441a81b9085e 0x1efc15387a109ce 0x137429c815d0646 0x20d2093c2bf00fa) (w 0x138c34987b9085e 0xc8c3d087b30d92 0x49c28a8519170a 0x1f629c82bf00fa)) (q (w 0x1bd413e818510c9 0x2c2a093c3230586 0x267c16d851912ca 0x1fc20aec0210aa2) (w 0x5ac3d7427d80aa 0x15a45a9869082d7 0xa42153c15d00fa 0x1a442ce82a70586))))) (q (q (q (q (w 0x9f40ae807d0ad2 0x2f9c0ae85390a32 0xb9c28c832884fb 0x20c1ed84210392) (w 0x57413e80750a8e 0x1dea041c5390a7a 0xf6c21083f5014a 0x57603a823b00fa)) (q (w 0x49a11dc94b0f41 0x8ec13186d901f6 0x26f2093c94b02ba 0xf6c21081c905ce) (w 0x20e0418539024e 0xa405581990f41 0x2ae041811903e6 0x1fd4643833d0b61))) (q (q (w 0x7cc07d807d0586 0x2ac3c4803d0666 0x13345f381190106 0x9b44d587f4807b) (w 0xb1401e80751362 0x1544191407d8052 0x2ae0af81f28107 0x49e3c9894b0f7d)) (q (w 0x25946528a7d0f71 0x16043ee87e30a32 0x20c01481271296 0xa40938af10bf2) (w 0x49e4a587f48107 0x1184652415d8dea 0xcec12b87b9030e 0x17f43f187dd0b6a)))) (q (q (q (w 0x2bc43de80fb0bf2 0x1ef43d988170f9e 0x57e0cd80fb1296 0xccc168849d15e1) (w 0x20c2c0815f0502 0x57405580fb0052 0x1d9a041c2c500fa 0x20c3ac80ab9296)) (q (w 0x1f601e802900fa 0x1e6c25284e30961 0xe32041c3150006 0x273c61b805908b6) (w 0x1984309862b0256 0x197c32b865d0b76 0x2dc18a84a509c6 0x1e6c3c4808302bf))) (q (q (w 0xa2403b80031296 0xf43ad819b0f3a 0x66607682588107 0x1e840e4c4ef1355) (w 0x1e6437486cd0106 0xb1401e807d0eb6 0x1ba40e4883c80fb 0x1f4162875b0f32)) (q (w 0x1a6c3b94083807a 0x29f4140842f01be 0x1f0c2fc87e30fba 0x1f6041802900fa) (w 0x1f603e81c91011 0x5763fa807502b9 0x1f43ac826d0155 0xb14041802902ba))))))) (q (q (q (q (q (q (w 0x2ac104407d807a 0x2ae52287728107 0x1a4c28c89b90d91 0x22dc36c40ab8156) (w 0x8ec4a580ab085e 0x2ae01e808300fa 0x20f43c487e90d99 0xccc3be88c282bb)) (q (w 0xc8c001834d02ba 0x1f401e80830156 0xf447583268107 0x13bc2b486910bea) (w 0x576052827e8157 0xc541f0878907f6 0x2ac36682d9061e 0x98c2b486910b3a))) (q (q (w 0x20c40484ef00fa 0xe402184bc8157 0x2ed416788208073 0x24ac14480770072) (w 0x17d4301826b0162 0x1a3c3098687104a 0xc9c2b486910b3a 0x28ea021c03d09de)) (q (w 0xf7426d838311f6 0x1e2421783fb07ea 0x9fc36680a50086 0x98c2b486910b3a) (w 0x20c40484ef00fa 0xc9c1318a710156 0x15a434885f5007a 0x1f4041880909de)))) (q (q (q (w 0xc9c34885f50e5a 0x20c40484ef0ad2 0x10e01e807d04c6 0x29f426d407d8042) (w 0x13c428a87c88107 0x15447d8b628157 0x1f74041802900ea 0x15ac34885f50d0a)) (q (w 0xa4136807d0156 0x6240504083807a 0x2ae40589308143 0x820e4c5d505a9) (w 0x1d40f9423b8906 0x1544010425987fa 0xa46280802084fb 0x29320f7c1ef0041))) (q (q (w 0x138c0a242a788ee 0xd5c00c815a828b 0x115c35d415b86be 0x60c0d78491057b) (w 0xafe20982a2835f 0x1d12167c2c50fe9 0x1fbc14042d5921e 0x1bca173c4c30006)) (q (w 0x82175c79308ae 0xa4357430180ce 0x1a43a343258d5a 0xa1423f4329807a) (w 0x8413e83291712 0x58c02380968673 0x206c2e18953013a 0xce43ad82d10e8e))))) (q (q (q (q (w 0x15f42bf8239047e 0xc1648931101a 0x8413e856106de 0xc5407484b4812f) (w 0x2243c4881b0d5e 0x1f424a894b0e8e 0xa14496838508fe 0x1b342b88b890f32)) (q (w 0x139c010856106de 0x15fc406879f0f36 0x24c42be82391676 0x482044c27d0006) (w 0x1b34084818f012e 0x1d1c131856106de 0x1f9a04ec08910e2 0x1b3437d874701e6))) (q (q (w 0x6cc6668183012e 0x1d6c2b0836f0042 0xce45314097813a 0xc04e875b012e) (w 0x118446e409784fa 0x148c4c2409d8a3e 0x2242c0821905c2 0x1aa45c487470086)) (q (w 0x10e010827d012e 0x31da044c0bd10c9 0x19c13d40978772 0x14642e28a3a8243) (w 0x8202ac3e700aa 0x1a2c1b741b389f6 0x1d1c02a836e84f7 0x1ba202ac51500fa)))) (q (q (q (w 0x9ec2678285900e 0x1e2418a807d0e8e 0x1aa428a879900aa 0x15628a807d0e8e) (w 0x82024c04915a1 0x83c01041d383a6 0x1860308020841f 0x8213dc5030041)) (q (w 0x75401041f183e2 0x334139828683ab 0x4340888786819b 0xcee54485828673) (w 0x82102c2050041 0x62c24841eb83d6 0xd36234878a867f 0x12321b1c4e50065))) (q (q (w 0x364015436b88c2 0x11ec1c180108057 0x444568839f07e6 0x82e1058020870b) (w 0xfcc53984bb097e 0x29321c2c3851746 0x20143d5438988fa 0x15f442589448717)) (q (w 0xe6628c8bca871b 0xbb404d82250bd5 0x1a4401b86030b3a 0x159c50b8b770b32) (w 0x13c43dc409b816a 0x79c15c422589ce 0x1aec438826f0536 0x2df215cc1890042)))))) (q (q (q (q (q (w 0x19bc1b6825d0096 0x1f2a033c06702c6 0x42c03380db81b6 0x9bc43887430536) (w 0x19e15c849f032e 0x36c222810b0e85 0x8415c8067093e 0x63c3674067831e)) (q (w 0x235436740db832e 0x65c33742b9880a 0x27e0cb809e8777 0xf0e1378b710041) (w 0x1b620f6c1ed0041 0x1fd21e3c6f50336 0x1d421e4c6e900ea 0x1d417b43cf9546))) (q (q (w 0x11f404243dd8e8e 0x192c24743df88f6 0x177c42889dd08d6 0x15ac3558689049a) (w 0xb4c03b8455089e 0x1d1433f874f059a 0x25643a481970ea2 0xf8616882c907ba)) (q (w 0xb3432789df10a1 0x21ec34783ad0766 0x9240cb856b150e 0x68c2b143b3849a) (w 0x1d3c0a543e589e2 0x1a3c32786910b76 0x1d143a984f10ac6 0x7041e881d08297)))) (q (q (q (w 0xe4c4cb88510b9e 0x11544e883570076 0x93429f8229089e 0x1912200c3b50a8a) (w 0x82202c069007a 0x2b4c0b144138a0a 0x1a1c54584c68837 0x98c052827f10c6)) (q (w 0xc1c212808d1282 0x1b2413c8020811b 0x58c046863d00ea 0x2361b4837106da) (w 0x20bc31e80750f0d 0xc2c183808d0956 0x9e62a88162811b 0x1b2413c85150265))) (q (q (w 0xda41b6837100ea 0xc24520413382c6 0x12940208cba84f3 0x186c4ed84b10c8a) (w 0x123c22883a906a2 0x2dcc13c84610916 0x3a402c87cf0c9e 0xb043fb86870d1e)) (q (w 0x145430e84ef0ad6 0xdb417e85f70042 0x1e1c0d2836906e2 0x58c046865513b2) (w 0x106c3108ba10cde 0x18f41838837002a 0x2941fc40418266 0xc1c185804104f3))))) (q (q (q (q (w 0xb0628a81628083 0x1fdc5a5803703e9 0x13bc2b586910b3a 0xbf42fb82c10c3a) (w 0x19bc4ec8787034a 0x1884099863d1742 0x195402082790836 0x106183830b011a)) (q (w 0x1a3a046c1911619 0x16ec2fb82fd105a 0x10430f856b0d22 0x13bc28a861c8267) (w 0x4ce09981f582c6 0x60c09887e10029 0xc2c1848ccd056a 0xdc402081650c3e))) (q (q (w 0x21ea098c36d06d2 0x134453485e102ae 0x27a4347864f0c26 0x121418a8687104a) (w 0x15ac348859d04c6 0x6a40908645056b 0x2c40ad83b70d06 0xd942ca83ef014a)) (q (w 0x541dd86dd09a2 0x133c309864f13d2 0x1a1c34788250f9e 0x8409886210ad6) (w 0x17dc160861d062a 0x10430f802905fa 0x4cc53f848103ea 0x4861b6836906e2)))) (q (q (q (w 0x2d2c0cd88a70029 0x14c42148655017a 0x2e740a782ad01d2 0x594185830908ee) (w 0x187c1b6836906e2 0x18840b181f50082 0x486090866f080a 0x69418a84f50481)) (q (w 0x48413e86c88263 0xdb41b4837102c6 0x4ce13e81628243 0x4cc3c3840d0cdd) (w 0xb0623b870c855b 0x49a170c2e114cd 0xf8c0074127929a 0xb7600182dc801f))) (q (q (w 0x70a17ec4ef0681 0x2fc00f41b18362 0x2fe10881d0803f 0x8b2002c4e10009) (w 0x13bc0e541c38456 0x7460d2881e8397 0x8200ec0bb0039 0x13dc01040bb84b6)) (q (w 0x8ae12e80208423 0x82116c2550041 0x19401042018402 0x18e031802080cb) (w 0x8202fc05f0041 0x79c01041ff83fe 0x7a60f4802083cf 0x820ebc1d70041)))))))) (q (q (q (q (q (q (q (w 0x7f401042038406 0x81e103802083fb 0xdda010c20d0041 0x1f0c00a420d8a1e) (w 0x1a443018121058a 0x59421485e70ace 0x1041b4836d06e2 0x4842668621023e)) (q (w 0x188200ac1330f0e 0x7d409084cd055a 0x5600a81330f0e 0xc3400a84cb0c89) (w 0x188200ac30b0242 0x86c13082e1169a 0x58c18685570abe 0x5432a830b0242))) (q (q (w 0x132a00ac1330f0e 0x54322830b061a 0x3ac1ac40158242 0x14a418484d28083) (w 0x58c0d9830d02c6 0x1942c3801481d7 0x1a4400d88228243 0x2d42b3809b142e)) (q (w 0x86a099c19b0137 0x2d5c00a4165845a 0x7d6032806103fe 0x7fe3d08333080d) (w 0x242c2478227071d 0x2e520c0c18113be 0x17042478181075a 0x16ec32989df0b62)))) (q (q (q (w 0xfe20c0c191024a 0x1e541ed832101c2 0x9560f78972844f 0x2e2a12dc0cf0279) (w 0x43c00a425d80ca 0x96a156cbfb0282 0x18400a425b8216 0x96e12d825d055a)) (q (w 0x1ff212ec0750d95 0xb861fe883500ea 0xa82183c0610709 0x79208bc1ed022e) (w 0x7961ed8ad116b2 0x1ac2184c0cf0029 0xc2e43c81a90326 0x2302186c2d10a55))) (q (q (w 0x44c0f2432184f6 0x9ec0a287a283cb 0x43c0f688928683 0xda655c8ad086a3) (w 0x84425481d71229 0x241ed830683af 0x27e115809e8013 0x2fe4010827502c9)) (q (w 0xab65ff82ac860f 0x1221b4c3db06d1 0x7bc0904045808a 0x48613d89228093) (w 0x82a1b6c0290f15 0xdb2119c20f0466 0x821b6c5710862 0xa7e150829f1642))))) (q (q (q (q (w 0x9d415081e70435 0xe2a1b8c78310e2 0x821bbc3fd06da 0x9521c2c1ef0366) (w 0x8c424438b9166 0x1cd45cc4023804a 0xd440f782190ab6 0x9616f838b04aa)) (q (w 0x5210cc10b0fa1 0x1840328203019a 0x9ec29186c08407 0x81a12ac27d0ade) (w 0x20021c5c29b0e4e 0x2d4598877701d2 0x1a442dd82c30dd6 0x23fc498823f0ad2))) (q (q (w 0x1b021c7c4cd05be 0x14bc1cc83bb88f6 0x14644fc4399900a 0xf8e29785290566) (w 0x2c5208bc2df022d 0xc0a1fcc1b303d6 0x4de09b8a4308f6 0x28341b884111379)) (q (w 0x262202c13707b6 0x133428e8383056e 0x4400980148133 0x241c2a7400d801a) (w 0xfe411684d90946 0x460d981eb0a5a 0x1d6401e80690e89 0x25141de800c8027)))) (q (q (q (w 0x19c40d980bb1436 0x39c5cb42b78a52 0x6e412d40e784ee 0x11e400641b9885e) (w 0x2a8c0bd82ec84b7 0x23641764277832e 0x65c5518461077b 0xb5433c86de87f3)) (q (w 0x106e3a4873f0ea2 0x108603080650029 0x2de20fac1f50281 0x10ae0cb88330b96) (w 0x1fd41278c5d0f22 0x50c00b80a501aa 0x43c0858421002a 0x158428384ad03ea))) (q (q (w 0x2094348859d0c06 0x356562856b0d0e 0xb410782470d55 0x42c21080150286) (w 0x3540cb8371021e 0x246c3cf402d958a 0x3561928b930526 0x31743c98ab50f11)) (q (w 0x3a406a81a90fea 0x2094348859d06e2 0x19dc347864f0d0e 0x2014193856b0d1a) (w 0x10d41ee802d0306 0xb6402832709b6 0x2b1406ac2c50835 0x50e0898742821f)))))) (q (q (q (q (q (w 0x1d243a8814b0d85 0x215443d414b8ac2 0x93e39b82ec83eb 0x1b5c1da8c9f07f1) (w 0x16ec30181970482 0x15ac34686770d22 0x1b140c88510864f 0x9dc36b43f98eb2)) (q (w 0x9dc38083ea84ef 0x1a442dd8603064e 0x9de2b5868f0c9e 0x107220dc32d0799) (w 0x1b7423084650df2 0x1e4c04d8aa3139a 0x193c30987690d96 0x9dc0cb856b0d1e))) (q (q (w 0xfac3624277958a 0x16ec13b87550eb2 0x15ac347864f0d22 0x741274277958a) (w 0x36c5a587f71066 0x1e2c3ae86cf1022 0x2b14193441d8ee2 0xbb41a58c90864f)) (q (w 0x2d2c1da80a906b2 0x1da4365879302a6 0x1a4430183f9064e 0x2b142b5868d0cee) (w 0x1db41f58788864f 0x1db41f287888697 0x118c37243eb8f3e 0x2a8c4e6809b0666)))) (q (q (q (w 0xa43e4832b033e 0x193c309868507d6 0x73c0d2856b0d1e 0x15fa1f5c1f309b6) (w 0x65c5518461188e 0x1d442b586910c06 0xdc2222cac50e7e 0x111622284498226)) (q (w 0xb422284490e91 0x9fa016cac50ac2 0xbe43ac44458aaa 0x118e1bb879685f3) (w 0xb601686a9021d 0x43e3a280330e8d 0x9dc0cb80e9064d 0xc9c07483f8864f))) (q (q (w 0x51c20e8ac504ee 0x180c2b0843d07fa 0x1a1c41286910b3a 0x9de562802d0ad6) (w 0x15ac346867707d5 0x200c56282f9158a 0x9de0168ac504ee 0x1aa2193c83b06c9)) (q (w 0xb6016814b04ee 0x56a13bcac50819 0x1dec1f4c0b107d2 0x1dc54386dd132e) (w 0x1a3c32786130512 0xd921f5c3b50ad2 0x11541f4853f0a42 0xa2403b8177089e))))) (q (q (q (q (w 0x19dc347864f0c26 0x167458083b50d1a 0xe5a0bbc5690d22 0x70424389970a42) (w 0x1fec01f817102ea 0xa2403b8b0102ee 0x1a442ce85f50d0a 0xed42b4868f0c9e)) (q (w 0x1d843b2817187d6 0x19dc0e782770eb2 0x2b1401685690d1a 0xf4c0fc835e82eb) (w 0x211c1f883ef0036 0xa2403b80c50046 0x1a1c41286910b3a 0x5de2b4868f0c26))) (q (q (w 0x17242ed8145017d 0x30fc07e85850b16 0x24ac16881e10ff6 0x1f3c301828900ee) (w 0x5dc2fa81df0d0e 0x15a4348859d168e 0x1e943ae87a904c6 0x2b140ba87a70f16)) (q (w 0x9dc01640bf805a 0x70622b810082eb 0x704543818b0201 0x1d645628765076a) (w 0x21ea080c0bf02ea 0x62434a4175958a 0x4043ae82d102ea 0x1f02016c02d017e)))) (q (q (q (w 0x15ac3488603034a 0x327c2c140bf958a 0x11840bac2c90203 0x11ec15d89848383) (w 0x14bc0a18519001a 0x14540a2874a8287 0x112434387cf0e9a 0x201c3fa41f98ad6)) (q (w 0x167462e81f907ba 0x15ac34388250d22 0x50c35483dc83f3 0xb40a4802d03f2) (w 0xaee230831083f3 0x159c347864f0ef2 0xd7e1e2800c8623 0xeec11583010352))) (q (q (w 0x5ac15a86ed0d66 0xc44297811f0002 0x228c28a86870f9e 0xc462b386910b3a) (w 0x418882b50f31 0x14540b58033023e 0xc462b386870f9e 0x50c3cd81450f31)) (q (w 0x1a1c3e785150622 0xd7a188c0330ace 0xb2115c22b0602 0x8aa0fcc1f90622) (w 0x65c0fc422b8776 0x1b320a4c02d0292 0x146400641f98696 0x8f6297823d0623))))))) (q (q (q (w 0x14541a5c1451011 0x10f4016823d0f36 0x1a1c3e780330ac2 0x1b0a1afc1490ad6) (w 0x1e6a1b2c1a500ce 0x10f411e439789d2 0xa41cb43c58ac2 0xb40a4835f078a)) (q (w 0xd7e22487448293 0xf421cbc44318d1 0x214450382cb1956 0xf161318485072e) (w 0x3241e282bb0915 0x1e342528a1516da 0x180c3b487910a2a 0x198434387cf0b3a))) (q (q (w 0x77c347864f0d0a 0x15ac34885f504c6 0x8ac37340c989d2 0x60c0d381a10d5a) (w 0x50c297835f0192 0x3260a4878f005a 0x1437f89bf03c5 0x11cc118823711e6)) (w 0x1984199853d0a2a 0x15ac347864f0d0a 0x589d2 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,548888),(1,2040039),(2,4888360327102978549473719382966295),(3,207993875794555023565875363844),(4,972895731307454599),(6,14631420108),(7,8486502191234995904659),(8,8892371071256174043204),(9,123709285892160),(10,9798992004),(14,102770058244427991996243973),(15,15384823265848149098501),(16,127555161342088),(17,1387146622072692741),(18,1040449174620266649),(20,712789),(21,123709353599129),(22,8855473106454410952825),(23,127008962437172),(24,118761551077428),(25,66527433515093),(26,28412966787176825094217735),(28,12101609103439419465735),(30,15101075511),(31,1396149973036736519),(32,1787965337627713545),(33,16711860310),(34,972895731307323527),(35,104465886683271),(36,8523364136589280223366),(37,13825794191),(38,1031441972680376372),(40,36574175475930884158791709),(41,4464621008333423632416),(42,1085491219616964694),(47,9731907719),(48,10268778631),(49,9731907717),(50,10268778629),(51,100609676443681),(52,15101075639),(53,5760466798533574741494133808070673),(54,3468379734762661847065),(55,72543814025372036230086789),(58,14295179351),(59,1491011),(60,54504960192324662075706155036718465030),(62,125359426814007),(63,117660696887324),(64,56494340006366492162824743079242678276),(65,1013427572023418935),(66,131956026753228),(68,3136185210800812793878),(69,4464580470439084851220),(70,4464580493528963162132),(71,238057085739040),(72,3468280650071422443539),(73,124824616366432827151122451),(74,8301998720050741059669),(75,1657386792259166225),(76,72543961910105989906440374),(77,299613528476544795043363528729),(78,72241545478794906656440352),(79,1085490667377401889),(80,391848905400557597),(81,123709488111769),(85,8855473088860748218421),(86,4464580470439084793875),(87,12550856870),(93,16174817457),(95,72544035224140542464417817),(99,34155954888309353340379168),(100,4665508870965069136419842809405505),(102,90170222338100),(104,1080981019094589574),(105,117107988783156),(106,4868332966094153561131805458219060),(107,117655261069376),(109,123155503390753),(111,117108257234996),(113,120411020517526),(114,117107988668468),(115,534854479023493318843078574133),(117,127003392000132),(123,3800277004653611393031),(127,1121512867729973332),(128,13577803541828695031888),(132,117659958190103),(135,7896161326732369788982),(138,999917328065290387),(139,118210453495943),(140,15101255873),(141,34155733455306929922613268),(142,117112150016204),(144,136904567333017),(147,136904298430492),(151,28412966809682178847457300),(152,30528955996461392325713942),(153,36573917050359472051167257),(154,13909299949570896601113),(155,131956765024449),(162,195719982784597),(163,7181353014),(164,569520125739457590595649445953),(165,72543814273085959123705910),(166,299612925378766113375397347337),(167,15973753047),(168,2302073),(169,544953148775776264),(171,14905446628856175190060),(173,1012734087889932557149410598930),(174,169334790332466),(175,7241082702925541322189292259483673),(176,15101288664),(177,131951194325124),(178,16174760113),(179,4464580474287509905446),(181,1603406818850963541),(182,1396146124410331163),(183,10330559522983360274449),(184,2454451368531102223718842961944629),(185,15101255863),(186,13577803499496893186111),(187,2454451368531102142630957777387525),(192,10323037385190202501307625255460892047198172397588),(195,7221384604042931439805398318759940),(198,8302034750498168823961),(201,4464621029774571528209),(204,8215069155850231644273202386100230),(207,124825760307802113252712527),(209,13909322466469521932313),(215,7139886074005424848778053487820824),(216,1080987620123844753),(217,16175145191),(220,1013427027100229785),(221,123709420240982),(222,7647018130941633363885788957450248),(224,13577312602189103497279),(225,34155991763765506909462560),(226,136905305628891),(227,1004369244941197344),(228,1000363754440829465052869738502),(229,99136381775375726948155400),(230,1013428677844263072),(231,1657456611449176161),(232,29318849481633906582274068),(233,11074052148),(234,15369281588),(235,127008962683013),(236,125908712800389),(237,100065759912069),(242,69521204589672050697101465),(243,12282355879),(244,11745419399),(245,15503581351),(246,12282290311),(247,15503646887),(248,15503515783),(249,117661972496408),(250,55314923963865996882092064),(251,8560329705974398378119),(252,871594420360442047809901568086),(253,1035932929870848134),(254,11208532105),(255,103372308125947652242915353),(256,11879620745),(257,128103373414452),(258,96768164659336),(259,127555161342116),(260,117661972824128),(261,127554490237064),(262,446469076843817237623383863097563736645650),(263,127555161325704),(264,15638257893),(265,1878051627853062164),(266,1031441424602669108),(267,1751958533525987372),(268,106115154256019),(271,12101573075742046683204),(274,136354877808745),(275,74961333839382948139171924),(278,16174686383),(280,36573843430019113010192416),(281,8560325178182092259462),(282,1044962122311327951),(283,125352446558295),(285,125906363514932),(286,132506587955415),(288,10330559516384881221654),(290,16040190086),(293,3579078225696647258134),(295,6490633536406537334828340118478852),(296,12953460911),(297,968382234062151812),(298,16711942358),(299,1261025489527685125),(300,83571004596248),(301,123710025187532),(302,684613669652955160),(303,3837386685925652897799),(307,435607954930828453739312737368978858622982),(309,12545173134338767101957),(310,963875881494413376),(311,12282388532),(312,12550823988),(313,12013690932),(315,8855473049821843562551),(316,117112082825237),(317,16712016101),(318,2040049),(320,116556286443604),(322,1085485170222088220),(323,97867541938228),(325,72543814182980427578867744),(326,103372308125947652242915350),(327,7261830580099695241453638686982150),(328,16175145189),(329,13577312602189237592081),(331,16711983320),(335,1044935730005196936),(338,963876435411075158),(339,132506655138007),(340,267912981744197853446667490079932874035512915261538308),(341,2040037),(342,7969952807179208827016),(343,7261379967809664439706084396597314),(344,100067571884085),(345,15973703895),(346,164714279970299058438886025767169621925920),(347,132506655137985),(348,1008892088639037473),(350,5756068751473296187416),(351,64987548226606215304986790),(352,123710025072726),(354,1286196),(355,105565599793205),(359,117661971677212),(362,7822239228153448603702),(363,252559717614778690169397649412),(364,66527366520900),(365,1581247),(366,72544330867513709645316279),(368,684613670659612725),(370,9187505487084369928276),(371,8523350610944776216669),(373,8855392004271011274845),(375,11806425149670294814737),(376,3969995448134959028906253561722105204618559492),(378,1581216),(379,117661972742198),(380,7896161332229927927872),(382,66527232229461),(383,16175079631),(384,10268844169),(385,131956765049038),(386,186922681524277),(387,72846340889406145347920008),(388,959350843269759108),(389,4543658415366607735971136334987319),(390,292764215905878036),(392,16175022286),(393,12101532542246559785030),(398,8301998720050741059670),(399,1031444175731146949),(400,136904567349461),(401,136353804877944),(402,117661972430864),(403,2292174755704676234238833057022001),(404,123709421002838),(405,8120885315),(407,436896997912608790),(410,13577312605488242499661),(412,9150553418602596302968),(413,1035949973442117766),(414,15237479035876024041494),(415,1585320401323032605),(416,107603585473712569298190421),(417,36573843402988166981034006),(419,1071983716048068679),(420,15436906723),(421,13135108718852106412117),(422,1008922871139590228),(424,106115154256007),(425,702645114753835061),(428,1787965337627672585),(433,544997684231725141),(434,5608247083309310836769),(435,31133049881308641494245398),(436,8486475169637701173382),(437,12581683814319306440736),(438,1121519462786007127),(439,117658012811350),(440,1499286),(441,689132665597231156),(443,123155570753623),(444,262471399174598938578800623644),(448,124258908299438),(450,1085494516071661704),(451,34155954870293305093259286),(452,132506655056079),(453,1044935730810634404),(454,96722957971798130401222688),(455,4868347825001439342530738818646041),(456,123153423269975),(457,1657386792259280967),(458,13577312602189103497295),(459,1860040528415645746),(460,132506184523872),(461,124832438029156795909070902),(465,117660697493590),(466,999917329072046233),(473,20106865611006789195321314662337224753),(477,1794263),(478,1441282737540964384),(479,1013427027301343385),(480,1540282205959020614),(481,118209782014004),(483,9150287705672744706081),(484,117658214146076),(485,4464580491881843572791),(486,1477237858623922246),(487,72542264336709468293611552),(494,117659958976566),(495,131956362371276),(496,72543371416086662208823359),(497,1085494518219276352),(498,36574175484938083413540889),(501,2454451368531102196690646114672672),(507,3579082729298288107545),(511,6491133728864293958900754025783321),(512,33618195400069979683109550768984533345449594593333),(514,1080982122364674231),(515,1540282755446259737),(516,1697919188435918913),(518,544992736026566711),(521,16712081641),(522,14966907031),(523,4464580493529634439193),(525,1477290086164570189),(528,10268852361),(533,435612607086821987808009876173335455498244),(541,8486470664936548933766),(546,169331434889236),(548,14429905049),(549,175934678769689),(561,123159664861280),(566,544988887064780855),(569,1585320400987480096),(570,66528037494869),(585,435612607086797223265232412330160432611348),(588,16711852185),(595,127006345191574),(604,824242854582845526),(608,1788117074863382532),(614,1581108),(615,1878047778421514269),(616,1585320400853245984),(621,126458199482470),(629,8412679134459850465366),(633,1026938370905677910),(639,14499438108649850052614),(645,684603224292237336),(646,1121528263711826068),(649,3568500366793346693032449944540187807946301446),(658,1648379043718479918),(659,1396198901975277621),(663,16174997711),(665,113945095885355379520225302),(667,3468379745757778149401),(672,555406626740450912682315862942615488167965),(673,100616321007668),(676,153933775577095),(677,1261029338288168967),(678,8560329707624404238519),(683,124258908332084),(684,4464580493531446640669),(694,8523368657785120546951),(697,61146779975913701523868611845883478020),(701,8523377660035163037760),(704,1425460),(706,1751936540138848260),(707,118209782268051),(708,1769950938648330244),(709,1787965337157812228),(710,124259512541362),(711,136352394838044),(712,1823994134176776196),(713,1842008532686258180),(714,1603338648727216196),(715,15385052987366524493892),(716,66524815949856),(717,4464580470437675474951),(718,3547445),(719,544992186270933017),(722,1396220891536728086),(724,15237402456538739040278),(726,1022605571670099404912532643862),(727,2150158270771006118245676999884844),(730,3449113),(732,3514649),(733,3547417),(735,3547421),(739,3547423),(742,118761551200403),(747,1044962122512515238),(748,1044962122512392367),(749,1783483730447679532),(750,1819512527466643500),(752,14942340130748496445506),(753,123709487784083),(757,6247244621162274576897000062631940),(758,29319661219447290957545510),(759,1441214007527972896),(762,3547447),(769,3547457),(771,3252551),(775,3449161),(776,3481929),(777,3514697),(779,3468379734762796032020),(780,3579082729298825060374),(781,14610298737421724516418),(785,31435871776159289401966624),(786,105565935550638),(787,124258908332215),(791,12282380463),(792,16175128759),(793,100617059221556),(795,206716307120229),(800,262472305979671133941301526556),(801,29319845686869884097708052),(807,3514721),(808,3579091732649453535264),(812,1017933926738911415),(813,3481957),(816,3383655),(817,16040911005),(818,3481959),(819,1585320401322909713),(820,29319919473864322891120665),(821,3579082731498989207584),(824,132506655138011),(825,725146067439984702),(826,34156213156239383447863364),(827,3481969),(830,8523368657784918974599),(831,1080963974248079414),(832,1085494519158980814),(843,136354810757232),(846,84628017354219986402648089),(847,84566139616379047476568660838226878578345867871453200),(849,1080990369507369166),(850,544992733879001120),(852,1499188),(853,544992733878943776),(858,1892545),(859,812187197062890234389511913540),(862,1031442526463230085),(864,222),(867,4169428084752130506777),(868,1117012568181407864),(878,193520556695584),(881,53171412006152339592386521244270780448),(893,13893116087),(894,8560329705974331129990),(896,66526158282805),(897,2150158270771006118225883240243209),(898,1589824000480419869),(899,7859258812693931016216),(900,954846144130785364),(901,7822243730107432730708),(906,9150409303414520447096),(915,1564849),(916,84629271732816998652125189),(917,7895909108658213396501),(918,1396163717603188786),(920,1022627332334852472087108960310),(921,544982287847432217),(923,262463238002884740209696759812),(924,1787965337627713540),(925,544988885588246553),(926,4169401060404111065113),(928,1441205211435089949),(939,62870636581019528467644549),(949,124805576818740),(951,544988887534706717),(953,1080989269391745172),(954,1843415),(957,544992733207896084),(958,95),(959,1117015317564457080),(963,1116972980930379896),(992,175926222970912),(993,175926222970909),(994,1540287703718486098),(995,871574472309425472300873646166),(998,131955757547605),(999,3416421),(1001,131955757621360),(1002,436896997308571656),(1003,1540284404713701401),(1004,1387155418165714969),(1006,3383639),(1007,5756068781163868618805),(1009,3383607),(1010,1013427028240834612),(1012,382841706145816601),(1013,1080982120351064196),(1014,1071984270166614182),(1018,117661972529180),(1019,4464580457792821952520),(1020,118211795427380),(1021,1396149973036736534),(1022,126458200227942),(1026,123159664599136),(1027,16174735517),(1028,125358687854692),(1030,1695934),(1031,2398355981899552522260),(1032,8264825944947502260245),(1034,122058677051444),(1036,169328482099236),(1038,1932097572764778528),(1042,3416405),(1043,10330469431197724491796),(1044,14899658804),(1045,105565935337525),(1046,129667624807785148856156185),(1048,34155881083312062117453853),(1049,96725429056282854917668884),(1050,127003794268213),(1051,968391031027638324),(1052,116009483796532),(1055,508960090045816887),(1056,544971293200875552),(1057,391848905400533024),(1058,170978420703264),(1062,9150274193224595308596),(1070,479135186863249520483660576843055971434524),(1071,104465886789779),(1072,1261043633482833928),(1073,3416373),(1074,1955580069388444942356),(1075,169336803598356),(1077,1117024664285020265),(1080,1564855),(1081,29319845709414273399390228),(1083,7895931627206777421888),(1085,544992733879058464),(1089,116010759012502),(1092,8523395679932774531204),(1095,7969714102104837128325),(1099,4361245458677495114858771834413064),(1100,31435650401713008331194376),(1101,32039670540121858879045636),(1105,1387155418165714973),(1108,107606942200102011802394692),(1110,3579060193707361017881),(1111,136352394838118),(1115,391848905400557593),(1116,194068164886560),(1117,1026926273861558336),(1119,1585329197751697440),(1120,136904768676053),(1123,1261090910939324424),(1128,1026920776303419446),(1134,34156213156237184156172320),(1135,34155991763780352531103776),(1137,34155881083315910609518624),(1138,12101573074642400837702),(1141,1396151622304178201),(1142,544991085618315332),(1146,29319845686869884097691656),(1148,864776896871931929),(1149,15503990991),(1150,382842804113686548),(1151,15973490871),(1154,1396146124410372121),(1157,19647332181193240051105812),(1158,1396151622304055321),(1160,7895909078422113665109),(1165,1585320400987488321),(1166,29319919505397767626555414),(1168,124259109626003),(1170,4868332964280174423327107244474504),(1173,1396151622304178214),(1175,999917329071923353),(1176,131956831928494),(1177,10883889788148015767558),(1180,1116971880478351369),(1182,4464621025928092852249),(1183,2398292919958219440148),(1186,1085498367650930864),(1187,124825649627337670324174870),(1189,16711950549),(1190,16711950551),(1191,8855464099249048592480),(1194,15503646877),(1195,9150553435095270719608),(1196,15101255870),(1198,4464580493529634553881),(1199,118761551708365),(1202,1117016417612955768),(1205,3209981195944173182996),(1211,1080981565830127687),(1213,1044962122310688903),(1214,1085495069048881318),(1219,1080989269995749536),(1235,1396163717603188789),(1237,544992733879001117),(1241,8855464092651978825812),(1246,1080989269391745234),(1250,16175128766),(1254,12987016787981905698841),(1255,12544240884268098887705),(1256,12101573076292473487368),(1258,3579051193653321211912),(1259,1878056575655387161),(1260,16711868629),(1263,1585320401255964704),(1266,1396149973036507155),(1269,1261054627055607827),(1271,1117010918779633784),(1273,29319587351400703724855321),(1278,12987016787981436035104),(1281,1396149973036711961),(1283,262471399174598936929398964252),(1284,2398355970353002627092),(1285,954863182198022167),(1286,14899749047),(1289,1540287703248216083),(1291,544953148775759880),(1295,17614157431096058850378155918396276740),(1297,116011228913830),(1300,118211795779732),(1302,122113314206249757130022944),(1304,10884056434532395089986),(1312,999917329072046230),(1313,1818817),(1315,16175128769),(1318,16175128798),(1319,423386195876323335),(1321,136903627808916),(1324,999917328870326343),(1326,29319919473846178935898120),(1327,1612350795918622799),(1330,977398225181523992),(1332,106397573658627413702639648),(1336,1396151622304153625),(1337,15302434948),(1340,28317776302989068642130713966038496449290116964356),(1344,1585320400517718048),(1347,4464580493531446640672),(1349,16711868569),(1352,100616454529047),(1354,25233924199),(1355,279808000370424893023302664236),(1356,16711950489),(1357,72846562326913268172849286),(1361,544997683829129248),(1365,25233924209),(1370,4169428084752130506774),(1378,131956831363177),(1379,12987016787980898795549),(1385,1974465),(1388,1657421977235603560),(1390,272378244514564324466885181462),(1393,188022595969049),(1395,1531279404817883156),(1400,175926222970905),(1406,118211795460249),(1407,127008962658482),(1409,118761551708293),(1417,66528037576771),(1420,1860039978256965687),(1425,207262304362521),(1426,1949879),(1428,238048629940256),(1431,1564846),(1434,238048629997600),(1435,3539065),(1437,131957436235919),(1445,4464580457792821968916),(1447,544971292731154457),(1448,15168323635),(1450,999917878962176135),(1452,972895731106570390),(1454,1396149973036736537),(1455,136904768757975),(1462,1603338648727339085),(1465,1585320400316006429),(1467,544953148775776276),(1468,175926223028253),(1478,1556575),(1479,131956697145449),(1484,1040455772025602214),(1487,13577312602188096593959),(1494,1585320401457225760),(1497,1121515609998917656),(1498,30830043577577798159613956),(1504,8781695141205171814550),(1512,106113072857112),(1516,954848886466486293),(1524,9150287705672744869909),(1530,1071984270166999175),(1532,968374537145335961),(1542,7969961814378463568008),(1546,8191327264456335212694),(1547,544997683829129281),(1548,968378385771577497),(1560,108211478923908868997890135),(1562,3837377684775390199876),(1563,1531279404348096532),(1566,15089828501747556081668),(1571,175934678769696),(1582,12545173132139743846429),(1587,13134550210374361849933),(1594,12282380454),(1605,125357278396444),(1606,132506655170758),(1608,1783483730917580844),(1618,15503966383),(1621,11806335077677747380245),(1625,123151745286196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2721270 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69c0a083010d59 0xcf407480050306 0x15ac34287890666 0x15ac3428b1909d2) (w 0x19aa002c78909d2 0x12945b682af0782 0x14f428a8473046e 0x1f7434387cf0666)) (q (w 0x1a3c32786850cc2 0x120a1c4e90ad6 0xb42b080c9086a 0xb2002c1490f1e) (w 0x142b0843d047a 0x3240a187888193 0x1e3c00286cb034a 0x1601681490ed2))) (q (q (w 0xb428a81450ebd 0x1d8454a86870f9e 0xb41cc80050eb2 0x7341648672800b) (w 0x2b1421486a312b2 0x1b0428d82c0805b 0xa4016834b0193 0x2a5434387cf000a)) (q (w 0x32601480c88287 0x50c0a2c7750411 0xb43fe4143800a 0xb600281430ec2) (w 0xf220a1c7750009 0x5bc19281b10266 0x50c21c86cd0f3a 0x16ec00280290ac2)))) (q (q (q (w 0x1a1c41283050d22 0x514562802d0ad6 0x90c2c0402d800a 0x6620a4c959029e) (w 0x2dc4138a2d0b36 0x1f402686cd0336 0x180c2dd810f0792 0x15a434886a9058a)) (q (w 0x1dd43cf879d0eda 0xb40028029158a 0x5be2a98a5e816f 0x2ddc12680590e6d) (w 0x63c43d85990fee 0x2dc0a482088333 0x7d2016c02d000a 0x634606855d0306))) (q (q (w 0x1a9205bc4290226 0x294293813b0306 0x108405b87450ef6 0x17d423b85e30852) (w 0x256205bc5650d22 0x159434886030896 0x2b1405b86cb158a 0x1401687590292)) (q (w 0x4ee0748370816f 0xccc0418745067a 0x1a143c781498f12 0x63656287931556) (w 0x1e2404186a90e89 0xb405b818c8107 0x275c404402d800a 0x145402a81f30d0e))))) (q (q (q (q (w 0xa401681430ace 0xa402a40b7800a 0x69e35482f6831b 0x69a0d8c51500f9) (w 0x180c0c686cd15e2 0x2dc0a185670d22 0xb601680050052 0x13a42b381490d09)) (q (w 0x8c4237820c816f 0x63c2038ae3128e 0x184c19984e901ea 0x1a143ee8a130d1e) (w 0x50c05b4149952a 0xb6002802d0f1e 0x1601681450009 0xed416a85590dbd))) (q (q (w 0x3062016c7490ea2 0x23fc16f853b047e 0x14161802d0df6 0x1bc40b8402d958a) (w 0x167445186eb0de6 0x133456285690d22 0x2de002802d0586 0x1ed4377818b07d5)) (q (w 0xb0c05b87a50f6e 0xb400284cd158a 0x40c0f08532805b 0x6bc0df40b7866e) (w 0xed40d182f50586 0x1b3a081c68f0c9e 0x40c36b4143871e 0x133454a87010346)))) (q (q (q (w 0x11843b786ee8207 0x50c0818a0d0586 0xff4002814b028e 0x1b5a081c02d158a) (w 0x1dc0e781710346 0x158c34686770512 0x50c3ec86ce8287 0x13342b186910b3a)) (q (w 0x68c3694143958a 0x158c0a187a50f6a 0x14081828900ee 0x14569802d158a) (w 0x2a8a016c0050232 0xb0c373818b0efa 0x14016878b0f26 0x6c00c808a8207))) (q (q (w 0x2e3200cc02313a2 0x40a011caa30592 0xba4009800515a6 0x223a016c02d000a) (w 0x115c19f408b8356 0x5404586e90207 0x7e410c83510842 0x1a442dd879d000a)) (q (w 0xed42b1868f0c9e 0xb456280330f3e 0x1f1c0d589108233 0x1f6436641438746) (w 0x193c08c810f0286 0x1a4434787970b3a 0x1456285630066 0x4660168561086a)))))) (q (q (q (q (q (w 0x46429e802901ad 0x466016800505d2 0x1cc45d683d71461 0x62c36e87c50796) (w 0x1e4416186e7069a 0x13a4199878b0ed2 0x1a14347864f0fba 0x1e3c3c484e90ac6)) (q (w 0x46601680050232 0x46418e80290025 0x1334016800505d2 0xeb45404005800a) (w 0xb3419382f2805b 0x180c4fe802d05da 0x1a1c41283050d22 0x466347864f13be))) (q (q (w 0x29e20a1c8eb0d9d 0x105c3bd82cb049a 0x14c13185f512ba 0x1a442dd81a50e52) (w 0x462029c4e50aca 0x5163ce8119832e 0x5c63cf80330ace 0x21ec2cc83e10765)) (q (w 0x2120c6c0770a7a 0x2bc436741a388f6 0x6be0868014834f 0x73614c87270409) (w 0x320efc51b0019 0x219c31741e188f6 0x16740f1c2df1262 0x186c056858a83eb)))) (q (q (q (w 0x19dc20082fc815b 0x1a3c346859d0c26 0x1d2c4688aab0d22 0x1d3c39f87510e92) (w 0x5ac1f5420d80ee 0x8662b386870f9e 0x1a1c3e7816b0231 0x3f4049422b8ace)) (q (w 0x168c2c480b107aa 0x5b40ca803b00ba 0x5dc1da88ed13a2 0x86411588bb0ebe) (w 0x1a442fa868504c6 0x1f3c0b5868f0c26 0xad201dc5670d0e 0xec3b287b1032e))) (q (q (w 0x159c34387cf02d6 0x1741d580788077 0x2ed430485a1173e 0x1fec07e85930b0a) (w 0x24ac16881930072 0x1d743d187a904d6 0x209462e803a8073 0x159c348859d0d0e)) (q (w 0xe426e82110077 0x84426e83fd0986 0x2094348859d0bea 0x19dc34786130d0e) (w 0x84410685670d1a 0x2aaa01cc07709ba 0x1cfc3a887490232 0x73c08c405d8e9e))))) (q (q (q (q (w 0x1e62b3868d0cee 0x135426b83450489 0xc04492404b8096 0x62c0ca86e10d4e) (w 0x19dc0e7807907d6 0x151203cc5670d1a 0x12c03c8247076a 0x8d42b3868d0cee)) (q (w 0x1401c805d0952 0x12e20687648073 0x12c01c81190d89 0x159c3468677039e) (w 0x65c3e0403980ba 0x180c27887650097 0x17401c85670d22 0xe45c7803a8073))) (q (q (w 0x4e201cc05d00ee 0x1ac4074830102ba 0x98c16881930ff6 0x13c4185859d0bea) (w 0x1d7445186eb0f52 0x1a4401c86cf0b3a 0x52a01cc05d0ace 0xe601c811f0e66)) (q (w 0x51201dc67f021d 0xe43e685670052 0x1e623186ce80bb 0xbe202ec03900ba) (w 0x172049c76509e2 0xe401d80930e66 0x44c024829e8073 0x84425481f703de)))) (q (q (q (w 0x17608c86d68093 0x51c02486d71556 0x172058c28907fa 0x2c45c7856b0892) (w 0xa241fe8147000a 0xee403786b080bb 0xcb41a288e501d6 0x2c60f785870f52)) (q (w 0x3ae20f857905b9 0x184c5bc86eb0162 0x1a3c21082c90c06 0xa842ad87a30d22) (w 0x12455588830b0e 0x1b3c3d4811317f2 0x17600281ef00ba 0x2394309868f0c6d))) (q (q (w 0x156c3af80eb065a 0x2fe402482a11106 0x1d7436283b50226 0xe40f7805d0eca) (w 0x51c08c405d800a 0xe042ae82be8163 0x175c2ec84a910e2 0x14075c1ef0422)) (q (w 0xa241fe80b081fb 0x2c607e8b8f0ad6 0x134418a8a690101 0x7401b80b10f62) (w 0x51c0d287f71696 0x167405e828907fa 0x184c34388250d22 0x2e3c2b5868f0c9e))))))) (q (q (q (q (q (q (w 0xd640e5401d81fa 0xf4c22e86410c7e 0x30dc63383f107aa 0x743d18135062a) (w 0x1f3c30983ff060a 0x180c2dd859d104a 0x15ac34886870d1e 0x140f780fd171e)) (q (w 0x2f414483fd028e 0x1d941f2875c803b 0x51c02e801d0eaa 0x7601c828907fa) (w 0x1bf44bd804f053d 0x7bc25482110bae 0x2e3c0198170806f 0x1e7a027c079006e))) (q (q (w 0xa43b6879d07ca 0x1e5c23a87a880bb 0x74049804f00ba 0x1dd400ec0050072) (w 0x13e3f487508073 0xec03e80c90039 0x305200ec01d0072 0x1201dc4290226)) (q (w 0x25541e4405d806e 0x1743cc8315099e 0xe43cf8aab0d0e 0x760028029003a) (w 0x344a2809f0719 0x1a44301852f0566 0x6cc29480398ace 0x741f1801d000a)))) (q (q (q (w 0x44597405d800a 0x14543cc831509de 0x460028029138a 0xb8c21081650709) (w 0x1fb45e0829b0216 0x20629481b303de 0x17602e80110039 0x18c43a382a70361)) (q (w 0x7402e82a70052 0x1ad4002401d800a 0x15ca00ec01d00bb 0xa2403b8019076a) (w 0x1a3c30986910b3a 0x24e2b3868d0cee 0x14a415983890019 0x2c627886d6813f))) (q (q (w 0x74354867f01a9 0x35629a8bf48193 0x14bc28c82b30019 0x324087c52901fb) (w 0x68c41440c9800a 0x12a410882350a36 0x1ec402886ec8233 0x7ac2c04051971e)) (q (w 0xc5422b88a8826b 0x65c0c641458de6 0x5ac4128051028a 0x2e3c2b186870f9e) (w 0xb1406482890232 0x40a028c005003a 0x1443b286e1076a 0x2e3c2b1868f0c9e))))) (q (q (q (q (w 0xb1406482890232 0x30da028c005003a 0x1dc371859502b2 0x209434886030512) (w 0xc542b186870f9e 0x2392081c45b08a6 0x22a20a2c3ab0726 0x1bac18a81450206)) (q (w 0x1443ae87a90f46 0x1a3c3098825058a 0x1f3c0b5868d0cee 0x4645c785630d0e) (w 0x1400e80c90512 0x32618a859680a3 0x146002810f00a1 0x6cc11681eb0041))) (q (q (w 0x40e0f78c748043 0x115c167411984de 0x3263cf84f10192 0x3243cc804d03f1) (w 0x16ec32780290f3a 0x159c34886870d1e 0x1d22064c051003a 0x1a44017860315e2)) (q (w 0x1e40198567129e 0x14064875d0f2e 0x4203cc051003a 0x4602e807900a2) (w 0x14a40d98945013d 0x1dd400840518176 0x26ac28d84ea80bb 0xb1436086e90582)))) (q (q (q (w 0x1e7c00e86a907ba 0x17410480110052 0x19c417f8310803b 0x44002801d00bb) (w 0x743ba8094803b 0x13c420640118022 0x14075801d8e8a 0x443ac87930f16)) (q (w 0x2db428f834680f3 0x281a04ac335079a 0x2a8c2208095072a 0x1b2c0d2893d07fe) (w 0x1e4400281ef0892 0x16ec301878d0ed2 0x1a1c3e786910b3a 0x1a3433b868f0c26))) (q (q (w 0x1e4c1da89b30ad6 0x1d1204fc0110f16 0x26cc3c5809f081a 0x1e6008875900f2) (w 0x1e242b384090f25 0x4403c87590f16 0x9203cc0050d6a 0x9616f81ef1832)) (q (w 0x95c0a980a905ad 0x2345ae80f3120a 0x16ec2fa82630322 0x1e2046c5670d22) (w 0x1d6204fc0050c62 0x14a400880510072 0xe600280790366 0x98c01c872d0f11)))))) (q (q (q (q (q (w 0x1d142b386910bea 0x1d6201cc011013e 0x1403c8039148e 0x11dc01d40398022) (w 0x176c23084c08077 0xb34169824d0afe 0x6245bc86ab0592 0x1f74348860309e2)) (q (w 0xa82028caab0d0a 0x14416480170e16 0x1e444aa87f516f2 0x1d6455586910c06) (w 0xec3c48793004a 0x4401c800503de 0xb840b98788802f 0x5c01c80050986))) (q (q (w 0x269c3c440178022 0x159c34885f50eea 0xe400980170e8a 0x20417040178022) (w 0x130c2fa89a70e8a 0xadc3ac82a70f12 0x440028039002e 0x743548017966e)) (q (w 0x443c580110f26 0x962668758803b 0x760088017003a 0x5c04140398eea) (w 0x760088039003a 0x1e2201cc005021e 0x4643a2803908da 0x443c58005002e)))) (q (q (q (w 0x94002801d00ba 0x14fa008c011002e 0x36c5514017952e 0x960c886c4803b) (w 0x277c26886dd0bc1 0xee28c81e08073 0x1772028c57f0a5e 0x160201cc2cd0072)) (q (w 0x6ba02ec0fd0a62 0x118420c8b551606 0xe945aa833a80f3 0x1692041c42507b6) (w 0xf7c20c808301d2 0x4421283db12be 0xf6c03c8aa28107 0x1cfc0cb8011084a))) (q (q (w 0x20a03cc7510e92 0x1e42b386910bea 0xef203cc0110ff2 0x1a44301853f0a3e) (w 0x20e2b3868d0cee 0x69404fcaa308c2 0x1cfc36180bb876a 0x32656287510e92)) (q (w 0x1a442fa82770285 0x5d45ae40eb8ace 0x1a3433b86910bea 0xed456286c50ace) (w 0x324075875d0eca 0x94145411980f2 0x3ac3ae811908c2 0x186a064c0790192))))) (q (q (q (q (w 0x3a439c841f0836 0x19dc0e0895c81d7 0x1cfc5558aa30d1a 0xd943a48751076a) (w 0x1e43a4873f0d86 0x27a08cc0c9158a 0x27e36b80db076a 0xcb41a788c71481)) (q (w 0x46405f809e8287 0x180c0d38ac500f2 0x2b1403c856b0d22 0x2dcc003409f8232) (w 0x4940e08a1f13ca 0x11041da80f30dba 0x6f402b8059117e 0xf6c1f38aa308c2))) (q (q (w 0x464064801100ee 0x1d743b283b50ec6 0x193c34885bb0bea 0x15ac34686770d1e) (w 0x2b1403c809f0d8a 0x27c3ae86c50322 0x18c0b1407980f2 0x29641e6405f80be)) (q (w 0x5540708a070fd6 0xa240a383db07ce 0x2b1c249406387fa 0x51c05280630d76) (w 0x1b5c00083fd0512 0xb64368409f925e 0xcb420f87eb0d7a 0x27c514830f06ae)))) (q (q (q (w 0x1a442ce860307b6 0x15ac347864f0c26 0xed45438aa30882 0x1b4c016892f0dae) (w 0x193c008892f0dae 0x2b14354856b0d1e 0x27e008892f01b6 0x1b5a05fc42503c9)) (q (w 0x27c03c401d803a 0x1184224801c813f 0x11243678079013e 0x704176401d80f2) (w 0x1fac56c8756813f 0xe8408a841f00be 0x21a064c51f07b6 0x14ec02f80730472))) (q (q (w 0x2cec064800f010a 0x1ce56280ba801f 0x1ec405dc6bd0fd5 0xf3419682d9083e) (w 0x1104503806306f6 0xf6c1f3848f150e 0x184c1fe8289028e 0x1e042b5868f0c9e)) (q (w 0x1642f540c98de6 0x20cc5a58a1701e2 0x15ac348859d0c06 0x1744292828e81c3) (w 0x15c1ac84ff0cda 0x2a4514830f06b6 0x50c11880e1014a 0x16ec00886dd0192)))))))) (q (q (q (q (q (q (q (w 0x184c34286610d22 0x26c2b5868f0c9e 0xa240a38781034a 0x1aa403987b707fa) (w 0x1ce00e8ac500f2 0x157c2528261072d 0x3c60d281c68193 0x16ec095814d01c1)) (q (w 0x1ec208ac56b0d22 0x9e418f83490192 0xea404d8379022a 0x1aa407887810f6e) (w 0x51c00883db07ce 0x11f434283fd0512 0x1184247848b08f6 0x2b142b5868f0c9e))) (q (q (w 0x7403c8073034a 0x20cc1278b4a80e7 0x15ac348859d0c06 0xb2400785828193) (w 0xd6430d82ed087e 0x2a4514830f06b6 0x50c08a86b1014a 0xe9c1dc83b10756)) (q (w 0x1a442dd86030106 0x1a3433b868f0c26 0x1bac3d48ac50ad6 0x1e943b886a90136) (w 0x441fe8289028e 0x7403c844901b6 0x164064408380e6 0x15ac34885bb0256)))) (q (q (q (w 0x26c1c182788137 0x51c00883db0d52 0xf7c3b883fd0512 0x74039808301b6) (w 0x7656280790892 0xb6420f80bb0ebd 0x287c1bd83cd065a 0xb40758125014a)) (q (w 0xff4144814707b6 0x1b143b288bf0eaa 0x110402b8059125e 0xf6c14588bf037a) (w 0x16ec3ae8765076a 0x1a3c32786130d22 0x24bc36287610ad2 0x1d740c88ac50022))) (q (q (w 0x4403c892f0d8a 0x60c1454073803a 0x109408980450282 0x11600886c50876) (w 0x118402281910515 0x1e400e875d00e6 0x11610e8156803b 0x27940b3803f0125)) (q (w 0xfe2b586910bea 0x2bfc158844d0605 0x193c42e8a8680e7 0x99a03cc56b0d1e) (w 0x62c5e840838a26 0x2a8c20680250127 0x1b0c28c86d70162 0x118400884250d9e))))) (q (q (q (q (w 0x11f423d800d08ee 0x65c1e740b18d82 0x11843a4873f0a32 0x11f423d800d08ee) (w 0x257c00840bb8d82 0x11ec006801107b6 0x52064c6c108fa 0x2c406440dd81ba)) (q (w 0x14640c883ce8163 0x3423b84610e92 0x326360847d08f6 0x2d3c3ae857b0119) (w 0x11ec23e801d0986 0x1464360847700ee 0x32423e847b001a 0x262058c6c10162))) (q (q (w 0x146435a81370692 0x44058809987b6 0x1b0423e847b001a 0x44c25380be8163) (w 0x1b1460b86d6817f 0x9d45cc40c98d9e 0x103c20882a30ab6 0x39c15140eb90e2)) (q (w 0x2c0c2b680d10fd6 0x740f780eb07ea 0x14642028871017e 0x3423b801107b6) (w 0x2c4360847d08f6 0x2941c18a28803b 0x340798151024a 0x44360847d08f6)))) (q (q (q (w 0x2c6360847701b6 0x32cc3b280251545 0x1fe405d80c90162 0x11dc2308519099a) (w 0x1b0423e847b001a 0x74354801d0022 0x1fac42f8014803b 0x2662028098804b)) (q (w 0x1082058c2bd0d95 0x6cc0f783070b0e 0x1b0420885708177 0x2fe1b881130db2) (w 0x602064c265101d 0x176c2358a5d0082 0x11542278249064e 0x74412681a5076a))) (q (q (w 0x3243c2837101d2 0xdc2020c0bd034a 0x1b04064c5710822 0x20b2020c04101a3) (w 0x36e2fe86010b6a 0x2f406d88330071 0x16cc43182d3034a 0x90447e85bb0ca6)) (q (w 0x10409d81a5017a 0x3443df4039817e 0x31c3a540398072 0x11841ef851b032e) (w 0x1d4400186c10e9a 0xff40a380390ea6 0x123a020c2890073 0xed40cb88b90efa)))))) (q (q (q (q (q (w 0x1b5a01cc03905a2 0x1d443df87e91516 0x20ca01cc0410072 0x1b22020c6030b3a) (w 0x2fe29783bb0a32 0x21201cc03904fa 0x176428d821b0cb2 0x225a063c4a9046a)) (q (w 0x39e35c8939076e 0x180c17685ef042d 0x117c31d802d0ca6 0x1e143de8155140e) (w 0x1b6405f87bf034a 0x3ae01c879515fa 0xb4413188451405 0x2902078cafd0db2))) (q (q (w 0xcb451486bd04a6 0x18e1b083cd00c6 0x1e140318b350c29 0x160a089c3750efe) (w 0xcb428f8a41052a 0x129461a86750abe 0x1ee41ed87b30692 0xb2433d8100822b)) (q (w 0x1e1403181130c26 0x18e1ba877f0f7e 0x1f3c30786770129 0x4062fd85fd0bfe) (w 0xbb416486630b05 0x1ecc08a81ef0202 0x3c43a9877f00c6 0xed4075837506f6)))) (q (q (q (w 0x1b640d280bf0f7e 0x18e01c879515fa 0x137443580c70449 0x694078875300c6) (w 0xe43ca8afd0db2 0x1d4a031c0bf0f7e 0x31e57e86d911d6 0x3ae11387eb06e1)) (q (w 0x2141de839d001d 0x180c06380eb0efe 0x193433b86530bea 0x39c3df83b5091e) (w 0x1e5457e86d9034a 0xb444aa8752801f 0x1b640d2800f0ca2 0x1efc3ca83b515fa))) (q (q (w 0x12a411a8302801f 0x3c26e886b044a 0xe4031843f0882 0x9f4007c0bf0f7e) (w 0x194c047857c80c7 0xed446e848f0a3e 0x1b0423081970f26 0x276401c8063010b)) (q (w 0x139c3c9408f801e 0x23c26e88c10502 0x3e01c800f00c6 0x1045bc87370249) (w 0x194c02c86030b76 0x1ef4230848f14ba 0xe605a81a10f0a 0x2072031c0b50619))))) (q (q (q (q (w 0x9fc43285e902f6 0x23e05a81a1101e 0x180c2dd859d07fd 0x1adc18c8738818f) (w 0x186c1938607127e 0x31c30a86530dba 0x157c1a484c303de 0x1ecc047826104ca)) (q (w 0x2d41da87850f7a 0x18e0d080630ea6 0x180c2ce842b0505 0x123c52e865300b2) (w 0xc9a047c0b50342 0x282449f80c7859a 0x1d0400f85fa81cf 0x39c0bd873902f2))) (q (q (w 0x12b4047846b0c36 0x6843c287bd00c6 0xff453280b5076a 0x2fc3df83db0dea) (w 0x2d6418f89bc803f 0xfcc581833901c6 0xe420c406387b6 0xfd403186d90fbe)) (q (w 0x1bd41da801f1606 0x1e5405f87bf07b6 0x8d42a68072803f 0x1efc1da83db0072) (w 0x2994112886b0952 0x1efc26e86f507fa 0x33c33e801480e7 0xed401c408f87b6)))) (q (q (q (w 0x23c36c87df1112 0x1cc58183f5044a 0xf6c00f80bf0f7e 0x115c22c84510f2a) (w 0x1b0200fc00f0dea 0x2aa01cc52f0076 0x9f4001803b9056 0x3e007801f05d2)) (q (w 0x7e3ef835306d1 0xd5c1ac83310c35 0x16cc30689eb0256 0x1b0428d83de80e7) (w 0x108c1ed89bd011f 0x294c581801e81c7 0x7e00183db0846 0x104c4608b5f0f15))) (q (q (w 0x38c4a6878a81cf 0x1d22073c00f01ce 0x1b3c36087e90192 0x39e00780e71516) (w 0x39a027c04f0dad 0x1dd43d540e7929a 0x3e00780e701d7 0xbaa073c15f0681)) (q (w 0x222078c2c3003e 0x1cfc131808981e6 0x38c0c887590192 0x2192064c27d0d82) (w 0x1b9c0ce80e381e6 0x1d14161826317b2 0x6444eb80728203 0x1bbc37883b5062a))))))) (q (q (q (q (q (q (w 0x115c05e8c8b0586 0x1dc080844f08aa 0x15bc26e827b01a2 0x9f406480f113b2) (w 0x2c2039c00f0006 0x1cc36282c3003e 0x39c2b74073801e 0x1bac3d1878b030a)) (q (w 0xb0c01c808f003e 0x1e9436787710f4e 0x3c039875d0006 0x4dc04c851c803f) (w 0x3c3b380bf0073 0x115c2c74073803e 0x1cc3ca8767011f 0x7e00f800f0f56))) (q (q (w 0x9608b82df0049 0xf601e80690ea5 0x7c00780698ece 0xc2200fc01f129a) (w 0x29943838b030012 0x47c1fe879507b6 0x1d9c3d5808f0013 0x1d9a039c01f001e)) (q (w 0x28c039408f8586 0x2a2c0078767003e 0xe43ca400f803e 0x7e0ce82630112) (w 0x1c402f837f010d 0x2c59d8239037e 0xb7c17a89ef1262 0x7c3a9802511fe)))) (q (q (q (w 0x1ad437a87ab0db2 0xcb4520400b8586 0xc5c02c89d4803f 0x2e569800a804b) (w 0x1040958059049d 0x180c2dd81a50c86 0x1efc1da89cd0ca6 0x1ef43c287ab0ece)) (q (w 0x17bc6484039801e 0x2a42a4858b05da 0x16ec0d280390172 0x1efc4e686530c06) (w 0x1ef43c287ab0ece 0x2fc36c800b001e 0x26004800b8eea 0x1ae41f6816f00d5))) (q (q (w 0x6d42df88250cc2 0xbec32986490c8e 0x884128818b0912 0x1ad449884610f72) (w 0x1ef40078a4305b6 0x30c3df83b50f0a 0x2c3d580090dea 0x1c143ca40098ece)) (q (w 0x3c1fe8a650922 0xed40d0800b023e 0x2c03187948073 0x17c382849080bf) (w 0xe41da81a1001e 0x1d4a01cc7bf0f56 0xe437a405f8892 0x23c05f87750012))))) (q (q (q (q (w 0x4f406584208013 0x2ca432940398282 0x1efc1da81970922 0x1eac005800f00be) (w 0x263ba80bf0012 0x282a005c2ab0da1 0x93a02fc00303c6 0x167402f87590082)) (q (w 0x23d432980590c06 0x1e443b488bf0c86 0x1060c88793076a 0x192202fc26301c5) (w 0x3c02088bf0426 0x7d431640638012 0x1ec402f8ae70ea2 0x13a02fc0030556))) (q (q (w 0x4ec098404f8512 0x13c3a882ab0f62 0x644020805f0eca 0x108c007819100c6) (w 0x2143ac40418012 0xc3c784e70586 0x1045ec80bd0f26 0x2a020c0090846)) (q (w 0x240078873062a 0x1b12027c6d7076a 0x13c02fc093032e 0xbc40058008809f) (w 0x124432488250f9e 0x1b4c27386d5001e 0x1b5c1da80090006 0x2ecc02780c500be)))) (q (q (q (w 0x2e00483fd0082 0xfc4314865b0681 0xaac2b787a3062a 0x1e2c40880030f4a) (w 0x3c00584270846 0x13b43d6400b8012 0x90c312400f89ce 0x22020c959029e)) (q (w 0x1d12005c00b0ae2 0x2a2c004404f81fe 0x26004827d0016 0x1eaa005c8350f71) (w 0x27447f4063807a 0x1e844568753141a 0x2416186f5033a 0x89401e87ab076a))) (q (q (w 0x1d9c3df87a1106a 0x1e8201ec6d90012 0x1e52005c0090016 0x694363406b8052) (w 0x1efc00487a100e3 0x2e01e86d90016 0x1b6400488b70f41 0x2b7201ec03d0ea6)) (q (w 0x129400487a10666 0x11844b2851b0f66 0x2c94360851f01ea 0x1e8441a87b9044a) (w 0x1eac36c87bf0012 0x722005c03d0016 0x92c3d985e106aa 0x14545b9832f123a)))))) (q (q (q (q (q (w 0x15c19987bd0f0a 0x2c05a869d0246 0x11a436c819101ea 0x1bd201ec0090f42) (w 0x1994323803d011e 0x18e431a87dd0b76 0x11a436c87b903fe 0x1e8441a80090f42)) (q (w 0xf63b380630012 0x5f40bf822f00f5 0x18645d68a07088e 0x11a43de8785065e) (w 0x13fc2e386470b4e 0x4bc31c87dd00b6 0x1f5c3ea8a4f0a6e 0xccc07a846900da))) (q (q (w 0x243d087850f72 0x1b6401e87ab034a 0x16e00487a1106a 0x1454403807d0ea5) (w 0x1b6407a83670dea 0x1ee402d803d0016 0x2e00487a1106a 0x1e843b38ab5115d)) (q (w 0x4e201ec7bf0012 0x62c37a405b8e2a 0xf63b3803d0586 0x247433283af055d) (w 0xcbc199824b0c6a 0x18e3d08785051a 0x1bd40c586b50f72 0x145416184690f66)))) (q (q (q (w 0x14f400487a10ece 0xdc43a9403d807a 0x1e8401e80e9020e 0x33c06e403d8012) (w 0x89401b886a80db 0x156c1c040738f7e 0x7bc29a829b1446 0x160c28f8c310f72)) (q (w 0x191c33087dd08d2 0x1efc1da891b00e6 0x243d080a10ea6 0x414499407b807a) (w 0x87c1cd889907b2 0x1e1419987c5051a 0x1f741da87a108d2 0x1d4c438807a810b))) (q (q (w 0x243d0803d0142 0x9d420a8b9880f7 0x7bc14d82a10ab6 0x183c03980850f72) (w 0xed448d86470c96 0x2843a981a10f7e 0x1ec00487a1007a 0xf4050875310e2)) (q (w 0x18a03dc0090f42 0x14543d9837101d2 0x1ec04087b90a7a 0x1d4c23481a10016) (w 0x243d0803d0142 0x14541a4838080f7 0x20342be811d0a62 0x1d4a042c519138a))))) (q (q (q (q (w 0x1e8401e8087907e 0x16a044c7bf0012 0x16e0d4830100de 0x19dc02d82930d71) (w 0xc8c06c891b0c9a 0x1bd424087a1007a 0x1cc3df83b500f6 0x16e00480890016)) (q (w 0x98c00488430f41 0xf40cb803d0ea6 0x1bd4403805a807b 0x21201ec03d00f6) (w 0x1a43d5405b90e2 0x28437a4069807a 0x2403487530f42 0x12841be896480d3))) (q (q (w 0x6b421783bf0936 0x2c01e87ab00d2 0x1a600487a100d6 0x17fc33b8073012d) (w 0x240dc87670f7e 0x2c01e87ab00d2 0xb1c0f780ae80e7 0x1cc17782c90156)) (q (w 0x1d9c37a81890f7e 0x1a400587950372 0x6dc35c803d0f56 0x2c3ca842f055a) (w 0x1ce01e87ab00d2 0x1cc21080cf0b99 0xf43d58795085e 0x42c21040738016)))) (q (q (q (w 0x1cc0d68039055a 0xf43d58795085e 0x1e84014800b00d2 0x1ac034805b0012) (w 0x952005c0090f42 0x10a01ec00b0012 0x150202dc00b0012 0x3e40778c3d0b16)) (q (w 0x252c0094069958e 0x2c01e805b0052 0x1ee1b786cc80e7 0x2d4004830d0e8d) (w 0x4241b340858336 0x25ac3a640898012 0x2c00180850112 0x1ce039819b016a))) (q (q (w 0x216155894b05c9 0x2c00480898052 0x16e01e807300b6 0x7cc03e8433052d) (w 0x24005894b05ee 0x1ea039c05b007a 0x1cc00580090112 0x2a02dc05b007a)) (q (w 0x16e02d803d024e 0x261a039c1971569 0x1434216829702d2 0x16e01e800b00b6) (w 0x714360851b04b5 0xf4042874500fa 0x2c021802900b6 0x13c36540098012))))))))) (q (q (q (q (q (q (q (q (w 0x2c13e8008807b 0x2e2d685a88013 0x13e19b805706b9 0xfa02dc01d0011) (w 0x8e00484f10046 0x6940ce807f04d9 0xf9c03a83dd0046 0x1822011c009003a)) (q (w 0x1e41bd86b702b6 0xffc04d802d0152 0x1ad43ad81a5127a 0x7403a84db03de) (w 0x180c1da8b1307ce 0x184c348859d0b76 0x73c011868f0c9e 0x13c4555868d0cee))) (q (q (w 0x1a2011c0090022 0x2d41a1812b00b2 0x1a442dd8b1309e2 0x24555868f0c9e) (w 0x8c170879e805b 0x1dea011c009003a 0x2400e82c30e56 0xfc029875a807f)) (q (w 0x13a4589801d0e8e 0xf3403c403f8012 0x13a4199819f005a 0xed458986130d0a) (w 0x2a54347864f117e 0x27c3ad402d8012 0x1184016803f141a 0x7400883e71546)))) (q (q (q (w 0x19dc0e786910c06 0x13a454a83b50d1a 0x8e0c880090046 0x4401180750f3d) (w 0x2012011c009003a 0x8e0118009003a 0xf9c011825d0d99 0x8e0048011003a)) (q (w 0x1caa016c3290eb5 0x63c3a3809b12aa 0x180c278802d15e2 0x1db43ce8aab0d22) (w 0x8c3cd8009003a 0xb201fc009003a 0x1db43ce84f10332 0x14e0118009003a))) (q (q (w 0xb3412682a90375 0xb40c7887b05e6 0x1a442dd860309e2 0x1e7455586850cc2) (w 0x2a4004801d0eda 0x8c01f80530172 0xb603a80108047 0x22011c0090046)) (q (w 0x16c3e9403f8266 0x1e7a011c0090046 0x743664053803a 0x1e6004802300d3) (w 0x2203fc0230a16 0xd8c12e408580d2 0x1e4004807f0dae 0x743cd40238046))))) (q (q (q (q (w 0x16c046879680f3 0x743a3407f8012 0x1dc004807f0113 0x2400e81b080ff) (w 0x8c03f8089011b 0x18c403c407f8012 0x1fe011807f0012 0x3232047c01d0f39)) (q (w 0x1e645268681073e 0x1e400484ef003a 0xb84011807f0012 0x743ad407f8012) (w 0x26600e87968127 0x8c29e801d01ad 0x1114264409b8012 0x1cdc42082230452))) (q (q (w 0x4943fb805901c2 0x16ec34286610b3a 0x242748a950d22 0x2761cc800880b3) (w 0x20ca02cc18f00b1 0x16743018059031e 0x26c03f8a950d22 0x166004808f0012)) (q (w 0x257204fc01d0ed9 0x164440c873b008a 0x23404e81a501ee 0x1a442ce84e904c6) (w 0x2404f808f152a 0x22402d8284808b 0x23c04f803f008a 0x16405480b90012)))) (q (q (q (w 0x1fc011809b013e 0x1d4009403f8012 0x22009c0090722 0xcc00940458b3e) (w 0x1140a4800909d2 0xfc19580090a7a 0x4e004807f0046 0x4c2858023810a)) (q (w 0x8c019825c807f 0x4c004803f09d2 0x8e00e87988027 0x13ca019c01d0dd1) (w 0x4c0048b8f0176 0x11602a8462807f 0x15602d80130f3e 0x444210808b0029))) (q (q (w 0x15201cc039021a 0x22202cc00909e2 0x20ac0f8812d0546 0x36403689870ef6) (w 0x26f43b9855d014a 0x44217853d05d2 0x1b600984630012 0x1b43ad88770745)) (q (w 0x15402c80130f36 0x77a02ac009003a 0x4421788fb02c2 0x15400980090f36) (w 0xe601c801280ab 0x2404c805b00a9 0x16603a800880ab 0x15202dc0810025)))))) (q (q (q (q (q (w 0x1aaa016c009005a 0x2545038b79018e 0x1b74247849108ca 0x8c08f8001032e) (w 0x14c1da81ef0026 0x1a4430183e700b6 0x193c30986870f9e 0x15ac34686770d1e)) (q (w 0x24044803f0012 0x12401b4023828e 0x8c00980090112 0x2403a84c3005a) (w 0x180c025802c8047 0x8c26185670d22 0x1ad404940238012 0xe2011c0090046))) (q (q (w 0x4c0d583a3084a 0x2403a8022805b 0x1032011c0090022 0x24011807909d2) (w 0x6dc357403780b2 0x146c16080970936 0x24022805300fa 0xdc0098797085e)) (q (w 0x159434686770eb6 0x8c02c807909d2 0x2dc05640378012 0x642328ac708d6) (w 0x1ba40c188771546 0xba401680d70746 0x1674309864f006e 0x13a42b286910d1e)))) (q (q (q (w 0x402c879d00f2 0x240118013023e 0xb1c1a486268033 0xb24406811d0a2a) (w 0x146440386e90e82 0x1bc25c402d8eb6 0xde06c81a90272 0x92422086dd0b5d)) (q (w 0x2b1c5518a87049a 0x1ba40d086ab0e82 0xa4c3578301006e 0x12040168053076a) (w 0x1d1c3ce811f0002 0x1a4430180130032 0x1a3433b868f0c9e 0x8c03c84e90aca))) (q (q (w 0x602c875b0012 0x1e5c022802b0075 0x16400980230002 0x28340c181c68003) (w 0x1d1c152800905ea 0x417480d70032 0x24011800500b2 0x1fe4000c009003a)) (q (w 0x1403a804c800b 0x2e643dc40098002 0x24741c381dd065a 0xed408384690bda) (w 0x1bd413882610342 0x1eaa009c001058a 0x1efc3a980130fca 0x20e4143876b0242))))) (q (q (q (q (w 0x37c0ea85150a86 0x1d9a009c36f0002 0x1400480130932 0x1a2004c001099a) (w 0x2bfa009c00900ea 0x5200cc00104e6 0xf0c11d821501a6 0x2aaa011c00104de)) (q (w 0xae03a879f1646 0x145401584cd04d9 0x400e801307ce 0x21ec5488b4a8057) (w 0x29403381e709d2 0x8ec26d826d0b02 0xac1ee802f099a 0x41f38013003a))) (q (q (w 0x1b6453282968027 0xae1fe80130012 0x4190805d0f7d 0x209c65589cc805b) (w 0x1f8c2dc864f0bf2 0x3cc1688a710be6 0x16dc33b8016806f 0x9a4126845908a2)) (q (w 0xdc4858643104e 0xed40d280f305a2 0x297c0278a1e802f 0x116422886610c1e) (w 0x155405985f90bfa 0xdc00b87c30e7a 0xb1437a83b505a2 0x1ef403b87b9044a)))) (q (q (q (w 0xac01680230ea6 0x419080130ece 0x86c06a8786802f 0x8440eb85570032) (w 0xf6c00980170952 0x426680010642 0x5e009832101d6 0x6628a80710f7d)) (q (w 0x643dc802f010d 0x2436c85150f7e 0x4c3b380170f42 0x16c413340198002) (w 0xccc12f800b0bf2 0x329407d87b9044a 0x1bd43df89650ea6 0x145428d85810d52))) (q (q (w 0x1ef400c87ab058a 0x1e8400486d90f0a 0x40098767002e 0x2e00084cc8013) (w 0x1b32004c2ab0012 0x1ca009c001009a 0x1c9c0234017820e 0x660f682070416)) (q (w 0x8e00a80650465 0x1602015c0110db1 0x4030820b03d2 0x19409a820a805b) (w 0x33401680150046 0x91c46f402d8002 0x3340118061041e 0x762011c00103aa))))))) (q (q (q (q (q (q (w 0x542c1847d08f6 0x91c10281e903f6 0x33429f85450a3e 0x19dc2c0800103aa) (w 0x8c10184910c9a 0xb1437a84570342 0x89400080090f2a 0x8440164023876a)) (q (w 0x2400887bf0046 0x4009851503aa 0x42011c0090056 0x13343b3402b8012) (w 0x8e00080230056 0xac011800900d5 0xe601586968047 0x28b201dc0010589))) (q (q (w 0x3b432985910c06 0x23d432189cd00ae 0x1bd45f48457004a 0x1dc3b381a50076) (w 0x243ca8023023e 0xac1da87530f7a 0xaac00084cd0072 0x9601480428047)) (q (w 0xa1a01cc0db15e1 0x4072403f8002 0x11e000826e808b 0x1602024c0011099) (w 0x4319404b8002 0x1e0008006809b 0x1aa2027c0011029 0x401740538002)))) (q (q (q (w 0x1560008836805f 0x37a02bc00106e5 0x401840598002 0x16e00081d48063) (w 0x19a02ec00103a5 0x410140658002 0x6000823a80cf 0x1a62fc85b10105)) (q (w 0x1e52035c0250645 0x2643d5406d8022 0x8c038c77500df 0x1b4014802b0f42) (w 0x1ba011c2ab0012 0x6203cc6cf06ee 0x1e4c36580570522 0x8c000805b0012))) (q (q (w 0xe2c14886d68033 0x64014801317f2 0x16c023804b03ce 0x79c1c540198046) (w 0x1fe14880578096 0x3a43018c470539 0x11c2b38b770d22 0x8c0328001014a)) (q (w 0x1a5c13d80568103 0x8c02d80470102 0x1fc3b240198032 0x8c02d80470016) (w 0x9c0e640198032 0x79c026829b12ae 0x16c023802b0096 0x15a013c0230002))))) (q (q (q (q (w 0x9c13d804700b6 0x1c240e640278046 0x240f3804d0536 0x8c000805b008e) (w 0x79c548402b8096 0x13940258b4b10f6 0xa403580130f36 0x4052802f0012)) (q (w 0x9c01180650032 0x2c10440018056 0x601380010012 0xfa004c01100d5) (w 0x1922009c04500ba 0xc5422b86670b2e 0x8e18d85968033 0x1d9a010c0210095))) (q (q (w 0x96436c402780ea 0xbe1ee87528057 0xfe00088090f65 0x29ca022c0430f41) (w 0x16421783fb0062 0x2c3b340318002 0x1ecc00e803e8097 0x26ac019403f8002)) (q (w 0x15e04484e1009b 0x15c03d80bf0f7d 0x18a02bc03f0076 0x1e40cb86f508d2) (w 0xbc01881070076 0x15c1fe802b00ea 0x1340444031807e 0x13601d803f09be)))) (q (q (q (w 0x1603d80050db1 0x5c03c404d809a 0x10bc3b94057809a 0x1d4017804900ae) (w 0x14f402683fd0056 0xae00083e70062 0x13c2c6402f8022 0x14bc28c8579001a)) (q (w 0x226a006c0fd00a2 0x30419b86490046 0x46c47186230922 0xc5426f84571062) (w 0x1040374023876a 0xec37a81890046 0xd24174800d0f7e 0x43de803f0986))) (q (q (w 0x1b40048029005e 0x2bc404440098056 0x1a44301801100ea 0x2401f84e10aca) (w 0xd5c0ed801e801b 0x123c1878a7308c2 0x1bd4308864f00aa 0x29c401b85f10be6)) (q (w 0x6941da8753023e 0x137c00080bf0f7e 0x157c3df806f04c2 0xd241ed80bf0eea) (w 0x1e84004803f0986 0x1c200fc001001a 0x1e8400f806d0072 0x1d4c3de800900ee)))))) (q (q (q (q (q (w 0x17e4655401f801a 0x11a41fb8b190c2e 0x95c003402b85a2 0x2c6430b85b10122) (w 0x69407d84690056 0x138c12f87ab000f 0x7c1fe802900fa 0x1dc004800d0ea6)) (q (w 0x52004c001007e 0x7b463a400d9242 0x360238013001a 0x26aa004c0530011) (w 0x1d1c01d803309e6 0x4403a8001003a 0x2408787b88027 0x6434f40158f42))) (q (q (w 0xec37a82e70342 0xed40028281062a 0x21ac3df87b300ee 0x4c00a80090f72) (w 0x4c3d080710002 0x560098014800b 0x2ed200cc2d113e5 0x95c2a581c3014e)) (q (w 0x1f8c2da890d104e 0x3cc3e185f90bfa 0x1d4c03b877500de 0xf1c37a87bf0012) (w 0x54435811f0076 0x400987a1000a 0x80454d897c800b 0x84016806103fa)))) (q (q (q (w 0x243dc85290366 0x4c36c800507fa 0x274400d84b2802b 0x61c20183190aa6) (w 0x192c3e787dd0c1e 0x11a448d86490c8e 0x1d4c00dc3b5020e 0x1443587b30f7a)) (q (w 0x400980150f7e 0x16c401a8860802b 0x1e23480071632 0x1d4c002801507ce) (w 0xa0200ac01300ee 0x1400480150052 0xff403e40158026 0x1d4c00a87ab000a))) (q (q (w 0x42002c0010026 0x40c0008349001a 0x1ee2006c005008e 0x14023800d0206) (w 0x10c409f40058012 0x1584545807a8013 0x164004400d800a 0x1e3c00b87928013)) (q (w 0x341b68009007a 0x1454c827d0006 0x4e24c80048013 0x2600480290019) (w 0x1e3c3c980730f15 0x2a6413e8003001a 0x240748013000a 0x9454580048013))))) (q (q (q (q (w 0x15ba004c0050012 0x26002800900ce 0x15c4367801b14c9 0x137c36a85611296) (w 0x9f436b80030da6 0x1b2c00080050da2 0x1aea006c0090d86 0x1b3c02f80230076)) (q (w 0x1b4c36a8025129a 0x1413e86d70006 0x2400680010da2 0x4a418987028013) (w 0x92c2d8860b104e 0x25dc07d833d065e 0x1ea415c86f30086 0x138c4a5803b13b2))) (q (q (w 0x1ec43a887b70f76 0x408f80770006 0x4e5a88036801b 0x3d455a80070e99) (w 0x10c0d280770006 0x9f400685710846 0x1a2003c0050012 0x3ec199825f067a)) (q (w 0x1e943d382b90dd6 0x10b401d87970e92 0x3c00385710846 0x47c03b8003001a) (w 0x4002827d0012 0x1b042058012800f 0xc3c983490dce 0x120421b803b0002)))) (q (q (q (w 0x243a2827d023e 0x3600380050ae2 0x343c5894d00f9 0x400280070e8a) (w 0xec00c86f2800f 0x1413e8007034a 0x1184334400d8012 0x69400683b50d82)) (q (w 0xec36f400d8012 0x1d2c3a687510046 0xc13e800d0e9e 0x240d28007000a) (w 0x39c375400d8002 0x1e9c2b7803b0572 0x944a687a50f46 0x47c03b80050006))) (q (q (w 0x400680070012 0x9c3ad400580a6 0x2c00e806d000a 0x1c002804a800f) (w 0xf9c008804a800f 0x2ad2003c007000a 0x11436288f901f6 0x15844ec84990076)) (q (w 0x9f43b280030ec2 0x1d7439f8005000e 0xdac4e74003800a 0xec37086c108ae) (w 0x9454586c50322 0x1d7c1da80030eb2 0x1d74003827d0eca 0x60298001000a)))))))) (w 0x44a6894b0411 0x58007000a 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h20 h28 h36 h44 h58 h59 h62 h64 h79 h81 h92 h100 h110 h122 h123 h126 h127 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u127 (R u126 (R u121 Z3132 121) 126) 127)
  have u118 := (R (R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126) u128 128)
  have u94 := (R (R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126) u128 128)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u86 := (R u118 (R u94 (R u85 Z1111 85) 94) 118)
  have u30 := (R u94 Z1500 94)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have good : Claims4 f s2721270 := ⟨⟨⟨⟨⟨(R u1 Z7 1),Z1027,(R (R Z2191 u44 44) u59 59),Z3618⟩,⟨Z372,(R (R Z1312 u28 28) u58 58),Z2435,Z3835⟩,⟨Z528,(R u37 (R u1 Z1672 1) 37),Z2686,Z3997⟩,⟨(R u15 Z749 15),(R u101 Z1935 101),(R (R u127 (R Z3261 u125 125) 127) u128 128),Z4095⟩⟩,⟨⟨(R u1 Z43 1),Z1129,Z2250,Z3670⟩,⟨(R u65 Z449 65),(R (R Z1392 u92 92) u123 123),(R (R Z2487 u110 110) u128 128),(R Z3900 u20 20)⟩,⟨Z576,Z1756,Z2812,(R Z4028 u20 20)⟩,⟨Z793,(R u101 Z1996 101),Z3351,Z4130⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1169 85),(R u37 Z2278 37),Z3746⟩,⟨Z477,(R u126 (R u94 Z1539 94) 126),(R Z2591 u122 122),Z3923⟩,⟨(R Z616 u92 92),Z1808,(R (R Z2881 u54 54) u64 64),Z4051⟩,⟨(R u21 (R u1 Z836 1) 21),Z2051,Z3460,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨Z175,Z1235,Z2382,Z3784⟩,⟨Z503,(R u127 Z1588 127),Z2649,Z3946⟩,⟨Z698,(R u37 Z1873 37),Z3052,Z4072⟩,⟨Z956,(R u121 Z2102 121),Z3560,Z956⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1038,(R Z2196 u59 59),Z3651⟩,⟨Z403,Z1341,(R Z2457 u44 44),Z3860⟩,⟨Z532,(R u101 (R u65 Z1698 65) 101),(R Z2696 u100 100),Z4009⟩,⟨(R u15 Z780 15),(R u37 Z1959 37),Z3319,Z4114⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1133 21),Z2256,Z3712⟩,⟨Z462,(R u94 (R u85 Z1478 85) 94),(R u121 Z2516 121),Z3904⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1761 u100 100),(R u127 Z2837 127),Z4035⟩,⟨Z814,(R u36 Z2016 36),Z3401,Z4137⟩⟩,⟨⟨(R u65 Z118 65),Z1191,(R u101 Z2317 101),Z3759⟩,⟨Z484,Z1553,(R Z2616 u59 59),Z3927⟩,⟨(R u15 Z622 15),(R Z1814 u100 100),(R u118 Z2889 118),Z4056⟩,⟨Z883,(R Z2058 u100 100),Z3488,Z883⟩⟩,⟨⟨(R Z189 u100 100),(R u57 Z1248 57),(R u15 Z2389 15),Z3792⟩,⟨Z512,Z1606,(R u36 Z2655 36),Z3951⟩,⟨(R u94 Z709 94),(R u101 Z1890 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4081⟩,⟨Z968,Z2135,Z3569,Z968⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1046 21),Z2203,Z3656⟩,⟨(R u1 Z411 1),(R (R Z1366 u28 28) u59 59),(R (R Z2461 u44 44) u64 64),Z3864⟩,⟨Z547,(R u36 Z1723 36),(R u37 (R u21 Z2719 21) 37),(R Z4019 u20 20)⟩,⟨(R u15 Z784 15),(R u37 Z1969 37),Z3325,Z4118⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1144 21),Z2265,Z3718⟩,⟨Z469,(R u85 Z1490 85),(R (R Z2562 u54 54) u58 58),Z3909⟩,⟨Z598,(R u36 Z1771 36),(R u127 Z2841 127),Z4040⟩,⟨Z818,(R u36 Z2023 36),Z3432,Z4144⟩⟩,⟨⟨(R u65 Z130 65),Z1213,Z2333,Z3763⟩,⟨Z492,(R u15 Z1559 15),Z2630,Z3932⟩,⟨(R (R Z668 u69 69) u79 79),(R u36 Z1831 36),(R u57 Z2925 57),Z4061⟩,⟨(R Z906 u20 20),(R u57 Z2067 57),Z3500,(R Z906 u20 20)⟩⟩,⟨⟨Z286,(R u121 Z1268 121),Z2409,Z3824⟩,⟨(R u15 Z517 15),(R (R Z1631 u28 28) u64 64),(R u36 Z2664 36),Z3955⟩,⟨(R u15 Z729 15),(R u101 Z1898 101),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4085⟩,⟨Z972,(R (R Z2143 u44 44) u58 58),Z3577,Z972⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1066 85),(R Z2219 u123 123),Z3663⟩,⟨(R u65 Z440 65),Z1384,(R Z2483 u110 110),Z3872⟩,⟨(R Z559 u79 79),(R u36 Z1728 36),(R u126 (R u118 Z2793 118) 126),(R Z4024 u20 20)⟩,⟨Z788,(R u101 Z1985 101),Z3333,Z4125⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1159 85),(R Z2273 u100 100),Z3724⟩,⟨Z473,(R u94 Z1532 94),(R u118 Z2573 118),Z3915⟩,⟨(R Z612 u92 92),Z1782,(R u127 Z2852 127),Z4044⟩,⟨Z822,(R u36 Z2030 36),Z3437,Z4151⟩⟩,⟨⟨(R u36 Z156 36),Z1217,Z2344,Z3776⟩,⟨Z498,Z1580,(R Z2645 u123 123),Z3937⟩,⟨Z684,(R (R u36 Z1840 36) u44 44),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4068⟩,⟨Z929,(R u57 Z2080 57),Z3517,Z929⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),(R Z1282 u81 81),(R u127 Z2416 127),Z3830⟩,⟨Z521,(R u94 Z1646 94),Z2678,Z3983⟩,⟨(R u15 Z737 15),(R u37 Z1907 37),(R u127 Z3257 127),Z4089⟩,⟨(R Z983 u81 81),(R (R Z2168 u110 110) u122 122),Z3614,(R Z983 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1031,(R (R Z2193 u44 44) u59 59),Z3619⟩,⟨Z400,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2437,Z3854⟩,⟨(R u15 Z529 15),(R u37 (R u1 Z1677 1) 37),Z2688,Z3999⟩,⟨Z777,(R u118 (R u101 Z1937 101) 118),(R u127 (R (R Z3263 u123 123) u125 125) 127),Z4096⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1130 21),Z2252,Z3680⟩,⟨(R u65 Z450 65),(R Z1393 u123 123),Z2488,Z3901⟩,⟨(R Z587 u44 44),Z1757,Z2813,(R Z4030 u20 20)⟩,⟨Z794,(R u101 Z1998 101),Z3352,Z4133⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1170 85),(R u37 Z2281 37),Z3749⟩,⟨Z478,(R u126 (R u94 Z1542 94) 126),Z2594,Z3924⟩,⟨(R Z617 u92 92),Z1810,(R Z2884 u64 64),Z4052⟩,⟨(R u21 (R u1 Z842 1) 21),Z2052,Z3463,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨Z179,(R u57 Z1239 57),Z2383,Z3786⟩,⟨Z504,(R u127 Z1592 127),(R u36 Z2650 36),Z3947⟩,⟨(R u94 Z700 94),(R u37 Z1879 37),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4073⟩,⟨(R Z957 u20 20),(R u121 Z2106 121),Z3563,(R Z957 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1039 u92 92),Z2197,Z3652⟩,⟨Z404,(R (R Z1363 u28 28) u59 59),(R (R Z2458 u44 44) u64 64),Z3861⟩,⟨Z541,(R u101 (R u65 Z1703 65) 101),(R Z2697 u100 100),Z4011⟩,⟨(R u15 Z781 15),(R u37 Z1960 37),Z3321,Z4115⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1140 21),Z2259,Z3713⟩,⟨Z463,(R u94 (R u85 Z1481 85) 94),(R (R Z2537 u81 81) u117 117),Z3905⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1762 u100 100),Z2838,Z4036⟩,⟨Z815,(R u36 Z2017 36),Z3412,Z4138⟩⟩,⟨⟨(R u65 Z126 65),Z1196,(R u101 Z2320 101),Z3760⟩,⟨Z486,Z1554,(R Z2618 u59 59),Z3929⟩,⟨Z651,(R u36 Z1819 36),(R u118 Z2897 118),Z4057⟩,⟨Z901,(R Z2059 u100 100),Z3491,Z901⟩⟩,⟨⟨Z261,(R u57 Z1251 57),(R u15 Z2391 15),Z3820⟩,⟨(R u15 Z513 15),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2658,Z3952⟩,⟨(R Z719 u110 110),(R u101 Z1891 101),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4082⟩,⟨Z969,(R (R Z2138 u44 44) u58 58),Z3570,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1052 21),Z2211,Z3658⟩,⟨Z429,(R Z1367 u59 59),Z2466,Z3866⟩,⟨Z548,(R u36 Z1724 36),(R u37 (R u21 Z2720 21) 37),(R Z4020 u20 20)⟩,⟨(R u15 Z785 15),(R u37 Z1970 37),Z3327,Z4120⟩⟩,⟨⟨Z87,(R u85 Z1156 85),Z2268,Z3719⟩,⟨Z470,(R u94 Z1527 94),(R (R Z2563 u54 54) u58 58),Z3910⟩,⟨Z602,(R u36 Z1773 36),(R u127 Z2849 127),Z4041⟩,⟨Z819,Z2025,Z3433,Z4145⟩⟩,⟨⟨Z139,Z1214,Z2336,Z3764⟩,⟨Z495,(R u15 Z1561 15),(R Z2641 u123 123),Z3933⟩,⟨(R (R Z670 u69 69) u79 79),(R u36 Z1834 36),(R u57 Z2926 57),Z4062⟩,⟨Z923,(R u57 Z2070 57),Z3501,Z923⟩⟩,⟨⟨Z288,(R u121 Z1271 121),(R u127 Z2411 127),Z3825⟩,⟨(R u15 Z518 15),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2674,Z3957⟩,⟨(R u15 Z730 15),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4086⟩,⟨Z980,(R (R Z2164 u110 110) u122 122),Z3578,Z980⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R u85 (R (R Z1075 u69 69) u81 81) 85) u86 86) u117 117),(R Z2220 u123 123),Z3665⟩,⟨(R u65 Z443 65),(R (R Z1389 u92 92) u123 123),(R (R Z2484 u110 110) u128 128),Z3875⟩,⟨(R Z560 u79 79),Z1729,(R u126 (R u118 Z2796 118) 126),(R Z4025 u20 20)⟩,⟨Z789,(R u101 Z1986 101),Z3337,Z4126⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1166 85),(R Z2274 u100 100),Z3742⟩,⟨Z474,(R u126 (R u94 Z1533 94) 126),(R u118 Z2579 118),Z3918⟩,⟨Z613,Z1783,(R Z2855 u117 117),Z4046⟩,⟨Z823,Z2031,Z3439,Z4154⟩⟩,⟨⟨(R u36 Z159 36),Z1226,Z2347,Z3780⟩,⟨Z499,(R u127 Z1583 127),(R Z2646 u123 123),(R Z3943 u20 20)⟩,⟨(R Z692 u30 30),(R (R u36 Z1842 36) u44 44),(R u121 Z2943 121),Z4069⟩,⟨(R (R Z934 u81 81) u86 86),(R u121 Z2093 121),Z3521,(R (R Z934 u81 81) u86 86)⟩⟩,⟨⟨(R Z323 u5 5),Z1288,(R u127 Z2420 127),Z3831⟩,⟨Z522,(R (R Z1657 u92 92) u128 128),Z2680,Z3985⟩,⟨(R u15 Z743 15),(R u37 Z1910 37),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z4090⟩,⟨(R Z988 u81 81),(R (R Z2169 u110 110) u122 122),Z3615,(R Z988 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z1036 u92 92),(R (R Z2194 u44 44) u59 59),Z3620⟩,⟨Z401,(R u94 Z1331 94),Z2439,Z3858⟩,⟨(R u15 Z530 15),(R u37 (R u1 Z1678 1) 37),Z2691,Z4001⟩,⟨(R u15 Z778 15),(R u118 (R u101 Z1941 101) 118),Z3317,Z4097⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1131 21),Z2253,Z3707⟩,⟨Z459,Z1447,(R u57 Z2490 57),Z3902⟩,⟨(R (R Z588 u28 28) u44 44),Z1758,(R Z2830 u63 63),(R Z4031 u20 20)⟩,⟨Z796,(R u101 Z2000 101),Z3357,Z4134⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1171 85),(R u37 Z2284 37),Z3756⟩,⟨Z479,(R u126 (R u94 Z1545 94) 126),Z2610,Z3925⟩,⟨Z618,Z1811,(R (R Z2885 u54 54) u64 64),Z4054⟩,⟨(R u21 (R u1 Z847 1) 21),Z2053,Z3465,(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨Z181,(R u57 Z1242 57),(R u15 Z2386 15),Z3789⟩,⟨Z505,(R u127 Z1597 127),Z2652,Z3948⟩,⟨(R u94 Z703 94),(R u37 (R Z1888 u5 5) 37),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4075⟩,⟨(R Z959 u20 20),(R u121 Z2109 121),Z3564,(R Z959 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1040 u92 92),Z2200,Z3653⟩,⟨Z405,(R (R Z1364 u28 28) u59 59),(R Z2459 u64 64),Z3862⟩,⟨Z542,(R u101 (R u65 Z1704 65) 101),(R Z2699 u100 100),(R Z4017 u20 20)⟩,⟨(R u15 Z782 15),(R u37 Z1961 37),Z3322,Z4116⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1142 21),Z2261,Z3715⟩,⟨Z465,(R u85 Z1484 85),Z2541,Z3907⟩,⟨Z592,Z1765,Z2839,Z4037⟩,⟨Z816,Z2019,Z3417,Z4141⟩⟩,⟨⟨(R u65 Z128 65),Z1197,(R (R Z2325 u110 110) u125 125),Z3761⟩,⟨Z488,(R u15 Z1556 15),(R Z2619 u59 59),Z3930⟩,⟨(R (R Z665 u69 69) u79 79),(R u36 Z1822 36),(R u118 Z2901 118),Z4058⟩,⟨Z903,(R Z2060 u100 100),Z3495,Z903⟩⟩,⟨⟨Z262,Z1256,(R u15 Z2395 15),Z3821⟩,⟨Z515,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u36 Z2659 36),Z3953⟩,⟨(R u15 Z725 15),(R u101 Z1894 101),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4083⟩,⟨Z970,(R (R Z2140 u44 44) u58 58),Z3572,Z970⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u21 Z1057 21),Z2214,Z3660⟩,⟨(R u65 Z434 65),Z1379,Z2468,Z3868⟩,⟨Z554,(R u36 Z1726 36),(R u126 (R u118 Z2790 118) 126),(R Z4021 u20 20)⟩,⟨(R u15 Z786 15),(R u37 Z1972 37),Z3328,Z4121⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1157 85),(R Z2270 u100 100),Z3721⟩,⟨Z471,(R u94 Z1529 94),(R Z2565 u58 58),Z3911⟩,⟨Z604,(R u36 Z1774 36),(R u127 Z2850 127),Z4042⟩,⟨Z820,(R u36 Z2028 36),Z3434,Z4148⟩⟩,⟨⟨Z141,Z1215,Z2340,Z3773⟩,⟨Z496,(R u15 Z1565 15),(R Z2642 u123 123),Z3934⟩,⟨Z671,(R u36 Z1837 36),(R u57 Z2927 57),Z4065⟩,⟨Z924,(R u57 Z2074 57),Z3505,Z924⟩⟩,⟨⟨Z291,(R u121 Z1274 121),Z2413,Z3827⟩,⟨(R u15 Z519 15),(R u94 Z1634 94),Z2675,Z3958⟩,⟨(R u15 Z731 15),Z1905,(R (R (R Z3104 u92 92) u122 122) u128 128),Z4087⟩,⟨Z981,(R (R Z2166 u110 110) u122 122),Z3579,Z981⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1077 21),(R Z2221 u123 123),Z3666⟩,⟨(R u65 Z446 65),(R (R Z1390 u92 92) u123 123),(R (R Z2485 u110 110) u128 128),Z3881⟩,⟨(R Z564 u79 79),Z1732,(R u118 (R (R Z2802 u86 86) u117 117) 118),(R Z4026 u20 20)⟩,⟨Z790,(R u101 Z1987 101),Z3339,Z4127⟩⟩,⟨⟨(R u1 Z101 1),(R u85 Z1167 85),(R Z2275 u100 100),Z3743⟩,⟨Z475,(R u126 (R u94 Z1536 94) 126),(R u118 Z2580 118),Z3920⟩,⟨(R Z614 u92 92),Z1785,Z2859,Z4047⟩,⟨(R Z824 u79 79),Z2045,Z3452,Z4156⟩⟩,⟨⟨(R Z162 u20 20),Z1227,(R Z2353 u62 62),Z3782⟩,⟨Z500,Z1584,Z2647,Z3944⟩,⟨(R Z694 u30 30),(R (R u36 Z1843 36) u44 44),(R u121 Z2944 121),Z4070⟩,⟨Z936,(R u121 Z2096 121),Z3524,Z936⟩⟩,⟨⟨Z332,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u127 Z2425 127),Z3832⟩,⟨(R u15 Z524 15),Z1659,Z2682,Z3987⟩,⟨(R u15 Z746 15),(R u101 Z1932 101),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z4091⟩,⟨Z1018,Z2170,Z3616,Z1018⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1037 u92 92),(R (R Z2195 u44 44) u59 59),Z3645⟩,⟨Z402,(R (R Z1338 u92 92) u122 122),(R (R Z2456 u44 44) u64 64),Z3859⟩,⟨(R u15 Z531 15),(R u101 (R u65 Z1692 65) 101),(R Z2694 u100 100),Z4003⟩,⟨(R u15 Z779 15),Z1958,Z3318,Z4098⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1132 21),Z2255,Z3708⟩,⟨Z460,(R u94 (R u85 Z1475 85) 94),Z2511,Z3903⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1760 u100 100),(R Z2832 u63 63),Z4034⟩,⟨Z797,Z2011,Z3384,Z4135⟩⟩,⟨⟨(R u65 Z117 65),Z1182,(R u37 Z2285 37),Z3758⟩,⟨Z480,(R u94 (R Z1547 u86 86) 94),(R Z2615 u59 59),Z3926⟩,⟨(R u15 Z621 15),(R Z1813 u100 100),(R u118 Z2888 118),Z4055⟩,⟨(R u21 (R u1 Z849 1) 21),Z2057,Z3467,(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨Z184,(R u57 Z1245 57),Z2387,Z3791⟩,⟨Z506,(R Z1600 u79 79),(R u36 Z2653 36),Z3950⟩,⟨(R u94 Z705 94),(R u101 Z1889 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4076⟩,⟨Z967,Z2117,Z3568,Z967⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1041 u92 92),Z2201,Z3654⟩,⟨(R u1 Z408 1),(R (R Z1365 u28 28) u59 59),(R (R Z2460 u44 44) u64 64),Z3863⟩,⟨Z546,Z1712,(R u37 (R u21 Z2716 21) 37),(R Z4018 u20 20)⟩,⟨(R u15 Z783 15),(R u37 Z1962 37),Z3323,Z4117⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1143 21),Z2262,Z3716⟩,⟨Z466,(R u85 Z1487 85),Z2551,Z3908⟩,⟨Z596,(R u36 Z1770 36),(R u127 Z2840 127),Z4039⟩,⟨Z817,(R u36 Z2022 36),Z3420,Z4142⟩⟩,⟨⟨(R u65 Z129 65),Z1202,Z2330,Z3762⟩,⟨Z489,Z1558,(R Z2620 u59 59),Z3931⟩,⟨(R (R Z666 u69 69) u79 79),(R u36 Z1825 36),(R Z2910 u128 128),Z4059⟩,⟨(R Z904 u20 20),Z2064,Z3496,(R Z904 u20 20)⟩⟩,⟨⟨Z284,(R u121 Z1265 121),(R u15 Z2400 15),Z3823⟩,⟨Z516,(R (R Z1630 u30 30) u64 64),(R u36 Z2661 36),Z3954⟩,⟨(R u15 Z727 15),(R u101 Z1895 101),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z4084⟩,⟨Z971,(R (R Z2141 u44 44) u58 58),Z3574,Z971⟩⟩⟩,⟨⟨⟨Z35,(R u21 (R Z1059 u5 5) 21),(R Z2217 u123 123),Z3661⟩,⟨(R u65 Z437 65),Z1381,(R (R Z2482 u110 110) u128 128),Z3870⟩,⟨Z558,(R u36 Z1727 36),(R u118 Z2791 118),(R Z4023 u20 20)⟩,⟨(R u15 Z787 15),Z1983,Z3331,Z4124⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1158 85),(R Z2271 u100 100),Z3722⟩,⟨Z472,(R u126 (R u94 Z1530 94) 126),(R (R Z2567 u54 54) u58 58),Z3914⟩,⟨Z609,(R u36 Z1775 36),Z2851,Z4043⟩,⟨Z821,(R u36 Z2029 36),Z3436,Z4150⟩⟩,⟨⟨(R u36 Z150 36),Z1216,Z2342,Z3775⟩,⟨Z497,(R u15 Z1570 15),(R Z2644 u123 123),Z3936⟩,⟨Z678,(R (R u36 Z1839 36) u44 44),(R u57 Z2928 57),Z4066⟩,⟨Z925,(R u57 Z2076 57),Z3506,Z925⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R u121 Z1277 121),(R u127 Z2414 127),Z3829⟩,⟨Z520,(R u94 Z1635 94),Z2677,(R Z3981 u20 20)⟩,⟨(R u15 Z734 15),(R u37 Z1906 37),(R (R Z3129 u62 62) u63 63),Z4088⟩,⟨Z982,(R Z2167 u122 122),Z3613,Z982⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u21 Z1082 21),(R Z2222 u123 123),Z3668⟩,⟨(R u65 Z447 65),(R (R Z1391 u92 92) u123 123),(R Z2486 u128 128),Z3896⟩,⟨Z565,Z1755,Z2806,(R Z4027 u20 20)⟩,⟨Z792,(R u101 Z1995 101),Z3341,Z4129⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1168 85),Z2276,Z3745⟩,⟨Z476,(R u94 Z1538 94),(R u118 Z2586 118),(R Z3922 u20 20)⟩,⟨(R Z615 u92 92),Z1791,(R (R Z2880 u54 54) u64 64),Z4050⟩,⟨(R Z825 u79 79),Z2046,Z3458,Z4162⟩⟩,⟨⟨Z173,(R Z1232 u86 86),(R Z2354 u62 62),Z3783⟩,⟨Z501,(R u127 Z1586 127),Z2648,Z3945⟩,⟨(R Z697 u30 30),(R (R u36 Z1844 36) u44 44),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4071⟩,⟨Z954,(R u121 Z2100 121),Z3525,Z954⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2430 u79 79),Z3833⟩,⟨(R u15 Z525 15),(R u37 (R u1 Z1666 1) 37),Z2684,Z3995⟩,⟨(R u15 Z747 15),(R u118 (R u101 Z1934 101) 118),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z4093⟩,⟨Z1025,Z2188,Z3617,Z1025⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
