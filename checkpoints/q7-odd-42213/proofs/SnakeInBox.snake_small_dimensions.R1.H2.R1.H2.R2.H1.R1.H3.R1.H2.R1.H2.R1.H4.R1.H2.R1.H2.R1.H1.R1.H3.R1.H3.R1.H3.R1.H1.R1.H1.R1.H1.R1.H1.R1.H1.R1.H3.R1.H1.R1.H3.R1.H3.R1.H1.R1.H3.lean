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
private def s2720205 : Store4 := (node (node (node (node (node (lf 548869) (lf 12819341499) (lf 15973728446) (lf 548869)) (node (lf 29139004497941) (lf 5704818693) (lf 3375481) (lf 29139004497941)) (node (lf 6509830173) (lf 14430134419) (lf 16107503728) (lf 6509830173)) (node (lf 11879686309) (lf 1876069) (lf 15772418144) (lf 11879686309))) (node (node (lf 13221666949) (lf 12953559221) (lf 3490073) (lf 13221666949)) (node (lf 7822122132367603810436) (lf 4765294601) (lf 9664659472) (lf 7822122132367603810436)) (node (lf 123708011454617) (lf 118211661586583) (lf 123157516910646) (lf 123708011454617)) (node (lf 62126769446959) (lf 925799) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 1677795335) (lf 12953575611) (lf 3408183) (lf 1677795335)) (node (lf 118209782161559) (lf 15906480325) (lf 11275567132) (lf 118209782161559)) (node (lf 1026915284316102788) (lf 1794261) (lf 14227767363) (lf 1026915284316102788)) (node (lf 3691421747) (lf 15906676941) (lf 3691421747) (lf 3691421747))) (node (node (lf 7674638247921714299016) (lf 106115624304816) (lf 3391829) (lf 7674638247921714299016)) (node (lf 7969714099905612644488) (lf 6510223377) (lf 15301640227) (lf 7969714099905612644488)) (node (lf 97318121824421) (lf 15101321423) (lf 117661971955796) (lf 97318121824421)) (node (lf 99517749035156) (lf 1085498367919390896) (lf 99517749035156) (lf 99517749035156)))) (node (node (node (lf 1597573) (lf 1548349) (lf 3293443) (lf 1597573)) (node (lf 46732801155093) (lf 125908377182341) (lf 3506553) (lf 46732801155093)) (node (lf 6509830161) (lf 186922681647124) (lf 116560312827956) (lf 6509830161)) (node (lf 15906349229) (lf 1062975421309026468) (lf 15772450916) (lf 15906349229))) (node (node (lf 4764803079) (lf 12685058205) (lf 3309861) (lf 4764803079)) (node (lf 30238247673875) (lf 745539) (lf 100065759117336) (lf 30238247673875)) (node (lf 417827) (lf 972895731106496662) (lf 131953610063926) (lf 417827)) (node (lf 132503030849705) (lf 991333) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 92919001325703) (lf 12819325111) (lf 3277117) (lf 92919001325703)) (node (lf 963853893275631750) (lf 14027448519) (lf 10469531676) (lf 963853893275631750)) (node (lf 10847144907794593103878) (lf 1843357) (lf 15033172035) (lf 10847144907794593103878)) (node (lf 12550840499) (lf 132507192058063) (lf 12550840499) (lf 12550840499))) (node (node (lf 10403094675) (lf 1597507) (lf 3490135) (lf 10403094675)) (node (lf 972865490711117960) (lf 132506252353741) (lf 12080971828) (lf 972865490711117960)) (node (lf 96768366002340) (lf 1843297) (lf 15772319828) (lf 96768366002340)) (node (lf 1396149973036711974) (lf 1666398938913718322) (lf 1396149973036711974) (lf 1396149973036711974)))) (node (node (node (lf 106662426886276) (lf 35738221977629) (lf 3449251) (lf 106662426886276)) (node (lf 99516071190675) (lf 6912925767) (lf 3416479) (lf 99516071190675)) (node (lf 53328528777233) (lf 14564368533) (lf 126455917625396) (lf 53328528777233)) (node (lf 12819243183) (lf 130857387704518) (lf 15772467302) (lf 12819243183))) (node (node (lf 11208302727) (lf 35738356244535) (lf 3244331) (lf 11208302727)) (node (lf 30238247673863) (lf 1695939) (lf 116558433779736) (lf 30238247673863)) (node (lf 99517413531813) (lf 123709622509721) (lf 116561118134336) (lf 99517413531813)) (node (lf 97318390276241) (lf 1941739) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 756683911430455428) (lf 11806208975238779502624) (lf 3506497) (lf 756683911430455428)) (node (lf 1261021641035644936) (lf 14966972615) (lf 123155772080156) (lf 1261021641035644936)) (node (lf 100616656707719) (lf 1008926177527169180) (lf 15435874371) (lf 100616656707719)) (node (lf 837769598330101906) (lf 132507191861423) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 14161207443) (lf 811075) (lf 3408225) (lf 14161207443)) (node (lf 981886983818403986) (lf 5839167571) (lf 1597608) (lf 981886983818403986)) (node (lf 10994736881380318609442) (lf 1585320401457250336) (lf 125358687682646) (lf 10994736881380318609442)) (node (lf 105015642742935) (lf 15168323762) (lf 105015642742935) (lf 105015642742935)))) (node (node (node (lf 10000343173) (lf 12953559227) (lf 3244301) (lf 10000343173)) (node (lf 99516071190661) (lf 127008023044231) (lf 9664225296) (lf 99516071190661)) (node (lf 88521223381137) (lf 1540282755446358086) (lf 12214362166) (lf 88521223381137)) (node (lf 16040452263) (lf 1071983720075411622) (lf 16108052592) (lf 16040452263))) (node (node (lf 13355901063) (lf 4362592303) (lf 3391797) (lf 13355901063)) (node (lf 100615582834835) (lf 1053962173398220994) (lf 126454038577176) (lf 100615582834835)) (node (lf 125906229469349) (lf 1827035) (lf 126456722931776) (lf 125906229469349)) (node (lf 132504104607913) (lf 132507057823949) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 113261375783055) (lf 106115691421873) (lf 3244363) (lf 113261375783055)) (node (lf 88520954929289) (lf 1712209) (lf 10469965852) (lf 88520954929289)) (node (lf 127005875298439) (lf 6510338127) (lf 16107044931) (lf 127005875298439)) (node (lf 1387137825643986964) (lf 1974385) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 1220629) (lf 1859779) (lf 3539297) (lf 1220629)) (node (lf 6375858209) (lf 14430150867) (lf 15302197348) (lf 6375858209)) (node (lf 128655344124076) (lf 15101206689) (lf 131955757547606) (lf 128655344124076)) (node (lf 104465886920854) (lf 1933500) (lf 104465886920854) (lf 104465886920854))))) (node (node (node (node (lf 9518817198302440767492) (lf 12685107355) (lf 15973728446) (lf 9518817198302440767492)) (node (lf 46731190542357) (lf 55531042021381) (lf 3408249) (lf 46731190542357)) (node (lf 4362346521) (lf 8043744303020015894674) (lf 1376376) (lf 4362346521)) (node (lf 12685025453) (lf 129757741859012) (lf 131956428636256) (lf 12685025453))) (node (node (lf 13221798021) (lf 12953559213) (lf 3522841) (lf 13221798021)) (node (lf 7822230220957683957892) (lf 663561) (lf 85772107743256) (lf 7822230220957683957892)) (node (lf 1008894837687255184) (lf 122609976533143) (lf 125356540198966) (lf 1008894837687255184)) (node (lf 62126769446957) (lf 991335) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 1677795333) (lf 106115691372719) (lf 3424567) (lf 1677795333)) (node (lf 118209782145171) (lf 1941709) (lf 98966515908636) (lf 118209782145171)) (node (lf 1026919682631049348) (lf 1794205) (lf 14228676692) (lf 1026919682631049348)) (node (lf 3959873587) (lf 15906676909) (lf 3959873587) (lf 3959873587))) (node (node (lf 7674638256168252850312) (lf 106115624304800) (lf 3490133) (lf 7674638256168252850312)) (node (lf 972865490711134356) (lf 62128917192721) (lf 15435874339) (lf 972865490711134356)) (node (lf 92919941079177) (lf 14967070935) (lf 123159530176596) (lf 92919941079177)) (node (lf 846776247694688404) (lf 132507124760752) (lf 846776247694688404) (lf 846776247694688404)))) (node (node (node (lf 1204359) (lf 35738222026805) (lf 3326211) (lf 1204359)) (node (lf 29139004465157) (lf 954875284410613892) (lf 3539321) (lf 29139004465157)) (node (lf 6510092321) (lf 1531270608053633044) (lf 117659824472116) (lf 6510092321)) (node (lf 3288719399) (lf 129757741613220) (lf 131956697071716) (lf 3288719399))) (node (node (lf 2617434119) (lf 12684992669) (lf 3211559) (lf 2617434119)) (node (lf 1677910023) (lf 12175328519692063703106) (lf 105563317338136) (lf 1677910023)) (node (lf 1351717) (lf 999917878962077846) (lf 12214796342) (lf 1351717)) (node (lf 106114751783057) (lf 991345) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 92918464454789) (lf 12819292335) (lf 3375425) (lf 92918464454789)) (node (lf 1253401) (lf 14966989007) (lf 13087506460) (lf 1253401)) (node (lf 100617059377319) (lf 1745101) (lf 15033983072) (lf 100617059377319)) (node (lf 12148170899) (lf 132507192058031) (lf 12148170899) (lf 12148170899))) (node (node (lf 14161191059) (lf 565315) (lf 3539287) (lf 14161191059)) (node (lf 1269787) (lf 1080987069898670284) (lf 12215189558) (lf 1269787)) (node (lf 92919873962120) (lf 1585320401457250336) (lf 131955623329876) (lf 92919873962120)) (node (lf 1396149973036711958) (lf 1859795) (lf 1396149973036711958) (lf 1396149973036711958)))) (node (node (node (lf 1409359877) (lf 33538661785629) (lf 3514795) (lf 1409359877)) (node (lf 117110136283283) (lf 127008023109831) (lf 3383707) (lf 117110136283283)) (node (lf 53330676293661) (lf 14295802005) (lf 131953475846196) (lf 53330676293661)) (node (lf 16040468655) (lf 130857387704486) (lf 131956831289446) (lf 16040468655))) (node (node (lf 13355786375) (lf 4362592315) (lf 3260715) (lf 13355786375)) (node (lf 47832447000599) (lf 1794255) (lf 117657945423896) (lf 47832447000599)) (node (lf 95119098552453) (lf 123709622493337) (lf 117660629778496) (lf 95119098552453)) (node (lf 132503030833321) (lf 1958123) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 9887797121270329483268) (lf 1441187619047702560) (lf 3522881) (lf 9887797121270329483268)) (node (lf 1261025489527685128) (lf 16040714439) (lf 125354795368476) (lf 1261025489527685128)) (node (lf 127005875314855) (lf 1826911) (lf 15436636262) (lf 127005875314855)) (node (lf 1482805) (lf 16040911055) (lf 1482805) (lf 1482805))) (node (node (lf 12013756563) (lf 1614019) (lf 3440993) (lf 12013756563)) (node (lf 1286173) (lf 6107603027) (lf 14228455508) (lf 1286173)) (node (lf 1433773) (lf 193520556703776) (lf 126458199326806) (lf 1433773)) (node (lf 104465887019174) (lf 3080313) (lf 104465887019174) (lf 104465887019174)))) (node (node (node (lf 11074084997) (lf 12685107381) (lf 3375385) (lf 11074084997)) (node (lf 117108257235077) (lf 963883583311200390) (lf 117657408552976) (lf 117108257235077)) (node (lf 106113677893785) (lf 1540282755446358038) (lf 13087719478) (lf 106113677893785)) (node (lf 16040583343) (lf 8121016421) (lf 983147) (lf 16040583343))) (node (node (lf 13356032135) (lf 4228341815) (lf 3506485) (lf 13356032135)) (node (lf 118207768879251) (lf 1712333) (lf 15771828248) (lf 118207768879251)) (node (lf 125905424130181) (lf 1794203) (lf 15772155968) (lf 125905424130181)) (node (lf 132503030800529) (lf 132507057823917) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 113261375774854) (lf 106115691421857) (lf 3293515) (lf 113261375774854)) (node (lf 119307817394325) (lf 6510223439) (lf 1376291) (lf 119307817394325)) (node (lf 819750800968704134) (lf 15101321435) (lf 16107724912) (lf 819750800968704134)) (node (lf 1387141674136010772) (lf 132507192107185) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 15944596496403) (lf 1613893) (lf 3285391) (lf 15944596496403)) (node (lf 1318945) (lf 14698586323) (lf 15436415078) (lf 1318945)) (node (lf 3288703013) (lf 1013431976446263456) (lf 14362280022) (lf 3288703013)) (node (lf 855784546461073558) (lf 1949918) (lf 855784546461073558) (lf 855784546461073558))))) (node (node (node (node (lf 1106053) (lf 12550824091) (lf 3227907) (lf 1106053)) (node (lf 29138736029701) (lf 125908377247941) (lf 3424633) (lf 29138736029701)) (node (lf 6509830169) (lf 1744981) (lf 105565196386356) (lf 6509830169)) (node (lf 15906250925) (lf 129757741858980) (lf 15033368672) (lf 15906250925))) (node (node (lf 1543577607) (lf 12953559197) (lf 3522845) (lf 1543577607)) (node (lf 1237015) (lf 1477224662940811272) (lf 11275534360) (lf 1237015)) (node (lf 303139) (lf 999917878962176198) (lf 126456051843126) (lf 303139)) (node (lf 62126769446929) (lf 8121098341) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 1677860873) (lf 12953575607) (lf 3506487) (lf 1677860873)) (node (lf 118209782145159) (lf 1679501) (lf 100066027552796) (lf 118209782145159)) (node (lf 1368103) (lf 1843413) (lf 14362001475) (lf 1368103)) (node (lf 3691405331) (lf 8855504637150434525356) (lf 3691405331) (lf 3691405331))) (node (node (lf 7674638256168252833928) (lf 106115624206496) (lf 3539285) (lf 7674638256168252833928)) (node (lf 972861642219094152) (lf 132506252353743) (lf 16107044899) (lf 972861642219094152)) (node (lf 97318121808009) (lf 14967038159) (lf 125358553464916) (lf 97318121808009)) (node (lf 103366241058964) (lf 132506990543024) (lf 103366241058964) (lf 103366241058964)))) (node (node (node (lf 1597575) (lf 33539064504349) (lf 3350935) (lf 1597575)) (node (lf 46732801187861) (lf 1026932878448541828) (lf 3219847) (lf 46732801187861)) (node (lf 35736342732825) (lf 186922681532436) (lf 123157382692916) (lf 35736342732825)) (node (lf 4228243495) (lf 1892455) (lf 15301804132) (lf 4228243495))) (node (node (lf 4765048839) (lf 7084401006900703232156) (lf 3309863) (lf 4765048839)) (node (lf 3691192343) (lf 1695949) (lf 10201096216) (lf 3691192343)) (node (lf 55528894275589) (lf 999917328870719638) (lf 12885450816) (lf 55528894275589)) (node (lf 132504104607919) (lf 876643) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 92919001325701) (lf 864796144299327662) (lf 3408193) (lf 92919001325701)) (node (lf 10330320810210796666888) (lf 16040730831) (lf 116558702215196) (lf 10330320810210796666888)) (node (lf 96218610196615) (lf 1745053) (lf 15301640259) (lf 96218610196615)) (node (lf 12550856883) (lf 16175194319) (lf 12550856883) (lf 12550856883))) (node (node (lf 10403111059) (lf 581699) (lf 3318163) (lf 10403111059)) (node (lf 119857237680274) (lf 1008921229322190992) (lf 12886278208) (lf 119857237680274)) (node (lf 96768366002312) (lf 193520556818464) (lf 14228062292) (lf 96768366002312)) (node (lf 1396146124410372118) (lf 1859763) (lf 1396146124410372118) (lf 1396146124410372118)))) (node (node (node (lf 2483101701) (lf 11658630518499585654812) (lf 3547567) (lf 2483101701)) (node (lf 86321931657349) (lf 118211393151111) (lf 85771570872336) (lf 86321931657349)) (node (lf 53330676293657) (lf 972894631594852500) (lf 12080578612) (lf 53330676293657)) (node (lf 12819226791) (lf 127008761233574) (lf 15436021862) (lf 12819226791))) (node (node (lf 11208351879) (lf 35738356211759) (lf 3309867) (lf 11208351879)) (node (lf 5838921751) (lf 1925327) (lf 123155503644696) (lf 5838921751)) (node (lf 125905692598437) (lf 123159866687700) (lf 123158187999296) (lf 125905692598437)) (node (lf 132504104607917) (lf 1925347) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 86321394720901) (lf 1441187619047604256) (lf 3547567) (lf 86321394720901)) (node (lf 1261025489527668744) (lf 16040845519) (lf 126454307012636) (lf 1261025489527668744)) (node (lf 127004935774343) (lf 6510338139) (lf 876611) (lf 127004935774343)) (node (lf 1387141674136125476) (lf 16040911023) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 14161240211) (lf 1630403) (lf 3490145) (lf 14161240211)) (node (lf 33537319477269) (lf 5704933395) (lf 14362673238) (lf 33537319477269)) (node (lf 1532077) (lf 15101321377) (lf 14362173526) (lf 1532077)) (node (lf 104465887019158) (lf 1702428286225432634) (lf 104465887019158) (lf 104465887019158)))) (node (node (node (lf 13221568645) (lf 12685107357) (lf 3408153) (lf 13221568645)) (node (lf 117110136316053) (lf 1035941177349128326) (lf 123154966773776) (lf 117110136316053)) (node (lf 123708011454621) (lf 1540278906820018198) (lf 116560447045686) (lf 123708011454621)) (node (lf 16040452239) (lf 843877) (lf 1925240) (lf 16040452239))) (node (node (lf 7305658333200028598407) (lf 4228309039) (lf 3522869) (lf 7305658333200028598407)) (node (lf 100615582834823) (lf 15906513101) (lf 131951596797976) (lf 100615582834823)) (node (lf 125906229502117) (lf 14698569883) (lf 131954281152576) (lf 125906229502117)) (node (lf 8855234388183685070992) (lf 16175177933) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 44531361882121) (lf 106115691323553) (lf 3342667) (lf 44531361882121)) (node (lf 119307817394313) (lf 6510223437) (lf 12080021539) (lf 119307817394313)) (node (lf 1035923583082487942) (lf 123710025162959) (lf 983107) (lf 1035923583082487942)) (node (lf 103366241173668) (lf 132507124990160) (lf 103366241173668) (lf 103366241173668))) (node (node (lf 29138736029715) (lf 5704884293) (lf 3359091) (lf 29138736029715)) (node (lf 2214830105) (lf 14295916691) (lf 1376363) (lf 2214830105)) (node (lf 4094042157) (lf 15504023779) (lf 125359358771296) (lf 4094042157)) (node (lf 4228358203) (lf 1949886) (lf 4228358203) (lf 4228358203))))) (node (node (node (node (lf 1204357) (lf 855787295844221082) (lf 3252619) (lf 1204357)) (node (lf 46730922074117) (lf 125907840311429) (lf 3449251) (lf 46730922074117)) (node (lf 4362346513) (lf 186922681647172) (lf 12080144436) (lf 4362346513)) (node (lf 12684992677) (lf 125909249589412) (lf 126459138850916) (lf 12684992677))) (node (node (lf 2617319431) (lf 12685058221) (lf 3227941) (lf 2617319431)) (node (lf 1677910035) (lf 630851) (lf 98966247473176) (lf 1677910035)) (node (lf 319523) (lf 999917878962176150) (lf 15772074038) (lf 319523)) (node (lf 106114751783081) (lf 925797) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 92918464454791) (lf 12953575599) (lf 3522871) (lf 92918464454791)) (node (lf 819738705199775878) (lf 1695823) (lf 105563585773596) (lf 819738705199775878)) (node (lf 56628540137479) (lf 1843405) (lf 14362894422) (lf 56628540137479)) (node (lf 12282405043) (lf 16175194343) (lf 12282405043) (lf 12282405043))) (node (node (lf 10134659219) (lf 106115489988768) (lf 3359063) (lf 10134659219)) (node (lf 972865490711134344) (lf 123709085573265) (lf 983075) (lf 972865490711134344)) (node (lf 792726454291169416) (lf 1008928926708973774) (lf 126458065109076) (lf 792726454291169416)) (node (lf 1499191) (lf 679987) (lf 1499191) (lf 1499191)))) (node (node (node (lf 1597587) (lf 35738221977645) (lf 3416479) (lf 1597587)) (node (lf 86321931657363) (lf 1630279) (lf 3277179) (lf 86321931657363)) (node (lf 53328528777241) (lf 117112149942421) (lf 125356405981236) (lf 53328528777241)) (node (lf 11879702695) (lf 6912794663) (lf 15435915366) (lf 11879702695))) (node (node (lf 10134560903) (lf 1564735) (lf 3195179) (lf 10134560903)) (node (lf 5838675991) (lf 1679555) (lf 13087473688) (lf 5838675991)) (node (lf 10773348923200854310916) (lf 119311441764505) (lf 13087801408) (lf 10773348923200854310916)) (node (lf 106114751766697) (lf 1007723) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 92919001391241) (lf 1581121) (lf 3440961) (lf 92919001391241)) (node (lf 1261025489527685140) (lf 14027448463) (lf 117658213859356) (lf 1261025489527685140)) (node (lf 127005338443943) (lf 1679517) (lf 15302418532) (lf 127005338443943)) (node (lf 12282388627) (lf 16175194287) (lf 12282388627) (lf 12282388627))) (node (node (lf 12013723795) (lf 680003) (lf 3375457) (lf 12013723795)) (node (lf 119859250954395) (lf 1728595) (lf 1376323) (lf 119859250954395)) (node (lf 96768365985928) (lf 1585320401457250336) (lf 123159664394326) (lf 96768365985928)) (node (lf 11437260579116744491030) (lf 1728691) (lf 11437260579116744491030) (lf 11437260579116744491030)))) (node (node (node (lf 4630814725) (lf 106115557187765) (lf 3383707) (lf 4630814725)) (node (lf 99516339658901) (lf 127007486173319) (lf 11275468816) (lf 99516339658901)) (node (lf 53330676293649) (lf 1761367) (lf 105565330604086) (lf 53330676293649)) (node (lf 11745419407) (lf 130857387475110) (lf 16107044971) (lf 11745419407))) (node (node (lf 11208417415) (lf 4362592311) (lf 3375413) (lf 11208417415)) (node (lf 47832446984199) (lf 1794243) (lf 125354526933016) (lf 47832446984199)) (node (lf 99517145063557) (lf 123159866671256) (lf 125357211287616) (lf 99517145063557)) (node (lf 106114751733905) (lf 16175177957) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 112710479126669) (lf 1441187618913386528) (lf 3490121) (lf 112710479126669)) (node (lf 88520954929301) (lf 16040714383) (lf 131951865233436) (lf 88520954929301)) (node (lf 127005875364007) (lf 6510338135) (lf 1925187) (lf 127005875364007)) (node (lf 1387141674136125460) (lf 8855513644349823500462) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 7748434236364146507923) (lf 1728707) (lf 3514795) (lf 7748434236364146507923)) (node (lf 10477894764999764770828) (lf 5839151123) (lf 15033761888) (lf 10477894764999764770828)) (node (lf 1532079) (lf 15101272225) (lf 15772336214) (lf 1532079)) (node (lf 100617260679318) (lf 1941693) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 11074183301) (lf 106115557138605) (lf 3424537) (lf 11074183301)) (node (lf 117110136283269) (lf 581701) (lf 126453501706256) (lf 117110136283269)) (node (lf 106113677861009) (lf 1540282755446259734) (lf 117659958689846) (lf 106113677861009)) (node (lf 1450033) (lf 8121098343) (lf 16107110512) (lf 1450033))) (node (node (lf 1122313) (lf 106115691405495) (lf 3359031) (lf 1122313)) (node (lf 118207768879239) (lf 1679557) (lf 10201530392) (lf 118207768879239)) (node (lf 125906229436549) (lf 1843419) (lf 12885884992) (lf 125906229436549)) (node (lf 1466419) (lf 16175177901) (lf 1466419) (lf 1466419))) (node (node (lf 6493974569610265067656) (lf 106115557105825) (lf 3375445) (lf 6493974569610265067656)) (node (lf 720660063086346376) (lf 7584096337) (lf 548899) (lf 720660063086346376)) (node (lf 1035927981531652230) (lf 15101321431) (lf 1597560) (lf 1035927981531652230)) (node (lf 103366241173652) (lf 132507124990128) (lf 103366241173652) (lf 103366241173652))) (node (node (lf 46730922074131) (lf 6778691653) (lf 3252619) (lf 46730922074131)) (node (lf 4362346525) (lf 14698602707) (lf 1925288) (lf 4362346525)) (node (lf 4094009381) (lf 1053968771944571074) (lf 126458870415456) (lf 4094009381)) (node (lf 4094124083) (lf 1818814) (lf 4094124083) (lf 4094124083))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x94a1fac3af07e9 0x11ca2d0c0ff046e 0x7d22d1c41f090e 0xbc418d45a5838e) (w 0x90412381788b4f 0x16ae1ab831e8b53 0x16b60e0808903ad 0x119a2d7c3650649)) (q (w 0x124c21f45b18926 0x7ac2dac41b0b67 0x16e60e080cf0b6f 0xf122ddc3ed0725) (w 0xb040f181390262 0xc6a2dec3ef061e 0x7040f545bf87ce 0xc722e1c0b50b83))) (q (q (w 0x2bc2d545c5816a 0x119c249845e8b57 0x105c23e83e88b8f 0x11f6248844c87d3) (w 0xdba2e4c49308dd 0x11821b7c40f08e2 0x173623885cb8922 0xfca2e7c3b70705)) (q (w 0x11cc208c411090a 0x174e2e484668ba3 0x11c41b945d586d6 0x11d22ebc461081e) (w 0x1766228847588ee 0x946128847d0871 0x7621b7c36f08c1 0x104e23184130876)))) (q (q (q (w 0x103e207848307e5 0x11f6185846188c2 0x16240bc45db85e2 0x113a2eec1310272) (w 0x112a208c2550822 0x6bc0bc45df8b66 0x178e2b485a88bc3 0x764207c40f0871)) (q (w 0x7040ec45e58382 0x17a611782548bcf 0x17ae28a809d0ad9 0x77a2f6c15103ed) (w 0x9822f7c0930396 0xf3c1ef45f18372 0x124424145f3876e 0x5440fc45f58872))) (q (q (w 0x17e62d482608bef 0x7d22fdc2210262 0x71c0ef45fd839e 0x6060c081788bff) (w 0x42300c4910871 0x11dc21d455f8abe 0x77a302c4630c07 0x52c0fc46078452)) (q (w 0x182e12481788c13 0x118a2ebc5d70619 0x6e40b7446388ee 0x1212307c1390c1b) (w 0xf7a242c44f090e 0xf9c1854611876e 0x10d621a81708c27 0x185608d822504cd))))) (q (q (q (q (w 0x75a30bc09501d1 0x121c221461987ce 0x86c11381788887 0xdc42e4843e8c37) (w 0x42c11b835703de 0x10fe0e381e083df 0x7a21e0c3c10709 0x8ac0bc45c98382)) (q (w 0x65c02d461d843a 0x102e206840a832f 0x11a2206c1cd07e1 0x7340bc446988ee) (w 0x188604683088c3f 0xdca311c5d904a5 0x6141ee462585be 0x11dc22b462787c6))) (q (q (w 0x108e20a842288af 0xa314c27f060d 0x982202c407080a 0xc22203c195031e) (w 0xfc2315c1d907ce 0x187c0fa462d85fe 0x71c0ee462f82ae 0x111e20a84468c63)) (q (w 0x179a319c14f02f1 0x105421e46358112 0x10c62188170882b 0x5e221ec4590555) (w 0x124420e4459842e 0xf0c1c244398872 0x45408784c68923 0x18e62e5841c8c6f)))) (q (q (q (w 0x33a31dc24507f9 0xc7231ec3090c72 0xc2422f841708ce 0x107e243841e882f) (w 0xa6a243c289070d 0xd5c1b8429b84ea 0x108430181d68c7f 0x175418f4603819e)) (q (w 0xbf40e783f08bab 0x18c02b82ea8c83 0xdca02bc11900be 0xb7c2ea45d98bb2) (w 0x191611b85c88c87 0xdb2323c2f9064d 0x87c22c46498216 0xf8c15e83de88b3))) (q (q (w 0x192e0c283f8857b 0xffa326c3d502f1 0x1946122864f86be 0x194e2d385c70611) (w 0x5d40e4814103b9 0xe401d81f68283 0x195e1be83928cab 0x105e1788291082d)) (q (w 0xdea32cc1ad04c9 0x38a32dc2e506ba 0x79200cc0e70032 0x63c1324097812e) (w 0x197e2d884808cbb 0x56a330c24503e5 0xedc1fc415b806e 0x6060c881808cc7)))))) (q (q (q (q (q (w 0x602332c0330729 0x99c0ef81e50392 0x19a604e83148ccf 0x782335c3ed03b9) (w 0xbe4334466d87da 0x19be0c983fc8cd3 0xe52205c40b0005 0x92c305467186fa)) (q (w 0x19ce09f81e08c17 0x119c249845f060d 0x117e178827f0636 0xff40ccc19903e5) (w 0x6540fb424b8496 0xf8a233c1c70b4a 0x1154229449385ca 0x19d630585a488a7))) (q (q (w 0x92e0e3824b0c35 0x19de111821902f1 0xdf41c846798cde 0x194e17886528cf7) (w 0x99a33ec22f07fd 0xfe210fc21f036a 0x98c333867f8762 0xd40cb46678442)) (q (w 0x65e1d983d6806b 0xdfa14ec2750539 0x9dc181437f84f2 0xa2e139828a8607) (w 0xf12146c2730519 0xcbc33443c58762 0x49e093814887af 0x192a097c125025d)))) (q (q (q (w 0xec42de4149844e 0xe20480028b7b 0x5c2204c42f02e1 0x116c15541718866) (w 0xaae22e82aa885f 0x10821fac48f07e9 0x1154212442188ee 0x10262468408884b)) (q (w 0x5c2213c47f084d 0x11b4001417188f6 0x10be236842e8007 0x42158c2b10021) (w 0x9cc008427784ee 0x9a6134801084e7 0x4213ac2750021 0xabc008427984f2))) (q (q (w 0xade15b8010855f 0x42219c4f10021 0x150c00844558a9e 0x1176297801088b7) (w 0x42236c55b0021 0x146c00844778a8e 0x11fe2a9801088f7 0x42246c4af0021)) (q (w 0x132c008448f8a96 0x3e00782b88023 0xae2004c0090571 0x18bc0fc400d801a) (w 0x12be12c86788573 0x157a0f7c0b503dd 0x1674004800d001e 0x2f405c855e8997))))) (q (q (q (q (w 0x8dc05a81ea89e3 0x14be0a983948a37 0x7d22a1c5f503ad 0x121412945478c16) (w 0x152e1e383de890b 0xfec1ff819b0499 0x153e0e0851a849b 0x14a22a9c5130a52)) (q (w 0x15922adc523074a 0xea428745f58752 0x7cc12481808a1f 0xf1c2dd816d02d6) (w 0xf1c1fe424982a6 0x192e0a983928c5f 0x19dc257824704c9 0x12be1218264848f))) (q (q (w 0x1892123c24704c5 0x7c0ee4669822a 0x5060a081c90cf3 0x98c0a4819102f2) (w 0xc32340c66704ce 0x184c0eb46398c72 0x1a02309c6010b96 0x5040ef46818442)) (q (w 0x2a420241418392 0xd561aa836c8d07 0x2a605481c503d5 0x71603f80a7019d) (w 0xb54342c3630995 0x7aa343c3fd07fe 0x172c2d9830907ce 0x2b4067841d0836)))) (q (q (q (w 0x24c04f82688d13 0xb0c1a084ca8d17 0x3c22e468d87f2 0xc9a22ec009001a) (w 0x2ac069468f814a 0x2c605886828d23 0xc1a341c0ad03d5 0xffa349c26f04d6)) (q (w 0x8842ff4695848a 0x1a6611083f88d2f 0x9ca34dc2210c61 0x3422a469d8046) (w 0x122234fc009001e 0x14ec22e46a188ae 0x1a8e1e683fa88bb 0x89c352c3bf07f1))) (q (q (w 0x2400684768d4f 0xffa2bbc577001e 0x1aae35386a98c16 0x1ab61a783430995) (w 0xff2357c5a907fd 0xa32358c1b50b52 0x1c0498315057e 0x5e430d86a4851b)) (q (w 0x1ad61e383fa8d67 0x5e235bc2d30805 0xfea0dac1b5035a 0x1a9c2d446b98766) (w 0x112c2d981ea8d77 0xdfe1da837e8897 0x17361b685cd0611 0x65a33cc67903bd))))))) (q (q (q (q (q (q (w 0x1af61ff83fb0336 0xdb235fc30104ed 0x1a4c2a045d18ba2 0x2b411b81ea8d83) (w 0x2c40a381ec8d87 0x2c621a84310006 0xc921acc35906e1 0x118434946c586c6)) (q (w 0xa0c043830c8d27 0xb44191829a8507 0x44c1b643238072 0x28c00580508d8f) (w 0x6600c80e301ce 0xa6a123c245048d 0xf1c35846c98592 0x199601886648d63))) (q (q (w 0xdb423785b10635 0x13e41d285008637 0x9841ed83f88d97 0xf6e1fe83cf0cee) (w 0xb7c1ab82910ba9 0x1b3e168829c8d9b 0x1b4610f85a904c5 0x1402369c3a309f5)) (q (w 0xe121cfc4fb073e 0x140236ac3bb027a 0x2d432946d78756 0x18fe085863e8db3) (w 0x66236dc37d0709 0xbe419441998336 0x1b7e16c83e08dbb 0xff2370c291063d)))) (q (q (q (w 0xdc0ae46e387aa 0x5760c28260806f 0xc72372c27f0619 0x197c1f946e78166) (w 0x1ba6137826d0dce 0x11f2230c461060d 0x1bae135826f0112 0xfcc24185cb0d81)) (q (w 0x1bbe0e081d68ddb 0x185a31cc639019d 0x108c0674617809a 0x1bce04080ce8de3) (w 0x26e04d806904d1 0x2d41ab81010635 0x1bd624083f28637 0x183c2ac46f787d2))) (q (q (w 0xeac01f84ef0a9a 0x9ac13682a50752 0x1ba637485448c1f 0x8c40bd817107e9) (w 0x94c0ea8257046a 0x155426f82110226 0x70420a84530552 0x9bc13685c48463)) (q (w 0x8d61f984810b62 0x72c07842a98a8a 0x84428381df0392 0x94c104834d0992) (w 0xfd604d848b08a6 0xfd226fc13903c9 0x14b42a4810b046e 0xfcc24185cb0d82))))) (q (q (q (q (w 0xfca1fac33b0a32 0xc72152c2a50d42 0x13ba2aac26f04da 0x2413445c5809a) (w 0xd141fa46a1801e 0x1b0609b84ee87eb 0x15021fac3f50dd9 0x75a37cc693068a)) (q (w 0x13c27746fb811a 0xb8424c811f01be 0x12241f9460f8c1e 0x152418d85448dfb) (w 0xc6e1378333065e 0x9ac13682e10549 0x47c01f85490932 0xc6c07180e50242))) (q (q (w 0xaa2136c06d0992 0x9b408d80e3065e 0x8d428c40e380da 0x9b62e280e8846b) (w 0x9b2152c11b01d9 0xa9411a8545065e 0x1bb404d80e304d2 0x26e28c833b07ea)) (q (w 0x9a2071c22103c9 0x1cc0ef42698d82 0x9a6071822104d2 0x1e4345847d0a81) (w 0x9a6135826f04d2 0x1532136c34d0991 0x88c1fc42a98752 0x109c097431b8786)))) (q (q (q (w 0x84c02e80530832 0x3540eb80f706e6 0x108c20a842508ea 0xfcc2f2848b0912) (w 0x41a28549021e 0x2041c080eb054e 0x70437585410992 0x63758541069a)) (q (w 0xaa2029c40f03ad 0x12b413485070002 0x14a000c5190136 0x1b0a029c1c10102) (w 0x181a02ec48b088e 0x77a075c07300d2 0x1cc03480ef0406 0xfca034c33b01d6))) (q (q (w 0x141c0e0805d80ba 0x146404d84ad00d2 0x77a034c0010a5a 0x2042a140738d16) (w 0x141c0e083f30422 0x3c4102820300e6 0x12b4296833b01e6 0x403486930a82)) (q (w 0x150413685190136 0xb9c1bd40018d26 0xc9c168832880d3 0x3ae16183f88137) (w 0x16ba000c0010ab9 0x112c12940ef8526 0xc9401c832681e3 0x8dc085825481ef)))))) (q (q (q (q (q (w 0x8161db83848407 0x1bda134c04902d9 0x9b6138826f0382 0x3b2138c3ab0ab1) (w 0x6000800b0676 0x1574000834d0dd9 0xa640aa86708003 0x1552076c3a30aa2)) (q (w 0x2fc2a283f30cbe 0x108437e42a7814a 0xcee0dc83e48667 0xfcc24584470a35) (w 0x103e05686f087eb 0x2440e5830100ed 0x3435040778176 0x6441f044198aae))) (q (q (w 0x109e1be8386884b 0x10020dbc1b704cd 0x3da225c2cb059a 0x1be42ae40f785fe) (w 0x1266114866288fb 0xff22a1c6930ab9 0xefc20c85a9079a 0x155c1fc834b0682)) (q (w 0xf7a2a6c5430a82 0x13222a8c3e5059a 0x884112850700a6 0x157428c854d0412) (w 0x82424240538a5a 0x1b0c0df807307e6 0x157428c85b3046e 0x11f42a48053022a)))) (q (q (q (w 0x157437a85430a82 0xaa6154855c80e7 0x13bc039855d01da 0x1ce2ae85190dd2) (w 0x141c0e0805d00a5 0x9c428c855d00e6 0xeac2ae40538aba 0x1794095838a80bb)) (q (w 0xf5c18a850700f2 0x12b4197855d0a32 0xf7a039c2f900a6 0x19dc0d680ed87a2) (w 0x9b4118852d0cc6 0xedc23e85490aae 0x15741f9848b0ab2 0x1b1c29642318a32))) (q (q (w 0xa9c195860f06a6 0x8c428380770562 0xfcc244845708ea 0x157423e85490002) (w 0xf72000c053095a 0xc4c00082d30592 0x13241db80730512 0x14c256832f069a)) (q (w 0xd0420c805d0ab2 0x94a000c2a90696 0x8d42ae40538226 0xdb2000c0010a8a) (w 0x112c1f0405d86ae 0x4230854080e7 0x62ae826b04de 0xc9a03bc10b04a5))))) (q (q (q (q (w 0xce4193423185fe 0x9140fc423585fe 0x9be0a981f684db 0x7820aec15d07f1) (w 0xfea138c1390122 0xd8435142a786be 0xc4e09c843e8553 0x116a18ac5bf03d9)) (q (w 0x15a40068009001e 0xc9c14c86be87a3 0x7240ee44198656 0x69c2f044578272) (w 0x11861e3839688b7 0x123223ec37d0a5d 0x12ec004800d001e 0xe8c1d58592890b))) (q (q (w 0x12b630583fc891b 0x16cc05985bf03d5 0x3f437944bb8b62 0x141e17f86c48993) (w 0x14660ce82d7032d 0x2d422284690b4d 0xd5c2e844698b86 0x150606285ec8a5b)) (q (w 0x322199c333019d 0x7cc103815100da 0x3260ab865680db 0x4e42a1c3b70db5) (w 0xe8c27084e30a93 0xf141fc44e38752 0x138c1d584e4878b 0xa2a26dc4e709b6)))) (q (q (q (w 0x85c22b42c18582 0x11642d48658842f 0xa6a10fc6d1043e 0x14bc22cc39305a6) (w 0x176082805c89c7 0x19da2a6c11f04c9 0xeac2734555879e 0x8c14544e589ca)) (q (w 0x75410486628047 0x13941f9848b082a 0x49409483a909c2 0x49626d84dd09ce) (w 0x4a61de82e907c9 0xa32138c1cb04e1 0x4c434d428d85fa 0x4b609681d885fb))) (q (q (w 0x7662d985b10629 0x342011c2bf0045 0x162434f43158166 0x1376148831c89b7) (w 0x38e04e813701c5 0x13861d583a90b15 0x9d42af83950919 0x77c0e583ed04d2)) (q (w 0x157a272c1a7013a 0x72c0a6814f091a 0x38c272809d03be 0xea42ce40e38442) (w 0x72407181790bba 0x8840f2813103be 0x88433f40e3813a 0x139e2e9831e89cb)))))))) (q (q (q (q (q (q (q (w 0x38c0dc84e50bf1 0x27411081e50262 0x404084849481c7 0xe641d9864c8213) (w 0x102e092840a892b 0xa202c1250809 0x49421a4003824a 0x10c60928430886b)) (q (w 0x5c2204c1250811 0x4940584171824a 0x12fc197857a8163 0x23c04a855e824b) (w 0xc2168126811f 0x10b60018434812b 0x39a272c37d0c95 0x185c278855f0092))) (q (q (w 0x24006848e89e3 0xaaa2abc581001e 0x170c25445598816 0xff22b4c22f048a) (w 0x6c0b445558aaa 0x18cc1cb401b82da 0x164e06086468b13 0x106620c829d0655)) (q (w 0x7e40fa814b0c3d 0x100e30584028b4f 0x8dc0f585df0b41 0x171610886fa8b43) (w 0x7aa2acc27d0ab1 0x18aa2e9c1c10166 0x122c24184150b96 0x96612c867e8bbb)))) (q (q (q (w 0x170a2efc0330535 0x3040fb45e1888e 0x7cc01b81f48bdb 0x10ec21084c8806f) (w 0xecc12c83fc8bf3 0x7b41f386e684b3 0xed41d9864a8c0f 0x104608584108c1f)) (q (w 0xed41d9803b0725 0x160411b84108c2f 0x14ec35c819f06be 0x149a12cc59d04b2) (w 0x185c14d82590c1e 0xe4212cc4ff056a 0x96612c83b50766 0x164215ac0c103f1))) (q (q (w 0xa7212cc2590746 0x9642ce43b58076 0x104604e81de84b3 0x189227fc12b02d1) (w 0xecc1ef452788ea 0x9662cc82590762 0xec6044827f0c25 0xa6a16ec2dd06e5)) (q (w 0x9ec2ed43b38072 0x16741d582588a77 0xa4013860684b3 0x102421540278166) (w 0x8bc2e14029824e 0x2d42df851a8b03 0x16462d8851b86ae 0x18822ccc01d0515))))) (q (q (q (q (w 0x10542e585c507ce 0x1a6c00f80a08b3b 0xa84068401f8d2e 0x346178830b063a) (w 0x1122150c13f0865 0x19d20b8c21502e2 0x884133421584b2 0xc760ac83948617)) (q (w 0x7d411f824302f1 0xeb41f441f584b2 0x48418543ad875e 0xfa61e3867a875f) (w 0x112626282250a2d 0x10c22dfc2590c15 0xe22119c2330472 0xf1c1c9443187ee))) (q (q (w 0xdf41c145c386fa 0x16a612c85a88bb7 0x17ea0bcc25902f1 0x96415c45fb84b2) (w 0x181e12c861c8573 0x19da0c0c2590301 0x96430d460b84b2 0x92e12c824a8c1f)) (q (w 0x9222a3c2590a8d 0x964004424984b2 0x185e12c86808013 0x3a006c2590019) (w 0x964355400f84b2 0x187612c86b28c37 0xf6a30fc2590d5d 0x9640da43db84b2)))) (q (q (q (w 0x87e12c821e836b 0x1ac2315c2590d75 0x964123464784b2 0x192e12c86a8848f) (w 0x116a256c2590959 0x9642d3445b84b2 0x100e12c84028b4f 0x18ca2c4c2590b11)) (q (w 0x9642aa463384b2 0x24007847a84b3 0x3c006847e88f7 0x16a413145558012) (w 0xc2e18581af0442 0x16a226ec5c709b9 0x171e1318267035e 0x193609a83bb0715))) (q (q (w 0x77c2fd81c908b5 0x17c22fdc22103ca 0x3c219462b8c56 0x116c13246578012) (w 0x171c11182190b52 0x18ae110862a8cb3 0x116a32fc1210cb1 0x19d61338263047e)) (q (w 0x864305845b095d 0x72412644af8cea 0x5e40e6806c8cef 0x83c21a406d8b4e) (w 0xf3c30744358416 0x1a061db838a8cff 0x17da213c139084d 0x6cc0bc45f7817a)))))) (q (q (q (q (q (w 0x2bc264468b8352 0x1a6e09c86308d27 0x19d608e82250ce9 0x9840d381af00d9) (w 0xb541b3406d848a 0x169a0d3c3ff07fa 0x3400845a78b7e 0x17a2008c009001e)) (q (w 0x48412345e9833e 0x1a862e583088d3f 0x1a8e1e381b307bd 0x11ea32bc00d0cad) (w 0x8fc0bc447b801a 0x1aa60e3826e847f 0x1aae13783ed0a5d 0x156211fc243047d))) (q (q (w 0x21c20542438502 0x50c0b4407f80fe 0x11641ca40878036 0x136404184be8287) (w 0x102e32a83948503 0x5b222cc2df0c7d 0x4d424845598bbe 0x11602284a08bbf)) (q (w 0x77232ac6c907c5 0x105c2ca46af82c2 0xbc426e8628882f 0x18a61a384ca89bb) (w 0x5e204bc229012d 0x183c22b866b0922 0x8a60b5816f031e 0x93222bc2c10709)))) (q (q (q (w 0x12460f2821b0442 0x8a21e2c0eb0789 0x8416042298272 0xa2a160c387070a) (w 0x6e42cf46b18276 0x13402482788d67 0x4e41388229040a 0xd4c35a85948d73)) (q (w 0xfea22fc45f09ba 0xce41a844dd87a6 0x137c33582c08d77 0x17ec06d85c68d7f) (w 0x1a2c2ac46c18442 0x1aac0e685bb05a6 0x33a137c15304de 0x10a409741038206))) (q (q (w 0x108423180d0825f 0x34621b843b0b62 0x108604480b30b5a 0x11d4214c3570c91) (w 0x57e0c7815e886f 0x63e1ab823708d1 0xdba234c4050465 0x1364250862105c2)) (q (w 0xdbe07d811b023e 0x18f423280f90bc1 0x22417883090ca6 0x69412a40f9815e) (w 0x63c2954465822e 0x7ac3508440831f 0x95a2acc1c105e2 0xd2426c45ad8346))))) (q (q (q (q (w 0xcfc31445bb811a 0x18a605a852a8bc3 0xc1405c833509e1 0x156219ac369062e) (w 0x1a2c07644f1846e 0xedc331821d0c0e 0x5c60bf817081db 0x9822acc0f90a55)) (q (w 0x19260dc83bf047e 0x40a329c46f0c7d 0xc6c2d44103815e 0x1b8a355c3ff0d43) (w 0xb541ff46c58b52 0x104c31046c987fa 0x19c0fb4413811a 0x90e13582428da3))) (q (q (w 0xde0f98407006d 0x16a2135c33908f5 0x18541fc8263030a 0x16a208dc2250236) (w 0x101e1fc8185877e 0xb0c23dc3390995 0x1b241ea860b07f2 0xc6c2d483ff07fa)) (q (w 0xafe15f828a8dc7 0xedc1c180230709 0x6141ef402386fa 0x191e32383c70c5e) (w 0x1b9e2c683a70b3d 0x1b8e2ca86e30c8e 0xdf426f81390581 0x137e1d385030b1a)))) (q (q (q (w 0x69a374c45b02d9 0x48435083ff0672 0xf541c946eb8cb2 0x140401184f88ddb) (w 0xafc1c146f18da6 0xdf410283b70276 0x138437584bc8277 0xbb215fc3170c8e)) (q (w 0x48408f82bb059a 0xedc13383e507be 0x123425c85870372 0xeac1d486f1057e) (w 0x9a414d42bf860a 0x16241db82c9096e 0x182c1e583e307be 0x86411186330372))) (q (q (w 0x8fc05c82b88797 0x14a40e084128173 0x9a4236812b0172 0x144c22d801b02d2) (w 0x18cc1e584bd09ae 0x86411182f1062e 0x182a00dc221044a 0x12342c381b90be6)) (q (w 0xea437882bf0036 0x6e37183050756 0xdba05cc193032d 0xbc4090858506ae) (w 0x99c1d086b284d3 0x12fc00d82690a06 0x163435c859e8573 0x1454281839d0742))))))) (q (q (q (q (q (q (w 0xae625f801b0572 0x16342cf819b0c21 0x116c1ce83a104ca 0x182c28a82690a06) (w 0x6c15c82190442 0x6e00d83a3097e 0x99630582230d89 0xffc36482c304d5)) (q (w 0x9a62ad86a107f2 0x76a043c14b010d 0x8fc30480a501a2 0x144c09d851081a3) (w 0x4ec292426b8a1e 0x4e435f42b98a46 0xdbe1d08594857f 0xe842cf441389be))) (q (q (w 0x99412c84df8b2a 0x140c2ac806d048a 0x148e06583170a2a 0x140c209862b0b3d) (w 0x6c18285230442 0xe8c07c826a8827 0x104c1d583a90de2 0xae207cc01b060a)) (q (w 0x1b4134452380da 0x32c18b80f90a46 0xea437883a30036 0x3e618284130756) (w 0x13fa134c2b90a51 0x108413480d10296 0x88c10c860b08b6 0x9ac04480f90412)))) (q (q (q (w 0xea437883a30036 0x6e18284130756 0x88415f862b0b15 0xeac1d486f10036) (w 0x14e200dc3050826 0xe8c29e85370276 0x34627683ab0752 0x1bb207cc3bf0d45)) (q (w 0x34209dc1790c66 0x6e00d853f060a 0x14f2068c3a30a71 0xf3c25642698756) (w 0xffa115c6070456 0x12b42df83cd08f6 0x9ae1fc83bf077a 0x40a15cc2a90bc1))) (q (q (w 0x80411641038846 0x104e0e085c4845b 0x322210c1a10869 0xcf418140c987aa) (w 0x734206820700ea 0xc0e197859280eb 0x81219ec1c70ced 0x3b4356445b8272)) (q (w 0x9bc16983b281db 0x17321d9c4e508fa 0xbc42c283570216 0xe42d3447b8036) (w 0x11f42ef83d30536 0x16542c6837d09ca 0xae42cf83a1074e 0x2d427845238a56))))) (q (q (q (q (w 0x1454281847b0a46 0x166223dc01b062e 0x4e421382290782 0x19fc25644f186fa) (w 0x14aa135c6a704d6 0x18a2291c26b0db2 0x148c2cf426b84d6 0x1ad420b452388f6)) (q (w 0x167c135852306a6 0x434067441788f6 0x163427885948a47 0x140c278c3a70742) (w 0x105e23d8305082e 0x7ec1cc83230805 0x1d40bc815707aa 0x119203ac5bf06fa))) (q (q (w 0x45e08b82e30bb2 0xc8e31781950b85 0x12821eac1210c2d 0x36419a4403822e) (w 0x161418b826f0492 0xe742ca8089097e 0x23426c80ed0b1a 0x6c0c78503082e)) (q (w 0x3b414040d98b0a 0x9ac22f858d0d72 0x140c20b80d90a2a 0x63c0e6807481b3) (w 0x23426c813b043a 0x105c18283170a2a 0xdf42ef85850036 0xe9c2c683a10b2a)))) (q (q (q (w 0x13c428180d90b3e 0x140c18280d90b3e 0x105c2dd851480eb 0xae403a40d980ea) (w 0x1d4278859e80eb 0x1d6281830501b2 0x1d206cc3a909f1 0x36403a40ed8dae)) (q (w 0xe0c13d8306831f 0x120c2e583b706fa 0x63c03a82f107e6 0x3b607680750da6) (w 0x3e631780f90b7d 0xd4c18c829f060d 0x120c2e582f10d6a 0x1d41f984810b62))) (q (q (w 0x8761d18586831f 0x1b6c2e181610a95 0x10dc2444161876e 0x1d400d824987e6) (w 0x9be1d1857e84d7 0x9ae03a818f04d6 0xcfc1a382a90aa9 0x9ac0c780750746)) (q (w 0x9ae1d18524831f 0x12e214fc3a30a21 0x87215cc4b70736 0x73409d421d8752) (w 0x54c2df81f307da 0xc1e0e083f485e3 0xc660c784e100e9 0xc641be85df05e1)))))) (q (q (q (q (q (w 0x1d40c7848d01da 0xfd61d58528866b 0x122a20bc3ab0a25 0x154a081c3f30206) (w 0xfcc2458447031e 0xeac03a801b066a 0x14ec213433580ea 0x3b418c833500ea)) (q (w 0x63c03a848d086f 0x160c28d852888bf 0x12042d8848b088e 0x63c00d83f30756) (w 0x1d422f80790626 0x6e18c833501da 0x12f4041834909ad 0x6c21b83ab031e))) (q (q (w 0x124139401b80ea 0x6c1388229009a 0xcd418c80ed084e 0x6e03a818f091a) (w 0xd2c32b407589e6 0x91436440ed8682 0xc662d180ce831f 0x140c19ac0af0665)) (q (w 0xd4c1b64437820a 0xd2c242445f8d6a 0x12160c7847b8682 0x95221bc4370949) (w 0xf4212ac2530842 0x13da1e8c33f068e 0x1d603a8345086e 0x172210c01b0ad9)))) (q (q (q (w 0x2bc067842308f2 0x1086210834d0c6e 0x10de1a0834b0995 0x1612278c19102f1) (w 0x54c27144218842 0x146e1a2856c89c7 0xf92210c4210036 0x1b229dc1b90c92)) (q (w 0xdf4271454b862e 0x48c3748087008e 0x88c10c860b04be 0x54c257854b044a) (w 0x6c2b68345062e 0x21e03a84210a56 0x461a0834b0021 0xcd210cc103010d))) (q (q (w 0x21c10c8535020a 0xd141a484cc8433 0x9e413a852e8843 0x40c1a2853089c7) (w 0x40e10c80870036 0x40c036c26500d9 0x1472081c075062e 0x131210cc01b068a)) (q (w 0x1474067810f069a 0x86429080af0036 0x40c1f9848b0846 0xd142584087810e) (w 0x866043801b0207 0xfcc244847508b1 0x12a407c84bd096a 0x21c03a84ab0432))))) (q (q (q (q (w 0x21c254831700da 0x1d604384bf00ea 0x10ac17b83ad0811 0x5fc0fe8127012a) (w 0x1bbc0c68015004e 0x16c42e981ed062a 0x12042238423082a 0x7042f283f30916)) (q (w 0x5605981e70002 0xd14286810f0669 0x54284834d0986 0x5603a838d0036) (w 0x83c0ed817b04ad 0x33c2da85d2804f 0x1614364810f045e 0xd3426c8345086e))) (q (q (w 0x6c00a80b30ada 0x5600a851500ea 0x12fa043c34509e5 0x129c03a84ab060e) (w 0x1b2423d4075802a 0x25600d84b10ad2 0xfcc245844700ea 0x5600a84a7097e)) (q (w 0x2dc0f6802d063d 0x340078272805b 0x134203ac289050a 0x54040834d068a) (w 0x2dc2108562816f 0x2de00a80810036 0xfcc244847500b9 0xd3404084d9024f)))) (q (q (q (w 0x15b200ac015016e 0x2dc00d8015024e 0x2de1a684d8802b 0x5400d83450a11) (w 0x144c1d58514824f 0xfa4287417b802a 0x1ad41a0836705a2 0xc5c28a812702f6)) (q (w 0x5600a801b0a12 0x12aa081c01b0206 0x11d418b806d0c7e 0x129416f83f30912) (w 0x5425f8103096a 0x117a036c015097a 0x122423a806d0216 0x12c424284ab07e6))) (q (q (w 0x12fc08184b50036 0xc1c254406d802a 0x5425384bf00da 0x122c22380950956) (w 0x5425384bf07e6 0xe6416b803c802b 0x9141ed406d852e 0x22e045812c812b)) (q (w 0xf82081c341034d 0xe3c2d541278596 0x106c2d985b103da 0x704040810f019e) (w 0xe6c269412d815e 0x33c21c86ee82f7 0xedc2a88010841f 0x6e41a6812d02f6))))))))) (q (q (q (q (q (q (q (q (w 0xb411e80288023 0x12ec0ec8213041a 0x106c10785b30b62 0xd5c08086930102) (w 0x2bc0e0858f09aa 0x4b400884c0805b 0xae2008c34d005a 0x16a412c402d8cc6)) (q (w 0x44016812d8446 0xfe40c282608023 0xf8c22582ec805b 0xb4305825b079e) (w 0xd2c0dc8659023e 0x6162d886e082f7 0x441b4817b0da5 0x5ee1a684c68023))) (q (q (w 0xdaa008c01101a1 0xd9a0ecc3f70dbe 0x10041a083f700e6 0xb412d825880e7) (w 0x25427581b90cb2 0x60c09340118022 0x14da016c3fb07ee 0xb8424f41278752)) (q (w 0xc5c2d481a6841b 0xd041b483f9077e 0x6a427641a7825a 0x1ce1e7831700e6) (w 0x6440ec818508dd 0x4041ab836900e6 0xf3c05a834d098e 0x1ce29e85050c1e)))) (q (q (q (w 0x1cc29c8323024d 0x1ce282853d0c1e 0x616331839b0a6d 0xe5c1f183ed0d5d) (w 0xb4416584ed0722 0xf340c285390d6a 0xd2c039834108ba 0x1642039c5050a7a)) (q (w 0x4b420341858b66 0xf3401684ac83b3 0x83e1ad86b4805b 0x8661a0834b0aad) (w 0x1b220e1c1c30859 0x96629a82578d42 0xa1628083a109f5 0xf4214bc36109b9))) (q (q (w 0xedc0dc83e505ca 0x13b40d384f68573 0xbdc12484f685ef 0x69c1ec80728493) (w 0x4042e8407383a6 0xc561a983fe85ef 0x1d400782790861 0xd2c1a0800d0012)) (q (w 0x8fc0d5854c8647 0x41408484490946 0x182c11182250202 0xeac12485008357) (w 0xcd62c086c88493 0x421adc3690491 0x93c0d54011849e 0x6ac0db81088357))))) (q (q (q (q (w 0x4260dc861501f6 0x14a20d5c0e30a6d 0xd6c03985170c56 0x6ac25b407387b2) (w 0x12ac110866a8357 0x6ac35c813908b6 0x16f41f841ab8752 0x4ee09d821b0392)) (q (w 0xe8c28880110a71 0x69c093401180e6 0x6e41e5826680e7 0x75407a817a824f) (w 0xfcc2f2848b082a 0x4ac09385050382 0x1cc1c083b70db6 0x14b40d580fb062e))) (q (q (w 0x145a07ac01106b6 0x6ac00a80f50212 0x414008852d06b6 0x46296810b0a5a) (w 0x3ec1ad865904d1 0x135a008c0110a5a 0x42c00840f58756 0x9e41c140118a5a)) (q (w 0x3c03a8009001a 0xf7c1a082bb059a 0x3441db81b90676 0x1ca084c35b043a) (w 0xd6c18b81090766 0x61c11640738022 0xd34081802d0646 0x93c10e83b707f2)))) (q (q (q (w 0xc5c1b4801100e6 0x1a2c0a5816880e7 0x4e434d821b0c1e 0x441ad821d00e6) (w 0x1ce1ad801101f2 0x1cc27040f9891a 0x542df85f680e7 0x177c14d80390d52)) (q (w 0x139423e837d05a6 0xd6c00880f900e6 0xd1427b4011862e 0x4412c821880e7) (w 0xd142bf40f9868a 0x15f2081c3a30022 0x4261a280110752 0xbc429040f981f2))) (q (q (w 0xfcc24584470a9e 0xdf42ef80110a1a 0xe12008c1030212 0x152409c84270276) (w 0x9242ef80f90022 0xd14081810906fa 0x3e60ec83da8023 0x19ca081c2450c5d)) (q (w 0xf2433d4109813e 0x4ee30c8308824f 0x6d20bdc089019d 0x19720c3c261040e) (w 0x442794195832a 0x7d20d5c01b034f 0x15b20dbc1c705fa 0xeac2b541d58bea)))))) (q (q (q (q (q (w 0xd142b681d50572 0x18243054087810e 0xeac2bd41d584b6 0x14ec2bc41d98036) (w 0x6c257837903b2 0x6da0ecc651010e 0x7e34b801f00ce 0x107430084ff03b5)) (q (w 0x7540a580a5019e 0x764104825f0c16 0x3ec041801f0a16 0x12cc33a84af099e) (w 0x21c00d83050ca2 0x6de00d84f4803f 0x7e328801f010e 0x7a043c1b709e5))) (q (q (w 0x144074401f8d3e 0x6540ad40518146 0xc941f583988147 0xb2416680a3050a) (w 0x2432d835d06f6 0x6405f80bb00a2 0xd1c1988121003e 0x195a00cc33f0692)) (q (w 0x146173833f068e 0x4841bd835d0cad 0x28e19f83470662 0x28c18280510031) (w 0xd74034801880a3 0xcc4090834507a2 0xd74034401980a2 0x64419f81bd0cae)))) (q (q (q (w 0x5243318263068e 0x641d783d50442 0x6632f83310242 0xe42002c005018d) (w 0x33a028c3d30526 0x170a009c0d30026 0xc92034c3e90076 0x6c28e40a387de)) (q (w 0x7340da40e98a3e 0x646148864282b7 0x65600d80110ac5 0x30418186cf0651) (w 0x157a0dbc32f05f2 0x11d433441bd8756 0x7661d584ca83ab 0x2a40f580410385))) (q (q (w 0x107c22180d30026 0x2a6082817a8027 0x11da0bdc5270911 0x49a0e1c049009a) (w 0xb3c02f41278526 0xee41c1405f80ca 0x179c05685f883eb 0xb5419542078102)) (q (w 0x104348421985a6 0x150c35885da8493 0x96e0dc816884b3 0x97e23c859d08e1) (w 0x16a134c3b907c9 0x11bc02e405b833a 0x66c0bc405d8976 0x8041f283e30312))))) (q (q (q (q (w 0xff405c82608337 0x56e0ad82608173 0x6b60d6860b0cc5 0xa1603a83b90bb5) (w 0xa7215cc31906e5 0x16a07bc50701ee 0x104202405b85ae 0x1a414d40418086)) (q (w 0xd941fd406987d2 0x187a164c3cd053b 0xca2167c12d0d4a 0x30c0fb42d58532) (w 0xb6c1ac42e7839e 0x23430c862085e3 0x11c42e58479082a 0x8040c184f085fb))) (q (q (w 0xa6c16886b68307 0x29c05584688607 0x80610085fe8633 0x1ac10080710b49) (w 0x1ae0e3837d07e2 0x4f41c281890c61 0x1ac1be815702f2 0x1c40e386d080e3)) (q (w 0xe140c481e28403 0x6640bc4189827a 0x1c41c982010312 0x1ae0e3837d00d6) (w 0x1c609f82c10ce5 0xdf409e82c10311 0x5642054199838e 0x10ca100c1c706fa)))) (q (q (q (w 0x1c4035820109c6 0x32038c1c706fa 0xfc417d807503ea 0x1c41be81c70536) (w 0x121c13940758792 0x11f421941f5870e 0xe540ac81f5027e 0x1c41be806b00ea)) (q (w 0x9d409f81f480eb 0xdf41c9839102b2 0x11b2100c07100d6 0x7d409f81bd837a) (w 0x62418783868537 0x7ec2df83f1027a 0xa6c0ac83950072 0x1c403581c706fa))) (q (q (w 0xa82038c20100ea 0xdf403581f50272 0x4f614c831c80eb 0x8434e821b03c5) (w 0xa841c3402184e6 0x55c0cc81790042 0x1ac0e3839508fa 0xdf4038813d00ea)) (q (w 0xa1c31680088043 0x71c13a813f070e 0xa4c1be813d00d6 0x12ca010c0710042) (w 0x1272035c4b10036 0x1b5c2814071820e 0x15b400d857a80eb 0x4fe0e68180820f))))))) (q (q (q (q (q (q (w 0x9620abc1830335 0xd5c02e4159876e 0x85c319825a80bb 0x6061be86d50272) (w 0x34004827507d1 0xea426d4189801e 0x189c17282e90312 0x5ba0c4c3c7041e)) (q (w 0xf94174828b003a 0x6cc1dd864d026a 0x760c486d3043a 0x6f20c4c3a309a9) (w 0x4e422b41998012 0x3620cdc37d084e 0x15920fac4e10372 0x83e2b882018036))) (q (q (w 0x7f60ff81fd03d5 0x7fe00d80110acd 0xc2417982f50485 0x88c0ae4217861a) (w 0xd5c273842882bb 0x90e05786cc8447 0x1fa12cc40d02f1 0x10406a80d30156)) (q (w 0xbc40e282ab087a 0xc7a03fc35505ba 0x41403f40ab815e 0x143c0b0829e80ff) (w 0x5862748515082e 0x9a20e2c23708c9 0x5040da425b85d2 0x5060dc8221035a)))) (q (q (q (w 0xf820d6c65909e9 0xf3417284010306 0xcfc1a3857706c2 0x582134c3b70cc6) (w 0xea42b842218442 0x58418584f484eb 0x84412881d6850f 0x15da0ebc08d0382)) (q (w 0x2e2128c33f068e 0x802145c2570d42 0x188c33442018022 0xd943424293822a) (w 0x7f40c681708537 0x6f20b8c1ed03d6 0xda061c0c50186 0x6c266403782b6))) (q (q (w 0x6c2b3415b899e 0x18740b0418d8ae6 0x7b60ff857283d7 0x15c20cac1950add) (w 0xf4c14e41fd8402 0x576122815c83ff 0x78a03fc47500fd 0x52100c1cb0126)) (q (w 0x614329401583a6 0x8dc078418585be 0x8a413881c2853b 0x1de22980768387) (w 0x762002c0070009 0x29404d41d9868e 0x77e0ef81608453 0x662138c00904ed))))) (q (q (q (q (w 0x9c20ccc00f001a 0xd3c0cc4271801a 0x82c01442778686 0xd041a581988053) (w 0xc3214fc1ff0417 0xb4c1fd42a18b96 0x3b4155c3650b5e 0x140c00884f505f2)) (q (w 0x1aac16786ca81db 0xda434c82c30d76 0x1a3c2e042cf8a06 0xffc310822f05de) (w 0x120c1a984470b96 0x4041f985d10916 0x6c27a82cf02c2 0x3cc28180ed09e6))) (q (q (w 0xb3e1f9850281db 0xba6281835305ed 0x13e20bdc17b07e5 0x584046831b0dca) (w 0xb8424b811f043e 0x11d424185cb06e6 0xc141b483370912 0x4040bd85010c3e)) (q (w 0x140c1f982e90a06 0x140c0d384f482f7 0xd5421e41a782f6 0x33c069807b0082) (w 0x43c16e80ad05e2 0x11d40d3832f094a 0xb3c24584890846 0x13bc076817b09e6)))) (q (q (q (w 0xb241cf404189fa 0xd0c1a7865703fe 0xd34043807b8a06 0x1b4a020c0410982) (w 0x140c27580750206 0x21e33c816080eb 0x1b5a020c04100e9 0x1ca03ac50307b2)) (q (w 0x7430f40738082 0x13cc00d84f506be 0x1cc03a85010a06 0x36200ec04109ee) (w 0xff2020c6d3024e 0x3da039c3cf084a 0x58203ac2b306c6 0x4c40b040cf8396))) (q (q (w 0x3b60e981d081a7 0x58207bc1dd02c1 0x2740b0410383c2 0x4c60f18160813b) (w 0x5820bdc1e502c1 0x24c0b040918122 0x26604c81608127 0x58204fc09f02c1)) (q (w 0x71c0b04137826e 0x71e0e48160834f 0x5820e4c21b02c1 0x89c0b041398272) (w 0x74631881608397 0x5820eec43f02c1 0x5240b041e187ae 0x78e30781608293)))))) (q (q (q (q (q (w 0x5820f2c24b02c1 0x119c0b04215842a 0x87e33581608437 0x582113c66d02c1) (w 0x1a9c0b0424b8c36 0xa361468160859f 0x58216ec49902c1 0x38c0b042e98626)) (q (w 0xbc61d7816081c7 0x58217bc33d02c1 0xc2c0b042fb8d36 0xc3e33381608617) (w 0x582189c5fb02c1 0x1b040b0431b8c56 0xc7e2488160863b 0x58204bc09702c1))) (q (q (w 0x10440b042bf857e 0x74e0e9822c8647 0x582116c5ef02c1 0x66c0b041818302) (w 0x42608481608337 0x582010c02102c1 0x5040b042018402 0x5860e181608283)) (q (w 0x15ec28f80ad0665 0xc960e086fa8387 0x20e07e80830385 0x9fc13e842f025d) (w 0xc3400b85450aea 0xc940bf830905e6 0xb1c143808d0bba 0x10541a4825102b6)))) (q (q (q (w 0xfcc24185cb0916 0x3f600f856101d2 0x474035808302b5 0x158400f80fd0242) (w 0xce415d84ca8107 0xeac011856a81fb 0x159c2b6811d8bea 0x56e11081de825f)) (q (w 0x4ea0bfc36307f5 0x96a09dc6010b96 0x84407841c38372 0xb8424d40f18382) (w 0x94607d811f06e6 0x13d212dc3a30ae5 0x17c401b416182c2 0x15e407c8532806f))) (q (q (w 0x104142865684fb 0x13d436b86d301b2 0x82a020c3410356 0x10428141ab8556) (w 0x8dc05a80f08083 0x195c14b86d281e3 0xa162818347067e 0xae2e4802b0b81)) (q (w 0x122c244842300fd 0xb7436b428787e6 0x1cc0f142ab8a06 0xb7c2808663076e) (w 0x122423a837305b2 0x1304089850307e6 0x13b414284f70556 0x19f402942ab803a))))) (q (q (q (q (w 0x4ec1b6844d06a6 0x44c046821104be 0x74276804109e6 0x7403d84c0803b) (w 0x13d414284f70556 0x7602084f30036 0x7600e80d90a05 0x20a020c33f03b1)) (q (w 0x15ec029c3050036 0x197c00e407b8036 0x12e409384bc8107 0xea41d183ab096e) (w 0x1ae1a2808300d6 0x640834083897e 0x1ae1a2806b0106 0x1102041c2570b19))) (q (q (w 0x1a0c13f80890542 0x15b41ae83ff045e 0x1ac1a281c1020e 0xf24249406b8106) (w 0x20e10e84e103ea 0x3d2035c06b04ae 0xf041a4812b040e 0x12341be833f0332)) (q (w 0x136a06cc06b09c2 0x6e409483a9067e 0x4a40ac806b003a 0x3d606c801d0372) (w 0x4a407a833f0aa9 0xe8c03580d90372 0x70c0ac40d9803a 0x36425c84b7097a)))) (q (q (q (w 0xeac1d483a30032 0x14c09740d9803a 0x17841a283a301b2 0x2742f1406b80d6) (w 0xbc418782630292 0x88400c812100f6 0xc6c2b5407b80d6 0x1ac097801d0742)) (q (w 0x3d6185801c81b3 0x3d206cc34501b1 0x106207ac06b06ea 0x34004800f018e) (w 0x49e067815a818f 0xc040938067064d 0x77a033c0f500d6 0x28415882950146))) (q (q (w 0xc14035822100ce 0x3d4063834901b2 0x79c03d833f068e 0x28609b817a80cf) (w 0x1410c814107c5 0x3d406382e500ce 0xcfc035807b03ce 0xafc3734005868e)) (q (w 0xafc0414067860a 0x140cc801d00ce 0xc14110833f068e 0xc2a002c0d900d6) (w 0x74002806b06ee 0x140298106800b 0x41a002c0d9060a 0x14e1a2820f0752)))))))) (q (q (q (q (q (q (q (w 0x41a033c3a70b19 0x3fc078406b868a 0x20e174801c80f7 0x72051c1350039) (w 0x54c00e40c785f6 0x3c61af86b481b3 0xdca07ac32103f5 0x7207fc2e30222)) (q (w 0xf9c31e404f809e 0xab415983508223 0x4be04486028253 0x5842b883a504f9) (w 0x1b7209ac24f0af6 0x8840bd41418066 0x4dc00e41538132 0x720a9c153026f))) (q (q (w 0x28400e415982de 0x740c084548143 0x6f41d183a908fe 0x606069801c82df) (w 0x642478091024d 0x7200cc153026a 0x39e07381278092 0x3aa0a9c1550039)) (q (w 0xd9413881c38442 0x2fc11a832b0652 0x71c0da41d98016 0x61e13080b9030e) (w 0x97400e80d302cd 0xec11081870b52 0x76414a82990066 0x2fc0058235054a)))) (q (q (q (w 0x72005c1350032 0x9bc2c240338272 0x34e1f681de8077 0x1b41cc819d00b1) (w 0x8840698153007a 0x37401d8299023e 0x6405f800b01b6 0x171c00e400b826a)) (q (w 0x39a005c2210016 0x2fc00581210662 0x40a005c1350032 0x8c200cc091019e) (w 0x35c09481990d76 0x196418e81c30236 0xc6c1b480e30626 0x2e005801d026a))) (q (q (w 0xee05d80bf0abd 0x7201ec1670039 0x2640504059829e 0x28614d83fa80db) (w 0x982069c01b0015 0x35e2d481790cde 0x5ec0c0815b038e 0xe8c2f540db8442)) (q (w 0x2e005801b01b6 0x5b409c81550b0d 0x12400581b90c1a 0x12340cd84e08017) (w 0xea40b7801d0016 0x36c048809d0132 0x34c06d809d0ada 0x1260b5801c8017))))) (q (q (q (q (w 0x2461a583410019 0x1612069c3650d69 0xaec1ee40db832a 0xff42f482bc81bb) (w 0xce4161857681c7 0xe841d5859481cf 0x1c608580708243 0x4d60d385410039)) (q (w 0x12fa09cc1510039 0x742086c4d9021a 0x5460f1814f8302 0x92c1fc86c901cd) (w 0x4407440e78b7e 0x173c22a40e98a3e 0x9cc13c81bd0752 0xac415782b70996))) (q (q (w 0x3f616580fc82ab 0x720adc1af0039 0x6cc00e41678362 0x4ce099801c82d7) (w 0x720b7c1b90039 0x6a400e41878376 0x5960b2801c832b 0x72026c04d0039)) (q (w 0x11c00e404b8096 0x52e0a5801c808f 0x720a6c14d0039 0x5a400e416382c6) (w 0x760b6801c82d3 0x7e201bc245006d 0xb9c0aa416d81b2 0x1814141419b809a)))) (q (q (q (w 0x5e2045c1c10116 0x2aa0cec16b032a 0x1982055c57b0522 0x440c641a981b2) (w 0xf20c6c317002a 0x3140fc41338266 0x4e413640c58272 0xbd405840bd817a)) (q (w 0x1c60c38070835f 0x17b400e81cd0339 0x6c614481e0830f 0x5020d9c0330205) (w 0x3640cd4141805e 0xa3406781b28337 0x5640af8048819f 0x7dc09f801c82bf))) (q (q (w 0x52c0bc413f83f2 0x151c2df81cd03f2 0x6d60b581588367 0x5540ad804d0265) (w 0xfb41f781cf04b2 0x4ce0d480bd01b2 0x5dc1f683030929 0x6a405e80d902e6)) (q (w 0x12205ec2450266 0x60c0b44133827e 0xef406e413f83e6 0x78c15d807281bb) (w 0xdfa039c3bd01d6 0x37422e41738cc6 0x91406240dd82fe 0x5e40c08158818b)))))) (q (q (q (q (q (w 0xf2018c14d0062 0x7ac0a683110282 0x3dc04f81c702aa 0x5bc110820102f6) (w 0x5de0c7820a8283 0x24006800f02a9 0x361a3833f0013 0x32007c01f0a49)) (q (w 0x51c10b41b983fe 0xeec0b583e4828f 0x5a20e1c64b0377 0x28c1c240318062) (w 0x1340aa41698786 0x54410a41cf824e 0x9520a8c0c10436 0x15e20ecc3190006))) (q (q (w 0x72c0a741df8756 0xfc40e48172829f 0xd8c17f82f7049a 0xb240a880730012) (w 0x3a40f280e682a3 0x70a073c2cf02a2 0x1b1c1b9835305b2 0x198c115818904be)) (q (w 0x9ac10e801b01ce 0x22073c48d0216 0xd3c1a1822f0d92 0x1054209818900ee) (w 0x1de10e86630412 0x6c03b815102c1 0x39c1f9848b043a 0x1cc0044077891a)))) (q (q (q (w 0x1b1a073c2c900ea 0x6240ab825f062a 0xb24004834f0576 0x96c03a821d0cc6) (w 0x1d619b80e70036 0x1dc03a801b04b5 0xe8c2b34075891a 0x9bc068807500ef)) (q (w 0x346154800c80eb 0x14a03ac075091a 0x89405c40e784d2 0xda05cc245031e) (w 0xde1d18525025a 0x11d41d1820d06e5 0x4b413380fb0912 0x99c08f826f07e6))) (q (q (w 0x1d4246816f025a 0x163c14384b881d3 0xdc0f380010746 0x9bc03a848d01d2) (w 0x141d1800e806f 0xc52007c075006e 0x3c03b4037845e 0x1d612881ac801f)) (q (w 0x78a03bc3630331 0x30c0f980870296 0x69c0a785470b7e 0x3a60c081b4810f) (w 0xf60f881830079 0x47c26780ff0935 0x2a605680a881f7 0xe4c1ca829900b5))))) (q (q (q (q (w 0x5f40144035806a 0x80c0c582530056 0xa6322810b046e 0x114c1d585970a7a) (w 0xe341f9848b088e 0x160a015c00f07ea 0x4ca015c02b0756 0x4f406c80c10336)) (q (w 0xfbc07a405b86fa 0xdf40b485bf04b2 0x3c06c86710192 0x4ca064c02b09c2) (w 0x19c40a186650072 0x138401cc0d906fa 0x3fe00d81de81eb 0x3c01580c901e9))) (q (q (w 0xac0dc800e8057 0x15e414b80408193 0x3c015801b0192 0xaf403880e28057) (w 0x114c164817f0012 0x3c1e383f30916 0xb2406e40418056 0x3c0158041078e)) (q (w 0x6c01182748083 0x1040158023801e 0x3c400d80e68083 0xae007802b0082) (w 0x734132815d01ad 0x9dc1a840418352 0x99435580eb06c6 0x3c270807183fe)))) (q (q (q (w 0x3ec0d640c98056 0x2a425940d78236 0x1224211847501ae 0x10428f83f30916) (w 0x3c00d856f0af2 0x22064c0c90056 0x34e1e3817f01a6 0xac00786470191)) (q (w 0xac14b800c8057 0x21c1fa402b801e 0x5fc00440878056 0xf1c039c2c900e6) (w 0xac00780870193 0xf0403b831e810f 0xdf401980510582 0x35e0e380f680ef))) (q (q (w 0xac007807709c1 0x32203bc08703ce 0xae00780770056 0x760ca80590039) (w 0x8a03bc02b01fd 0x34a011c0770056 0xae0b783c7057a 0x91406c82b50179)) (q (w 0x8c08e800e80ef 0xd601a80568047 0x15e15382190019 0x78a043c0710515) (w 0x2f63318073079e 0x11e023804b0379 0x22025c0a703b1 0xd2c16480098682))))))) (q (q (q (q (q (q (w 0xcb403780ec814f 0xdfc12082d307e2 0xbe412b83ff07f6 0x3bc105406f8d7a) (w 0x8c14f848c8193 0x552069c023014e 0x73a061c0c30bfa 0x37606c818705ce)) (q (w 0x1fa06fc0c101bd 0x1fe2278451083e 0x9e2298415004d 0x163413d812b0d01) (w 0x2241d8861303b6 0x38e129844d0c02 0x75a073c0ad0539 0x5c431a40eb833e))) (q (q (w 0x107420d86010b66 0x70405680a9025e 0x91406140a9820a 0x7c29540c3818a) (w 0x46c29f401f800a 0x43c2078478818b 0x10429540ed8102 0x2c400b863481df)) (q (w 0xbd410986010b66 0x4bc31c841d0836 0x132411e823b0c7a 0x14aa00bc689015a) (w 0xd9403740b182ee 0x1be10580b103ce 0x15742cd81c1002d 0x5e2ca8081021e)))) (q (q (q (w 0x48c162804700c1 0x1c28c81970326 0x18ec12380fd0d76 0x5c29586950186) (w 0x12fc037856d0252 0x1892003c4d90b0a 0x3bc087859f01da 0x12fc26c8585000e)) (q (w 0x93c2cd80a8800f 0x1c1a6856d01e6 0x2e200bc4bf0b0a 0x1c00b852b0082) (w 0x5e2a88436800f 0x18f2020c16f076e 0x8ec10985b3035e 0x4bc20d808b047a))) (q (q (w 0x13242c6856d0b72 0xb24331868d015a 0x43c2ae859b025a 0x11e0e084d90102) (w 0x165402380950a55 0xac00384bf0b0a 0x8bc343402b800e 0x11e05681050b72)) (q (w 0x186044834d0ad9 0xac030834f008d 0x8fa023c4bf0b0a 0x11c29582610d4a) (w 0xac003816f044a 0x94021804a800f 0x45415c802701aa 0x19a423c84530846))))) (q (q (q (q (w 0x161429f859f05be 0x16b2012c59b0aba 0x95411c8233086a 0x1f41248003080a) (w 0x108c08a8025010a 0x167c334847908a6 0x166c2ae85850a7e 0x10da001c4bf000e)) (q (w 0xdc07140258592 0x84417e811506da 0x14fc26c80a70ada 0xc2c284bf000e) (w 0x9e16486ac800f 0x7c001c003000e 0x39c25f40078a7e 0x1c26c8211021a))) (q (q (w 0x59c031402b8382 0xb5c2df82cd06ee 0xfec327800d00ae 0x29401f804506be) (w 0x4ec20e852301aa 0xac29583450ada 0x12fc040810d0006 0x1e00384d90422)) (q (w 0xe00383490005 0x15b417c81250355 0x1e00180cb062e 0xc142cf807106dd) (w 0x167c033853f000e 0xdcc17e856c800f 0xc0658317024a 0xb7c1088113001b)))) (q (q (q (w 0x82c11485a08057 0x704108856d05f2 0xfe17e8372806f 0xb7c1088113006e) (w 0xde2cf85850056 0xbe40db809b0121 0x10e00180c10ada 0x26c19483b50bd9)) (q (w 0xc241c482ef07da 0x16342e583c30146 0xdcc13d827f08e2 0x6cc021808d0bae) (w 0xc01b852b0182 0x161401582df0226 0xae00384d90b3e 0xde2b682f90191))) (q (q (w 0x844089800d007e 0x167c16f800709b2 0x137a003c02b0b0a 0x7a2003c0070372) (w 0x110416d8463028e 0xc9409d836b0876 0x3604681c105fa 0xae29f80f9000d)) (q (w 0x3201fc025000d 0x74c1ff823706a6 0x198c1db838b0146 0x844089824f0b36) (w 0x1b942c6830d04f6 0x234209843b08c6 0x1364015803f0ada 0x344003400d800e)))))) (q (q (q (q (q (w 0x16540068585007f 0xaec02782ec801b 0x5ac0dd80a302b2 0x10c1ce858c8087) (w 0x165406081b30592 0xc003800d0a56 0x8bc07582bc801b 0xf1c317856d0142)) (q (w 0x44c0068007004a 0x9601584d90b0a 0xc01280dd0a55 0x1e01f800d000e) (w 0x1a006c003018a 0x1632012c4df004e 0x42c2eb827f0ce2 0x1e4047829902a6))) (q (q (w 0x15b42c2859f05be 0x4642014027865e 0x14aa015c0070006 0xac117823702da) (w 0x14401a402b804a 0x67c25086e706fa 0x14ac11b8203022e 0xdcc23c845301be)) (q (w 0x1c01280270216 0xb7c006802b0006 0x14aa013c5850b3e 0x13c0cd84a1038a) (w 0x11e42298027024e 0xb7c012810b06e6 0x16142cf800d0006 0xc2417782d4804f)))) (q (q (q (w 0x14aa015c079011e 0x394093819b0406 0x11c422985cb0056 0x1c001837308f2) (w 0x9201ac10b004a 0xac0704037806e 0x12842e5804f0232 0xd41b981a508e2)) (q (w 0xc013810b006e 0x167c16f8025000e 0xbaa013c585001a 0x67c032805f069e) (w 0x114c08c80550406 0xdcc08b84790942 0x73c295810b046e 0x9c05d80c10076))) (q (q (w 0xc2cf82df001a 0x282001c585000e 0xc00383c7069e 0x6e40124003804a) (w 0x2fc04d40038006 0x7c2c240078562 0x9608a8242801b 0x1752013c3450b09)) (q (w 0x20406682910546 0xd5c25f8105015e 0x15b405b80030af6 0x2ac23584230036) (w 0x15ec1ab84bf0b2a 0xc2bd80150006 0x88a006c53f001a 0x15ec2ca8291015e))))) (q (q (q (q (w 0x12fc00685850006 0x1ac001857b002a 0xcd4295400d8006 0x11e403b8447086e) (w 0xd5c36683710b2a 0x15ec083853f001a 0x362cf82df0006 0x41c1a6810109b1)) (q (w 0x1652006c00d0006 0x1042c68647073a 0x3400181070a7e 0x14ac0ae81b2801b) (w 0x3429f80a5016a 0x1b9a006c0030af6 0x14ac2cf81210072 0xc2bd800d00f6))) (q (q (w 0xf3435284ac802b 0x6c2b68437005a 0x3403d852b002a 0x14aa006c0030af6) (w 0xd340834015830a 0x36001800d09b2 0x6c006851b0b09 0xeac001c0030af6)) (q (w 0x340c68578801b 0xc1d1800301a6 0xc1a28022801b 0xb606985728057) (w 0x15d201ac0d30a3d 0xb441f4403781a6 0x34c2b886b500d2 0xc01680030752)))) (q (q (q (w 0x36001818d001a 0x15ba01fc0d30a65 0xe8c006404381a6 0xd2c004400d8006) (w 0x138406e82748013 0x36a022c00d0006 0xae00180d30056 0xd2023c0110005)) (q (w 0xe2022c003008a 0x34001803500b6 0xd60018011008a 0xe601a83070005) (w 0x114c22380290055 0xe401b83f30916 0xa60018035071a 0x122423a80750019))) (q (q (w 0xfc069800307e6 0x44001802b0052 0x3600180230006 0x3402383a30059) (w 0xc006800f0006 0xcc11382048007 0x33c003400d8006 0x6c417c832f013a)) (q (w 0x582003c0090006 0x2600180070022 0x51414784950b29 0xd5c0f785d50322) (w 0x6fc08982df016a 0x25c26c81cb038e 0x14ac01380030066 0x40c0bd82270b3e)))))))))) (q (q (q (w 0x274019800d03ba 0x2429f857b0006 0x1e001800b000e 0x260a986650091) (w 0x20c084809302a9 0x2e00181a7026a 0xcc2a183a303d9 0x440ef800301a6)) (q (w 0xc0a0400d81a6 0x3400384be801f 0xc05e859e8053 0x1b0c0ea84448057) (w 0x2c2958131037e 0xc29f802b0066 0x45405682b8805b 0x14ac016807905be))) (q (q (w 0xa4015853f0016 0x8dc149402d801a 0x2c295802d0412 0x3429f80290056) (w 0x884007828a8017 0x157c00480030066 0x80410f817b013e 0xcc006800b0442)) (w 0x2600680270006 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,53),(2,15101075511),(3,15369674905),(4,15369691349),(6,15369674873),(8,14295179351),(9,69952773377026010453851045877095014422),(10,6715155336914478489665),(11,1085497266863997048),(12,90170222338100),(13,712789),(14,132506654728328),(15,15101075576),(16,127008962437172),(17,1736825),(18,4169428084752130777113),(19,14295171168),(24,837766298721116212),(25,15369281588),(29,968358042658701432),(30,7047507517102942773384),(32,1085493418573439096),(33,123153423269974),(36,11141415048),(38,10268778629),(41,15302664406),(43,123709555400854),(44,15503581351),(46,436896996771946521),(54,103364361756724),(57,132507124817972),(63,11843287130214052151321),(67,72543998794588037716648124),(73,117107988783156),(76,84122639835188),(79,117107988668468),(94,132506520838196),(99,125906699345972),(105,1761401),(107,103366643712052),(108,15503646887),(116,132502762094644),(123,103366039732276),(124,1974465),(129,97867541938228),(131,14363033720),(134,702645112807104545),(136,3136176193705483616276),(147,10268778631),(155,11074052148),(156,12282290311),(159,851280946833703076),(164,11879686196),(165,12282355879),(166,11745419399),(167,12282339380),(170,9798992004),(172,11812503688),(173,12953460909),(175,1035927980860309638),(177,11208532105),(178,11879620745),(188,12483674284),(189,103365100077108),(192,11611185204),(206,16174760113),(211,12282388532),(227,12550823988),(228,12685107252),(232,103366375276596),(241,12685000756),(254,125358687854692),(257,1441205211435032624),(272,12953559092),(278,117110606028852),(314,125358687854678),(318,117655261069376),(320,702645112807268373),(348,3579028655863706599444),(399,999899183841443892),(401,959370086669557812),(447,15436906723),(482,131956697694380),(560,132506654916774),(657,10330469431197724491796),(731,1265545583842967574),(735,12819292332),(800,124259109626003),(810,8892402617900418334854),(817,16175112380),(820,1585329197751476249),(883,16107995256)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2720205,get4 s2720205 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2720205 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x198c00b81c90339 0x167a005c003076e 0x52007c00b004a 0x167c00785950042) (w 0x15ec00384bf0016 0xc006853f0012 0xae2005c00d004e 0x1e416f80b3021e)) (q (w 0x5ec2cf852b09b2 0xcc02080c7069a 0xc00f85850442 0x1c25f857b0016) (w 0x57a003c009001a 0x12fa004c155009a 0x35c0bc400b8046 0x1240a4814d03c6))) (q (q (w 0x36001812702b2 0x1b4024805903c5 0x340aa8009009a 0xcc004c0030032) (w 0x2e003800b0006 0x15ea006c0070045 0x1c2b6801b017a 0x3e00680030b3e)) (q (w 0x684334801308e5 0x1fc11b82030346 0x1c2b68001015a 0x454007852b0b36) (w 0x6006800b0a7e 0xf640008221010d 0x6c2bd800f06d2 0xc00680070ada)))) (q (q (q (w 0x2e00180f68003 0x5ea007c0030205 0xc04940138006 0x5e0018098802b) (w 0x69a00cc003013d 0xc0e3401f8006 0x9600182208043 0x78a013c00303a1)) (q (w 0xc18f40298006 0xb600183228057 0xca01ac0030459 0xc09b40338006) (w 0xe60018180806f 0x53a01fc003018d 0xc07440418006 0xc60018030808b))) (q (q (w 0x15b2001c00300e5 0x10c2c240478046 0xac00b803a8087 0x12fc198835f00ae) (w 0x15ec00080430066 0xd240214017801a 0x16dc291402b8002 0xffc11780ad0222)) (q (w 0x11c14084d9021a 0x14fa01dc0cb000e 0x5c015803b000a 0x10c006857b06be) (w 0x1c023801b0002 0x1c011852a8003 0x52c09f40018002 0xfc019801f0052))))) (q (q (q (q (w 0x8c08340018002 0x5400c8154800b 0x6401b800e800f 0x6401b8012801b) (w 0xb2009c03502aa 0x11401481790042 0x7f42c64015803a 0x42c680d30002)) (q (w 0x8dc02e4017873a 0x6e32081548033 0x16fc01c803d004d 0x4e40fb81f3005e) (w 0x3600f800d0036 0x4400080d304e9 0xa00ec0230037 0x15ec00b8595078e))) (q (q (w 0xe000801d0dce 0x58c0b2865508c1 0xf1c00a8009024e 0xc18b80170b2a) (w 0x74373801d097e 0xc18b80050002 0x7429580030032 0xc18b8052800b)) (q (w 0x400e80050b0a 0xdfc00680228007 0xbc00340058002 0xe4005800f007a) (w 0x7dc0f980230b7e 0xc00f800501b2 0x7cc02085be800b 0x7c002859501b2)))) (q (q (w 0x9f2001c0170006 0x1600180d30022 0x1429f80f90b3d 0x6c02340058006) (w 0x56c01c8030800f 0x9400983c502ea 0x1c00080030a7e 0x16023800507b2)) (w 0x8c00180f90a7d 0x8c3738005060a 0x8005060a 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h20 h28 h36 h44 h52 h58 h59 h62 h64 h79 h81 h92 h100 h110 h122 h123 h126 h127 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R (R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123) u128 128)
  have u125 := (R u127 (R u126 (R u121 Z3132 121) 126) 127)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720205 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1475 85),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R u1 Z7 1)⟩,⟨Z471,(R u36 Z1727 36),Z3858,Z471⟩,⟨(R u15 Z781 15),(R u121 Z2106 121),(R Z4030 u20 20),(R u15 Z781 15)⟩,⟨(R u85 Z1103 85),Z2541,Z4136,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u126 Z1539 126),Z3437,(R u65 Z70 65)⟩,⟨Z507,(R u36 Z1822 36),(R Z3915 u124 124),Z507⟩,⟨Z822,Z2211,Z4056,Z822⟩,⟨Z1191,(R u52 (R u36 Z2653 36) 52),Z1191,Z1191⟩⟩,⟨⟨(R u36 Z150 36),(R u127 Z1583 127),Z3574,(R u36 Z150 36)⟩,⟨Z548,(R u101 Z1937 101),(R Z3943 u20 20),Z548⟩,⟨(R Z932 u81 81),(R u126 (R u110 Z2361 110) 126),Z4081,(R Z932 u81 81)⟩,⟨(R u57 Z1239 57),(R u126 Z2796 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z402,(R (R Z1654 u92 92) u128 128),Z3708,Z402⟩,⟨Z613,(R u36 Z2029 36),Z4001,Z613⟩,⟨Z1016,(R u127 Z2416 127),Z4114,Z1016⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z2909 u128 128),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1500,Z3325,(R u65 Z23 65)⟩,⟨Z475,Z1758,Z3863,Z475⟩,⟨(R u15 Z786 15),(R (R (R Z2140 u44 44) u46 46) u58 58),Z4039,(R u15 Z786 15)⟩,⟨(R u85 Z1111 85),(R Z2592 u122 122),Z4143,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u126 Z1545 126),Z3495,(R u1 Z92 1)⟩,⟨Z515,(R u37 Z1882 37),Z3924,Z515⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z2220 u123 123),Z4061,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1215,(R u52 (R u36 Z2661 36) 52),Z1215,Z1215⟩⟩,⟨⟨Z175,(R u127 Z1592 127),Z3602,Z175⟩,⟨(R Z560 u79 79),(R u101 Z1985 101),Z3947,(R Z560 u79 79)⟩,⟨(R Z959 u20 20),(R u126 (R u110 Z2371 110) 126),Z4085,(R Z959 u20 20)⟩,⟨(R u121 Z1268 121),Z2838,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z437 65),Z1659,Z3722,(R u65 Z437 65)⟩,⟨(R Z617 u92 92),Z2051,(R Z4017 u20 20),(R Z617 u92 92)⟩,⟨(R (R Z1037 u92 92) u116 116),Z2435,Z4119,(R (R Z1037 u92 92) u116 116)⟩,⟨(R (R Z1363 u28 28) u59 59),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1512,Z3333,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z488,(R u36 Z1773 36),Z3875,Z488⟩,⟨Z792,(R u110 Z2156 110),Z4043,Z792⟩,⟨(R u85 Z1157 85),(R (R Z2641 u116 116) u123 123),Z4149,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1554,Z3521,(R u65 Z117 65)⟩,⟨Z520,(R u101 Z1894 101),Z3929,Z520⟩,⟨Z920,Z2256,Z4068,Z920⟩,⟨Z1220,(R u101 (R u85 Z2736 85) 101),Z1220,Z1220⟩⟩,⟨⟨(R Z190 u100 100),(R Z1627 u28 28),Z3618,(R Z190 u100 100)⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1995 101),Z3952,(R (R Z589 u28 28) u44 44)⟩,⟨Z970,(R u110 Z2377 110),Z4089,Z970⟩,⟨(R Z1282 u81 81),Z2842,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z447 65),(R u37 (R u1 Z1678 1) 37),Z3759,(R u65 Z447 65)⟩,⟨(R Z669 u69 69),(R u57 Z2067 57),(R Z4021 u20 20),(R Z669 u69 69)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2460 u44 44) u64 64),Z4125,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1384,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z1384,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u126 Z1530 126),Z3375,(R u65 Z63 65)⟩,⟨Z499,Z1811,Z3904,Z499⟩,⟨Z814,(R (R Z2191 u44 44) u59 59),Z4051,Z814⟩,⟨(R u85 Z1168 85),(R Z2646 u123 123),Z4155,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u15 Z1561 15),Z3564,(R u65 Z129 65)⟩,⟨Z541,(R u101 (R Z1904 u69 69) 101),Z3933,Z541⟩,⟨Z924,(R u110 (R u101 Z2304 101) 110),Z4072,Z924⟩,⟨Z1226,Z2791,Z1226,Z1226⟩⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z1634,Z3665,(R (R Z350 u69 69) u79 79)⟩,⟨Z596,Z2011,(R Z3958 u124 124),Z596⟩,⟨Z982,(R u15 Z2391 15),Z4095,Z982⟩,⟨(R (R Z1312 u28 28) u58 58),Z2859,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z459,(R u101 (R u65 Z1704 65) 101),Z3764,Z459⟩,⟨(R u15 Z734 15),(R u121 Z2093 121),(R Z4026 u20 20),(R u15 Z734 15)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u110 Z2476 110),Z4129,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R (R Z1392 u92 92) u123 123),(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1481 85),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R u1 Z18 1) u5 5)⟩,⟨Z472,Z1732,Z3859,Z472⟩,⟨(R u15 Z783 15),Z2112,(R (R Z4031 u20 20) u124 124),(R u15 Z783 15)⟩,⟨(R u85 Z1104 85),(R (R Z2588 u116 116) u122 122),Z4137,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u126 Z1541 126),Z3439,(R u65 Z71 65)⟩,⟨Z510,(R u52 (R u36 Z1837 36) 52),Z3918,Z510⟩,⟨(R Z825 u79 79),Z2214,Z4057,(R Z825 u79 79)⟩,⟨Z1197,(R u52 (R u36 Z2655 36) 52),Z1197,Z1197⟩⟩,⟨⟨(R u36 Z156 36),Z1584,Z3575,(R u36 Z156 36)⟩,⟨Z554,(R u110 (R u101 Z1939 101) 110),Z3944,Z554⟩,⟨(R Z934 u81 81),(R u126 (R u110 Z2365 110) 126),Z4082,(R Z934 u81 81)⟩,⟨(R u57 Z1248 57),(R u126 Z2797 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨Z404,(R (R Z1655 u92 92) u128 128),Z3713,Z404⟩,⟨(R Z614 u92 92),Z2031,Z4003,(R Z614 u92 92)⟩,⟨Z1018,(R u127 Z2420 127),Z4115,Z1018⟩,⟨(R Z1339 u122 122),(R (R Z2910 u116 116) u128 128),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1501,Z3327,(R u65 Z25 65)⟩,⟨Z476,(R Z1760 u100 100),Z3864,Z476⟩,⟨(R u15 Z787 15),(R (R Z2141 u44 44) u58 58),Z4040,(R u15 Z787 15)⟩,⟨(R u21 Z1130 21),(R (R Z2593 u116 116) u122 122),Z4144,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u126 Z1546 126),Z3500,(R u1 Z102 1)⟩,⟨(R u15 Z517 15),(R u37 (R Z1888 u5 5) 37),Z3925,(R u15 Z517 15)⟩,⟨Z883,(R Z2221 u123 123),(R Z4062 u124 124),Z883⟩,⟨Z1216,(R u52 (R u36 Z2664 36) 52),Z1216,Z1216⟩⟩,⟨⟨Z179,(R u127 Z1597 127),Z3614,Z179⟩,⟨Z565,(R u101 Z1986 101),Z3948,Z565⟩,⟨Z967,(R u126 (R u110 Z2372 110) 126),Z4086,Z967⟩,⟨(R u121 Z1271 121),Z2839,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z441 65),(R u37 (R u1 Z1666 1) 37),Z3724,(R u65 Z441 65)⟩,⟨Z618,(R Z2058 u100 100),(R Z4018 u20 20),Z618⟩,⟨(R (R Z1039 u92 92) u116 116),(R (R Z2457 u44 44) u46 46),Z4120,(R (R Z1039 u92 92) u116 116)⟩,⟨(R (R Z1364 u28 28) u59 59),(R u121 Z2942 121),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1517,Z3337,(R u1 Z37 1)⟩,⟨Z495,Z1808,Z3881,Z495⟩,⟨Z793,(R u110 Z2161 110),Z4046,Z793⟩,⟨(R u85 Z1159 85),(R (R Z2642 u116 116) u123 123),Z4150,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u15 Z1556 15),Z3522,(R u65 Z118 65)⟩,⟨Z522,(R u101 Z1895 101),Z3930,Z522⟩,⟨Z921,Z2262,Z4069,Z921⟩,⟨Z1221,(R u101 (R u85 Z2742 85) 101),Z1221,Z1221⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1629 u28 28) u64 64),Z3619,(R Z270 u5 5)⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1996 101),Z3953,(R (R Z590 u28 28) u44 44)⟩,⟨Z971,Z2382,Z4090,Z971⟩,⟨Z1288,(R u127 Z2849 127),Z1288,Z1288⟩⟩,⟨⟨(R u65 Z449 65),(R u101 (R u65 Z1692 65) 101),Z3760,(R u65 Z449 65)⟩,⟨Z671,(R u57 Z2070 57),(R Z4023 u20 20),Z671⟩,⟨(R u85 Z1060 85),(R (R (R Z2461 u44 44) u46 46) u64 64),Z4126,(R u85 Z1060 85)⟩,⟨(R (R Z1389 u92 92) u123 123),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u126 Z1533 126),Z3432,(R u65 Z64 65)⟩,⟨Z500,(R Z1813 u100 100),Z3908,Z500⟩,⟨Z815,(R (R Z2193 u44 44) u59 59),Z4052,Z815⟩,⟨(R u85 Z1170 85),(R u52 Z2649 52),(R Z4156 u124 124),(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u15 Z1565 15),Z3569,(R u65 Z130 65)⟩,⟨Z542,(R u110 (R u101 Z1933 101) 110),Z3935,Z542⟩,⟨Z925,(R u110 (R u101 Z2311 101) 110),Z4074,Z925⟩,⟨Z1227,Z2792,Z1227,Z1227⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1635,Z3668,(R (R Z352 u69 69) u79 79)⟩,⟨Z604,(R u36 Z2016 36),(R Z3981 u20 20),Z604⟩,⟨(R Z983 u81 81),(R u127 Z2411 127),Z4096,(R Z983 u81 81)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2889,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z460,Z1712,Z3823,Z460⟩,⟨Z777,(R u121 Z2096 121),(R Z4027 u20 20),Z777⟩,⟨(R u21 Z1077 21),(R Z2486 u128 128),(R Z4130 u124 124),(R u21 Z1077 21)⟩,⟨(R Z1393 u123 123),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1490 85),Z3321,(R u65 Z19 65)⟩,⟨Z473,Z1755,Z3860,Z473⟩,⟨(R u15 Z784 15),Z2117,Z4035,(R u15 Z784 15)⟩,⟨(R u85 Z1106 85),(R (R Z2589 u116 116) u122 122),(R Z4138 u124 124),(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u126 Z1542 126),Z3458,(R u1 Z90 1)⟩,⟨Z512,(R (R u36 Z1840 36) u44 44),(R Z3922 u20 20),Z512⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2217 u123 123),Z4058,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1202,(R u52 Z2658 52),Z1202,Z1202⟩⟩,⟨⟨(R u36 Z159 36),(R u127 Z1586 127),Z3578,(R u36 Z159 36)⟩,⟨Z558,(R u110 (R u101 Z1940 101) 110),Z3945,Z558⟩,⟨Z936,(R u126 (R u110 Z2367 110) 126),Z4083,Z936⟩,⟨(R u57 Z1251 57),Z2802,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨Z405,(R (R Z1657 u92 92) u128 128),Z3715,Z405⟩,⟨(R Z615 u92 92),Z2045,Z4009,(R Z615 u92 92)⟩,⟨Z1027,(R u127 Z2425 127),Z4116,Z1027⟩,⟨(R (R Z1340 u92 92) u122 122),(R (R Z2911 u116 116) u128 128),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1506,Z3328,(R u65 Z27 65)⟩,⟨Z478,(R Z1761 u100 100),Z3868,Z478⟩,⟨Z789,(R (R (R Z2143 u44 44) u46 46) u58 58),Z4041,Z789⟩,⟨(R u21 Z1140 21),Z2594,(R Z4145 u124 124),(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1547,Z3505,(R u1 Z104 1)⟩,⟨(R u15 Z518 15),(R u101 Z1889 101),Z3926,(R u15 Z518 15)⟩,⟨Z903,(R Z2222 u123 123),Z4065,Z903⟩,⟨Z1217,(R u37 (R u21 Z2719 21) 37),Z1217,Z1217⟩⟩,⟨⟨Z181,(R Z1600 u79 79),Z3615,Z181⟩,⟨(R Z587 u44 44),(R u101 Z1987 101),Z3950,(R Z587 u44 44)⟩,⟨Z968,(R u126 (R u110 Z2374 110) 126),Z4087,Z968⟩,⟨(R u121 Z1274 121),(R u127 Z2840 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z443 65),(R u37 (R u1 Z1672 1) 37),Z3756,(R u65 Z443 65)⟩,⟨(R (R Z666 u69 69) u79 79),(R Z2059 u100 100),(R Z4019 u20 20),(R (R Z666 u69 69) u79 79)⟩,⟨(R (R Z1040 u92 92) u116 116),(R (R (R Z2458 u44 44) u46 46) u64 64),(R Z4121 u124 124),(R (R Z1040 u92 92) u116 116)⟩,⟨(R (R Z1365 u28 28) u59 59),(R u121 Z2943 121),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1524 u62 62),Z3339,(R u1 Z38 1)⟩,⟨Z496,Z1809,Z3896,Z496⟩,⟨Z796,(R Z2167 u122 122),(R Z4047 u124 124),Z796⟩,⟨(R u85 Z1166 85),(R (R Z2644 u116 116) u123 123),(R Z4151 u124 124),(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1558,Z3524,(R u65 Z126 65)⟩,⟨(R u15 Z531 15),(R u101 Z1896 101),Z3931,(R u15 Z531 15)⟩,⟨Z922,(R (R Z2270 u100 100) u124 124),Z4070,Z922⟩,⟨Z1223,(R u101 (R u85 Z2745 85) 101),Z1223,Z1223⟩⟩,⟨⟨Z284,(R (R Z1631 u28 28) u64 64),Z3620,Z284⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1998 101),Z3954,(R (R Z591 u28 28) u44 44)⟩,⟨Z972,(R u15 Z2386 15),Z4091,Z972⟩,⟨(R (R Z1310 u28 28) u58 58),(R u127 Z2850 127),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z450 65),(R u101 (R u65 Z1698 65) 101),Z3762,(R u65 Z450 65)⟩,⟨Z683,(R u57 Z2074 57),(R Z4024 u20 20),Z683⟩,⟨(R u85 Z1062 85),(R u110 Z2465 110),Z4127,(R u85 Z1062 85)⟩,⟨(R (R Z1390 u92 92) u123 123),(R (R Z3129 u62 62) u63 63),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u126 Z1536 126),Z3433,(R u65 Z65 65)⟩,⟨Z501,(R Z1814 u100 100),Z3909,Z501⟩,⟨Z819,(R (R Z2194 u44 44) u59 59),Z4054,Z819⟩,⟨(R u85 Z1171 85),(R u52 (R u36 Z2650 36) 52),(R Z4157 u124 124),(R u85 Z1171 85)⟩⟩,⟨⟨Z139,(R u15 Z1570 15),Z3570,Z139⟩,⟨Z546,(R u101 Z1934 101),Z3936,Z546⟩,⟨Z927,(R u101 Z2320 101),Z4075,Z927⟩,⟨Z1231,(R u126 Z2793 126),Z1231,Z1231⟩⟩,⟨⟨Z366,Z1640,Z3670,Z366⟩,⟨Z609,(R u36 Z2022 36),Z3983,Z609⟩,⟨(R Z985 u81 81),Z2413,(R Z4097 u124 124),(R Z985 u81 81)⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R Z2906 u116 116) u128 128),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z462,(R u36 Z1723 36),Z3833,Z462⟩,⟨(R u15 Z778 15),(R u121 Z2100 121),(R Z4028 u20 20),(R u15 Z778 15)⟩,⟨(R u21 Z1078 21),(R u121 Z2516 121),Z4133,(R u21 Z1078 21)⟩,⟨(R u21 Z1449 21),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1496 u125 125),Z3322,(R u65 Z21 65)⟩,⟨Z474,Z1757,Z3861,Z474⟩,⟨(R u15 Z785 15),(R (R (R Z2138 u44 44) u46 46) u58 58),Z4036,(R u15 Z785 15)⟩,⟨(R u85 Z1107 85),(R (R Z2591 u116 116) u122 122),Z4141,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u126 Z1544 126),Z3491,(R u1 Z91 1)⟩,⟨(R u15 Z513 15),(R u37 Z1874 37),Z3923,(R u15 Z513 15)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z2219 u123 123),Z4060,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1213,(R u52 (R u36 Z2659 36) 52),Z1213,Z1213⟩⟩,⟨⟨Z173,(R u127 Z1588 127),Z3579,Z173⟩,⟨(R Z559 u79 79),Z1958,Z3946,(R Z559 u79 79)⟩,⟨Z956,(R u126 (R u110 Z2369 110) 126),Z4084,Z956⟩,⟨(R u121 Z1265 121),(R u127 Z2837 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1658 u92 92) u128 128),Z3716,(R u65 Z434 65)⟩,⟨(R Z616 u92 92),Z2046,(R Z4011 u124 124),(R Z616 u92 92)⟩,⟨(R Z1036 u92 92),(R Z2430 u79 79),Z4117,(R Z1036 u92 92)⟩,⟨Z1341,(R u57 Z2928 57),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1511,Z3331,(R u65 Z32 65)⟩,⟨Z486,Z1765,Z3870,Z486⟩,⟨Z790,Z2152,Z4042,Z790⟩,⟨(R u85 Z1156 85),(R u52 Z2604 52),Z4148,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1553,Z3519,(R u65 Z116 65)⟩,⟨(R u15 Z519 15),(R u101 Z1890 101),Z3927,(R u15 Z519 15)⟩,⟨(R Z906 u20 20),Z2253,Z4066,(R Z906 u20 20)⟩,⟨Z1219,(R u37 (R u21 Z2720 21) 37),Z1219,Z1219⟩⟩,⟨⟨Z184,Z1606,Z3616,Z184⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1988 101),Z3951,(R (R Z588 u28 28) u44 44)⟩,⟨Z969,(R u126 (R u110 Z2375 110) 126),Z4088,Z969⟩,⟨(R u121 Z1277 121),(R u127 Z2841 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z446 65),(R u37 (R u1 Z1677 1) 37),Z3758,(R u65 Z446 65)⟩,⟨(R (R Z668 u69 69) u79 79),Z2064,(R Z4020 u20 20),(R (R Z668 u69 69) u79 79)⟩,⟨(R (R Z1041 u92 92) u116 116),(R (R Z2459 u46 46) u64 64),Z4124,(R (R Z1041 u92 92) u116 116)⟩,⟨(R Z1367 u59 59),(R u121 Z2944 121),(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1527,Z3341,(R u1 Z45 1)⟩,⟨Z497,Z1810,(R Z3900 u20 20),Z497⟩,⟨Z797,Z2170,Z4050,Z797⟩,⟨(R u85 Z1167 85),(R (R Z2645 u116 116) u123 123),Z4154,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u15 Z1559 15),Z3563,(R u65 Z128 65)⟩,⟨Z532,(R u101 Z1898 101),Z3932,Z532⟩,⟨Z923,(R (R Z2275 u100 100) u124 124),Z4071,Z923⟩,⟨Z1225,(R u126 Z2790 126),Z1225,Z1225⟩⟩,⟨⟨Z288,(R (R Z1632 u28 28) u64 64),Z3658,Z288⟩,⟨Z592,(R u101 Z2000 101),Z3957,Z592⟩,⟨Z980,(R u15 Z2389 15),Z4092,Z980⟩,⟨(R (R Z1311 u28 28) u58 58),Z2855,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z455,(R u101 (R u65 Z1703 65) 101),Z3763,Z455⟩,⟨(R Z693 u46 46),(R u57 Z2080 57),(R Z4025 u20 20),(R Z693 u46 46)⟩,⟨(R u85 Z1066 85),(R u110 Z2474 110),Z4128,(R u85 Z1066 85)⟩,⟨(R (R Z1391 u92 92) u123 123),(R u126 (R u110 Z3204 110) 126),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1537,Z3434,(R u65 Z69 65)⟩,⟨Z505,(R u52 (R u36 Z1821 36) 52),Z3911,Z505⟩,⟨Z820,(R (R Z2195 u44 44) u59 59),Z4055,Z820⟩,⟨Z1182,(R u52 Z2652 52),(R Z4162 u124 124),Z1182⟩⟩,⟨⟨Z141,Z1580,Z3572,Z141⟩,⟨Z547,(R u110 (R u101 Z1936 101) 110),(R Z3937 u124 124),Z547⟩,⟨Z929,(R u126 (R u110 Z2358 110) 126),(R Z4076 u124 124),Z929⟩,⟨Z1235,(R u126 Z2794 126),Z1235,Z1235⟩⟩,⟨⟨Z400,Z1646,Z3707,Z400⟩,⟨(R Z612 u92 92),(R u36 Z2028 36),Z3989,(R Z612 u92 92)⟩,⟨(R Z988 u81 81),(R u127 Z2414 127),(R Z4098 u124 124),(R Z988 u81 81)⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R Z2907 u116 116) u128 128),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨Z463,(R u36 Z1726 36),Z3854,Z463⟩,⟨(R u15 Z780 15),(R u121 Z2102 121),(R Z4029 u20 20),(R u15 Z780 15)⟩,⟨(R u21 Z1081 21),(R Z2537 u81 81),Z4134,(R u21 Z1081 21)⟩,⟨(R u21 Z1452 21),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
