import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s2753176 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597470) (lf 57349) (lf 57349)) (lf 26940786647049) (lf 14966972615) (lf 137454121795762)) (node (node (lf 11342520453) (lf 15301640259) (lf 11342520453) (lf 11342520453)) (lf 3288719401) (lf 999917328870719638) (lf 3514795)) (node (lf 7822122132367603810436) (lf 136901614182553) (lf 52232641437727) (lf 3342661)) (node (lf 34636696870935) (lf 15503843527) (lf 15638257893) (lf 3506553))) (node (node (node (lf 2483134469) (lf 1335363) (lf 2483134469) (lf 2483134469)) (lf 10994736881380318609442) (lf 123709085573265) (lf 2072827)) (node (node (lf 112711552868493) (lf 15772319828) (lf 112711552868493) (lf 112711552868493)) (lf 97318457409680) (lf 1810525) (lf 3490073)) (node (lf 10268893319) (lf 139100905971869) (lf 193520556802128) (lf 3539285)) (node (lf 417827) (lf 1044949476048404616) (lf 1958123) (lf 92368640737296))) (node (node (node (lf 4764803079) (lf 16644333688) (lf 4764803079) (lf 4764803079)) (lf 7315234853) (lf 14430134419) (lf 1153060609606779068)) (node (node (lf 7674638247921714299016) (lf 126459138850916) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 20669964324) (lf 68725718491165) (lf 3326247)) (node (lf 101715631349911) (lf 1597507) (lf 1876069) (lf 3490145)) (node (lf 88253503491431971867082756) (lf 5436448837) (lf 1067481769849749676) (lf 92369177608216))) (node (node (node (lf 13745036271623) (lf 13087703092) (lf 13745036271623) (lf 13745036271623)) (lf 4228243495) (lf 120960574849172) (lf 17249050873)) (node (lf 99516071190675) (lf 12013854871) (lf 121510330736797) (lf 3473717)) (node (lf 119859250954395) (lf 13758931077) (lf 1892455) (lf 3309935)) (node (lf 8412526040113556504708) (lf 15906611405) (lf 1657385143260282928) (lf 98966515908636)))) (node (node (node (node (lf 1335429) (lf 15301640222) (lf 1335429) (lf 1335429)) (lf 1333091880732508168) (lf 14966972559) (lf 3080313)) (node (node (lf 11342651529) (lf 1925187) (lf 11342651529) (lf 11342651529)) (lf 3288703017) (lf 6241869851) (lf 3211529)) (node (lf 1237015) (lf 12819341499) (lf 123710025162959) (lf 3162443)) (node (lf 10551960982613777399830) (lf 15503777927) (lf 15638257833) (lf 3375485))) (node (node (node (lf 10000343173) (lf 14362632278) (lf 10000343173) (lf 10000343173)) (lf 1925293) (lf 15101206673) (lf 2056379)) (node (node (lf 17043571204103) (lf 125358687682646) (lf 17043571204103) (lf 17043571204103)) (lf 11289668610479358230546) (lf 68725718605909) (lf 3440925)) (node (lf 14429642887) (lf 1564735) (lf 141302345490593) (lf 3473751)) (node (lf 1466531) (lf 876623) (lf 8389501029) (lf 116557896908816))) (node (node (node (lf 4765048839) (lf 11274838056) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 1531274456545771588) (lf 17249034463)) (node (node (lf 1812127763) (lf 138553766936676) (lf 1812127763) (lf 1812127763)) (lf 846777897163571364) (lf 139103322218715) (lf 3522857)) (node (lf 720660063086346376) (lf 811075) (lf 1603336999258325028) (lf 3391845)) (node (lf 125905692598437) (lf 6241755205) (lf 7449927727) (lf 116558433779736))) (node (node (node (lf 9740061023700435124228) (lf 125356405981236) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 91277957943850287122137102) (lf 1540282755446358038) (lf 141304157634784)) (node (lf 117110136283283) (lf 101167016493206) (lf 8265136760400524181660) (lf 3277119)) (node (lf 156136825397274) (lf 125908377247941) (lf 1612349146650951718) (lf 3441009)) (node (lf 10846892702916925472774) (lf 1695823) (lf 1007699) (lf 117658213859356)))) (node (node (node (node (lf 1597575) (lf 16643981342) (lf 1597575) (lf 1597575)) (lf 6789194545579406164104) (lf 5436465169) (lf 17181909224)) (node (node (lf 24740957921293) (lf 16644595832) (lf 24740957921293) (lf 24740957921293)) (lf 3288702993) (lf 14832853203) (lf 3293453)) (node (lf 47830836387863) (lf 16845889723) (lf 14967038159) (lf 3293515)) (node (lf 123705863938201) (lf 8486466157489704943750) (lf 16712016041) (lf 3473789))) (node (node (node (lf 11074117765) (lf 15302156388) (lf 11074117765) (lf 11074117765)) (lf 1532067) (lf 6107603027) (lf 208915598884956)) (node (node (lf 43433863667727) (lf 136353804124246) (lf 43433863667727) (lf 43433863667727)) (lf 1532083) (lf 68725987057749) (lf 3440927)) (node (lf 153933305790472) (lf 1564859) (lf 1013431976714698912) (lf 3277149)) (node (lf 55528357437477) (lf 1794253) (lf 8389500973) (lf 9664552976))) (node (node (node (lf 10134610055) (lf 123156577386536) (lf 10134610055) (lf 10134610055)) (lf 12684992653) (lf 186923151433796) (lf 17248805055)) (node (node (lf 12013707411) (lf 138553901154406) (lf 12013707411) (lf 12013707411)) (lf 846777897163456660) (lf 139103053766813) (lf 3260715)) (node (lf 828750302635262088) (lf 1859779) (lf 130307766132901) (lf 3539301)) (node (lf 99517413499013) (lf 7315496973) (lf 16040714415) (lf 126454038577176))) (node (node (node (lf 92919001325703) (lf 136351522422836) (lf 92919001325703) (lf 92919001325703)) (lf 16040468655) (lf 122609976631495) (lf 3227907)) (node (lf 99516071190661) (lf 12416622745) (lf 9298167940976408625308) (lf 3440961)) (node (lf 88521223348365) (lf 8412670172895966150788) (lf 127008828350631) (lf 3359091)) (node (lf 15503532199) (lf 5436465167) (lf 679987) (lf 10469859356)))) (node (node (node (node (lf 1089541) (lf 12080021539) (lf 1089541) (lf 1089541)) (lf 8560118009301034123400) (lf 6510223377) (lf 140754200363192)) (node (node (lf 86321394720901) (lf 123159530176596) (lf 86321394720901) (lf 86321394720901)) (lf 401425) (lf 16846151899) (lf 3375385)) (node (lf 10256524826167014998022) (lf 139100906021045) (lf 1585320401457348688) (lf 3391829)) (node (lf 123156108116112) (lf 15637995657) (lf 909419) (lf 83572547584016))) (node (node (node (lf 7231862348606289805445) (lf 1925155) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288703013) (lf 14430150867) (lf 141304224653533)) (node (node (lf 10035244958226898321416) (lf 15033262176) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 169328347856932) (lf 68725987057693) (lf 3309861)) (node (lf 18790686728) (lf 2621502) (lf 1859683) (lf 3375457)) (node (lf 29140078338053) (lf 1794243) (lf 139104127590605) (lf 85772107743256))) (node (node (node (lf 13355901063) (lf 15771959336) (lf 13355901063) (lf 13355901063)) (lf 3288719399) (lf 120960574963908) (lf 140754267521214)) (node (node (lf 14161207443) (lf 16913358972) (lf 14161207443) (lf 14161207443)) (lf 12819308711) (lf 139103322218701) (lf 3277107)) (node (lf 10404369013426501148690) (lf 11953868503918561476612) (lf 1062977070778040484) (lf 3457383)) (node (lf 6641602578041397330052) (lf 14027432077) (lf 7449747505) (lf 138548666662936))) (node (node (node (lf 92918464454789) (lf 14362001475) (lf 92918464454789) (lf 92918464454789)) (lf 16040583343) (lf 122060220809414) (lf 3326211)) (node (lf 117108525670533) (lf 16711622809) (lf 53332690001999) (lf 3547567)) (node (lf 121506572181645) (lf 56630687883271) (lf 1044962122311188646) (lf 3408249)) (node (lf 8486285992611741450374) (lf 14027448519) (lf 2056371) (lf 1335326))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767326) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920688686960707141640) (lf 16040714439) (lf 2039929)) (node (node (lf 92919001391241) (lf 15302418532) (lf 92919001391241) (lf 92919001391241)) (lf 3288719377) (lf 1794139) (lf 3547567)) (node (lf 7822230220957885309074) (lf 1116994424494424216) (lf 12913153249393756454942) (lf 3211591)) (node (lf 52231030431771) (lf 13893165191) (lf 128108608659625) (lf 3539321))) (node (node (node (lf 4630618117) (lf 1597603) (lf 4630618117) (lf 4630618117)) (lf 1433773) (lf 15101206733) (lf 16980599003)) (node (node (lf 112710479093893) (lf 136353669906516) (lf 112710479093893) (lf 112710479093893)) (lf 1466419) (lf 53332555817045) (lf 3522841)) (node (lf 118207768879239) (lf 139100905906333) (lf 123710025212065) (lf 3359063)) (node (lf 811043) (lf 127556637982856) (lf 1925347) (lf 98965710602256))) (node (node (node (lf 4764852231) (lf 16912449571) (lf 4764852231) (lf 4764852231)) (lf 11879686309) (lf 14698569875) (lf 1139548160517701820)) (node (node (lf 7674638256168252850316) (lf 15301697636) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 103916265447589) (lf 105181121531399715726917660) (lf 3408169)) (node (lf 101715631349909) (lf 565315) (lf 59930162274341) (lf 3514795)) (node (lf 88255274378863047984037892) (lf 6241787981) (lf 1135037413930401964) (lf 98966247473176))) (node (node (node (lf 22541666164743) (lf 116560312827956) (lf 22541666164743) (lf 22541666164743)) (lf 3154436111) (lf 1761367) (lf 17249050849)) (node (lf 117108257235091) (lf 12819161239) (lf 139103053717661) (lf 3506485)) (node (lf 119859250946194) (lf 15369674949) (lf 1612349146651181126) (lf 3342703)) (node (lf 1368103) (lf 14832738445) (lf 202317522141232) (lf 10469531676)))) (node (node (node (node (lf 1597573) (lf 15435874334) (lf 1597573) (lf 1597573)) (lf 1333091880732491784) (lf 16040714383) (lf 3080313)) (node (node (lf 6198790635083801870468) (lf 1597547) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288703017) (lf 6376087635) (lf 3227913)) (node (lf 17044108140563) (lf 12685107355) (lf 15101321431) (lf 3195211)) (node (lf 10551960982613777399822) (lf 127008023109831) (lf 16712016101) (lf 3391869))) (node (node (node (lf 11074084997) (lf 15033172003) (lf 11074084997) (lf 11074084997)) (lf 1433763) (lf 1008921229322190992) (lf 2072701)) (node (node (lf 25840603766799) (lf 126458199326806) (lf 25840603766799) (lf 25840603766799)) (lf 1482931) (lf 51133398294557) (lf 3490077)) (node (lf 963853893275631750) (lf 4228341791) (lf 141302345474257) (lf 3539287)) (node (lf 1859747) (lf 12175328519692063703106) (lf 7315693645) (lf 117657408552976))) (node (node (node (lf 10134560903) (lf 13087604776) (lf 10134560903) (lf 10134560903)) (lf 12684992677) (lf 186923151433810) (lf 17249034431)) (node (node (lf 10109185075051814371347) (lf 15435915366) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 846777897163571348) (lf 123709890977949) (lf 3162411)) (node (lf 828750302635278484) (lf 1614019) (lf 1603340847750348836) (lf 3424613)) (node (lf 99517145063557) (lf 7315497029) (lf 13503516619794991923246) (lf 117657945423896))) (node (node (node (lf 84122371432583) (lf 126455917625396) (lf 84122371432583) (lf 84122371432583)) (lf 11879702695) (lf 1540278906820018198) (lf 3162371)) (node (lf 86321931657349) (lf 104465954029718) (lf 9298167940976811344028) (lf 3350935)) (node (lf 156136825397260) (lf 117111747289221) (lf 128108608643271) (lf 3457393)) (node (lf 11745435815) (lf 5436465223) (lf 1007667) (lf 123155772080156)))) (node (node (node (node (lf 1335443) (lf 16912449566) (lf 1335443) (lf 1335443)) (lf 8560118009301034123428) (lf 6510223437) (lf 140754200363192)) (node (node (lf 42333143965709) (lf 16912449603) (lf 42333143965709) (lf 42333143965709)) (lf 3288670225) (lf 16846135515) (lf 3522833)) (node (lf 47830433718279) (lf 16845856923) (lf 1008928926708973774) (lf 3342667)) (node (lf 123705863938193) (lf 15637995717) (lf 1117020816129425576) (lf 3506557))) (node (node (node (lf 11074183301) (lf 15435874339) (lf 11074183301) (lf 11074183301)) (lf 1925307) (lf 5704933395) (lf 1711436586065690716)) (node (node (lf 113809185431687) (lf 138552827412566) (lf 113809185431687) (lf 113809185431687)) (lf 1466515) (lf 53332555767837) (lf 3522847)) (node (lf 18790686742) (lf 1564847) (lf 1153045214564941984) (lf 3342685)) (node (lf 29139809902597) (lf 1695939) (lf 68726792429645) (lf 15771762704))) (node (node (node (lf 11208351879) (lf 125355600674856) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 121510330785941) (lf 16846282943)) (node (node (lf 14161191059) (lf 16643981419) (lf 14161191059) (lf 14161191059)) (lf 12819308723) (lf 123709890928845) (lf 3309867)) (node (lf 17044376608787) (lf 1613893) (lf 128108474179749) (lf 3359079)) (node (lf 125906229502117) (lf 14027432133) (lf 1076488969238724782) (lf 10201423896))) (node (node (node (lf 10268778631) (lf 138550545711156) (lf 10268778631) (lf 10268778631)) (lf 12819226791) (lf 122609976631447) (lf 3252619)) (node (lf 117108257235077) (lf 16711622837) (lf 1826911) (lf 3473729)) (node (lf 103914654638229) (lf 1630279) (lf 131407143297191) (lf 3391859)) (node (lf 127004935774343) (lf 6375989319) (lf 1666398938913718322) (lf 15771861020)))) (node (node (node (node (lf 872488965) (lf 12080930868) (lf 872488965) (lf 872488965)) (lf 8560118009301034107016) (lf 12396644407632502292496) (lf 2056315)) (node (node (lf 95117487743109) (lf 125358553464916) (lf 95117487743109) (lf 95117487743109)) (lf 97318524493969) (lf 14967070875) (lf 3408153)) (node (lf 10256777031044682629126) (lf 139100906021021) (lf 193520556818524) (lf 3424597)) (node (lf 1335331) (lf 15638077637) (lf 876643) (lf 85771570872336))) (node (node (node (lf 1105927) (lf 1335403) (lf 1105927) (lf 1105927)) (lf 3288702989) (lf 14698586323) (lf 139104127525053)) (node (node (lf 10035389090457605750792) (lf 15772418144) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 20669964338) (lf 68725718556749) (lf 3211559)) (node (lf 88520954929301) (lf 21475344432) (lf 6913040483) (lf 3408225)) (node (lf 55528894341157) (lf 1925339) (lf 139104127590573) (lf 10200793112))) (node (node (node (lf 13356032135) (lf 136350717116456) (lf 13356032135) (lf 13356032135)) (lf 4228259887) (lf 120960574963860) (lf 140754267390142)) (node (node (lf 14161240211) (lf 138555109113976) (lf 14161240211) (lf 14161240211)) (lf 12819308695) (lf 123709890863261) (lf 3375413)) (node (lf 120407060603027) (lf 11953940561512599404548) (lf 1044961022799544484) (lf 3309933)) (node (lf 8412526040113757855906) (lf 14832738501) (lf 7315529777) (lf 10469228572))) (node (node (node (lf 9731907717) (lf 14362894422) (lf 9731907717) (lf 9731907717)) (lf 16040452239) (lf 122060220809366) (lf 3350935)) (node (lf 117110136348821) (lf 101716973658265) (lf 53332690001951) (lf 3178821)) (node (lf 8117288054694580748428) (lf 12027664488512300269574) (lf 1071984270166769830) (lf 3424633)) (node (lf 1384489) (lf 14966989007) (lf 1859795) (lf 11274616862))))) (node (node (node (node (node (lf 1106053) (lf 14362001438) (lf 1106053) (lf 1106053)) (lf 1333091880732508196) (lf 13893165199) (lf 3080313)) (node (node (lf 10268844169) (lf 15435874371) (lf 10268844169) (lf 10268844169)) (lf 401455) (lf 6376104027) (lf 3383707)) (node (lf 7822230220957683957892) (lf 1531963) (lf 123710025195735) (lf 3227975)) (node (lf 52231030431767) (lf 15503909063) (lf 16712016103) (lf 3187075))) (node (node (node (lf 4630814725) (lf 14228414548) (lf 4630814725) (lf 4630814725)) (lf 1417379) (lf 14027432081) (lf 16980598971)) (node (node (lf 112711552966797) (lf 138552693194836) (lf 112711552966797) (lf 112711552966797)) (lf 3959857203) (lf 68725987057755) (lf 3244315)) (node (lf 14429659287) (lf 851282596235411612) (lf 141302345490641) (lf 3408215)) (node (lf 1351843) (lf 127557309087880) (lf 2056427) (lf 9664225296))) (node (node (node (lf 2617434119) (lf 16912769148) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 8043744303020015894674) (lf 1153060608667254972)) (node (node (lf 7674638256168252850312) (lf 15772450916) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 103916265447573) (lf 105181121517887267174711324) (lf 3424553)) (node (lf 101715094446217) (lf 581699) (lf 1603340847750594628) (lf 3539297)) (node (lf 99517413531813) (lf 7315529805) (lf 1957999) (lf 10201096216))) (node (node (node (lf 22541666164741) (lf 117659824472116) (lf 22541666164741) (lf 22541666164741)) (lf 7449468967) (lf 52232641372183) (lf 17249018081)) (node (lf 99516339626131) (lf 104465954128038) (lf 139103053652125) (lf 3522869)) (node (lf 1286173) (lf 14295801989) (lf 1612349146651181094) (lf 3375473)) (node (lf 56628003282983) (lf 15906480269) (lf 202317387923504) (lf 13087506460)))) (node (node (node (node (lf 1204359) (lf 876574) (lf 1204359) (lf 1204359)) (lf 128104447402149) (lf 1712209) (lf 3080313)) (node (node (lf 1155085) (lf 1925315) (lf 1155085) (lf 1155085)) (lf 3288702993) (lf 104576584825608357357961242) (lf 3326217)) (node (lf 47830433718291) (lf 16845873339) (lf 15101321423) (lf 3244363)) (node (lf 10551960982613777367054) (lf 118211393151111) (lf 136904835899561) (lf 3416479))) (node (node (node (lf 13221568645) (lf 15033720928) (lf 13221568645) (lf 13221568645)) (lf 1532079) (lf 1728595) (lf 1711436586065690716)) (node (node (lf 43432789811215) (lf 14362173526) (lf 43432789811215) (lf 43432789811215)) (lf 12550840499) (lf 68725718605853) (lf 3522845)) (node (lf 1253401) (lf 4228243487) (lf 141302345474209) (lf 3359067)) (node (lf 1351717) (lf 1695949) (lf 7315693613) (lf 123154966773776))) (node (node (node (lf 11208302727) (lf 116559507521576) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 186922681647172) (lf 17248936159)) (node (node (lf 10134659219) (lf 15772467302) (lf 10134659219) (lf 10134659219)) (lf 828761849185206420) (lf 139103053766869) (lf 3195179)) (node (lf 828746454143238280) (lf 1630403) (lf 130307497681061) (lf 3457381)) (node (lf 125906229469349) (lf 5167947789) (lf 16040911055) (lf 123155503644696))) (node (node (node (lf 92918464454791) (lf 12080472116) (lf 92918464454791) (lf 92918464454791)) (lf 12819243183) (lf 1540282755446259734) (lf 3187075)) (node (lf 99516339658901) (lf 104465551376534) (lf 9298167940976811278492) (lf 3375425)) (node (lf 88521223397517) (lf 125907840311429) (lf 131407277777095) (lf 3482023)) (node (lf 127005338443943) (lf 6376005711) (lf 811091) (lf 125354795368476)))) (node (node (node (node (lf 1597587) (lf 11274616867) (lf 1597587) (lf 1597587)) (lf 8560081976655523119240) (lf 53331750395921) (lf 17181909176)) (node (node (lf 9887797121270329483268) (lf 16913031292) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 401449) (lf 14832853147) (lf 3358995)) (node (lf 47830836371475) (lf 9224227824150620029082) (lf 1843297) (lf 3178833)) (node (lf 123705863905425) (lf 13356277897) (lf 1925227) (lf 3539325))) (node (node (node (lf 13221666949) (lf 15436374118) (lf 13221666949) (lf 13221666949)) (lf 1053944579064430754) (lf 6107619411) (lf 208915598770268)) (node (node (lf 113261375774854) (lf 125359358771296) (lf 113261375774854) (lf 113261375774854)) (lf 1482805) (lf 68725987057741) (lf 3178789)) (node (lf 153933305790472) (lf 21475344432) (lf 1153045214564843680) (lf 3211615)) (node (lf 55528894308389) (lf 1794255) (lf 68726792429613) (lf 136349106503696))) (node (node (node (lf 13355835527) (lf 126455112319016) (lf 13355835527) (lf 13355835527)) (lf 15906218125) (lf 117112149942421) (lf 16040845503)) (node (node (lf 10403111059) (lf 16644923512) (lf 10403111059) (lf 10403111059)) (lf 12416606375) (lf 139103322218709) (lf 3326251)) (node (lf 32437673631771) (lf 55531042086981) (lf 130307497435301) (lf 3408231)) (node (lf 125905692565637) (lf 14832771277) (lf 7449976913) (lf 15771828248))) (node (node (node (lf 11342520455) (lf 14227767363) (lf 11342520455) (lf 11342520455)) (lf 11745419407) (lf 118211661586583) (lf 3260675)) (node (lf 117110136316053) (lf 12416524441) (lf 53332690034775) (lf 3506497)) (node (lf 121506840682645) (lf 56630687948871) (lf 1071984270166999238) (lf 3252619)) (node (lf 15503581351) (lf 7449731143) (lf 2056419) (lf 136349911810076)))) (node (node (node (node (lf 2483101701) (lf 548899) (lf 2483101701) (lf 2483101701)) (lf 876591) (lf 15101206735) (lf 8389615707)) (node (node (lf 95118293082253) (lf 126458065109076) (lf 95118293082253) (lf 95118293082253)) (lf 97318390276241) (lf 14698569883) (lf 3424537)) (node (lf 10268893331) (lf 103915996946589) (lf 1585320401457348688) (lf 3473749)) (node (lf 303139) (lf 127557309087940) (lf 1007723) (lf 9663922192))) (node (node (node (lf 1543577607) (lf 1925283) (lf 1543577607) (lf 1543577607)) (lf 7315267629) (lf 14295916691) (lf 1153060609606910172)) (node (node (lf 114910844690577) (lf 136354475212896) (lf 114910844690577) (lf 114910844690577)) (lf 169328347856932) (lf 51132995575837) (lf 3227943)) (node (lf 101715094462613) (lf 21475344432) (lf 15504023779) (lf 3440993)) (node (lf 55528357404677) (lf 1053962173398220994) (lf 130307497500845) (lf 10200834072))) (node (node (node (lf 7305658333200028598407) (lf 138549740404776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719375) (lf 117112082825364) (lf 140753462083774)) (node (lf 7748434236364146507923) (lf 12416508055) (lf 139103322218653) (lf 3391797)) (node (lf 120409073885339) (lf 14295867589) (lf 1062975421309026468) (lf 3211631)) (node (lf 8412490009117514285188) (lf 15906480325) (lf 202317522370640) (lf 10940022812))) (node (node (node (lf 92919001325701) (lf 15033172035) (lf 92919001325701) (lf 92919001325701)) (lf 1450033) (lf 118211594469526) (lf 3416479)) (node (lf 117110136283269) (lf 136901614280873) (lf 53332689936415) (lf 3227973)) (node (lf 8117414155484147122316) (lf 12027736546106338197510) (lf 1071983720075411622) (lf 3449251)) (node (lf 26940786663461) (lf 16040730831) (lf 1859763) (lf 12080021534))))) (node (node (node (node (node (lf 1204357) (lf 15033171998) (lf 1204357) (lf 1204357)) (lf 1333088032240467976) (lf 16040845519) (lf 3080313)) (node (node (lf 11342585993) (lf 15436636262) (lf 11342585993) (lf 11342585993)) (lf 3288719377) (lf 8255152219) (lf 3178761)) (node (lf 7822230220957885309060) (lf 4228341787) (lf 15101321435) (lf 3342663)) (node (lf 10551960965571011592206) (lf 14430036103) (lf 136904835915945) (lf 3219847))) (node (node (node (lf 9463472261) (lf 14362001443) (lf 9463472261) (lf 9463472261)) (lf 1532077) (lf 123709085556881) (lf 2056411)) (node (node (lf 918828892453707908) (lf 123159664394326) (lf 918828892453707908) (lf 918828892453707908)) (lf 3557187603) (lf 53332555816989) (lf 3391773)) (node (lf 14429642899) (lf 1135011022429847708) (lf 123710025113761) (lf 3424599)) (node (lf 1368227) (lf 127557309071496) (lf 1941613) (lf 13087408144))) (node (node (node (lf 4764917767) (lf 98967321215016) (lf 4764917767) (lf 4764917767)) (lf 11879686285) (lf 1744981) (lf 17249034479)) (node (node (lf 7674638256168252833928) (lf 136354743648356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101716973625493) (lf 123709890978005) (lf 3457321)) (node (lf 6789122479188201341064) (lf 680003) (lf 1603340847750594596) (lf 3375461)) (node (lf 95119098552453) (lf 5436448781) (lf 7449927759) (lf 13087473688))) (node (node (node (lf 22541666230281) (lf 123157382692916) (lf 22541666230281) (lf 22541666230281)) (lf 7449600047) (lf 1540282755446358086) (lf 141304224751841)) (node (lf 117108525670547) (lf 104465954128022) (lf 9298167940976811344076) (lf 3211583)) (node (lf 156132597514252) (lf 15369543813) (lf 1612345298024710182) (lf 3408241)) (node (lf 56627600613383) (lf 8707854109071898083468) (lf 1007715) (lf 116558702215196)))) (node (node (node (node (lf 1335431) (lf 1925150) (lf 1335431) (lf 1335431)) (lf 128105521160359) (lf 6510223439) (lf 141303956185273)) (node (node (lf 15944059559941) (lf 16643981379) (lf 15944059559941) (lf 15944059559941)) (lf 401453) (lf 14967087323) (lf 3244301)) (node (lf 17044108140551) (lf 12819325083) (lf 14967070935) (lf 3260747)) (node (lf 88521223381137) (lf 127008023044231) (lf 15638241449) (lf 3441021))) (node (node (node (lf 10000375941) (lf 15301640227) (lf 10000375941) (lf 10000375941)) (lf 1925295) (lf 5839167571) (lf 208915598884972)) (node (node (lf 25840603750407) (lf 15772336214) (lf 25840603750407) (lf 25840603750407)) (lf 12148170899) (lf 53332555767885) (lf 3359007)) (node (lf 153933305790472) (lf 1432179320012783646) (lf 1153045214564942032) (lf 3178845)) (node (lf 29140078370853) (lf 1679555) (lf 8389501005) (lf 125353990062096))) (node (node (node (lf 13355786375) (lf 117659019165736) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 1531274456545771588) (lf 17248936127)) (node (node (lf 10403094675) (lf 136354877866086) (lf 10403094675) (lf 10403094675)) (lf 846776247694688404) (lf 121510733455517) (lf 3244331)) (node (lf 828750302635278472) (lf 1728707) (lf 130307766132933) (lf 3506533)) (node (lf 125905424130181) (lf 7315628109) (lf 16040911023) (lf 125354526933016))) (node (node (node (lf 9731907719) (lf 15772057652) (lf 9731907719) (lf 9731907719)) (lf 11879702671) (lf 12617996332616565440534) (lf 3195139)) (node (lf 117108525703317) (lf 12416622761) (lf 9298154428528259072156) (lf 3408193)) (node (lf 103914654638235) (lf 125908377182341) (lf 128108608413863) (lf 3539313)) (node (lf 11342766215) (lf 7449747535) (lf 811059) (lf 126454307012636)))) (node (node (node (node (lf 873787397950718084) (lf 11275624488) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118005452542083208) (lf 5436448785) (lf 16712007864)) (node (node (lf 9887797121271134789636) (lf 117661971955796) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288670225) (lf 14967070931) (lf 3277079)) (node (lf 47830836371463) (lf 103916399665309) (lf 53332690051153) (lf 3375445)) (node (lf 88521156264080) (lf 15638077639) (lf 893035) (lf 3383707))) (node (node (node (lf 13221798021) (lf 876579) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 5839151123) (lf 141304224768221)) (node (node (lf 44533509398537) (lf 126458870415456) (lf 44533509398537) (lf 44533509398537)) (lf 169328347856932) (lf 53332555702301) (lf 3227941)) (node (lf 153933305790472) (lf 21475344432) (lf 1153045214430625952) (lf 3318163)) (node (lf 55528088969221) (lf 1925327) (lf 110016824868412175078228012) (lf 138548129792016))) (node (node (node (lf 11208417415) (lf 11275165736) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 121510330671253) (lf 140754267521246)) (node (node (lf 12013723795) (lf 16912449643) (lf 12013723795) (lf 12013723795)) (lf 12416606359) (lf 123709890928797) (lf 3359023)) (node (lf 50029859676187) (lf 55531042021381) (lf 1062977070778040516) (lf 3424615)) (node (lf 125906229436549) (lf 15906513101) (lf 7449976881) (lf 136349643374616))) (node (node (node (lf 84122371432581) (lf 14228676692) (lf 84122371432581) (lf 84122371432581)) (lf 16040452263) (lf 122609976533143) (lf 3293443)) (node (lf 99516339626117) (lf 16711622825) (lf 53332690034719) (lf 3522881)) (node (lf 121508719763613) (lf 47834057990151) (lf 1071984270166999206) (lf 3375481)) (node (lf 15503515783) (lf 7449862223) (lf 2056403) (lf 138548935098396)))) (node (node (node (node (lf 4630585349) (lf 1597475) (lf 4630585349) (lf 4630585349)) (lf 876603) (lf 14027448465) (lf 8389615675)) (node (node (lf 112710479126669) (lf 14227955796) (lf 112710479126669) (lf 112710479126669)) (lf 97318457409704) (lf 9224371956933029675162) (lf 3473689)) (node (lf 118207768879251) (lf 139100905971885) (lf 193520556818512) (lf 3490133)) (node (lf 319523) (lf 114362498449544) (lf 1941739) (lf 10939924496))) (node (node (node (lf 2617319431) (lf 16643981347) (lf 2617319431) (lf 2617319431)) (lf 3020201997) (lf 14698602707) (lf 1153060609606910140)) (node (node (lf 7674566190327676371080) (lf 138553498501216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 169328347856932) (lf 68725718556701) (lf 3309863)) (node (lf 88520954929289) (lf 2621488) (lf 8634112179769926238370) (lf 3473761)) (node (lf 55528894275589) (lf 1679437) (lf 139104127393965) (lf 10939990040))) (node (node (node (lf 1122313) (lf 12080144436) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 990909030104334484) (lf 137454927200446)) (node (lf 86321931657363) (lf 12819259543) (lf 139103053717709) (lf 3424565)) (node (lf 102265051635858) (lf 15369609413) (lf 1062977070777794724) (lf 3285391)) (node (lf 8412526037914533249156) (lf 13758931085) (lf 202317522370608) (lf 92369446043676))) (node (node (node (lf 10268778629) (lf 15033983072) (lf 10268778629) (lf 10268778629)) (lf 3288719401) (lf 122060220711062) (lf 3449251)) (node (lf 6641530511650192507012) (lf 136901614280857) (lf 52232909938719) (lf 3293509)) (node (lf 8117414157133615890572) (lf 14430101703) (lf 136904835916005) (lf 3473785)) (node (lf 22542605918217) (lf 14027448463) (lf 1728691) (lf 548894))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23761ba84f908cd 0x125c17684730a25 0x1df439e44738bfe 0x146c46fc69d0e7b) (w 0xc7416848e18266 0xb9a0e8c0f703a2 0x10bc23448e38556 0x18b42f4844891cb)) (q (w 0x23a62c483a091cf 0x1d9c475c78d0e91 0x1a14391846c91db 0x23c609b88ef8d32) (w 0x13ec23648f389f6 0x23de288847891eb 0x1e2a47cc7970e45 0x23f639d88fb8f1a))) (q (q (w 0xa47fc51b0c5a 0x15da480c06300ca 0x17dc32b49038bfa 0x5fc1858162920b) (w 0x23e434c417b82f6 0x11a2484c469120f 0x39c00b490b8be2 0x243622c845b006a)) (q (w 0x243e31e85f708b5 0x112a488c6210c79 0xdfc23f4913885e 0xd9422e49158a12) (w 0x24662fb891781fa 0x23d248dc5f10575 0x198448848f58222 0x247e4388873123b)))) (q (q (q (w 0x1a9a490c53b0ac5 0x3d422d46a78f1a 0x24962c886189247 0x249e39187970e2d) (w 0x5ac36f877d0d51 0x1e3437742b7856e 0x24ae31086409253 0x17ca496c7970e71)) (q (w 0x216a3b8c6850ee2 0x1902497c2fb05fe 0x24c63318621063e 0x1ca2499c77d0dbd) (w 0x1c6249ac7590eda 0x24e639d89378f1a 0x24ee3e7858b0fad 0x155a49ec58f0f9d))) (q (q (w 0x1dec304493f8b1e 0x24b439149418cfe 0x250e0f88578925b 0xe142bc4945870a) (w 0x25263a18740928f 0x24a436e494b8dea 0x253e39d851c929b 0x1c6a4a8c38508f9)) (q (w 0x113c35489538efa 0x1e4c31846a982d6 0x114449c851892ab 0x255e1ae84588a33) (w 0x24bc423830110e1 0x2566310863e925f 0x24924adc38708fd 0x142c4ad42fd85fa))))) (q (q (q (q (w 0x257e331892a92bb 0xb024b0c7970f11 0xcd44b1c6f11266 0x259e0e2823492cb) (w 0x25a63f080f50fcd 0x190a4b5c35d08c1 0x25be250896d8b4e 0x211a4b8c2a5065d)) (q (w 0x14724b9c84d01ea 0x164430b497589e6 0x1aae34086aa92ef 0x1e024bcc36310d1) (w 0x25ee3a086090d02 0xeac36987370e21 0x7bc174497d8442 0x3a415782ca92ff))) (q (q (w 0x260e1c380169303 0x1b524c2c1c505a1 0x1de236ac2210cf6 0x116a4c3c6dd0f1a) (w 0x7bc17549898872 0x26362f785489317 0xcf24c7c3210c81 0x3bc43149918652)) (q (w 0x116a4b4c96901da 0x13841de499389c6 0x252c19e4995899e 0xbc417a8846932f) (w 0x266e17a87de9333 0x26761d183d30749 0x5a4cfc78d0db9 0x215a448c8411122)))) (q (q (q (w 0x1d0c37149a185ea 0x1c724d2c71f1347 0x11344d3c74d0eda 0x11824d5c5491353) (w 0xd7427089ad81ce 0x26c61598016935f 0xb2a4d9c1f10af5 0xcc411a49b58642)) (q (w 0x26e64a6833e936f 0x184a4ddc7430e3d 0x12c43ec49bd8cc2 0x260e1a68982937f) (w 0x85a4e0c191100d 0x1dea4e1c1a5034e 0x181c4e2c6f10efa 0x1de24e4c33d138f))) (q (q (w 0x182422689cb926e 0x256a4e7c42f139b 0x1e5c3a949d18a0a 0x27562ff82e893a7) (w 0x11324ebc623093d 0x1b4c11049d98be2 0x276e26a895e8da7 0x27762c481f30431)) (q (w 0xba24efc2430541 0x26c60f883891362 0x86410b833313bd 0x277e2c481f105d6) (w 0x56e221815b093d 0xaf24f0c9cb0c09 0x200400b49e38bd6 0x12e40b548018ff2)))))) (q (q (q (q (q (w 0x69c0d482e893cb 0x26d615589b493cf 0xaec499c9330f1d 0x24324f4c4b90c62) (w 0x1df43c7490d932a 0x27ae4998630932b 0x26e614a89b90581 0x16a431a49ed836a)) (q (w 0x27c6249860093df 0x13841ae80f908c1 0x10ec21e83bd002e 0x13844b5490d921a) (w 0x27d64a682ba93e7 0xcfa4fbc0850291 0x9f419f49f9852a 0x27f62fb865e93f7))) (q (q (w 0x27fe17c82f30f85 0x1802500c2f90f91 0x24a43c546378c6e 0x1b743c686c29407) (w 0xa5415c8205140b 0xa6419f4a07836a 0x282e07581509413 0x2836362877d0de1)) (q (w 0x27d614c89f5067d 0x1f3c507c3630ab5 0x1f3a508c1ad036a 0xcc5078a1393da) (w 0x28561ae84df08c2 0x137c16089eb0fb1 0x1e6250bc4590942 0xd741d3842513ea)))) (q (q (q (w 0x283c50387ce93eb 0x197a4fac9f50056 0x1c8c2338a1989e6 0x17ac31887890d0a) (w 0x28543ec84b913ea 0x1f0c17b82d90f82 0x185a50ac61703c6 0x17dc50a4a1b85e6)) (q (w 0x27d42f585f1142e 0x1f04508835d03c6 0x27d63e1861705ee 0x10f4300861b142d) (w 0x1f0450889f5002e 0xd341ae82f705aa 0x185c02d81a706e6 0x246c23349f58f86))) (q (q (w 0xb5616a86009423 0x27d41de843b0c4e 0x185c48687b91436 0xd341c283810f96) (w 0x15cc2b7805b034e 0xb024fac7d50ae2 0x285633e81ad0dba 0x81250bc4fb0f75)) (q (w 0x128422c4a1d835a 0x1c9e3be8726943f 0x19c2510c6210cad 0xc3678a238eea) (w 0x156c12785c2944b 0x93c10d4a278aae 0x8d2514c5c30492 0x1df43624a2b863e))))) (q (q (q (q (w 0x28ae18c8a2a945b 0xeac0018a230e19 0x259e4b382cc9447 0x1c32517c36f144d) (w 0x179c2a34a318eea 0x28d615582cc9467 0x8d251bc5b90aad 0x2d218dc31b0646)) (q (w 0x6d42a44a3984ea 0x19e633d86789477 0x180233dc2af01b9 0x17b42a24a3d8c4e) (w 0x19f438c87490892 0x28fe07280168e93 0x146a520c2b10c01 0x146a521c67d0e76))) (q (q (w 0x291e2588a458e72 0x291c342872308cd 0x1f6450b8373085e 0x27d43e483850f96) (w 0x291e07289b493eb 0x8d2524c1b50409 0x3dc4da4a4b8562 0x27d633089f4949b)) (q (w 0x291639186851489 0x188c3004a4f88ce 0x294e259844a94a3 0x27d452ac56f0c21) (w 0x23f647e852093eb 0xce252bc9390a35 0x1e2a52cc2bb129a 0x23d2521c6311486)))) (q (q (q (w 0xa5419e4a5b948a 0x297e314823494bb 0xcfc530ca030c5d 0x299614a820894c7) (w 0x18ba533c5d50a3d 0x4444794a698b62 0x1a8e34186a291e7 0x29ae14a85a914c5)) (q (w 0x147a536c109026d 0x254c3c74a6f8832 0x18c42f4844a94e3 0x1a043c7871f14e7) (w 0x1b7e36f86e30cfe 0x29d633986710005 0x17c433f871b0895 0x1b7c31882bb0f1e))) (q (q (w 0x19f434d81388cff 0x29de2d4862c8e37 0x4ca53cc5a90a89 0xaac1644a7b8212) (w 0x1b1639e86c494fb 0x1b22188c3110c01 0x7b411a46c98d06 0x1a0e34186e483db)) (q (w 0x29f239eca250441 0xbcc51a4a2583a6 0x2a0636f82ba94ff 0x211c33fc67f0bd6) (w 0x2a16258867e9507 0x197a367c6cf0441 0x17a43164a878652 0x2a2e2f385449513))))))) (q (q (q (q (q (q (w 0x8d2546c70d0755 0x18d2547c31d062e 0xc344b34a919406 0x18c24b3c5a50bf2) (w 0x1db43b54a938bd2 0x179454ac73f0ed7 0x17c09c4a978a42 0x1b743c6869a9533)) (q (w 0xa545244a9b8272 0x2a7e4ec82bc953b 0x2a8633e86dd0e32 0xb2a551c0330595) (w 0xbcc53e4aa58496 0x2aa6378833c954f 0x1562555c2f311c5 0xd4c2264aad8b76))) (q (q (w 0x24dc34d4aaf8ab6 0x19b433580029563 0x19f438c844a8cd7 0x12cc09c866d8d36) (w 0x7d45538a8f0fee 0x10bc46c89f5034e 0xcfa559c3851166 0x1c6433e8ab58dde)) (q (w 0x1fdc55bc4b30896 0x8040fa8aa7151e 0x10bc46c81a710ba 0x6b455981f1035a) (w 0x28fa559c3851166 0x2a3c55382cb0066 0x81251fc2ab05e6 0x1c6433e82950d86)))) (q (q (q (w 0x180255cc42f0896 0x12cc55c4abb81b2 0x7d442e8a3f0fee 0x78c0d3834d03e2) (w 0x23641c288b300b6 0x1db43634a3f9566 0x80c55cc69f1567 0x19cc33889010272)) (q (w 0xef41df83ab0e1a 0x197c31382950702 0x43427984f909ea 0xdcc1a6846b08ce) (w 0x236446b857303c6 0x204a101c8931086 0x19ce09986718222 0x80c39186850d32))) (q (q (w 0x10bc0f882d910ba 0x1c8c47a88128407 0xd4c22687170d0a 0x21740da88c90ab6) (w 0x15c42b7837303e2 0x21cc10181ad085e 0x27d41c288b3147e 0x146a101c56f0c2e)) (q (w 0x13ec3fe470d8966 0x4241948aaa9203 0x1a6c37781330672 0x112c38c867d147f) (w 0x296e27d8a5a957b 0x286252fc5a514bd 0x1d04318851b0c36 0x1bd433e86810f16))))) (q (q (q (q (w 0x1ff250cc33f0dde 0x12c452d842f157a 0x2ac40994a5b86e6 0x2a1452d4abd8896) (w 0x2afe194833894b7 0x19f438c878b14e5 0x2a1443284b1147e 0x27d41c2820314b6)) (q (w 0x28fe376833e8407 0x1bc434ec77d0d39 0x2b0619e8a5b8266 0x28fe3918685147d) (w 0x2b0e19e85d90a41 0x80a562c56f1435 0x188432c4ac78cc2 0x12cc52b8a529593))) (q (q (w 0x1c66494871894af 0x184c2b982d91591 0x80e2b78203158e 0x200a494c91b14a5) (w 0x198452a4ac791ea 0x2b3602f81369597 0x2b3e33e86dd0575 0x225a568c36f0ab5)) (q (w 0x1a043c94ad3870a 0x2b5614a8a628d03 0x1bb43428723158d 0x7c44268295067e) (w 0x2b4c4fa820306e6 0x186c54342038406 0x69c1a6890c8d0b 0xa74063472380b6)))) (q (q (q (w 0x17ac318490d813a 0x1b743c58a878576 0x1b7639d867d8cfa 0x197c151832914b1) (w 0x2b1e21d86270c02 0x4cc35089a30575 0x2b4e27d88129347 0x2b5e236892d0a3d)) (q (w 0x283a56cc36f08c1 0xcfc46486ef142a 0x15c42b7829513da 0x2b2c0f8885d0406) (w 0x1e2c02f871a942b 0x12841ea8631074e 0x186c2fb835d08b2 0x1c6c31383bc8e37))) (q (q (w 0x15bc1c085a5069a 0x1c6e50a89f50406 0x1e2e21e82b30c01 0x27e250cc2951431) (w 0x1d043a18adb8dea 0x286256fc51b15bb 0x211c39187e10972 0xe04562857310de)) (q (w 0x15bc30b82d905ee 0x17ac15d4ae18406 0x1e4c3718a8695c7 0xd7456383bc95cb) (w 0x17c20684f3074e 0x1d0409c85210a36 0x12e457287430d42 0x27d42b98571069a)))))) (q (q (q (q (q (w 0x2b84101856f0702 0x2b1e4f687ec93eb 0x12842308033141e 0x1e2c00b83651432) (w 0x1c8c4fa871b0fbe 0x15cc2b8834d034e 0x16c1c082d905ee 0x2b84101856f0c2e)) (q (w 0x118407c87f28e37 0xd9450c84a10972 0x169442c878b002e 0x15c41a681a70e36) (w 0xb6417b805b0ae6 0x80e101856f0c2e 0x2b141018a1510e5 0x12cc3fb42039596))) (q (q (w 0x1c8e03b80be8e37 0x80c4fac2f90c2d 0x291423642038ade 0x286621c847a942b) (w 0x197a522c0990e45 0x542562c6290662 0x4242354acb8112 0x1d0c37a833e95c3)) (q (w 0x2b9e29087418e82 0x1e42574c293067d 0x17ac363862f0eda 0x281e2d48a07153a) (w 0x185a54ec2950ff5 0x92c1934aeb85fe 0x2bbe17c861295db 0x1562578c2f30c25)))) (q (q (q (w 0x27d2579c55b07ba 0x1a7c09b4af58ade 0x1b1e10486c70eda 0x155a57bc111100d) (w 0x189c1de85bd06be 0x69c562865f046a 0x15cc2b8856f069a 0x80c52a86651176)) (q (w 0x229a2b9c1f50702 0x199457a87cd15ee 0x185a562c20314aa 0x1924562847105aa) (w 0x22d42b8856f0ae6 0x198445f8867140e 0x80c52a866503c6 0xb5416c861685ab))) (q (q (w 0xb562b78a1b0ade 0xa542b8ca5b067d 0x29543328af50f9a 0x117216ac2d50406) (w 0x7c442845738872 0x2954332820305aa 0x281e25f8a8085ab 0x295615e85ef0a8d)) (q (w 0x1be43be86e50e96 0x4aa372c7950f1e 0x158a52dc013001e 0x12fc4894a818bda) (w 0x2bd625f844a958b 0x2be60aa815712f9 0x2bee2bf853d0af1 0x2bf600380050255))))) (q (q (q (q (w 0x1d2a57fc5cf0469 0x2a8c5534b01932a 0x141423c4aa38556 0x110423e4b03887e) (w 0x2242583c127160b 0x249c2254b09824e 0x444401492791ca 0x4c633681309617)) (q (w 0x185a336c9610ea5 0x24d423547538b16 0x77416449618ad2 0x158a586c227055a) (w 0x16c174466d8cda 0x13bc2974b0f80b2 0x2c4e29e85769623 0x1da258ac5850c2d))) (q (q (w 0x1d5c2ef87698efa 0x2c5e13981f88eaf 0x2c662ff89d505ce 0x53a3abc7570ac9) (w 0x2c3c58b4b1b809a 0x49423e82e905ce 0x54401582cc962f 0x17c42374b1d81e2)) (q (w 0x2c862118536963f 0x29c43194b2389b2 0x1d2a593c44f164b 0x55c0b4474b8efa) (w 0x1d663b687588efb 0x2c5c594c12513cd 0x9ac09081f8962f 0x2cae17282e7034e)))) (q (q (q (w 0x2be2596c07f1415 0x16a431740ab8156 0x11f42b782e8965f 0x1db43a6456f824a) (w 0x53c014814a8e9b 0x2cc625084608edb 0xb34165830915d9 0x2cce0fa82e495db)) (q (w 0x18c44cac9950ef5 0x23e43bb4b358c0a 0x2ce61b98566966f 0x2cee3028b3708d1) (w 0xd4c2a44b3d885e 0xa401582d0967f 0x18144e5844a9683 0x2d0e02785789397))) (q (q (w 0xb225a2c0f508b9 0x10e45a24b478bfa 0x19e633c80029693 0x5a40b5809115f1) (w 0x2d36285847e9697 0xba25a7c2490ab9 0xccc4db4b5183ee 0x2d4e25f8630936f)) (q (w 0x18d25aac22d064d 0x75c1664b57897e 0x2d6e13b82e496b3 0x2d7631083330cb2) (w 0xaac471827305d1 0x2d86312823516bf 0x2bd25b1c53b0ac9 0x2d9e2178b6593c2)))))))) (q (q (q (q (q (q (q (w 0xb325b4c3890749 0x1da43bd4aa5954a 0x1dee285847a8ed3 0x2dae19485c50cbd) (w 0x1bda38cc7190675 0x2db619d86f78df2 0x159a5b7c9b711c5 0x2d745154b718a76)) (q (w 0xd8c0ee4b738556 0x4025bac2cd08ba 0xb925bbc00d000a 0x135422d4b7980ae) (w 0x249e217892696f7 0xcea5bec02d08b9 0x18d25bfc5a91522 0x1aca340c71f0d02))) (q (q (w 0xdcc1cf46b38df2 0xca432d471f88d6 0xeac51886fc9703 0x17d42ae4a3186b6) (w 0x9340ee4b838c7a 0x14c51c4b858062 0x28e60d28b8480a7 0x174a1c8c34d0721)) (q (w 0xd4429f45d38b42 0x11161a784448a7f 0x7e21b8c34b06e1 0x167c2e041f9834e) (w 0x170e2cf85c28b83 0x7620eec1a503b9 0x6940ef41d9834a 0x7860d281e083bf)))) (q (q (q (w 0x16da0edc1a503b5 0x67c0f445b78b2e 0xaa60d082a883d3 0xdea1adc34306b5) (w 0xd141be437b868a 0x7060ce81c086fb 0x172a1acc34306b1 0x6740e145cb8b32)) (q (w 0x277603a89dc8387 0x2912551c2f31545 0xbdc4bb4a45831e 0x28a62cf8a28970b) (w 0x26c2586c2311619 0x19dc00149b1869a 0x19be33780028cef 0x32a001c6750005))) (q (q (w 0x1b2c11040cb8d2a 0x1a5636682208ceb 0x9a2110c6d10441 0x1b6415442698dae) (w 0x1b2e38483aa8553 0xeaa366c70b0755 0x1c441d546d18e1e 0xeae38983aa8daf)) (q (w 0x17ca246c72d0919 0x1e5c35745f38ee6 0x32e3cb80ca8d5f 0x1232134c79704d1) (w 0x1e342f9448d8f2e 0x1a863a186a08be7 0x1a4a356c6f90d59 0x1e1433a46938df2))))) (q (q (q (q (w 0x1b2e3c286ca8ceb 0x1a52337c7870cdd 0x1e1c36646958f0e 0x1a2e3ba868a8d9b) (w 0x1af235bc7750d6d 0x1dd437e46bd8eea 0x1be63ba87048db3 0x882001c75f0005)) (q (w 0x1d7c36842218ebe 0x1a4639b86908da3 0x19da37ec7370dfd 0x1cdc36b46778e6e) (w 0x1b0637586c08daf 0x5a346c6eb0d19 0xecc00b46eb911a 0xd3e1a780168767))) (q (q (w 0x5a1a5c34b002d 0x222c00b46ff903e 0xd061a080168e0b 0x5a1a6c34d002d) (w 0xebc00b435186a2 0xee61dc8016875f 0x5a384c84b002d 0x21dc00b470b9106)) (q (w 0x1c4644a80168e1f 0x5a389c87b002d 0x1f1c00b472d910e 0x1d0e43f80168e6f) (w 0x5a3afc861002d 0x1f9400b47738f4e 0x5600a83bc802f 0xef23bac8230779)))) (q (q (q (w 0x441de400b8016 0xef641e87748023 0x14fa375c83d0dd5 0x66c37f453f8356) (w 0x1c1641d87048dff 0xd421a0c8210681 0x205c38443518356 0x1c2e418870a8e13)) (q (w 0x1c42387c8250e1d 0x20a43894711908a 0x1cb641a872c8e27 0x1d0a39bc7bf0e6d) (w 0x206c3af4743905a 0x1dce3cf87728ebf 0xaf200bc7dd002d 0x6d452a47758bde))) (q (q (w 0x18d42d3855c8f0b 0x118422e84a10bf6 0x1e364e3833e8f0f 0x1e5e0da898d0571) (w 0x118421e8365069d 0x1cf23cfc4d508b6 0x6cc3d3c2a7054a 0x7723e3c2c10576)) (q (w 0x1f961668aa50056 0x1e5e4cf88eb0f2d 0x2c00880151121 0x23ac2a3481f91aa) (w 0xcfc2f386ef1047 0x20d60da85a914d6 0x20f6090811d0695 0xcfc425c67d0ddd)))))) (q (q (q (q (q (w 0x4744484861897e 0x143400848778242 0x94c320487b8a0e 0x17dc441c5c110ff) (w 0x116c230888787ba 0x223626a888b921e 0x277410b824303c1 0xb2a44ac1f30b12)) (q (w 0x17e43148aa5064e 0x181c4c382ba931b 0x27764db82e6938f 0x271630489c50671) (w 0x295607180f30e11 0x29ae28084ff0dad 0xe8a5c3c2991391 0x474090883d069a))) (q (q (w 0x2e2e0e582cc9713 0x7bc1a74b8d8556 0x220c31e4b8f93aa 0x2e4621e834a9107) (w 0x2e4e22c83dd1105 0x13544888b958c42 0xa9c0a980ca972f 0x624055818c8197)) (q (w 0x1c22055c18d015a 0x1d7a056c121023a 0x17920c4c121023a 0x2e6e3028b998ed2) (w 0x151a5cec1f10aed 0x20d25cfc6e10e9a 0xcc1644835852a 0x2c3658682ad1743)))) (q (q (q (w 0x6dc5d1c6fb06b1 0x103c2a385450d96 0x179c30e84b1096a 0x1dac59786350bca) (w 0x1bbc37988eb11f6 0x2e9614a85a9067e 0x2e9e1688a3902fd 0x23ec2a385e70c59)) (q (w 0x10c45114ba991d6 0x2ac422844318866 0x2ac62098a968867 0x1bc419f4bab8b56) (w 0x2ebe09c8bad8d3a 0x10c25d8c24f0b81 0x276415d4bb380c6 0x1cf25dac99f126e))) (q (q (w 0x196a39ec1e503ce 0x17142ef4bb78c42 0x8125ddc5a71773 0xb2a5dec1ad03c6) (w 0xeaa586c2ad161a 0x190a5dfc40f0826 0x25bc2f24bc18bf2 0x13dc28d496f8a42)) (q (w 0x2f1637b89f89787 0x228c5e3c60d0f06 0x165c2cc85de9793 0x67c0ce82049797) (w 0x46c0018696979b 0x112c0328bb28237 0x16da5d9c4b30272 0x4e22dbc6d70eb6))))) (q (q (q (q (w 0x1da4306475b8d46 0x2f3e2518bc28ed3 0x19e45e8c10b0265 0x2f561f085c097a7) (w 0x178a5ebc50f103d 0x1bdc19f4bd98b8a 0x29d25eec78317b7 0x1d6c032806317a2)) (q (w 0x103c3518bcf151a 0x14ec2e5475b8826 0x16b40d885df0a8e 0x1d443b786d50eba) (w 0x2f3c3ad8bbf0d9a 0xcb43a08413081e 0x234c41f88110656 0x1a8c099475b911e))) (q (q (w 0x147c3b781850ebb 0x2f7e310874112de 0x2eaa5f0c7410a3d 0x2f7c4084bab895e) (w 0x1a7409c475b8eb6 0x2f3c5e98bbe97bf 0x2f7c03280631022 0x1a743b5894912de)) (q (w 0xcf437886f30dea 0x223c469883f0eb6 0x2f243c688c70c42 0x25be07d845a8eb7) (w 0x19025e4c383073d 0xdfc47b4bd387c2 0x2f8e26f895697bf 0x11e406780fd1305)))) (q (q (q (w 0x1334287849f08b6 0x21045ef8be3103e 0x116a5f2c6210872 0x2f944584be781fa) (w 0x14823adc75b0f1a 0x12cc5d98be9881e 0x2f944514bab9756 0x223c469883f1756)) (q (w 0x24dc34e8949118e 0xcfc37786f10dea 0xc843c688b10fea 0x1ec063475b8eb6) (w 0x104c2904bab8132 0x18c08781369767 0x165c2cc85dc97cb 0x68c2a3882e97d7))) (q (q (w 0xa543ad4bed833a 0x220453c88928eb7 0x14825f7c3430692 0x18bc46b4bf18962) (w 0x2ea25f9c5970b3a 0x27ba5fac5a90962 0x2fe62588bf791f6 0x14825fdc59d0c59)) (q (w 0x187c3184bfd8bb6 0x30062d8863497ff 0x1972601c9ef11b5 0x13cc334833d0652) (w 0x25242ef851b0b8a 0x1e443c986f70ed6 0x16a428a8c030f2a 0x7943ab4c0391b6))))))) (q (q (q (q (q (q (w 0x2c22602c5e70b92 0x300c4634b098252 0x300e14a875b178e 0x1fd44b7c43912dd) (w 0x128425884b91146 0x2f1c45888db1806 0xd0c224475b8eb6 0xaac1674c03868e)) (q (w 0x30263658714980f 0x151a605c38508f1 0x165c5fd4c0d8b36 0x16cc1aa874897f7) (w 0xf04545862c981f 0x11c2b345b38b66 0x97c12c8b629823 0x304e032813884b3))) (q (q (w 0x151c60ac74d0efd 0x10c260bc53b0c16 0x300c225845106aa 0x306e1fb85629833) (w 0x1146084c1d87e6 0x307e35187829823 0xd62610c60b026e 0x14ec2a24c238782)) (q (w 0xb3c2fc8640984b 0x96c12e818c984f 0x30a61e7854484bb 0x15d2615cc1f0c19) (w 0x14ec6084c2d870a 0x18842d3863c985f 0x30362cb8c0c9863 0x18ba619c5b50c5d)))) (q (q (q (w 0xdc1a54a8b9516 0x30de1958338986b 0x16d62da8a331865 0x2c00a80110e15) (w 0x30e611e86349867 0x82a61dc6690cb5 0x254261ec1b700ca 0x1a840994c3f8872)) (q (w 0x2ae655c820a9883 0x7dc1764c438272 0x10e407d845e988b 0x30d60d28c34988f) (w 0xcf2624c61b0cbd 0x166c2a24c4b865a 0xf6c2764c4d8b2e 0x1d643bf4c4f88ba))) (q (q (w 0x541a647598c16 0xf041e288e698a3 0x1d063a0851a91cf 0x5400580110e25) (w 0x1ba41974c53915e 0x315e2fa865e98ab 0xabc0748aa516e9 0x4a423e4b75922e)) (q (w 0x1bc419c4c59870e 0x134440f4c5b8d3a 0x1a8c6094c5d89ca 0x3186580854498bf) (w 0x772605c4391815 0x318e1798a7d1546 0x2f945e88c1314e9 0x2986530833897cb))))) (q (q (q (q (w 0x1792632c66112b1 0x1a740974c678b52 0x31ae258851a98d3 0x146a20ac4150a41) (w 0x6941644c6d8972 0x17e41664c6f8352 0x4e446f851e98e3 0x12042fd857898e7)) (q (w 0xdfc1c38c5098eb 0x31de074834c98a3 0x31e62f28a950a39 0x245a63dc2f30eb5) (w 0xd841d34c7d8872 0x2a4419f4c7f884a 0x11fa641c5b11903 0x1bc1d24c85870a))) (q (q (w 0x26741b883a2990f 0x2aa634e8aa8933b 0x14fa63fc07b18fd 0xb41ce453f8b46) (w 0xdc41ce4c89874a 0xd4432486009917 0x1172646cb0708f2 0x4242b84c8f81d2)) (q (w 0x11fc3288aaa9923 0x324614a8c909927 0x2872649c75b1926 0x3dc3788a7f145a) (w 0x88c5518327067e 0x78c0d381f9069a 0x192c23d82e5024e 0x7ec30086490c52)))) (q (q (q (w 0x2c62324c6610556 0x192250ec47513ce 0x7ec50e853f052a 0x185c2c28c93070e) (w 0x112a324c75b18f6 0x31ee28d89399272 0x18525d0cba10595 0x9e42e94c9385e6)) (q (w 0x325e5db8a21192b 0xe7a5e9cbd318c9 0x19246494c998096 0x170463246498eb6) (w 0xd84212839e9937 0x4a423f4c9d80f6 0x11041a74c9f870e 0x328e206851c9943))) (q (q (w 0x318e1798b7318c5 0x329607d8a8f0595 0x22cc45688791749 0x2a9a653c6491152) (w 0x2dcc631863f049e 0x318e17986610c42 0x7ec3ad88af1052 0x312a324cca70c92)) (q (w 0x25ec28d475b8506 0x32a64bd8520994f 0x96419e4cab881a 0x32b635b81c084b3) (w 0xdea60ecc1d0a3d 0x17c10a4caf8092 0xfbc1f585629963 0x151260ecc1d1967)))))) (q (q (q (q (q (w 0x86265ac3430692 0xccc1724cb784fa 0x9c0614cb983d6 0xa3419f4cbb818a) (w 0x32fe27e851e997b 0x11e2660c1eb05c9 0x9040e04cc38a1e 0x331e3bc8608998b)) (q (w 0x2cd2664c35708a1 0xb542bb4ccb8bd2 0x3642224ccd8aea 0x13c41d884ea999f) (w 0x13c64a4878089d7 0x462668c36303b9 0x29a08cc0030d2e 0x9e06180c5004e))) (q (q (w 0x14d2061c10905d5 0x199c30a4697883a 0x3356042815099a7 0x2d266bc6650c29) (w 0x29a028c40900a2 0x91c01783e302f2 0xe420bcc0bf018a 0x10bc4e54cd98802)) (q (w 0x3376039870899b7 0x337e03f80f102a1 0x2a2a670c4d508c1 0x17b45934ce38b52) (w 0x26ec2274b278bce 0x18cc2a285e90e9e 0x1345a14633964e 0xba4026814c964f)))) (q (q (q (w 0x16a463086349687 0x146c496846898c3 0x339621c8c58925b 0x329a673c12508f5) (w 0x13c428f4ce98972 0x1dc0a84ceb8c0a 0x33be4ea847c99db 0x15b42e94cf1824a)) (q (w 0x10642f24cf38806 0x33de039834e99eb 0x2a5a67cc4fb1259 0x77254bc2990832) (w 0x18d267dc0370aa6 0x12c0a84cfd9602 0xd946684cff8296 0x19ac37d835a99a3))) (q (q (w 0x23f647e86349a03 0xb34681caa503b9 0x341e2dd86429a0b 0x1c22684c8f911c9) (w 0x15da685c0df01d6 0x147a101c5750406 0x1ddc3024d0d89f6 0x15fc29e85569a1f)) (q (w 0x2d6e13c8b5a9a23 0x1c22689c43908f9 0x33442304d1581ca 0x3f4074870899a3) (w 0xaac5bc8aaa9a2f 0x346602b81f896f3 0x13a253cc53b14f1 0xe141ce4d1b875a))))) (q (q (q (q (w 0x347e1a984589a3b 0x297a690c43908b1 0x26dc32e865b16b6 0x34961b184589a47) (w 0x2d62512c31d1449 0x4a46894d2781ee 0x34ae29d85469a53 0x24b268ac0f71a29)) (q (w 0x34b625284f5086a 0x112a61ccc39067d 0x1822245c4850916 0x30543024d2f966e) (w 0x2732699cbef1a63 0x18024e6c343068e 0x31043714d358a7a 0x116401a845a9a6f))) (q (q (w 0x10ce21981329a73 0x300a505c07d1415 0xabc61a4c038962 0x114269dc2d10596) (w 0xd942304d3d8966 0x30542a24d3f81f2 0xd241a18c158c0e 0x34bc2354d418b52)) (q (w 0x15d26a1c1091a5f 0x5ea6a2c5cd0702 0xd14235417b8146 0x2c1a04d47868e) (w 0xd9c1cf4d49802a 0xd241a18a3a9a97 0x353e12781d89a9b 0x5323c3c3630f0d)))) (q (q (q (w 0x155422f4d518112 0x354e1b1845c8aab 0xe8a6aacb711109 0x32246454d57870a) (w 0x356635b81c29917 0x25da6adc3630abd 0x162c44043018602 0x112438e874d1a9a)) (q (w 0x1d426aec343068e 0x100423e4d5f8d06 0x19845db4d6188f6 0x35962c286109ac7) (w 0x359e22d83db08b9 0x1522627cc4f08b5 0xcf26b4c6e10e9a 0x15fc3084d6b8526))) (q (q (w 0x35be26984609adb 0xaf26b8c6650c21 0x16423d4d738d06 0xf742e04d7588f2) (w 0xe361c6847e9aef 0x11f26bcc4391ae9 0x20d442f4d7b80ae 0xd1c2264d7d9092)) (q (w 0x153c3084d7f8686 0x196a6c0c90f19c2 0x155a6c1c657192a 0x10e45f14d8586c6) (w 0x362607789929b0f 0xe241d14d8b8872 0x14f40f985789b1b 0x17dc6ba4d8f8712))))))))) (q (q (q (q (q (q (q (q (w 0x182459b8d469b23 0x351e2118530966f 0x364e211835f073d 0x3d46cac36308c1) (w 0xabc22080dc9b2f 0x426ccc11f01c2 0x116a4e8c91513a2 0x446a44d9b887a)) (q (w 0x48c1c64d499112 0xe1c6c989d0871b 0x170a4e8c0730246 0x10f46a94d9384aa) (w 0x367e28289d69b3b 0x368628285091a91 0x368e2838627093d 0x36961fd83fd0cb9))) (q (q (w 0x11646d3c5f70c79 0xe7a6d4c3d307ae 0x94c2e14dab80fe 0x36be07183409b5b) (w 0x1ffa6d8c2950bc5 0x11044a84db389f6 0x36be0798dae9b6b 0x26223f2c0890fc9)) (q (w 0x159c4424db781de 0x36ee1b1839c9b73 0xe926dec1ad0abd 0xfec1cf4dbf8702) (w 0x48c23f80731b83 0x371603983b29b87 0x26226e3c4fb0a35 0xd8c6904dc981ea)))) (q (q (q (w 0x2c1c6e283a29b97 0x22244108c511a92 0x2240a28b169b8b 0xe9a0a2c12512a2) (w 0x24dc39d81451946 0x1f8c43a84b3089e 0xacc06e80df01c6 0x126c6d0834110fa)) (q (w 0x10fc23d8c5909e6 0x4941a183471b8a 0x2c5c0e489dc828b 0x126e09288891042) (w 0x2e1c0fc832905d9 0xbc417a81d90446 0xd0415984410936 0xe1c1c287a50abe))) (q (q (w 0xe9c1d1842507ae 0x5144fa888f024a 0xbb40f18208828b 0x1e0c19486c90937) (w 0xacc14986051392 0x1cc42487a50682 0x51402f8089010a 0x5164fa888f024a)) (q (w 0x36843d2c43f08f5 0x36862118ca39a92 0x371617a8bc71091 0x14646a484f30f49) (w 0x21d42af84b307ae 0x3ac07980330fc6 0x368443e8dc5029a 0xe9c1d1840d07f2))))) (q (q (q (q (w 0x4941a1814500fe 0x155a0a2c9f5111e 0x14662fd855b1a9e 0x1e326a4c9370899) (w 0x14f4442856703fa 0x274c16081ad0ab6 0xd143c187770d06 0xbd442486090692)) (q (w 0xbc442f82f9111e 0x23e46d9846683fb 0x27126a7c6090eee 0x23e42358467030a) (w 0xd1c1a287ff1a1e 0x85a0a2c14510f2 0x38c6ce4d0f83e2 0x36ce039814e9b43))) (q (q (w 0x185c4474dcd8242 0x2d0a0a2c1fd028a 0x6440a541fd8242 0x373e2c581449687) (w 0x117462c80f30681 0x273443a84391b42 0x29726e8cdcf111e 0x159c0f182eb0652)) (q (w 0x1e0c3bb86f713a6 0x21241a483450c0e 0xd1c1a28d43110a 0x16042c78dd110f2) (w 0x5166e7888f028a 0x223a6a1cabf05d9 0x5146e2c2f91b8a 0x17dc4c8865e828b)))) (q (q (q (w 0x374633086149b9f 0x224c5f789a71805 0x13ec23749a79ba2 0xd1417481090ffe) (w 0x12846304dd3868e 0x78c6e985ff08b2 0x221447c89d30ace 0x224c5f785850e8e)) (q (w 0xd241a183451ba2 0x269c43a86171102 0x16144424dd3828a 0x78c0f88d54910b) (w 0x374c6a7888e9aab 0x35326a7c347068a 0x217c44788491a62 0x374e17882f905ea))) (q (q (w 0x353e0a288811a9e 0x11646eac4a1194d 0x49421c847b09e6 0x21d26ebcd4f10f2) (w 0x375e6eb8dd9939a 0x357407584b30fc5 0xd041cc8849029a 0x185c23e805b0b22)) (q (w 0x2aac2ff82b310be 0x357609282eb05ce 0x376e0fc8651193d 0x185413985850602) (w 0x223c43a8d5d0c2e 0x5144408dd31bae 0x1852139cd4f10f2 0x275423d8ddd8ca2)))))) (q (q (q (q (q (w 0x49443a8d5d04e6 0x223c0a288811ba6 0x9ce6a788791bae 0x10e422e8ce51b5d) (w 0x9ce1398d4f10f2 0xbe41398cd710f9 0x5146a088809a9f 0x223a6a0cd4f111e)) (q (w 0x10e443a8d4f139a 0x36bc092877a9b5f 0x11626d7c27310fa 0x198c4884dd389aa) (w 0x21d46efc4d51baf 0x23ac2a285a7139e 0xd241a186070ef2 0x353c447827310fa))) (q (q (w 0x350444981451102 0xba20a2cdaf10f2 0x3d4166427383e2 0xb401a814c9a83) (w 0x1340278cf09a9f 0x2c1c1c989f49b5f 0x183414c8bdc9bc3 0x378e1b1814497bb)) (q (w 0xd140f185671109 0x13ec23348858692 0x21e26f2c347068a 0x1ffc6f2865108f6) (w 0x27541758cd710fa 0x1d1c47c89d3110a 0x223c30b861517de 0x22166f1862b1a66)))) (q (q (q (w 0x221417882f51af9 0x3552442cde31102 0x212417a82eb068a 0x5141b188811a9a) (w 0x1ddc4e9877911d6 0x1e0c37b8abf0c1a 0x2a945b74d338c1a 0x217c15582f101ea)) (q (w 0x34ce44488211a66 0x223c6a6c2f91ba1 0x221644288931a66 0x208444283651079) (w 0x377464f4885828a 0x21f46f08d5d0682 0x4946a7888510ea 0x26a45f74d33828a))) (q (q (w 0x334c48a8ca306be 0xd0c1a381251a66 0x26a64428875028a 0x119c27986650a5d) (w 0xf6c1e9874711f2 0xd1c1a2837117de 0x2b821b8c885028a 0xdc43a38d4f11f2)) (q (w 0xd14669875317de 0x26a443c8145068e 0x22144d38874828b 0x27d20a2c14510fa) (w 0x5160a283718b16 0xb9c4d3c3291389 0x223c4428dd89353 0x2240a74145828a))))) (q (q (q (q (w 0x328e13e89c8910b 0x1e323f2c7e50299 0x37140a24d338526 0x93612681d8828b) (w 0x28d26aac2ef0595 0x85a6aec2ef039a 0xe7a6bec5890102 0x543874dc580f6)) (q (w 0x376645080110016 0x377607080f10e1d 0x11fc23d838f1941 0x73415682c89943) (w 0x34be2178d2e9bc3 0x7a26f1c03703b1 0x37962b1856704ca 0x250a492c2f71249))) (q (q (w 0x16a460a4de78a7a 0x4400a8736982b 0x367a6f4c7d50016 0x426cfc4c9087e) (w 0x2b226f5c41d0846 0xc2411a4ded936e 0x37be320863d04a6 0x330a3d3c7a70575)) (q (w 0x3c45524cc3887e 0x37ce04281469be3 0xb0415380250231 0xa7410a41198576) (w 0x11fa03cc079038e 0x16f42ae4df5824a 0x379e2c18de69bef 0x174a6fcc4d312ad)))) (q (q (q (w 0x29ba6fdc27b0816 0x2f326fec299132e 0xa5419e8a0d941a 0x2e9440a4dff902a) (w 0x30ac099482f905e 0x380625089269857 0x1b245e6c2951799 0xb2c06686fe9c07)) (q (w 0xb940f58a2b1546 0x20e40cd8aab16f2 0x2d62551c2f30556 0x48408e86ff01e2) (w 0x7146314e058556 0xccc51582c9136e 0xbcc155819b1072 0x381c0e68dfe9c0f))) (q (q (w 0xca41998a2b0592 0xbcc15588390336 0x2a8c64888149bff 0x37fc5558e050f7a) (w 0x20e40cd8c6305e6 0x4ca551cdff1546 0x9141084c5b98b6 0x37fe1798cd69923)) (q (w 0x20742c58591105d 0x14fc55d481d906e 0xa54506833e905f 0x20ac40e8616906f) (w 0x2a8c42182f31bfe 0x20ae1798976903b 0x2e2a2b7c56f162d 0x4a44bf484381fa))))))) (q (q (q (q (q (q (w 0x8344db82e492ff 0x20e40cd82cd154a 0x30aa506c2ef0556 0x380c3c14aa38212) (w 0x37d255dc8150c0e 0xca44e44b8b8a16 0x4242eb82e71c07 0x162441981330aca)) (q (w 0x23ac4e9858f17da 0x1e0c3bc87770d46 0xaac0d1819f0c1a 0x67e40e883f05de) (w 0x1bfc0f7812105d1 0xaac50680e101e2 0x67e0cf87bd05de 0x1b240cf8bcd1029))) (q (q (w 0x207441f86050f06 0xbbc0788b8c833f 0x48408e86fe8347 0xbbc15587e48baf) (w 0x68c2eb48339aba 0x28361778a348baf 0x66c50681c516dd 0x283617785d71072)) (q (w 0x283407080f10dfd 0xaac2eb82e903de 0x14fc18845d785de 0x66c0e281cd046a) (w 0xc2416443119072 0x4e2506c2ef0556 0x17c5e6c609183e 0x8d416482450436)))) (q (q (q (w 0x66c0698311141a 0x175c3de819f1072 0xba40f888e316be 0x207441f82ef0556) (w 0x8d41228ba08623 0x72c014821b141a 0x238c0f783110dfe 0x20e40cd82e916be)) (q (w 0x2a8c177819f0556 0x175c3de881d107e 0x7c4417812a8623 0xca417382e500ae) (w 0x18243c186f70672 0xbbc155819b12ce 0x20fc23183111aba 0xaac16585d7103a))) (q (q (w 0xaac65c831105de 0x72c109482f85de 0xb94093826d0dfe 0x25fc0cf81eb16be) (w 0x1ef20cfc2ab05de 0x207441f85d71546 0xbbc1888b8c84db 0xc3c55282348baf)) (q (w 0x175c37f844101ba 0x25fc0cf826d11c6 0x20e40cd882f104e 0x2aec18882ef0556) (w 0x2cea0cdc81d107e 0x2c4a0cfc65f09e6 0x19c09c426d83ea 0xc462ff82cc861f))))) (q (q (q (q (w 0x354a2ebc1d31559 0x17ec50746ff8872 0x2076206851e8f7b 0x1852413c53d1859) (w 0x17dc240482f85fe 0x208c36148398cbe 0x25fe25889129047 0x51a506c43d16e9)) (q (w 0x117a55dc12100e2 0xe242bc4b1386c6 0xf5c1d34b7583e6 0x307e1eb855697db) (w 0x185a65cc2f90c29 0x35cc3c14e0585ee 0x6760ce81a10c12 0x51a0d0c2f51595))) (q (q (w 0x12bc5d94e078112 0x382e17c8cd29c13 0x1312706c3fb0a6d 0xb7457d4e0f8786) (w 0x20dc702881495f7 0x205641b88150b22 0x251241bc2f70c25 0x47c6da49458a7a)) (q (w 0x20540ce883e9b6b 0x35420cdc19b1032 0x5143e2419d85ea 0x1f161f28d92828b) (w 0x377240ac2f316f1 0xbbc5c6481981ea 0x2de61ea8da8907f 0x251255dc2f51575)))) (q (q (q (w 0x18844c649458b06 0x28360098a0c931b 0x2f4a5c6c4bb181d 0x1444a4bd38c42) (w 0x2e5e3318b96912b 0x30122dbc5970b6d 0x8e42da4c058502 0x303e1478c828b6b)) (q (w 0x40e0818007020d 0x2252083c66117a5 0xf0c2d9489580ea 0x239e25d88e68b67) (w 0x2f4e1d180351339 0x320e42d80870f69 0xeaa582c0cd1609 0x28ea6c9c4a3095e))) (q (q (w 0x17dc2aa4a3b8a76 0x138c3208645184e 0x117a2aac0fb0642 0x19142fb824f1aee) (w 0x3ec190898f184e 0x2ed43bc498f89c6 0x6fc15e4c278c16 0x34060cd8d009aef)) (q (w 0xb026d4c6631441 0x128422589a5934a 0x14fc3004ddd8c7a 0x384e21485369c23) (w 0x23926b4cd690579 0x2bd2483c133120e 0x17ac2f8863114e2 0x30ce4628c3294e3)))))) (q (q (q (q (q (w 0x7a270ac6210c01 0x4342344e17807e 0x19ac27a84351c33 0x66c1ac86fb0d96) (w 0x3400281048df7 0x4341ba8a22820b 0x288e0cd88e508ce 0x140e36687350a05)) (q (w 0x31da39ac5ab0a89 0x386e22d8c7781fa 0x112270ec43f0901 0x19e468083ab0952) (w 0x9942e54e1f8336 0x33b60788cec84cb 0x340e07a8d031a81 0x1802710c5cf0af5))) (q (q (w 0x12e43fa4e238c8e 0x28ce5198b2e9c4b 0x2bfa67eccfd1a55 0x389e2be8aff8b42) (w 0x2882706ce0d0a65 0x23ac3c24e298cc2 0x178c11e85b69c57 0xaac6aa4e2d8bba)) (q (w 0x12c027847e9aab 0x38c61c28b029c5f 0x11a26e2c3651b89 0xdf2719c11109fe) (w 0x12844e54e358e0e 0xa9415d4e378a62 0x220c2dd863c9c73 0x38f62fd845e9c77)))) (q (q (q (w 0x146a71fc111026d 0x2be2720c51f0786 0x66c5a54af98336 0x1f1e0cd87c69697) (w 0x19aa39ec19b0e79 0x66c001466b8336 0x19be0cd866e8007 0x19e2218c19b0861)) (q (w 0x66c53a46798336 0x19de0cd867694eb 0x2aa369c19b0da5 0x66c36a40ab8336) (w 0x1b3e0cd86ce8dab 0x1a5233ac19b0ce9 0x66c11046958336 0x30660cd8c188443))) (q (q (w 0x25f208dc19b0235 0x66c5f2497d8336 0x4660cd811897cb 0x38120cdc19b0f4d) (w 0x7bc10c47a78b1a 0x3ac4484e4380e2 0x4242344e4581be 0x392636887309c8f)) (q (w 0x16044134e0f9c1e 0x19dc35f81e89c97 0xa36146897c9c9b 0x15ea727c2f91629) (w 0x2c5461f838505ba 0x19ac3434e518b0a 0x1af40f4468780d2 0x128c63d4e538d9e))))) (q (q (q (q (w 0x443a14e5589ea 0x395e45d80150016 0x11ea72cc6790755 0xaf272dc441024e) (w 0xf541cf4e5d836a 0xd746b38d390052 0x39862fc863c9cbf 0x398e12a825302fd)) (q (w 0x2d7a0f6c1a703d9 0x49450c4e6585e2 0x39a60ea855e9ccf 0xc92483c111120d) (w 0x29f2735c223045a 0x13d45464e6d85de 0x7ac5254e6f89f2 0xbdc525c2eb05ce))) (q (q (w 0x267c25f8a869ce3 0xbc45ac4a8791f6 0x26dc32f4e7381e2 0xd9407984609ceb) (w 0x1184014839e9cef 0xbbc4214e7986ca 0x2a3437c837c9087 0x3b45b387f286fb)) (q (w 0x53c066815096cf 0x47409086ea9cf7 0x39fe20c8ca89cfb 0x3612740c2ab0c01) (w 0x106a6c2c5a30b3e 0x16c44be4c099812 0xb9468c82e69d07 0x36162c78d849a33)))) (q (q (q (w 0xb02742c0f302a1 0x3a265188e87804a 0x38d2745c64910dd 0x168c5ce4e358cf2) (w 0x169431e4b9d8b42 0x378c2ab4e8d8b3e 0x168c2cf82290ab2 0x51e07581469bc7)) (q (w 0x53258dc0571635 0x1802747c11f01c6 0x4940a74e91885a 0xd4067834c9d27) (w 0x3ac06f834c819f 0x340a74ac18f0292 0x34e2681c2ab05e2 0x275423d4e978872))) (q (q (w 0x2cfe59f845e9d33 0x16842d2850b0cbd 0x1e0c37b89fa9d37 0x144c32f4e9d8c12) (w 0x3a7470288d49d3f 0xb3407683269d43 0x2141d24ea38592 0xa94153873c9d4b)) (q (w 0xca408482ec9d4f 0x8a4750829e9d53 0x7ec14f4ea1845e 0x3ab63c688d49d57) (w 0x8bc14f827d0b22 0x18b2750cea10452 0x308c757c61d0952 0x169419486589847)))))))) (q (q (q (q (q (q (q (w 0xca40614eb18b42 0x35ee02d8d7a8187 0xae23b1c6d50ec5 0x17244be4eb3835a) (w 0x1bee01286fa9d6b 0x25f275bc0f50595 0x27b44624eb9851e 0xbdc43788591bc6)) (q (w 0x1fca6f1c61705e6 0x12c425c88a11b6e 0x164442c4db78942 0x144c6c14ebb9bc6) (w 0x14541dd83b71d7b 0x3afe2d28de30b0a 0x3aec44485951749 0x231475f866111b2))) (q (q (w 0x2ea275fcde30b16 0x301439d897d0362 0x104c207861f0c3a 0x165463c88ff0a36) (w 0x3a2a5d4c5a91112 0x2dfa602c8c5106a 0x13cc32f8c798652 0x30143ea8db71752)) (q (w 0x16842d2866111b2 0x16144668ebb052a 0x118c6f1858b118a 0x25f25d4cebf0c2a) (w 0x22ea602c5ad0b56 0x2cc25d4cba919ae 0xbdc5d44b3186a6 0x3a2e2c588c49b6f)))) (q (q (q (w 0x21ba75dc42d0895 0x21645d482f313da 0x2ea66f18e8b1b6e 0x15126dbc1ad0ab9) (w 0xae2662c549198a 0xa241054de3854a 0x10a429842898362 0x3afe36a8bbe9d17)) (q (w 0x3ab2760c2950bc9 0x2164756c2951752 0x147c2528bbe9d87 0x44c33c4ec58a36) (w 0x19453a4ec7821a 0x3b2e30f862e9d93 0x2e72766c40f12f9 0x198c7584b9d8b12))) (q (q (w 0x3a3626a8e8c9d9f 0x238a74dc3291d35 0x4446154ed185de 0x23543ea880f1da7) (w 0x3a6c45d4ed59752 0x235276aced5115e 0x3b5476bcba9138a 0xe7c1a989ce9dab)) (q (w 0x2354217846706e6 0x1bea76cc8af1752 0x2d8c2a285630092 0x22242ca8c170a76) (w 0x36144628ba911aa 0x22843c685d90bb6 0x1de447588af1db2 0x39043bb89d311f2))))) (q (q (q (q (w 0x1ecc043840f081a 0x252428f8ec30832 0x3b543ea860d0f02 0x1e3237dcba911aa) (w 0x1f565d488d5051e 0x1e2c62c8d390dd5 0x25f45e788a10872 0x203c196832b0faa)) (q (w 0x103c5ce88cd0df6 0x146c28f8e410942 0x169430687811292 0x3b0c44485a30b2a) (w 0xce45d488d51daa 0x235430687830dee 0x3a6c19c45959752 0x235430287830dee))) (q (q (w 0x25f22d1c8af1752 0x2afc32f46fb850a 0x165427985a10b4a 0x235430687830dee) (w 0xa8c15d45959752 0x203e75982108fab 0x2282444c6690cad 0x2ea446a80f516ce)) (q (w 0x2a1c45048c58b2a 0x165406f80e30fe6 0xb040d787c68fe7 0x2c6c3f986ea919b) (w 0x1654175876d0296 0x1fce07c8ad88dd7 0x2b661cc83950abd 0x21640f1805f14c9)))) (q (q (q (w 0x128466d88a094cb 0x1694331863d1d1a 0x167e5d488d50b3e 0x16540a68a6505d1) (w 0x29960c883269143 0x228473e82cb163a 0x1b2446282330452 0x167c46c86070f06)) (q (w 0x16541788ba911aa 0x35442ca48a18556 0x54453282d09637 0x2c6c73e807d0396) (w 0x8cc11482f11142 0x167c46c88c50b2a 0x3b3c4e242299176 0x1eca119cba911aa))) (q (q (w 0xa6473e80511976 0x197c29485250dd6 0xce419f83291d62 0x1bdc756885905ea) (w 0x236430387830ef2 0x8bc2d085a50466 0x235443785951d42 0x14611488bb1752)) (q (w 0x168a114c2951391 0x1592028c8bb00a2 0x3bc565422f8bce 0x16941948e9e8467) (w 0x118c1dd83b70b42 0x1bdc19c80510a2a 0x2ea446a860d0f06 0x51e03e814680a3)))))) (q (q (q (q (q (w 0x15921dbc4b50829 0x238a1ddc26104ce 0x2ea446a82f1134e 0x1444578595024a) (w 0x149603e814c882b 0xbd42cfc7d505cd 0x1e0c3418ead10b2 0x22bc2ca81250c1a)) (q (w 0x235420a886f00a2 0x532028c3291752 0x14476b441581e6 0x16560d6821080a3) (w 0x24a22d0c2990679 0x1b4a2d1c683126e 0x4d22d2c6d70362 0x1eea375c0630226))) (q (q (w 0x198c5db47b3822a 0x19e41bc846a90b3 0x30a4224486f9d8e 0xaa43b848a186aa) (w 0x306a10fc59d043e 0x87c5468a2306ea 0x23e4217800314ea 0x1cc4261400393a6)) (q (w 0x1ccc261421f8da2 0x11ac2338ec70916 0xf241a1877711f2 0x24dc217844b089a) (w 0x1a3403442a98ef2 0x1cc676987fa8da3 0x146c1f584a31519 0x10bc28f84671c82)))) (q (q (q (w 0x22be08887fa8e67 0x1b2a45dc0670415 0x130c154872f07e6 0x112c22683c90916) (w 0xaa63bc8937085e 0x13e46158ec71b25 0x1de449b842f0896 0xd0c68044c38c16)) (q (w 0xfcc00f8a308e5f 0x4e2462c46b026a 0x1a8c26188d5803e 0x24dc217844d0f06) (w 0x1cc2261c60b0ef2 0x122c46248d9978e 0x112c22683c911ca 0x6d416048c5885e))) (q (q (w 0x165c2ce862e9253 0x24a634189289447 0x1ff2532ced30ff9 0x38fc3fe4b1b8222) (w 0x364c1f5851e96cf 0x2ea60dd82c0973b 0x1c425d3c31d174d 0x141c6f44c1b80e6)) (q (w 0x3b417889b49853 0x361617882e89977 0x1dac71fc2951795 0x2d8273ec60b0efe) (w 0x7dc2bc4b6180a2 0x3a6e17887d89d1b 0x177274fc2ab1b09 0xb021fac3eb07ea))))) (q (q (q (q (w 0x16ec2ae4ea1835e 0x3ac615382ba9d5b 0xa2e14582810d9d 0x3ace25d84a91519) (w 0x3b0e195832d0d9d 0x3b0c19c4335866a 0x984131818a9d9f 0x11341e48d008317)) (q (w 0x13743ed42618896 0x17ac31642639026 0x34061e585e48c5b 0x9362ae80310499) (w 0x34065df8d010755 0xa9c152873d0ac9 0x4843a14ed58bde 0x3b660008a309daf))) (q (q (w 0xd6e1ad86fd0d71 0x47476dc1210e21 0x2a940d28b6f1dbb 0x3a6c1558a3516b2) (w 0x14443987d91192 0x3b862fa85569dbf 0x36a2771c3c10a41 0x16ec0ec4ee58b9e)) (q (w 0x8d602882349dcf 0xc6a517c051145d 0x144547431b80a2 0x289e0288a26951f) (w 0x28aa4dbc051136d 0x1445b94a2b80a2 0x2dbe0288b6e96e7 0x2a4eec05113b9)))) (q (q (q (w 0x144008400b80a2 0x5602880148023 0x329243dc05110f5 0x1446314ca580a2) (w 0x31460288c5098c7 0x2742691c0511a45 0x1446f749d180a2 0x37b60288dec9bdf)) (q (w 0x39c26f5c0511bd5 0x14473a4e7180a2 0x7b602881ec9ceb 0x3b5a028c0511495) (w 0x2c3af4a4b823a 0x3ba65ad8e749daf 0xaac17880ed0599 0x3bae3e688670fd6))) (q (q (w 0x190c1f28e630b81 0xa547014e6382fe 0x24c44db865a9c07 0x1f343ec86630c42) (w 0x14ca776c7bf0f86 0x69c1668d850276 0x198c4988d23034a 0x1c42777c2f10556)) (q (w 0x37ac0058ef1802a 0x398a779c423083a 0x1cb2731c3210c42 0x3bd600580150022) (w 0x2f1c46cc8d90f81 0x3be62c4839c9def 0x18d277dc7591241 0x3c4004efd91f6))))))) (q (q (q (q (q (q (w 0x181477e87789dff 0x38245184efd8b52 0x17c0984f018686 0x540088ed69e07) (w 0x6a40d282cc9daf 0x3c1e3b585de9e0b 0x3c2600580150e11 0xe2785cc111bc9)) (q (w 0x2f1c3fd4f0d8132 0xbbc77b4f0f89f6 0x447784f1185e2 0x14043fe4ef18016) (w 0x3c564f186309e27 0x2b2a1adc35b0385 0x13646f44f178322 0x2edc2e785cd1bde))) (q (q (w 0x198c31087bf1b52 0x3c6e2dd863e9e33 0x1f6a774c6211dd1 0x63c3ce49c19382) (w 0xc6c4954f1d8fb6 0x4c00488009e3f 0x2aec495831b1e43 0x27043fd87db04c6)) (q (w 0x198c5db83330c56 0x3c8e7748a2a84c7 0xaac6aa8f05154a 0xebc0f782e49e4b) (w 0x7140e685c1136e 0x2934736864318de 0x18841558321148e 0x170426187b88b83)))) (q (q (q (w 0x3bdc409844d0686 0x12c427d84a1085e 0x18143bc89370966 0x204a523cf1119b6) (w 0x12cc52387db1976 0x291e66d84fb0962 0x2b2a526c3570899 0x201a793c85d05f6)) (q (w 0x3cae3e68f299da6 0x292c5b74f2d948e 0x292e41681c50396 0x22fc736831f1e45) (w 0x4b45258eeb097e 0x2f1c428882d1e5a 0xaac5238cdb09e6 0x2b40a54eeb9e22))) (q (q (w 0x28945d34f2399be 0x3b40c88f22974f 0x3c445e38ef70fbe 0x78c2b4880a9e47) (w 0x4244e982e904e6 0xfdc3058d2f0eee 0x12143ff850307e6 0x12fc7918cdb0976)) (q (w 0x15a61558f1119b6 0x2a3c660c9b71981 0x3cb61558d55063a 0x3cbe0d38a5b05d1) (w 0x26dc0e28ca30421 0x7bc02582e50652 0xba41558f2f0256 0x3dc769873703de))))) (q (q (q (q (w 0x12fc7918f2d01ca 0x3bac2b48f2f19b6 0x118c1558f11148e 0x3cc676987b89947) (w 0xccc4db8a8f1309 0x15a46518f30930b 0x336c77584bf148e 0x3c440768f168ad3)) (q (w 0x71464882d09947 0x3614172813f136e 0xb8c0a64c918556 0x2d8c2e2865f0112) (w 0x32440f181f10fde 0x1f746ae898d0fda 0x36160f78d849e2f 0x384078813b002e))) (q (q (w 0x18143bb89d31e2e 0x4846c24f178556 0x38407880171e63 0x15a46518f171596) (w 0x336c27984bf1e46 0x15a67758f110556 0x2f1c42e8eef1ded 0x3c5e76988129947)) (q (w 0x3c8e3318b7312bd 0x198c4988f2f1a45 0x118c7768f170556 0x1d645b14eed9e22) (w 0xb8c0cf85c50eb3 0x23446a881e30212 0x26342178c9103e2 0x4b476f81911e22)))) (q (q (q (w 0x3614388419f908a 0x67c07080f10276 0x3bb47778ca30556 0x12845238eeb0ad2) (w 0x3c9a0cfc4f319b6 0x3cc43884c91978e 0x67c64880e101e2 0x15a46518eed1dde)) (q (w 0x13cc52382ab1dd6 0x3c7a0cfccdb0942 0x67c48045698cc6 0x12147698502948f) (w 0x217c3e18f1319b6 0x67c66d84bb148e 0x2f1c0d088469923 0x12fc3f08c910322))) (q (q (w 0x67c66d8a4710ce 0x1d7c038814e8343 0xbd406f80eb0312 0x32440d08ca38322) (w 0x211c66d84bf0fc2 0x67c5238867178e 0x32461998dee8343 0x3bae3108edf8cb6)) (q (w 0x6844398eed8cc6 0x67c40d8a4710ce 0x67e66d84a109e6 0x140c0d0c1110265) (w 0x291e25d84b1090a 0x25f2777c501100d 0x4844c54f138656 0x29d42a18ed89317)))))) (q (q (q (q (q (w 0x17ac15380250c5e 0x3acc22682bb0582 0x3b6625d8485085e 0x24dc3c1868310fa) (w 0x12c4302877911f6 0x12c4777819f19b6 0x130c3dd4eef99b6 0xaa2261c9cd09f6)) (q (w 0x3caa78fc44d11aa 0x2f743ce44c38986 0xc6c4b64f27831e 0x197c2e285cf0bba) (w 0x1dfc3b589a70c42 0x3ac453a496d8c0a 0x3ac649b844d06ae 0x3c9e26184fb1e4d))) (q (q (w 0x47440080191461 0x2f743ce8df31d62 0x10bc22687830d06 0x2aec17a8779126e) (w 0x12bc54687fb1e4e 0x13e4242819f0c0a 0x2f1c66d812d028a 0x2b82795c4fb0986)) (q (w 0x1e744058df306f2 0x3c847958bdd12da 0x1fec17a8f271576 0x23e428b84a1085e) (w 0x336c30288130eee 0x13cc77784c309f6 0x269c4c5496d978e 0x3ac3fd82f51002)))) (q (q (q (w 0x13ec5e3896d01be 0x13ec25987db0986 0xf244e7496d99b6 0x12144038501043e) (w 0x3bbc66d812d028a 0x25f255dc4c312da 0xa9411c8ae1865a 0xaec160878d138a)) (q (w 0x37ce30287830d06 0x201c2808abb097a 0x5140cf8cdb090a 0x130e4b684c3025a) (w 0x150c12086b50385 0x17ac012862f0cd6 0x43461389c70582 0x23ec3dd8bc70226))) (q (q (w 0x1e0c3bc8d2f0d06 0x121428183f30c0a 0x12ec2618515033e 0x3c7a335c9cd19b6) (w 0x1de435189371afe 0x19ac3dd860b0f06 0x19ae2618515085e 0x23145238a4d0551)) (q (w 0x2cdc351893711f2 0x4443c187790eee 0x145466d842f0c16 0x336a154c5010986) (w 0x1a0c0a285011db2 0x1de447d89370f06 0x67c33582a90c16 0x2edc1998568918b))))) (q (q (q (q (w 0x1ee446287d90cc6 0x13cc33582a90f7e 0xaa62618cdb0942 0x66c04a82830f19) (w 0x1a940ac8167047e 0xb040128a750d1e 0x11ac089810d1c72 0x35fc226850307e6)) (q (w 0x1a0c356893711f2 0x182c3c187790eee 0x1454242842f0f76 0xaa425e819f0986) (w 0x5146f9415999b6 0x12f40ac85011da6 0x67c66d84850552 0x1d6c146878c82b3))) (q (q (w 0x1fda141c4bb186e 0x1404141828d9dda 0x6544e087dd0f36 0x121425084f30322) (w 0x1bdc09681450a2a 0x202a154c60b0f06 0xa8c2f782730ac6 0x4243fd82f50576)) (q (w 0x140c1f983f708d6 0x14542428bc7085e 0x1e0c341812d028a 0x182c3bb89d311f2) (w 0x336c25d84c302b2 0x150c518466b833e 0xb042f580250c5e 0x19ac280844d0576)))) (q (q (q (w 0x514242842f0976 0x24dc3c18683025a 0x564305877911f6 0x3bb2335ccdb033e) (w 0x98c06f80eb1dfe 0x1132131c5151026 0x98c280821f0792 0x13cc5e3842f0cd6)) (q (w 0x51428a84850942 0x182c3bc8937025a 0x98e66d84c302b2 0xa0c3cd84291c6d) (w 0x13cc21787db0a02 0x1bdc0968145090a 0xa34154860b0f06 0x128427982630fba))) (q (q (w 0x98e0ac84c319b6 0x1fec141c5011be5 0xa360968145178e 0x158c08482731015) (w 0x140c1f983f708d6 0x17bc14682f50506 0x23e44e982bb0546 0x182c3c187770d06)) (q (w 0x4b40a28263097a 0x336c242842f02b2 0x5662618515033e 0x37920cfc1cd1cd9) (w 0x17043dc42638a76 0x3b1c46a844c8507 0x3c44141428d885e 0xa0e77b87c30fb2)))))))))) (q (q (q (q (q (w 0xa0c146c28d1739 0x23e44a48467068a 0x1ddc3c086a3126e 0x181459e87830ef2) (w 0x329c25084b10966 0x24f2141c159085e 0x273c1a9839d1d62 0x273428f8733081a)) (q (w 0x3bdc217846706e6 0x1e044a487830d06 0x23e423380470ef2 0x2cf4217860d0eee) (w 0x272a141c1590506 0x25242338283051a 0x1e04351893711f2 0x27343c187790eee))) (q (q (w 0x564217860d167a 0x61c0ab83aa8507 0x195a021c04306ee 0xe4420081878806) (w 0x2b242038512851b 0x26dc02842a9976e 0x3b44c28ed080a3 0x21143fb887306ef)) (q (w 0x211a261c99910ba 0x21a2281c7df1976 0x1ccc53a85bb06ae 0x11343fe81150c86) (w 0x170440d80510646 0x11c084812d028a 0x1706310842f08ce 0x2dbc18f81c51cd9)))) (q (q (q (w 0x140c2e087e10fba 0x2f1c08489990986 0x1e044a48779126e 0x2cf4302877711f2) (w 0x329c25984b10942 0x1132261c1590506 0x4543998a751d0e 0x1e0c34181450ff6)) (q (w 0x1e044a48779126e 0x1ddc47c8467008e 0x4b459e842f0c0a 0xa0c0ac84c3178e) (w 0x63c48680508a07 0xe842c787af1062 0xd4c1b9808905ea 0x3ac42068937089a))) (q (q (w 0x514233851f0e66 0x1de4084842f025a 0x2cf402387830d06 0x10bc3bb88f908ce) (w 0x29bc28182830986 0x56430287811292 0x163c75887ec8b83 0x147c399840d0742)) (q (w 0x1e044a4844d06a6 0x12cc2e0808906e6 0x1e0c3418779126e 0x23e42338b3d008e) (w 0x130c21786050eee 0x4b40a28159194e 0xe42141c5030506 0xe7c1d380590b12))))) (q (q (q (q (w 0x1f32261c50d0a4e 0x1f62281cb3d15ee 0xe822e0c8130222 0x3dc39b466b87ae) (w 0x2614347c7b901ca 0x39440046a58f72 0x4443ed81d1130a 0x238c17481ef0d4a)) (q (w 0x3bdc25f82ab00a2 0x1a9659e810913ce 0x1a9402889310b81 0x3bdc59e810913ce) (w 0x56466d84a10a06 0x2c6c59e45c18506 0x17060ac85c10f86 0x2cf47888b1b0f85))) (q (q (w 0xdda2e0c1590b82 0x214441687eb05f6 0x3b40c88ba686ef 0x1a964f387df16de) (w 0x3612399cbc71aa2 0x3c400b879b8556 0x1a9439980ed01c2 0x12840848bc71332)) (q (w 0x4245e38377097e 0xdde66d84bf167a 0x211c4cc8ca31aa1 0x12fc1bb88670fc2) (w 0x2f1c59e810919b6 0x292c18f82c886ef 0xbec41682ab16de 0x214445f8b3d0212)))) (q (q (w 0x37bc47146a5978e 0x1884331810916be 0x2f1c40b885d167a 0x23160f787108e67) (w 0x4242508d510e65 0xddc66d86a5167a 0x17044cc81590506 0x231474f48d5978e)) (q (w 0x235407080f11e46 0x1ccc59e810913ce 0x1a942508bc71332 0xa0c2e0837719b6) (w 0x6a582b2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,37726159635387299315964970111592729404921029378052),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(19,515044718053547161499015979150),(33,4549741321142182380552906247130221153695744007),(40,828756900778885270),(41,13825794191),(60,8560068465856640852101),(85,389300641935232441916208542080267184160785),(86,756688860172288040),(97,101166210342935),(101,124824616379946375282081811),(103,7342691439533838475398),(129,954862087519273109),(130,954862087519248519),(131,139104932700348),(140,762591920605391526695320870918),(141,25994340227052891329839108),(152,3394583760612538630152),(162,548888),(163,55616823422432118175875205),(172,544993835404157013),(173,9224371956933029240979),(188,66800826099900788803485832),(189,544759511306622050728527675525),(195,1153058958460182727),(196,810732055700734004),(197,10551960974367977103386),(205,762603103169222970812621963268),(206,92919001432212),(207,125906699329705),(208,153937466613785),(209,99517144965253),(224,10773132750418941878276),(225,10773348923201055662084),(232,828761848849604741),(236,810742502202318980),(237,1026919682631073957),(238,1026915284316102788),(239,1026919682362613892),(240,1026919682631049348),(244,1324083581899038726),(246,1040433780048076967),(252,1035923583082487942),(254,828760198239912071),(257,9187550532977523703905),(271,2515281263158786803703400460992540),(272,1806001728584532012),(276,8120680489),(279,1612356293946564646),(281,7859141730651176411289),(282,102266259734690),(294,71335072983970160288530573),(300,13209309965288424849455),(302,10551960975468025602070),(304,841829452995864776645932007428),(305,108209708004950944006864902),(306,1648378493358686247),(308,124825649438156246720233486),(310,1071984270167023791),(313,1040432680939102358),(321,544993835538374741),(324,1333121018059104264),(325,1783483730447704105),(326,9445858992104333172870),(340,9445872499604948959422),(347,3394439627833014984716),(362,136904701436071),(382,140754199945385),(384,16711491737),(391,153934379556881),(392,950360688592978068),(397,1139514621251829917),(410,14611262516536061296671),(416,80273342496835),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,124804368744580),(428,1459212463857246212),(429,30225949706237499448532996),(440,16711983257),(443,378847435417733784365666312244),(445,1468220762757849094),(446,262474119257666047147430658054),(454,999917328669024391),(456,1035945575865442438),(469,15053020595190753755202),(471,923326993851793540),(473,932334193106534532),(475,1585335794821341201),(476,986377388634980484),(477,1612345298024652847),(478,119860593524899),(506,202317387915335),(522,7859141721854412128389),(536,262468981064678267941168398340),(537,414377899525873686),(546,981902380739747986),(569,8265145763751085457574),(581,186923352809557),(582,124826092304153396034289690),(589,89467521215953768823463944),(609,557140423188953901275286790280),(629,1135030266232471708),(632,3088737),(641,67705454253605979266146389),(652,70126147096801536703266948),(658,6789163011584847675525),(671,15436906723),(682,9445872502353392214173),(692,9335065932171148804253),(695,70427862038360933298143385),(696,3221430294),(697,118211795779732),(714,6789194545579405934629),(719,1387213151184011317),(720,21475344401),(721,15976758422209103831069),(722,17614319690372888063741565640026431525),(729,14021128846212858519629),(730,14021128846212858257453),(731,307042076661112988414421516332),(736,5608355192242570960948),(737,138554371571884),(741,1648378493358686254),(745,131407076245678),(747,9335097462319832539309),(761,1878068121400131634),(790,1711436585126035507),(793,114852565035852490252918852),(795,9482765988852080984242),(804,8412530502476195242009),(821,8744801638765108428936),(822,1715931938080702534),(823,1769950938648330244),(824,1134975281656963095),(825,1261146442451050521),(826,1751958533056086060),(827,1823994134176776196),(828,1842008532686258180),(829,7748447747163028619411),(830,229256563753013),(831,68725651447861),(832,187475122028636),(833,3547445),(834,130856782880831),(835,19948751844240868136501252),(837,3252489),(838,3350793),(839,6678405983748827086872),(840,3318029),(841,3547409),(842,1769972931565568044),(843,1153045214564835488),(846,3449113),(848,3514649),(849,3547417),(850,6678266348517724954676),(851,3416349),(852,3394583760615424368652),(853,3514653),(854,3547421),(855,3383583),(857,3547423),(859,3252517),(862,3252519),(864,3350823),(866,2892073),(867,1771072099553237975048),(868,3547433),(869,14352044320389790793794),(870,14499618272979467206722),(871,1783483730447679532),(872,15089616805076205092868),(873,1819512527466643500),(874,1842030525603495980),(875,14942340130748496445506),(876,3252549),(878,194072191664181),(879,169882935853141),(882,1715930838434488356),(885,1261055727171215367),(891,3547457),(892,3252551),(893,262470492037476332793191866412),(894,3318085),(895,125908511531156),(898,80273342496875),(900,756685010740740136),(901,1026900988382969956),(902,1585320401457291293),(903,954843394345042004),(904,1134987379439861884),(905,963850593599782998),(908,22884630576),(909,9297861642867715055701),(911,103370832305365757205299222),(913,62870046267194771252543621),(915,3449175),(918,1035908187637710950),(919,3689691126247949647876),(920,756671263690522649),(922,1603336999258398788),(923,684627416702812184),(926,2150190453584585897409895756611588),(928,53332622934064),(929,1008886589873487968),(932,15385071001765033975876),(933,3449189),(934,3481957),(937,16711983288),(939,4058770141607283261478),(940,544996034964398118),(941,175925014814737),(942,29058342934),(943,810728206269186100),(945,1652879341253935148),(948,3022969),(949,3481969),(950,828750302635278469),(952,1860053722890649650),(953,657604719426961424),(954,169331434889252),(957,123709488251030),(958,1279072877815259165),(962,13135468948546837192745),(963,14020556937442922496125),(965,137454121820307),(966,991280),(971,1878056574514536489),(973,815244451555491975),(975,9335065928322052685958),(978,122060489285782),(979,16711983273),(985,684594973726924819),(990,1044961021927252132),(994,16913375373),(995,762603103169222970812622249990),(1002,20670996533),(1010,68915560935102387431063700),(1017,1031445275242373253),(1024,80273342496798),(1031,762626681281511635831277133874),(1034,136901949825159),(1036,815235655193903188),(1038,193528073035870),(1039,1117012568181407864),(1041,1337628469735735332),(1043,1071984270167023831),(1045,16711590057),(1047,140754199945369),(1049,815244451555491988),(1050,68726255165481),(1051,140754200363177),(1052,8781650096413811916950),(1054,887298197302730884),(1055,99517144924293),(1057,959366238378991749),(1061,176480005619765),(1068,139103322226878),(1072,562996686222655517),(1079,8296352310013454361379438493581316),(1083,1116976830361927800),(1085,123710025072775),(1087,9445872513899875238061),(1089,9445872513899271258316),(1090,828755250907390102),(1091,77380587575316034992365765),(1092,9298285049411872227550),(1093,9445872501804106424468),(1094,9445872501804441968788),(1096,1116972980930379896),(1098,8523422683936004055175),(1104,107606942186589563183054925),(1111,756652568838610967),(1117,10920688686960572833809),(1126,93091199117336788429250566),(1132,756688308402839592),(1134,12618036870511105556559),(1135,2892057),(1136,436900847075663894),(1137,104465954152598),(1138,1540282755446382614),(1139,14021056788617746849869),(1140,8523332619641111781512),(1141,3416421),(1142,3023205),(1143,1265563178176659478),(1144,3468379737509561810952),(1145,3579060201952221798408),(1146,12618009843414641926169),(1147,118211594543302),(1148,3383639),(1149,3416445),(1150,563009333559525456),(1151,4612235516962065334364),(1152,810701265616691252),(1153,1071984270166614182),(1154,140753462083795),(1155,423386199433142297),(1156,1265563178176757782),(1157,1540282755446104086),(1159,9445872506202152935572),(1160,140754468831452),(1161,186923151450197),(1162,123709488226454),(1163,117112082702469),(1164,138003004956805),(1165,20670210101),(1166,139104932954332),(1167,8707854093673298853940),(1168,1612349146651205702),(1169,990909030104211609),(1170,17181909161),(1171,423388948346871830),(1172,238051045842985),(1173,140754468700348),(1174,3579091739247999860758),(1175,833250051756556328),(1177,3121461),(1178,2941271),(1179,3416405),(1180,194069977014354),(1181,1049422284114919448),(1183,1062975421309026473),(1184,3448953),(1185,1044962122311188649),(1186,127008962699433),(1187,1044962122311327910),(1188,3514721),(1189,2892097),(1190,2629941),(1191,1873550777609060432),(1192,127008023134358),(1193,3449173),(1194,235303877951580),(1195,120960574963917),(1196,140754468831420),(1197,122060220317831),(1198,123709487759495),(1199,139103322210492),(1200,33249260460539738727956502),(1201,21542379556),(1202,34088417624100),(1203,621503028255454755554388623508),(1204,689132662241525788),(1205,120960574922900),(1207,990910129817165981),(1208,11732412986796280234014),(1209,6198795141428650868776),(1210,1585389670891225168),(1211,16711614633),(1212,959375034605666356),(1213,2891897),(1214,262470492037476332793191841836),(1215,1531292599292977237),(1216,959370087072440467),(1217,968383332164452484),(1219,3088693),(1220,120960709206164),(1221,855785095612801159),(1222,1130504673687732372),(1223,9445872501803636400285),(1224,21476401200),(1225,1139527817807241364),(1226,3121529),(1227,23689936944),(1228,101715093651496),(1229,833251703238492188),(1230,8560316187477793636484),(1231,3416373),(1232,101715094102056),(1233,29140413784086),(1234,22884556836),(1235,1564793),(1236,101167016362105),(1237,3726683702387559399460),(1238,990909029164490899),(1239,117111746961555),(1240,69822808715641422282408068),(1241,1071984270166769833),(1242,1139511872942481556),(1243,12819202210),(1244,3557105700),(1245,3514709),(1246,139104932921528),(1247,9297843613625530097688),(1249,1044936279962443912),(1250,991294),(1251,8120606770),(1252,8120680496),(1255,66526292648004),(1256,1031448024155627655),(1257,3383655),(1258,116010826121366),(1259,9335052421375286984858),(1260,186922681532467),(1261,139103322153148),(1262,828760199515095190),(1263,8523224517304049074312),(1264,2793593),(1265,169333045501988),(1266,1279091020159754252),(1267,12349366422),(1268,4612235510911798231069),(1269,169882936098908),(1270,6778429481),(1271,208915598712924),(1272,1017935026519163058),(1273,117111746961556),(1274,16712007833),(1275,720660063086346385),(1276,2621481),(1277,2621617),(1278,130856783601854),(1279,136901613223960),(1280,1121512867863625752),(1281,3121473),(1282,2531625),(1283,562996686222671901),(1284,2621457),(1285,6789163015433608175749),(1286,959367887847751827),(1287,1044961022799683748),(1288,12618960106785448968245),(1289,1026904281481289752),(1290,3579091739247999762454),(1291,684600476050317336),(1292,122060220833942),(1293,16712007861),(1294,69521167678161807784345734),(1295,117112082825309),(1296,140754468847838),(1297,25502392427),(1298,1031425481885720733),(1299,9298203974172413624516),(1300,76171071437359852419358856),(1301,1139514621721690274),(1302,3449129),(1303,76170886956420413016080517),(1304,262473514794756239832709087236),(1305,14021128846213328445476),(1306,101167217803412),(1307,9335097462319832735940),(1308,125355601207437),(1309,13134545706772720951337),(1310,124259512500402),(1311,2809904),(1312,137454121795771),(1313,563017030140936284),(1314,7674552683927042113669),(1315,46525515416144515758638963849773465625),(1316,10920927384338698674214),(1319,3579091739247999860806),(1320,1139534965237235890),(1321,1531277205324840989),(1322,7859069664260307075112),(1323,436900846606368797),(1324,4161183794),(1325,117658684162199),(1326,21475344425),(1327,138000387637410),(1328,68727664902206),(1329,68727664902192),(1330,810714459219066905),(1331,1585328099045417054),(1332,208915598884909),(1333,122407650373614628820762655),(1334,153941761531912),(1335,193520556818449),(1336,563000536660860957),(1337,1711554783766872149),(1338,1787965337157812228),(1339,1711436586065633372),(1340,1603350193733673028),(1341,18791718937),(1342,103366442524836),(1343,136901345706132),(1344,1612349146651058246),(1345,6641584539998488272936),(1346,68725986992181),(1347,1878069769794920477),(1348,1711436585126035539),(1349,14021128846213328445508),(1350,14610298737421724516418),(1351,851279847053607069),(1352,176480005750876),(1353,208915598639187),(1354,3023201),(1355,59380138213393),(1356,18791604249),(1357,20736843784),(1358,11274690590),(1359,12545173125541533229092),(1360,1878047778421514276),(1361,10134429721),(1362,828761849185280148),(1363,136901815607460),(1364,18858098736),(1365,136901949825174),(1366,9335097462319832473764),(1367,102767254987942251570307154),(1368,486442092244607024),(1369,3481897),(1370,3407920),(1371,436895898602438685),(1372,1265537886321934344),(1374,414377900465397782),(1375,2621631),(1376,34088081891350),(1377,12987949040801688551486),(1378,1531292598621872157),(1379,1026906480504545308),(1380,140754468847806),(1381,828755250907390100),(1382,153940822007830),(1383,27984830514),(1384,8560320698775009263749),(1385,1134975282328625239),(1386,68727664902185),(1387,3579091736498750930966),(1388,1062975419496824969),(1389,3506217),(1390,2891817),(1391,53332622934057),(1392,2150158270771006118244577152696351),(1393,20670537781),(1394,235303877705781),(1395,53332488618032),(1396,21475172369),(1397,136904768397465),(1398,76169374120719644240347284),(1399,140754200363161),(1400,140754200363189),(1401,1044961022799618212),(1402,1531292598487629853),(1403,1008859098927800343),(1404,2150128559605231334346751075393563),(1405,9187519006128649740439),(1406,117657945956485),(1407,1076487317018214562),(1408,3121509),(1409,123709756727494),(1410,118210788761747),(1411,14430027923),(1412,1117010915222388856),(1413,954810955395702807),(1414,8412562077158187901096),(1415,109413756452999),(1416,5192920848324896149781944565596316),(1417,1031445275242807444),(1418,16711999672),(1419,69521167673649961417113753),(1420,69521019982594984262156422),(1421,810695765172363287),(1422,6789217068524942598277),(1423,12617996332615759978518),(1424,1153045214430601376),(1425,1153060607928934560),(1426,1535796200598241372),(1427,1044962122310688903),(1428,118209849352345),(1429,69520245219349387025907865),(1430,828750302903738501),(1431,208915598884965),(1432,117107921231941),(1433,1040435979876712623),(1434,68727665008732),(1436,1612398074918617126),(1437,544987237797478422),(1438,544987237797502998),(1439,881479806750528373025441333284),(1440,846777897163235461),(1441,8301863581822666064020),(1442,959382182505652377),(1443,1022420481855627428),(1444,968391031027835033),(1445,47189744013587044651344906969040527377),(1446,123709488152726),(1447,8449626707038779580580),(1448,1040432680938946695),(1449,1711436586065502237),(1450,1135011021691650204),(1451,1711436585125978141),(1452,8449437547608159715461),(1453,131403989008559),(1454,1153060605177249967),(1455,101167217893526),(1456,76473819184912146277613718),(1457,1612349146651205670),(1458,563016479579717661),(1459,10330987377042521268232),(1460,1044962121102721159),(1461,137453852549183),(1462,29058646064),(1463,828761848782536854),(1464,1612345298226036774),(1465,9445872480361213501602),(1466,1044962122310951047),(1467,954848893111279751),(1468,1153060607123661005),(1469,1139534415078768788),(1470,959382179284066437),(1471,563005484933038128),(1472,140754267390015),(1473,77380587570812985120686244),(1474,2039977),(1475,8120680465),(1476,8560018917463640047748),(1477,123709488152729),(1478,1878069770868924493),(1479,63777626147688221615734916),(1480,7859263343234412232836),(1481,633901773896644841369205645522),(1482,77380587575316034992382162),(1483,1139536065151541458),(1484,207265190248496),(1485,66527701893168),(1487,1391671665264181284),(1488,846777897163571333),(1489,1747442840008957956),(1490,4612163455519736479785),(1492,169331569106989),(1493,7674638256169058181253),(1494,2302000),(1495,3221430280),(1496,130307430383781),(1497,193520556802125),(1498,229253879201845),(1499,140754468716734),(1500,202326179414064),(1501,202326180470832),(1502,1333157309995941929),(1503,15053020599039849799746),(1504,1139540462862303411),(1505,1585320401323122719),(1506,3547177),(1507,991273),(1508,936862535100989575),(1509,24696938544),(1510,8120377352),(1511,1585320401255964703),(1512,153933708468243),(1513,8560316187477793742984),(1514,130307430523052),(1515,9150589481488167305336),(1516,202326179184688),(1517,3547184),(1518,991249),(1519,14430126287),(1520,53332622835760),(1521,139102516822221),(1522,14647975838707683155993),(1523,990909030104211589),(1524,193520556802127),(1525,24696938576),(1526,1067480668794552456),(1527,195729983045699),(1528,1585335794821406800),(1529,25503432811),(1530,15385147562959034818596),(1531,229256563826780),(1532,1878069770869022805),(1533,208915598762076),(1534,1585326998728441905),(1535,208915598639163),(1536,208915598639149),(1537,1531292599292960835),(1538,269902968825080357342314709038),(1539,103366241058964),(1540,262472305868950137102397882384),(1541,127008492937429),(1542,195720251220004),(1543,8389361709),(1544,1612345298024325127),(1545,153934379556869),(1546,563016480653590596),(1547,544994935452770340),(1548,841831266974935055394060419076),(1549,9297848144166145523836),(1550,13209454080476299665487),(1551,8560320698774741164228),(1552,66522131382280),(1553,940932357460450251106844975108),(1554,1603340847884836932),(1556,8302039249149590962200),(1557,8120377366),(1558,1071984270166999255),(1559,1612345298225651719),(1560,140754468700269),(1561,1026940575633997924),(1562,108312969494662),(1563,21475319839),(1564,1711543788650594349),(1565,9298285049410932687038),(1566,10920927381589449711621),(1567,127008023158934),(1568,28789907478),(1569,216195324518277128),(1570,1040435979473830023),(1571,8117535783463230546077),(1572,130856783429755),(1573,175925082054687),(1574,195720251220036),(1575,76170591758968490734878868),(1576,8043748802220791185540),(1577,981902380337037398),(1578,1801474489457164318),(1579,130857119236286),(1580,14430126215),(1581,4160954390),(1582,9335169515514481582200),(1583,238047019081733),(1584,563005485335937092),(1585,9335174022960722018466),(1586,139104932954300),(1587,1657393389127729200),(1588,231448875548680),(1589,1585335794821480533),(1590,1585335794821480477),(1591,103366442524835),(1592,1130504673687797908),(1593,436900846270357512),(1594,70126220933327874010955926),(1595,7859209291242790887558),(1596,860256255083249712),(1597,436900847076155474),(1598,118211795656837),(1599,127557107327109),(1600,68726725247024),(1601,1116968032187777040),(1602,127008492937366),(1603,1044949476047986823),(1604,127557309087877),(1605,8560316187478465282246),(1606,77681416956056404927496324),(1607,959382182505652371),(1608,9445872513898734149794),(1609,17181909173),(1610,131407076245695),(1611,1153060608264618190),(1612,936857587298787463),(1613,9335174022962265686188),(1614,112713230590085),(1615,14899929223),(1616,8523395679379461947524),(1618,64382089111547529435299997),(1619,66526963810396),(1620,66526963794000),(1621,114907086069852),(1622,14646949005897947717636),(1623,1468220762757849127),(1624,8560081976655523119113),(1625,1612345298024800335),(1626,195720318328899),(1627,8560118005452541853745),(1628,17181909145),(1629,139100368904345),(1630,21475205137),(1631,1585320400517718047),(1632,6789203556077598482594),(1633,14698602694),(1634,881501563282706316697627066372),(1635,3407993),(1636,1531279404817883141),(1637,68727597662291),(1638,1121527164670107874),(1639,981902380739747991),(1640,8117526753722108256404),(1641,139104932864184),(1642,828750302635262097),(1643,16711950520),(1644,1035950524204638342),(1645,66526628208725),(1646,6198795139782940852264),(1647,828761847977156741),(1648,1139534415078654100),(1649,1711563579859968068),(1650,14430150791),(1651,122060220809369),(1652,563016480385122333),(1653,66526963810384),(1654,6789217058628868120709),(1655,968382783885197462),(1656,968382783885197465),(1657,131407277514926),(1658,1657384043010195473),(1659,7785255666367503343748),(1660,3579082729299630088214),(1661,1049447026616762533),(1662,4612172463818771496996),(1663,828750302635262087),(1664,8276134274198908866357629110730800),(1665,8412674663849263308932),(1666,68915560935102388437680260),(1667,9335178527112722612397),(1668,1860038328989687830),(1669,6198813158030546354216),(1670,1585320400987488287),(1671,8560329682881567031432),(1672,1121526065091354820),(1673,118211795796118),(1674,6678478045741919027240),(1675,7859128219301800099880),(1676,8486358059002610696360),(1677,8265136760400524206236),(1678,1044962121573073092),(1679,120960574963781),(1680,120960709206212),(1681,9445732866023583219874),(1682,125908847075538),(1683,8449437547608159789189),(1684,118211795796103),(1685,1603340847884836900),(1686,563003285842878486),(1687,544983389372465174),(1688,2924665),(1689,8120508433),(1690,1126026915805282482),(1691,20736843798),(1692,120960574963845),(1693,7268863942938726662278),(1694,1531277205324726301),(1695,120960574529669),(1696,7859141737249454194841),(1697,175933807181974),(1698,127558852821199),(1699,1013431976714674336),(1700,229253879316548),(1701,1031438677165801605),(1702,16980582553),(1703,887310291930628229),(1704,828755250437603476),(1705,125908377288852),(1706,103366241099924),(1707,1044962121572974728),(1708,14647165178680061501444),(1709,1062977070777933988),(1710,125906229469332),(1711,2924853),(1712,118211594543254),(1713,139104932839614),(1714,17181909223),(1715,117112082899092),(1716,3726683693039764258852),(1717,175926021529617),(1718,140754200355045),(1719,1013427027905642644),(1720,16712007905),(1721,238047824592932),(1722,122060220809351),(1723,1387164214124494853),(1724,122060220833927),(1725,118211594215559),(1726,8523224517305122979973),(1727,22817710147),(1728,633901773859715322775500136596),(1729,1153058958997176526),(1730,6678523088335531065479),(1731,139102651064525),(1732,1139527817807241369),(1733,1139528917520195737),(1734,1044962120297414791),(1735,1044962122512277639),(1736,138003609215111),(1737,123314344747336099095494722),(1738,125908847075476),(1739,1031445275242569881),(1740,968373436022988947),(1741,120960574455955),(1742,125908376780947),(1743,1139534415481462938),(1744,125908376821907),(1745,1013430877135978650),(1746,140751515803838),(1747,1153060608667254995),(1748,139104194666718),(1749,936857587298803845),(1750,138554371571901),(1751,968375085223190663),(1752,202317522141225),(1753,828750302635278471),(1754,127008022667411),(1755,1062975421309026341),(1756,13208904638571102101542),(1757,1044961021927227590),(1758,1062977070777794597),(1759,1044962121103302792),(1760,1004416529646256264),(1761,7933032305682778628231),(1762,959381083127947397),(1763,1585320401323089951),(1764,990910129817165977),(1765,125908847091925),(1766,101165808427143),(1767,1441282737542160432),(1768,16980582584),(1769,1139534415078768836),(1770,121504155836510),(1771,139104060448988),(1772,981901280825409620),(1773,77681970380892765792043175),(1774,633901773896640259145234554916),(1775,139104060448981),(1776,8449455565305607004329),(1777,169328750534692),(1778,108209708004949294739423238),(1779,127008962560169),(1780,981897982155882520),(1781,123709689569415),(1782,1153060608801079458),(1783,77380587633858430155210914),(1784,6789217068525815013509),(1786,122060220711065),(1787,8449626711987856973988),(1788,123709354033357),(1789,16040902799),(1790,53332622688273),(1791,16711950517),(1792,995347200534552598),(1793,12818784297),(1794,16712007849),(1795,6789163015433339715732),(1796,193520556744781),(1797,139104932864153),(1798,1153045214430617760),(1799,20605184100368234344513846969725632540),(1800,1126026365982359730),(1801,1153045214430232721),(1802,139103389237426),(1803,1324083581899038729),(1804,12617996332616565071891),(1805,66498779337645340180627590),(1806,999919528229519510),(1807,3791296842547965798877896812522907600360095748),(1808,1044962120431952038),(1809,1157556511042060466),(1810,9150287690829337993309),(1811,69823804902881143901438114),(1812,139104932970718),(1813,15385971725539402489897),(1814,7464233776522707283905759834374210),(1815,122060220211335),(1816,127008694296791),(1817,12617982821817683009561),(1818,30830486412040401280090116),(1820,20670013493),(1821,9445872513898734256301),(1822,1022438075987951764),(1823,24696938537),(1824,193520556818509),(1825,8560118009301034016903),(1826,9150292209824074612856),(1827,1540314091997552722),(1828,12876304794493026664514),(1829,130857387729111),(1830,19948973304261589440970756),(1831,16711999641),(1832,1121527164602867925),(1833,32038674249289998237229062),(1834,436899197473169490),(1835,1008926177124515936),(1836,262470492037476332790507159556),(1837,14899929235),(1838,1387164214124494889),(1839,959382183109771397),(1840,1153060608667254963),(1841,76472970796814341418229908),(1842,99517547618454),(1843,122060220833945),(1844,8707908163811694452869),(1845,103915929854108),(1846,103366241099940),(1847,119687567288493311217205314),(1848,9187334327205899813014),(1849,1031423832416788613),(1850,1126030763625906338),(1851,120960574496901),(1852,990909029970133125),(1853,828750302635253896),(1854,8121049129),(1855,66526963793937),(1856,137454121795765),(1857,2535571103424878000936832075251758),(1858,7859141725702904152197),(1860,6247244631439509246815586105180213),(1861,1013431976714305681),(1862,1044962122311188615),(1863,7933059319581075726472),(1864,137454121533523),(1865,968375085693083784),(1866,492749102924242514252317917318),(1867,120960709206149),(1868,999917327125627030),(1869,1135008823070654488),(1870,1450105),(1871,99516943638678),(1872,169328347815977),(1873,623978001639660807331530440857),(1874,1044949476048052369),(1875,2150190453584401461496005454520324),(1876,97867675459607),(1877,97318457409577),(1878,9335083949869669654692),(1879,1711436585126027349),(1880,8458747822204953894204662205554694),(1881,119688268305299409180672066),(1882,2251609940426824538008949281472556),(1883,7859159753297432559769),(1884,262470492037476332793191866414),(1885,186931137445973),(1886,77380476863324196186013902),(1887,262472608100405034161413668908),(1888,202317387923497),(1889,1783483730783207455),(1890,123323420671528301392281666),(1891,15089828501747556081668),(1892,119988322751631005075972102),(1893,208915598770235),(1894,2150175605558518084890695901233196),(1895,1783601381413060639),(1897,66526292205593),(1898,59485184138905807599756631675460984836),(1899,981897982156111924),(1901,9297848146915528573052),(1902,1134991228871409788),(1903,9445872513898868605090),(1904,1130533264413204676),(1905,1585320401323008069),(1906,1139537714419056815),(1907,76473302878739515617616004),(1908,76472749273754222057586850),(1909,1153060607727730850),(1910,1139534415682830498),(1912,1135026966690889852),(1913,1135030815786934396),(1914,1035947774888738918),(1915,92369178271831),(1916,1040445876421034153),(1917,544996034964398150),(1918,68727597736028),(1920,7139670654000441053934441030262788),(1921,5054822254096882540566),(1922,101167217795220),(1923,233653603762224),(1924,8043708269822064246824),(1925,108209708004949294739423255),(1926,59243416400319521383055493),(1927,756671264362061911),(1929,2150158270771006118244576347389983),(1930,14020912673430140526628),(1931,1134975283939172377),(1932,76473081499819325693034520),(1933,9445872513899338105005),(1934,725163654659670032),(1938,9335052401581527212180),(1940,1008872843427635225),(1942,6789217063577274523796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753176,get4 s2753176 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753176 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149c20e85d30cad 0xd4c1d1839f0b12 0xdcc044814f089a 0x1ddc49b88f908ce) (w 0x88c21786050ef2 0x2664423881b00a2 0x21cc3318621178e 0x1a9459e810910ce)) (q (w 0x56414185c106ee 0x1706012826086ef 0x140e14181590a05 0x94317854304c1) (w 0xb0422685eb054e 0x21f4352c42f0576 0x23ec49b87830d06 0x1cce023860b0ef2))) (q (q (w 0x1fac2dd83230c85 0x25f475884ab116a 0xdd42b285c90d9e 0x9cc17488b703c6) (w 0xaec15185ef054a 0x8dc31089d310fa 0xbd4084882d00a2 0x112c22683c90942)) (q (w 0x1ccc45f8779126e 0x1ddc47c8467008e 0x182c3c18683085e 0x140c59e8bc710a2) (w 0xa0e0ac83770506 0x23ec3c186830d49 0x182c3bc89371afe 0x15943e84503808e)))) (q (q (q (w 0xbb42e281e303e2 0xa8c3df89b71bda 0xa1419b46a58bde 0x29d43698ec30e67) (w 0x16ec3e783570cee 0x244415286a5046e 0x1eec33187b30576 0x42477b82830fb2)) (q (w 0x274c3c186830dee 0x119c28180471afe 0x56459e877711f2 0x10bc226844b0942) (w 0xddc3058779126e 0x7c42b2880a8d4b 0x37b417685c503c6 0x1ece2f782a3136e))) (q (q (w 0x1b4c14285c90bbd 0xfd41ab8e350cee 0x1ecc2dd82371012 0x35fc4e982bb054a) (w 0x24442d387f9089a 0x42477b88130cc6 0x1dfc3b587830d06 0x23e42338503008e)) (q (w 0x10bc22584a10eee 0x4443058779126e 0xa0c3528b3d021a 0x9ca141c15906ee) (w 0x174c51045038566 0xe7c2c4841d0a4e 0x8e419f46a58746 0x9845d48ece8f67))))) (q (q (q (q (w 0xb0408c802514ea 0x4b40a282bb054e 0x11c3c186830dee 0x1de449b842f089a) (w 0x4478441198c16 0x23e408c846684c3 0x2cf4217860b0eee 0x4661bb828302b2)) (q (w 0x42404482f5029d 0xa0e2e485e282b3 0x27221bbc2ab04e5 0x17f44a148c5850a) (w 0xb9246ac58904e6 0xc5411a490d83e2 0x24dc29d88a09263 0xc6c0bf48a191d6))) (q (q (w 0x24f608887d082ff 0x78c0f88b630fa1 0x23564d888d492db 0x232a4c2c24f0469) (w 0x16640f181f10aca 0x274c17489b18b36 0x181459e87770212 0x27065e3811910ae)) (q (w 0x20324e5ced31019 0x198c29749cd89f6 0x16642cb85dd081a 0x18143bf876b09e6) (w 0x336c25089cd1172 0x1de447d8a2311ae 0xa8c4e081190c0a 0x167430287790be6)))) (q (q (q (w 0x17ce08c859b085e 0x17cc4d089cb0fa5 0x3bb208ccbc70232 0x12fc59245f389ba) (w 0x1f1401c49c195ea 0x273612289b69397 0x2042510c2e50422 0x335c4384a4b89f6)) (q (w 0x68e0d18876949b 0x21c255dc1130ced 0xd841cf4b2592ee 0x2a940284b378846) (w 0x2e7643b8b6e967b 0x1aa210fc3c9043d 0x12f625e83550126 0x26dc54781c50591))) (q (q (w 0x22440f782e50666 0xaac79680e501ee 0x68a5d3c1191082 0x21041558b3d0232) (w 0x361444841a38232 0x68c07880e110ee 0xa0d1c2ab0232 0x54c1e8801b06f2)) (q (w 0x5a40b5846b0c6a 0x13fc35688f90f26 0x249c39087171376 0x10bc25f8af50262) (w 0x3c9424b8cce8007 0x204400188db0c02 0x111c467853f0a76 0x231c44782ab08c6)))))) (q (q (q (q (q (w 0xf4608481191aba 0x236c51084bf1e05 0xccc4db8a2b038a 0x4241e881f105ca) (w 0x46442082ab085e 0x46442082ab167a 0x4643fa898d1aaa 0x33457e810087a3)) (q (w 0x2552510c463088e 0x2bd400189bb0bce 0x10bc51588db097e 0x44408c8841111e) (w 0x71446788110592 0x2884028837716be 0x1fd40d187d707a2 0xaac08c8841174e))) (q (q (w 0x7144db400392ee 0x1409081008347 0x28ac5764101819a 0x46459243d18596) (w 0x198449240038006 0x24ae330892a92ab 0x24dc39d8dc70ff9 0x184e2c3861292ef)) (q (w 0xc17b82ef10e1 0x132c40f40038232 0x2c9655e87d69443 0x8d259ec58f0749) (w 0x2ab411a4ba78b76 0x309e14c8b7e955b 0x28ac6f08b471559 0x9ae10b821b04d6)))) (q (q (q (w 0x156c2ac83dd0b85 0x3b454782d0955b 0x333e37b876e9947 0x9aa64dc1071935) (w 0x177a135c1cd1386 0x71411a4cdb8472 0x355616582d1055a 0x13e4207837515ad)) (q (w 0x36162588abc9abb 0x526f0c5af1d05 0x30226f9c4cb09b6 0xfbc2ef4e3787de) (w 0x2aa409b4e838bca 0x3a1e08c88109553 0x2042758c2791bdd 0x274c4904ecf8222))) (q (q (w 0x3b662e68da89da3 0x207a510c4db1441 0x3b5a777c5070a1a 0x53a77bc4c909b2) (w 0x6445058eff90ee 0x291c33f4a0b8112 0x23941fa8a0b0fae 0x1a8c47c876b08d6)) (q (w 0x1e543c487910fea 0x16a42178b2f1382 0x27060018119111e 0x1a0657a84bf0d01) (w 0x11ac47283f5148d 0x1b8c47c876b0d42 0x291e15d86db0dc2 0x282c2f587d70cfe))))) (q (q (q (q (w 0x1a043fa888f1382 0x46421780030b52 0x3c0e76787d69383 0x270478181191415) (w 0x16a421786810fea 0x1d743ca49c18232 0x18bc2f58a468ebb 0xc33f842f0eba)) (q (w 0xbd43eb8ecf0ebb 0x27042d48119111e 0x291e08c88db118e 0x119a784c3f51e15) (w 0xfe41c84f1186e6 0x291a78fc3a3074e 0x3b1c1d54a478cca 0x9f435b83349e43))) (q (q (w 0x6b4010821b0386 0x1bdc35682bf02d6 0x1c8453886df0b62 0x1fd457a84bf0d02) (w 0x2044044858f1416 0xc2a081fb085e 0xd9c2af40218232 0x2b820e1c58f039e)) (q (w 0x241c62d85010656 0x1d742d888110d6f 0x12a425d8119111e 0x16c608480030cfe) (w 0x223c40881110d6d 0x12a42d88051046e 0x843eb867f0976 0x46446d8841148e)))) (q (q (q (w 0x242c15d40218006 0x267c47c8a6b0b63 0x1a6c34c828f0da6 0x4cc2b8832b065a) (w 0x12ec408811118b6 0xbd43eb86b78cfe 0x46446d888f0042 0x272c0e140218006)) (q (w 0xb9a36fc1cf06ce 0x945da49cb957e 0x865c28020948f 0x73c1b38d0f1e3d) (w 0x163c17a88770242 0x1bdc4c84a6b8112 0x3c8e010866895c3 0x193c4814f258602))) (q (q (w 0x9ce0f8827305d6 0x21f42d48af70eb9 0x8445a87cd0042 0x2a14001464f9e4a) (w 0x2c3c1a6464f8c9e 0x9ce2c382728ebb 0x1f6456989071025 0x8432788bf1e4a)) (q (w 0x241a010cf230f4e 0x73c108464f89f6 0x2bde2c18d0e95a7 0x25f2587c405073d) (w 0x2242687c4bb0952 0x10642904f238566 0x29ac4e088c69e4b 0xbd445e88db08c6))))))) (q (q (q (q (q (q (w 0x3b0a535c1190fae 0x29c419d82bf1ab2 0x5ac04789c10532 0x1c8437b86830d5a) (w 0x65457a84bf0f6a 0x204450588850fea 0xbd45358051046e 0x236c42081fb085e)) (q (w 0x4643eb88bd0006 0x270653a8ec2811f 0x10bc27d893918d5 0x236c04788110962) (w 0xa645d7408f8232 0x236c44786b69273 0x23e0018119011e 0xba2505c507103d))) (q (q (w 0xbdc3094a6b823a 0x23c01089248c27 0x6940d382128043 0xde41ba8e58811f) (w 0xa6c04c817e9ab3 0x10643da818f1756 0x23e439c8d0d081a 0x10bc67c88e50942)) (q (w 0x5fe07584fb1082 0xb941588aff1205 0x295c0bf87f495ff 0x10bc43b881109f6) (w 0x4640108e598212 0x46445e88851e4f 0x3cb64cb8d0c9e57 0xca44c58f2305cd)))) (q (q (q (w 0x1ed420c82991e5a 0x295c3fa8f2b031e 0x10bc793881109f6 0x37f2791c119117a) (w 0x63c53a87b51d86 0x5fc0a38117022a 0x295c3fa8f230032 0x223c217881109f6)) (q (w 0x3c9c4208051046e 0x8408c8663117a 0x363e2c78d8e82ff 0xbd408c817f0fad) (w 0x8d20bfc1190fae 0x8214dc29d0536 0x292c08c88bd0cc6 0x241c4084f278232))) (q (q (w 0x5fe08c817f1e4e 0x188422584a11bdd 0x3c9e4208bb70666 0x22124d5c7751355) (w 0x3cae17a821105c6 0x20c79581c71dfd 0x9f414c87b5032a 0x3c9c39086f70676)) (q (w 0xbd45db8329136e 0x5fc4208021085e 0x46445e84f30fae 0x132426c881e9dff) (w 0x13241fe881e9e4f 0x22f459185330a6a 0x4645258efe9e57 0x5fc7958da89e5b))))) (q (q (q (q (w 0x3cae08c88bd0042 0x2ac358872711c9 0x3cac0ca87b5097a 0x1fd419489b7046e) (w 0x223c21785f3176e 0x84408817f1082 0x46445e87d71e5a 0x17ce59188bc8157)) (q (w 0x10bc2268d090e2d 0x162408283908d63 0x130c1d3839f1aa2 0x108c0c886b106a6) (w 0x141c40f85f30112 0x111c17a80ab0a1a 0x8400182b508c6 0x1f5c79688bd02fe))) (q (q (w 0x16fc40f40ab8232 0x3bb4488850d0a0e 0x210417a805109ba 0x1ac614285de8987) (w 0x4643eb81590155 0x55c1f483aa82b3 0x132426c8169103e 0xbaa393c88f0942)) (q (w 0x12ac0b44d099bde 0x233c2338d5902ae 0x19e43938d0903e2 0x1ab447c89ab037e) (w 0x113439087170d06 0x223c0108003085e 0x12ae0bf81191082 0x1a9408289df0519)))) (q (q (q (w 0x12ac1a980891aa2 0x5640ca87b5097a 0x45c08a84c30fea 0xbd402888110446) (w 0xad42178463088e 0x1f5c0bf88410006 0x42408c88bd1e5a 0x2ae01086210156)) (q (w 0x224411181ef1a11 0x381c0a3805101be 0x210449384a11cb2 0x45617a86210232) (w 0x169c0acc29919e9 0x1ca4250876b1222 0x63c3da88e5124e 0x840bf8119022a))) (q (q (w 0xa3652b87f4822b 0x1f5c08c842f022a 0x4560558f2d0232 0x295c3fa81471e45) (w 0x145408c842f05ea 0x128461841478212 0x24dc3b5844b0bca 0x106428f873b0e7e)) (q (w 0x1fd40c787b50532 0x464217814714ae 0x2ac08a817f0042 0x2ae08c87d71e5a) (w 0x2eda08ac4dd0ad1 0x16e42dd89b71dde 0x113425083531706 0x24dc420842f124e)))))) (q (q (q (q (q (w 0x21dc0e788e50e4a 0x51e08c87d7117a 0x1442dd8e010c79 0xbd442081470c42) (w 0x2cf20a3c1190fae 0x36a41fe84030112 0x132426c881f0a1a 0x188402885bb0c7a)) (q (w 0x210417a81470212 0x3bfc08c88bd0fae 0x8405588c702fe 0x1f456941478232) (w 0x37b40f5887704e2 0x2104191831b00a2 0xaa64db82a88957 0x256432085bb09a2))) (q (q (w 0xa3442086210956 0x84217846305ea 0x2ac46387d702fe 0x3cb40a385150232) (w 0x13fc280821e8157 0x242c2798ede828f 0x18844cf88f90576 0x2c9434d86990942)) (q (w 0x10bc40881110266 0x5fc08c88410042 0x2ae00180ab025a 0x24dc5da85c10581) (w 0x3b8431e417f933e 0xb0210fc5b906be 0x1984010428d803a 0x249405540218156)))) (q (q (q (w 0x175449040218042 0xaa61d882a88957 0x220c1d683b11d79 0x3b942648dee897b) (w 0x1efc3108bb71e32 0x177454a851e8987 0x17062c28aee8ad3 0x188432c8407176d)) (q (w 0x4d655c81348bab 0x1c74341874d0f09 0x9dc17546a58e42 0x1c9e34182c08e3b) (w 0x762394c58b0c21 0x3b9c2ad47858496 0x1cc44849278aae 0xd9c0eb855a9357))) (q (q (w 0x270e04489c293bf 0x2d2a52bc5cf0aed 0x77a54ac16b0126 0x12442224ab98066) (w 0x2bbe393878295a7 0x7b611a81ed14ad 0x204251bc35f146d 0x1fc4d54a578342)) (q (w 0x2cf632788089357 0x1b842d3874d1a55 0x6d41608ddd1697 0x30c619489649707) (w 0x111267ac64f0ff5 0x6843fd4497892e 0x112c49487209a13 0x10bc32788091253))))) (q (q (q (q (w 0x24a465c87ce9c03 0x22d2700c42f1c02 0x12842178e011252 0x2cf659e87ce9c03) (w 0x17064f688b50b82 0x12f623186210979 0x12f2703c7670bbd 0x2ad225ece010b82)) (q (w 0x173c6f645c18f2e 0x1e5e4af81150646 0x239440581911279 0x1b6c27988f91646) (w 0xeb41608b831b06 0x137421786211106 0x1f3a36dc1b51aca 0x360c0c884f3120e))) (q (q (w 0x220c40483ad1646 0x13746b286db0c42 0x174c56446db897a 0x39ac19483ad127b) (w 0x18844af89651106 0x2e0e3108b829c03 0x128414a81b51c01 0x24a62178d651252)) (q (w 0x1a8c70581a10f9d 0x10bc22587211012 0xeb46f7893c9c03 0x12844af88831cd6) (w 0x24a441886211c02 0x12f625e86db1aca 0x1b6e67a8cb90f81 0x1f02494c4fb0ff5)))) (q (q (q (w 0x14bc0c884f3120e 0x220c3fd83d71646 0x33d626e86210c7a 0x21ba700ce0b0f81) (w 0x352447c83ab06ae 0x13fc28080cb1142 0x241c088869b0d32 0x215c21787fb0342)) (q (w 0x359442a8e011092 0x21444298cf50fbe 0xa7a065c4bd0db6 0x12f606380bf04de) (w 0x32a36dc9ed1169 0x36f46ee40cb8cc2 0x87e10f85b907b6 0x31ea312c625174d))) (q (q (w 0x1ca4065486f885e 0x139431e40cb8cc2 0x198430848a18b72 0xaa267ac58b174f) (w 0x247c441864104a6 0x10bc2318c7b0942 0x1454310881b0c56 0xaa606587291202)) (q (w 0x335c3fe890713fd 0x6844ff490190ce 0x112c39086a30ffa 0x358c13c8def0942) (w 0x335c48084f31c52 0x206c21782a910ce 0x53a065c0cb0c42 0xaa60c78b2d0312)))))))) (q (q (q (q (q (q (q (w 0x220a065c6610195 0x1894322490187ae 0x24f2312c31b0c82 0xc2419246458baa) (w 0x18844af8e3b127b 0x30a62ea8c289a93 0x3b02480c9010c79 0x173c1364ddd91da)) (q (w 0xac40ae83149c03 0x16e411a89b7103e 0x189272cc6430b76 0x396275ec8411c02) (w 0x18844208e010636 0x231c29e85811a8a 0x13ec63d84a113da 0xa5455b87f51022))) (q (q (w 0x32c217887110b6 0x39662e38eb4956f 0x3ad643889ed10b5 0x267c5da88dd1d11) (w 0xcfc37686ef11f2 0xf9a744c42f1caa 0xd7c2728425013e 0x12bc7444edf8b72)) (q (w 0x3ad440884fb18f6 0x234c2178ab7119e 0x216c14a8871111e 0x38345054ab78196) (w 0x1f5c0c885330be6 0xe9c2b6839e9d13 0x2b24283881f0846 0x30c43318bb70baa)))) (q (q (q (w 0x82c226805f06a6 0x1b843718ab31376 0xa5421781b50582 0x3af46a446e1917a) (w 0x207c28384c9176e 0x14f42c0821f1a8a 0x216c21786e1118e 0x2adc45e86630c42)) (q (w 0x2af210fc0cb10e2 0x10bc0888907028e 0x282c29941478c56 0x13740a38e888dc3) (w 0x198c44788d302ca 0x198c5c14147917a 0x282e467842f117a 0xde408b85c512c1))) (q (q (w 0x1a0c4668ded03ce 0x38ec22682570e42 0x137445081470c4a 0x210444788d3085e) (w 0x22f433188110c42 0x1c8457085d4828f 0x132426c844b103e 0x19124b0c6630942)) (q (w 0x25843208e6b1bde 0x233c50588c7028e 0x2adc45e8663043e 0xa544388841085e) (w 0x51e065862110b6 0x111210fcdfd0f69 0xc5406dc0db093a 0x387224ec2b11482))))) (q (q (q (q (w 0xaac42149618a1e 0x282e1558e729087 0xdda4c5c2f51315 0xbd4721437785de) (w 0x2af60ca8e8a956f 0x38ca218c3470861 0xd1471a4ae1886a 0x9ce17b82729707)) (q (w 0x355236fc0810dbd 0x12fc5384c6f98de 0x28c61a18a3094e3 0x3ba21bec34506f9) (w 0x165c6f04d498446 0x30162cb8c049aab 0x39626acc3451ab1 0x10d472a4de18b32))) (q (q (w 0xf4678283d09bfb 0x387a680c3431a01 0x15544c74e1d8862 0x263e1158d488aab) (w 0x33e2261c6630985 0x2f2c6804d498222 0x387e1798b149a03 0x3742719c3290e31)) (q (w 0x32e4aa80cb05e6 0x137431e8b4b0581 0x35c25a5c621036a 0xf6c31e4e359276) (w 0x390e2fc82ec8c7b 0x32c46980ab028d 0x395603983a4828f 0x3966211841d0015)))) (q (q (q (w 0x190c29f8ad31c29 0x22440e9824f03ee 0x28ac6f880e10592 0x39945b782e707a2) (w 0x1f5c1788cbb1d3e 0x118c15588110222 0x51c0658841088e 0x35aa1e8c1090c42)) (q (w 0x1f5a569c65f0652 0x12cc3fa8cbb0c9e 0x13ec0a3842f18f6 0x1f5a327c0cb1022) (w 0x261265dc0cb120e 0x2dcc1648959161a 0x150465d82f116ba 0x51c15580cb1082))) (q (q (w 0x74c5b749858cc6 0x282c5b988770592 0x26144638cbb05e2 0x51c15580cb1082) (w 0xbc459242c98cc6 0x12844ac824f14fa 0xccc4db8def1456 0x198c16484f30cb6)) (q (w 0x10bc408864f117a 0x32c31081471082 0x71453e414787a2 0x2ac0a342c99456) (w 0x172a055c0cb11a6 0x383437040cb8ec6 0xf462868696828f 0x198c2f981471e4e)))))) (q (q (q (q (q (w 0x19c5544147917a 0x17ce78386f28b97 0x2042327c42f19f1 0x2a945ce46e19a92) (w 0x210417882ab1416 0x15fc2e68ccc8ec7 0xa1436a49858a7a 0x28ac6374aa9851e)) (q (w 0xdde0848376961b 0xd32055c1190155 0xac40f64b258712 0x26dc1728b9d8bfa) (w 0x6d46b94c6f83e2 0xce475481329977 0x68408889089ae7 0xb02744c8111ce7))) (q (q (w 0x295a754c1b5133e 0x27b44384eb58d36 0x3af6308885b118e 0xaf2484c9090265) (w 0x3b86153810d1a6e 0x242621b810d1211 0x66a477c8ef0265 0x3b965d482c1037e)) (q (w 0x231a715c99f1c55 0x198442d8ee793da 0x3ba433088709dd3 0x38ac7034ebd9d7a) (w 0x3ba62c28ee69c0f 0x3ba6774858510b5 0x3af4774858510e1 0x284e50987c09d7b)))) (q (q (q (w 0x93c31c803319a1 0x283c3088557124e 0x2c2c2b84ee986c6 0x14f477482950156) (w 0x207a77fcebd0afe 0x351411a8a410876 0x155c12786211c02 0x160451b8363141e)) (q (w 0x2ac45188410a7a 0x249c0198ce09e33 0x14f42c08363141e 0x3af477f8f189e47) (w 0x3c662bf8ee89dff 0x2ac77f885b109a 0x1f2277fcebd0a7a 0x14f477f87d71e32))) (q (q (w 0x264a75ec0ab1d7a 0x4ca77fc0e7087a 0x44428f88df91be 0x1a443694f1989f6) (w 0x3cb601984609e57 0x200a797c36f15a2 0x8041604f318156 0x18243c186830f1a)) (q (w 0x188443f89108403 0x3cce4a48dc690ff 0x1ff279ac679177d 0x1e0c35181390402) (w 0x1fec75e8ed30c12 0x1f02100cebd1da6 0x3af41008f37978e 0x11ac1f98b828403))))) (q (q (q (q (w 0x14f42c08a0e9707 0x267c47c85b09d7b 0x3ce6099869b0d32 0x315279dc5871c09) (w 0x137c40f4c558442 0x17c47444f3d899a 0x3cec5258e898576 0x184c52b4f3f8402)) (q (w 0x295c53d82729e83 0x3cfc37186a11e82 0x3cec45e4f3f8402 0x21c279fc2011e7e) (w 0x3cfe1008f3f1e76 0x184a7a0c2851dc9 0x3d0e76786138cce 0x3a227a2c423074d))) (q (q (w 0x13cc099869b133e 0x316c19486210cb6 0x184e30988711e86 0xacc4a18d391649) (w 0x184a744c5fd0bfe 0x184e1008f3f0cc6 0xcfc09c827d1961 0x1bdc0f882c1035a)) (q (w 0x18243c186a30d06 0x73c5684cb194ca 0x32c43094f3f8a7a 0xd344a146138402) (w 0x198c3cb494386a2 0x2e4c730479789aa 0x2aea5c9c5f90bfe 0x2aee6bb8133021a)))) (q (q (q (w 0x32c635186f71ae5 0x184e30985890401 0x2c7a730c01f0a91 0x1b5415d8ee50086) (w 0xa14359868311f2 0x1e343c18777051e 0xefc2dc87cf0c0e 0x1ee41928de9060a)) (q (w 0x21fc279850d0a0e 0x130c6ef895f0f2e 0x1efc0a287bb0cc6 0x1f2426a87c30fa6) (w 0xbb2021c0ab0c26 0x1efc2c48e89134e 0x1f2426a820103e2 0x10c08480ab0c26))) (q (q (w 0x363c3c587368087 0x130e2c4853d1e7e 0x1a0c3dd84fb0b61 0x18243bb88f90f06) (w 0xcb446247978f9a 0x1f3c3dd81171dca 0x1a0c3cb86210986 0x80402186090f06)) (q (w 0x2ac3e487d3028a 0x1f5a021c6130f86 0x80430980431e76 0x45e073875e8087) (w 0xb02100c0e71121 0x365444644c38f66 0x221c487461389aa 0x1e5e271899308c2))))))) (q (q (q (q (q (q (w 0xd2a3d9ca9d067d 0xda41de8011002a 0xd1c233488786de 0x8a44234347868a) (w 0xa545d68136918b 0x138c6ca8796921f 0x2c7e0ad80148f2f 0x35925d6cbc710a1)) (q (w 0xec42894e898cc2 0x137c76b4513875a 0xc2c1924f43899a 0x3d2621a84689e8f) (w 0x3d2e14a82990f41 0x140a7a6c1950f1a 0x1d0a281c2f5023a 0x427a7c0e301e6))) (q (q (w 0xb021e9c3d307fa 0x1162502c20b140a 0x3d4e2668f518876 0x39cc34d899f1235) (w 0xd4c6124e738342 0x10b42f68b3e9eab 0xd3c07f845e967f 0xef400a800b0022)) (q (w 0x242a7abc5b9110e 0x220a7acc69911f2 0x357c1604f5b8a26 0x338401b8d409abf) (w 0x3d415582f11a06 0x133426f8e569a07 0x135407a888a9ebb 0x3d861a78dd29ebf)))) (q (q (q (w 0x368c4918d891e8d 0x362626a895f0876 0x369448289231279 0x3834297819107fa) (w 0x24f41734da38a1a 0x14dc077813b0286 0x257c7af8b931116 0x1354310890110fe)) (q (w 0x3d1e20e852e9727 0x1e5a7b1c0cd01fd 0x14ba3cbcb2302e6 0xb144454f658846) (w 0x374a7b3c6210c82 0x13546c04f698bee 0x3d5c6d38dd29b03 0xd3a6d3c4d5110e))) (q (q (w 0x22840088f57877a 0x374c77f87f30bee 0x1fce26a88871b4e 0x14dc441839b1ed1) (w 0x19121cdc4d51646 0x21fc0b9893d1cd6 0x3b626d3c4d512be 0x17146f64ed98a1a)) (q (w 0x12de25b85209ed3 0x33da13fc27f0679 0x39dc22d8149087a 0x10b4788839e9ed7) (w 0x3b92788cbe3010a 0x10c42a892106f2 0x244444183dd1e22 0x211c7a585d90c42))))) (q (q (q (q (w 0x1a0c424885310ae 0x96c3bb89d311f2 0x1e0c37b8339067e 0x1e044a4851f081a) (w 0x13cc32d49118c1a 0xcfc14a89110c42 0x1e0c37b83390652 0xcac3fd49118c1a)) (q (w 0x3db620784a712fa 0x212442b87df051e 0x390414a855504b6 0x1e044a4851b0a3e) (w 0x1e0c37b833f0672 0x2a72488c9110c1a 0x1bdc19f891109f6 0x1eca488c60d0f06))) (q (q (w 0x25246e387830dee 0x2444250860d0f02 0x24466e387fa8f67 0x98254ec42d1c8d) (w 0x3d4c384839f0706 0x368473b80851e22 0x147c250840d06c6 0x23e44a489290a36)) (q (w 0x1e343bb87811e96 0x2f1c46c87b30c12 0xe0c1d147b3975a 0x146c7b6851e9c8f) (w 0x24a442b88491c82 0x1e3419c8285051e 0x1e044a487830dee 0x6c0b34f118c12)))) (q (q (q (w 0x59e35686a30272 0x16c225bc413096d 0x24a440b8f6b0212 0x1ddc47c87830d06) (w 0x63c73188470c12 0x3c443ef84e301de 0x1fea2d8cbdd0f42 0x147c2078e0f15c2)) (q (w 0x2ac3158e410a36 0x24a4731c8571092 0x252478885b10f82 0x18243bb878111f2) (w 0x131672484c48b63 0x392622d8a9d1ed5 0x3b1a710c1f51c41 0xdd44904f1180ca))) (q (q (w 0x2f1c2d84f6b8b8e 0x39260c78e488b63 0x3b1c33c843708d5 0x365c73b89269edb) (w 0x16041d34f6f86c6 0x3dce07784609ee3 0x3dd6212841f04c1 0x146a7bbc5fb0ab9)) (q (w 0x1dca7bcc4f5094e 0xe7c04280730832 0x3494216846706e6 0x147c250840d1cee) (w 0x25243bb88f90a36 0x3c3c6d083630f02 0x4ca2d8c60d0b62 0x271418381671d8e)))))) (q (q (q (q (q (w 0x1e34142828f12fa 0x1a8c42b87c1177e 0xd1c25b8f790f06 0x147c207877711f2) (w 0x2f1c30687811292 0x1f020b3c5b11e1e 0x16c43bb88f91cc6 0x18343c0894902ce)) (q (w 0x59e5e38929178e 0x147c28d84a7177d 0x16c617d8b0c894f 0x30344d880890b29) (w 0xa3c4be89a11186 0x9f412d832b081e 0x5140fd878d0672 0x23ac3c186f7025a))) (q (q (w 0x18343bb89d30ef2 0x116c54e814c8b2b 0x3de42ca4a9d8112 0x252428f81671c82) (w 0x5322cac60d0f02 0x1ec2586c461107a 0x1ec641d87f11c92 0x10d423481090339)) (q (w 0x4b40a287b1098a 0x30943f7419d8942 0x25a43f682b5112a 0x116419e83530bb6) (w 0x262c0908b8f0652 0x3bc00b87dd1336 0x10640ce80f301c6 0x1e0c37b81fb081e)))) (q (q (q (w 0x1ddc47c877911d6 0x146c2508e410a3e 0x67630687811292 0xaec152880d12f9) (w 0x1e3419c825b051e 0x1a0c37b812d028a 0x1ff22edc60d0f06 0x176c4cc8a9d01ea)) (q (w 0x6747bc8595081e 0x147c28d8e410942 0x59c0fd80ab0c56 0x1e044a4877711f2) (w 0x163c1d3419d8c1a 0x10342cac3630112 0x6743c089490a3e 0x2cea0cec1670c1a))) (q (q (w 0x3d42d845db8212 0x263a2d8c7fd0ff2 0x26643fe85b10556 0x107c6df45b183f6) (w 0x1f762fd8a368f63 0xa3c4c7ce3912f9 0x1e3425b899b850a 0x1e0c34184f509f2)) (q (w 0x203430687811292 0x3c741194a9d89f6 0xbd45ee8a9d0fb6 0x67427d812d028a) (w 0x13cc0b385b102ce 0x13120cec19d09f6 0x252429085dd079e 0x8ce3bf876b0f02))))) (q (q (q (q (w 0x5147bc899b0f19 0x1e044a487830d06 0xe82262c40f0c1a 0x1e322d8c58f06c6) (w 0x8dc729499b8bb2 0xbb43dd89b70316 0xa944cd896d0aca 0x1f3c29d87710546)) (q (w 0x42402383730b62 0x12242438b3b08ce 0x21c2628e0f086a 0x18ac5ee840f0f32) (w 0x5140b381fb0156 0x10c3e887d30f7e 0x1e0c359819d056a 0x39043bb89d311f2))) (q (q (w 0x252428d851f081a 0x9aa023c60d0f02 0x176c5c7418b8b1e 0x14fc3c58e15085a) (w 0x67431087bf02ce 0xc7c6608a2a84d7 0xb92243c2ab05de 0x9ac0e281f1136e)) (q (w 0x1efc243819f1cda 0xaac0b3884305de 0x67402387c3033a 0x1e32023c19d142e) (w 0x21c2d888091e82 0x18343c186830f3a 0x2f740b38373081a 0x284402381110226)))) (q (q (q (w 0x147c61588f9068e 0x1e0c34187811292 0x2034023860d0eee 0x29940238c2b0222) (w 0x6fc730426b808e 0x3b4c40541bf8272 0x743ba8f0a868f 0x30ac09c84651d8e)) (q (w 0x39bc1d586bd0913 0x1a0c35184f509f2 0x182c3bb89d30f06 0x13e411984b7098b) (w 0x182c3c0894909ea 0x1a0c35184888467 0x182c3bb89d30f06 0x2efc11944898d82))) (q (q (w 0x157a119c48909ea 0x163c1b181c90b76 0x18843fc88091cea 0x13141e483cf184a) (w 0x23ac27d84f30a42 0x18343c089490ef2 0x11c13582330b8a 0x18ac055816703f6)) (q (w 0x2ac31582331336 0x11c135816703f6 0x158c23281328467 0x9ac11985990b36) (w 0x1ddc4e987830d46 0x1ffc3fe80470c1a 0x13ec405826b09f6 0x6760ce804304d6))))))))) (q (q (q (q (q (q (q (q (w 0x2d7c4f382c916dd 0x1a8c099810905de 0x59c0ce860d0f06 0x68c53e4047808e) (w 0x163c507416785ca 0x7400f854a833b 0xd8c59283a28347 0x8ce79f80891b42)) (q (w 0x2f8a135cebd034a 0xfe41c880110fba 0x2242ca8f530746 0x2c1a742c986c6) (w 0x12265778608879f 0x3af413581cd0085 0x152e0798518898b 0x3d7c4808da70a6d))) (q (q (w 0x135431086631116 0x1ace02388510bb7 0x37ac7a686630a6d 0x34946d08f53069e) (w 0x205c73b86b306c6 0x2364023885109aa 0x23342f783ba8d67 0x274c14a82bb066e)) (q (w 0x1e0c3bb86f70d06 0x2f1c35947718c0e 0xe9c027839c8d67 0x10b420f871e8eeb) (w 0x138c7ae845d0332 0x53473b83650212 0x11c7a787431596 0x262a38fc08905ea)))) (q (q (q (w 0x18843c5871f157e 0x1e0c3bb86f711f2 0x11c3e6853f0c0a 0x78c59c471f8d66) (w 0x3f439b4799873e 0x176e2ed871e8f3b 0x191424387971cd5 0x257c43f89b71106)) (q (w 0x176c3df86210cc6 0x176e38f84d50d66 0x6a40d38a5b05d9 0x24841bc8e4c8e3f) (w 0x10dc70c479796c6 0x1f761538aba886f 0x1afc3ee81bf0f2d 0x2d8c490837903d2))) (q (q (w 0x3ca23cbc53b0776 0x3da43cb47dd808e 0x23ac3c186830d46 0x18343bb89d30ef2) (w 0x1acc0fd866310fe 0xca438f85db09aa 0x118c2ed812d0fba 0x32d42d38dde8f2f)) (q (w 0x257c24387fc9017 0xca438f8ed309aa 0x202c3cb8463025a 0x1de447586b30fba) (w 0x1c7e4e285db0c1a 0x20223cbc1931d15 0x1c7e2ed871f1da6 0x118c3e6858f0591))))) (q (q (q (q (w 0x202e359871f008e 0x368c6c4888719c1 0x16ec26a895f0cc6 0xef47b0480d9bbe) (w 0x38c0798011110e 0x198c4068da31b12 0x16ec2dc84d512be 0x30a432d43bd9bbe)) (q (w 0x377c33185b9077a 0x202c38f83290c42 0x181c3c186f70672 0x34942fd819c9017) (w 0x369c706480d839a 0xd8c6ca8f530fe6 0xad426a812d0cc6 0x1fce38f880b0fba))) (q (q (w 0x13540d0880d0ff9 0x18343c186a30fba 0x202c359871f0fe6 0x1c7e3318b928d67) (w 0x176c02383bd116d 0x1acc1a386b30fa2 0xef614b88ba868f 0x203a2edc0471759)) (q (w 0x9f43a182a300fa 0xca43c6898b05ca 0xbd40f885030672 0x1e0c34186f70bb6) (w 0x219c1a380430c0e 0x121c0b34503808e 0xd1c17781f10556 0x140c2ed8047105a)))) (q (q (q (w 0xd1c021871f008f 0x17ec2c48b7482cf 0x11c68181668a07 0x7d41558d728bb7) (w 0x257c7b389e71456 0x198c099810909aa 0x1a8c02386f7068e 0x59c79b860d0f06)) (q (w 0xddc09945db8bb6 0xdde30687830d46 0x1e7c39b82fb1e09 0x338421e850306ca) (w 0x140c5cb46b396f6 0x3d407480fd0e6e 0x59c2ed83770d66 0x15720b3c047068e))) (q (q (w 0x1eca1bbc1d706de 0x10c7918f6f0c72 0x131429e83630aae 0x176e0b383470b02) (w 0xd3c6f583890739 0x33446928f5301d2 0x176c0eb804709aa 0x6942ab84c50b76)) (q (w 0x14f475e83630b02 0x34aa023c34702ce 0x253472e41679bba 0x100c2e94347867e) (w 0x176e0928950898b 0x15e2359c50b08f1 0x15ea38fc3850b12 0x20da32acc750caa)))))) (q (q (q (q (q (w 0x235a139c58704e6 0x165c330858795aa 0xb6c32d479f8b3a 0x186628586190f67) (w 0x38ac3b382950bbd 0x35b23eec5990b2e 0x215c3ee88c30f3e 0x2bec3a9427384e6)) (q (w 0x20d442b47f3870a 0x2e9c46b8b1505ee 0x9cc3f988c30b0a 0x9cc70f886c84e7) (w 0x251442b4273915a 0x9cc46988c31cfa 0x3be23f9c8ad1196 0x232c5f5840d070a))) (q (q (w 0x23ac3b58c4d06a6 0x39f43bc877f10ae 0x234c3f988ad0c16 0x335a139c8cb04e6) (w 0x1fce2fb865b05b6 0x19346b2480b8cca 0x18ba406cc0b1ca2 0x6d4606874d0f22)) (q (w 0x2aaa407c59d0b2e 0x21b474f8e651bb6 0x2e1442b8615101e 0x4942b083711186) (w 0x20de17c8dd111ae 0x181a20ac07f0829 0x358c2c34843932a 0x16742cb877b05b6)))) (q (q (q (w 0x161e17b88570a16 0x18ba45dc0fd16b1 0x232e304877911f6 0x23362ce859711ae) (w 0x15941b981e319dd 0x18243bb89d30ac6 0x22b4551859b0b32 0x2e1442b494d84e6)) (q (w 0x374446b8a63052a 0x2ec24b6c59d0b2e 0x2a9c63281070aa2 0x234a4cacaf116e6) (w 0x230a4a6c94d12da 0x235c5d3858b0fba 0x32ec3a847dd950a 0x6d470a8c0d0546))) (q (q (w 0xbdc42b88c30a7e 0x235a4b6c2f310da 0x162c461896d101e 0x1f7444f84390c22) (w 0xbcc42b886d0f3e 0x38fc0f447dd85ee 0x1241bd87070d82 0x8741d485630aca)) (q (w 0x1ddc4e9859b0b32 0x234c304877f0ed6 0x9cc45685610fba 0x1c1210ec7d3129a) (w 0x37bc26c80110016 0x188441d8e5b0f4a 0x100c199850b176e 0x142c6d48663176e))))) (q (q (q (q (w 0x19b431743a9969a 0x2d341b983a911ae 0x166c2cc859d0b2e 0x232c46943a99172) (w 0x16742cb84750b0e 0x161e21c847888eb 0x11e44058c2b11a5 0x11d628584750212)) (q (w 0xb6c23a885911ad 0x87445c850b0752 0x9cc45687d3129a 0x268473e88d2843b) (w 0xdcc67843a985f2 0x38fc42b85631362 0x1ddc4e9859b0b32 0xea4304877f0ed6))) (q (q (w 0xea61d48dd111a6 0xea4466883711a5 0x8764568273043a 0x1472139c91b0895) (w 0x14721d4c6d5177e 0x169c317447589fa 0x11842a584588b33 0xd1e14a83468a97)) (q (w 0xbb22cdcbf70ddd 0x17b4233459d824a 0x200a336ccb307da 0x280466b47d389f6) (w 0x202e2d485de8fbb 0x57a407c663192d 0x190406a830b02de 0x188c692890082bf)))) (q (q (q (w 0x228c0b7c43b0992 0x178666785e0906f 0x2e6a466c7291201 0xec4441491b8532) (w 0x57c23d48838c46 0x14cc311843f1b3e 0x2f743d5815f8992 0x2ac264852f0852)) (q (w 0x25b66988c24929b 0x188c466815f1161 0x13244a680ab0a5e 0x20dc5ee87a882bf) (w 0x5bc31189010e52 0x57c264852f0852 0x17c4153817e82bf 0x5fe795809482df))) (q (q (w 0x219241bc05b05d9 0x1c3a466c8630156 0x11e24a6c0470156 0x14247a3499b86fe) (w 0x15ae2b5853e9343 0x266a4d8cb9f1cb9 0x32241a7499b8a12 0xdfc4cd8c9f1cb6)) (q (w 0x1a5a500c509083a 0x2ac6ec46978a12 0x17ec2be4a0f98a6 0x17ec23c457d88f2) (w 0x296e282815e9423 0x1a8c09c801f08a1 0x2a7639d89370e8a 0x2aee2e6838b0ae9))))))) (q (q (q (q (q (q (w 0x2b5609481270695 0x2bbe61c8bff0d9d 0x306242cc50b10b1 0x33240998139007a) (w 0x2bee310864295e3 0x118422e849109d9 0x2c962ff8d668923 0x112c01e801f0861)) (q (w 0x1146099813908a2 0xfc020c0410acd 0x5a01fcc2f026e 0x12c425c870f188e) (w 0x34c454545678942 0x1e0a4a0c9410f1e 0x69c0d4860d1962 0x2d6617c8cd69673))) (q (q (w 0x103420c80c10f51 0x2cac0fc816704ea 0x226c2d48585113a 0x282c018802b109a) (w 0x474172870f041a 0x19845b789b7114a 0x2bac5ac8899104a 0x6b40fe8aa51926)) (q (w 0xc615582f9059a 0x12e45bf858b1135 0x213433088a5052a 0x2054174832903de) (w 0x25a407688190202 0xbe46498aeb0062 0x2d6444c82ab056a 0x40641a88a48063)))) (q (q (q (w 0x3552106c57f0ab5 0x226a13ac61f0c3a 0x3744452883506e2 0x2134018886305f2) (w 0x33409540318602 0x17ac2cc855e9657 0x166616082bb035a 0x22625bac25b12f9)) (q (w 0xb025bdc0ab008e 0x169c69285fb1b6e 0xd8c318862f0942 0x2f407781989727) (w 0x16455b8dcd029a 0x8cc2ca83a31e3e 0x22417a858f06c6 0x69c0d585788467))) (q (q (w 0x2e6e4148385156f 0x2e7e288850f1dad 0x2eb643280471199 0x6940d482251d45) (w 0xbe45944bb18462 0x2ec40558818981b 0x3c0d482ff059a 0x2ec66068829034a)) (q (w 0x270a606c6610c89 0x1c2c41a88170b22 0xbe46a6884506e2 0x3c4208bb10ebe) (w 0x270e3df80130012 0x36a2594c2f51651 0x2cbc3854bb18a16 0x118425086349833))))) (q (q (q (q (w 0x17ac5c98c189853 0x4c07a875f0576 0x350260cc00f0012 0x2cc431a4c2f85e2) (w 0x1e1c38585a919c6 0x1a0c47588fb1832 0x181c38787830ef2 0x253442281a50232)) (q (w 0x1efc00780090026 0x150c61447879386 0x16e42ae4b3186a6 0x2ca470187089833) (w 0x1c4c0d481a70b3a 0x6a600780130012 0x20e22cec4db1a8d 0x6a241cc4050816))) (q (q (w 0x6a63df89c30f0e 0x112a3c3c4d31641 0x69457947bf9996 0x8942ac85c30356) (w 0x158a0d5c1ab034a 0xd624e1c565195e 0x2ce40d447018e02 0x3c00980091122)) (q (w 0x6ae2c581aa95e7 0x85c04780870541 0x19244158816811f 0x20ae50d8af28543) (w 0x23a590c2951885 0x8ac0d381a5044a 0x2e6a047c59105ee 0x205a594c5850086)))) (q (q (q (w 0x20845d2808f811e 0x6ac38588451076 0x3c004801315e6 0x85404387729043) (w 0x24009827d0532 0x16440d381a5001e 0x6965798295102e 0x2bcc2c2882b1651)) (q (w 0x1a740d0482b825a 0x27b4384483b8de2 0x20ec1508b850ebe 0x1984394870b1002) (w 0x2bcc00780090026 0x6960d2833d1042 0x20ac0d283291819 0x6a4579822b1042))) (q (q (w 0x8ae26b8460834b 0x3fa150c50b1431 0x1994416480189ae 0x20b2410cd65034a) (w 0x20ae0d282f319ae 0x23a41dc2f719ad 0x2114415875f106a 0x23e00780090026)) (q (w 0x23e04781ab1061 0xc920d5c1b31d4d 0x1cb411882251696 0x69441686671042) (w 0x24007875f011e 0x23c1128c9b0026 0x3c00480130e16 0x89417b8816844b)))))) (q (q (q (q (q (w 0x23c0d2882d19a6 0x69441686670e52 0x23c3338c93011e 0x2242047c1a5105a) (w 0x3c0d4808f1672 0x2502004c0090026 0x332c5b2400f8b52 0x12a4318408f897e)) (q (w 0xd3c1a686b2834b 0x49423e41a98012 0x896004834f069a 0xc9664982ab1919) (w 0x2242410c2ab1c29 0x11e419284f3194e 0xd4441087110ace 0x395c1a7834d0696))) (q (q (w 0xee41d783b30352 0x287c47043258012 0x1c3c004834f0696 0x4240928737150a) (w 0xd3423c847d09e6 0xecc0d48e57069e 0x1d7c00483b9075e 0x30ac44841a9864a)) (q (w 0x42430082d71ba2 0x1884004834f06a2 0xd3423e81a90e22 0x89439b8009069e) (w 0xa2c0318ec88353 0x292410382a7054a 0x270a103c1b51cba 0x2e4a112ca8d0df2)))) (q (q (q (w 0x38aa145c70f15c6 0x23ec145870b0b52 0x4643c187790d06 0xecc0d48c530c0e) (w 0xa2e00483b9075e 0x1dca192c58b144d 0x20d438545678852 0xd445078711064a)) (q (w 0xebc1d981a90696 0x26c2415c0090772 0x1b9453b862d0bce 0xc9438585a9036a) (w 0x12841d783510c56 0x241a5834f08b2 0x18dc65c462d9056 0x249a372c3510546))) (q (q (w 0x1b941a38c330b16 0x18b438884e301fe 0xd44415845d08b2 0x7ec15a834f0696) (w 0x241dc83af0766 0x25341458710868f 0x6a462983471122 0x241dc83af0766)) (q (w 0xd3c1a584588517 0xfc0868686868f 0x18b629d8bcd0266 0xa44372c4f912f9) (w 0x179428f84a5050e 0xa1e20c8f25076e 0x97c25a84a50dc9 0x17742f28ca90a3e))))) (q (q (q (q (w 0x14ec0df862c84bf 0xd2c20688e90e5a 0x23ac3c186a3069a 0x1dcc043877713a6) (w 0x1de447d8ecb050e 0x1e044a4877f0ed6 0x253438885a90c16 0x1c141a081a918a6)) (q (w 0x241d783b30772 0x97a0dfc28b0e12 0x1c140df85e50b6a 0x1e044a488eb0682) (w 0x23ec765877f0ed6 0x1c442d4860b0ef2 0xecc0d48c53129a 0x6fe00483b9075e))) (q (q (w 0x97e53481bb13c5 0x6ec30e84c11bc1 0x3b2c59786350bba 0x23ac47d876b1a56) (w 0x181c2d487790efe 0xa460048346850f 0xebc1d981bf1cad 0x10aa0dfc0090772)) (q (w 0xd1e1ce83a3010e 0x1cdc2c781bf0e15 0x22444a684ed01de 0xd341a583470b22) (w 0xecc1dc81a918a6 0xa2c3848009075e 0xa1c44841bf8522 0x10342c785910e16)))) (q (q (q (w 0x3fc044839f0746 0x374c26b8711002e 0xd2c1a0845d037e 0x1c2415a834f069a) (w 0x5e00482910516 0x20020dfc58f144d 0xe8c1a3845d0112 0xa4400b872d0b12)) (q (w 0xecc1a7834d0696 0x1c2415a8009075e 0x46462940178516 0xebc1d983b90352) (w 0x5e00b870f0012 0x21c39b89390ee5 0x16441d1805f0112 0xa2c3848017103e))) (q (q (w 0xecc1dc834d0696 0x1c3a00bc009075e 0xd1c29584590042 0xd2c38282fd073a) (w 0x6a4629834f069a 0xebc1d983b90b22 0xa1e00b875f0012 0x1de45fb81bf1865)) (q (w 0x1c3c22c84a10c0a 0x22444a687110006 0xd3c1a58351050e 0xecc1dc81a918a6) (w 0xe00b8009075e 0x17c0338567073d 0x1cdc07d84ed179a 0xd2c1dc8b4508ba)))))))) (q (q (q (q (q (q (w 0x1c241a783af069a 0x5c3af81190e1e 0x6a4629862b0006 0x241dc83af0766) (w 0x103c27a8f20837f 0xd3c0df8d24850f 0x6a462981190e1e 0x241d783b30772)) (q (w 0x29dc30d8e80837f 0x1de447d81bf0e16 0x241a783510c16 0x4aa0dfc0170ebe) (w 0x1dcc206839f010a 0x192c0ac8ec105ce 0x395c38481a90c2a 0x1804001834b19ae))) (q (q (w 0x5c3af82f30556 0xd3c1d783b30772 0x1dac1a88009069a 0x180430d8a770f22) (w 0xc9438585a90556 0xd2c1a881bf103e 0xebc1d983b9069e 0x18ac00b875f0012)) (q (w 0x5c6ff875e8007 0x116438784b11cae 0xecc1dc834f0696 0xc2508009075e) (w 0x46422c870e8257 0xc250812b1122 0x6a4629834f0696 0x241d783b30772)))) (q (q (q (w 0xaac31b8c928007 0x2534507881f08b2 0xd2c1a880030e22 0xee40d48c53069e) (w 0x1d7c00483af0766 0x90c5a74003802e 0x4ae2f58b34802f 0x11aa0dfc5051ae9)) (q (w 0x198c0af428b8bd2 0xbf660f8a268523 0x3cc22e4341873a 0x3840788712868f) (w 0xede090879a86a3 0xee608e81210e25 0x96629d83bb04b1 0x541ddc00b0005))) (q (q (w 0x141c2b3c4231bd6 0x19942998e0d0a6e 0x166e2cd89f88b6b 0x18b631a8a0313f1) (w 0x18de2c283811915 0x192e4cf88fb1e29 0x2232372c1b51dc1 0x12d429047059b02)) (q (w 0xdc2a981de8e17 0x1cb61b181de8e27 0x1cb239bc6ef13f1 0x1182396c4591a72) (w 0x1c4e389858b1572 0x14623b9c0371e59 0x1cb4389879b86c6 0x354a0efc77303be))))) (q (q (q (q (w 0x17ac59747138f36 0x1a0c3c882b90e5b 0x16a469587510e9a 0x16a43ca86348573) (w 0xdc019845c8f37 0x370423f40338872 0x123c20088869003 0x20ae21c8ca108fa)) (q (w 0x20c62ba840708f1 0x101e201840708fd 0x23a627084cf0015 0x1e32493c4f31ba9) (w 0x10f46474941847a 0x1b9c0d0832e929b 0x14143d2432f8d2a 0x83629e820c8a0b))) (q (q (w 0x1a0c34ac8fb0b31 0xd1a373c7830ef2 0x133c22d434786ca 0x8ae077822a9407) (w 0x116a50fc2f90295 0x1cea524c43d01d2 0xe422d1c7450b46 0x29a6002807f1ee2)) (q (w 0x29de46489ed10b9 0x54422d802d1721 0x64426b822b19fe 0x8ae3328d64805b) (w 0x2ae62d484a10c59 0x162c1cb88690a5e 0x17dc31086b310e6 0x20ec423850b0cca)))) (q (q (q (w 0xb6c20385d29077 0x20ec32d86570666 0x142c3328cd70456 0x3b0c13f483b9ae2) (w 0x30dc61c8be50d9e 0x1cec37b86a311f6 0x13cc63587fd0e8a 0x9fe258886d10be)) (q (w 0x32a2327c1110c9d 0x11f2571c4b111ce 0xed42764af3823e 0x162c6dd4b29875a) (w 0x2ce604387a2966b 0x2d2e628837f0015 0x123c1fd83d51dad 0x2d961b48d6e969f))) (q (q (w 0x5ee1d884db02f5 0x18b25c8c0eb0291 0x3d2c19f4b93897e 0x107c5878a449737) (w 0x33d44394a4580fe 0x18042b5847c961f 0x184431082d305b6 0x10e443986610c2a)) (q (w 0x361c76b456b961e 0x15ac6b185d50a1e 0x247a2b5c8730cc2 0x21cc3308603172a) (w 0x5cc1cd8472961f 0x16142e982771cd6 0x2c3c31086411ac6 0x3d0c5d38ac91116)))))) (q (q (q (q (q (w 0xe6e43986610baa 0x3522445c87f136d 0x10c29f8e15085a 0x21cc4ff82f905a6) (w 0x128426a88670ffa 0x37441cd856b10ca 0x206c1cd888b10e6 0x198439488730cc2)) (q (w 0x20ec466439b90e6 0x21ca2b5c8730736 0x101c6c1488b92aa 0x18545d382db0b0a) (w 0x233433086211c52 0x146a587c8730736 0xca458784f3132e 0x219c4458847052a))) (q (q (w 0x18846f784a10ad6 0xccc43986611036 0x2e9c2c286448ad7 0x21cc2b5888b8cc2) (w 0xa542f989f8932f 0x247c2d38955108e 0x41c4cb8e6b09ca 0x358c5648b9f0b8a)) (q (w 0x19841cd88cd0ad6 0x211a1cdc8730c06 0x3074112456b970a 0x1407f42259c12) (w 0x4a4093875e8be7 0x2556644875e923f 0x21ba4cbc38f1a51 0x208c61e486f8962)))) (q (q (q (w 0x33cc23c41b7836e 0x208e32d85f70c22 0x34423d84990c01 0x35c3004499819a) (w 0x1174249882b01af 0x14f421c849908b6 0x2c3e46f85209057 0x302a415c0071055)) (q (w 0x265c3af8d39091e 0x20ae21c881b1056 0x11641f085810aad 0x10e44158ed7110e) (w 0x1604418482b8a7a 0x14f421c882b0716 0x20ae5cf847a8717 0x217c343810f1855))) (q (q (w 0x1a8c5e882950532 0x643e1860d0f06 0x18343c186a30272 0x32aa418c7c30ffa) (w 0x265e43388878942 0x265c1fe8b4f1b51 0x2e5477b8996972b 0x10747188ed6932f)) (q (w 0x131c3df8862972b 0x221c433841d1dae 0x12843028779126e 0x1efe4cb887307aa) (w 0x3b5a443c90511ed 0x309c3d14997883a 0x1284394842910d2 0x124c32d83290736))))) (q (q (q (q (w 0x1efc438852b169e 0x219c1ea899710ce 0xff41fc88868927 0x221e46e897c8a57) (w 0x1bdc5c289f9108d 0x103425085210e8a 0x124e3df88710926 0xc92154c0850551)) (q (w 0x1efe6a983630bf6 0xed41fc858709cd 0xbdc42344e787aa 0x265e438833d052a) (w 0x27fc7028be5108d 0x217c35189971d86 0x2fc24cbc87110da 0x21c41cd89970e8a))) (q (q (w 0x1bd44a48bf0932f 0x21c41cd8c0f132e 0x2d3e7b987e0932f 0x21a43d185a91235) (w 0x124c2068d250852 0x21b422887c29237 0x1de449b87830d46 0x11fc02f8a6c97ef)) (q (w 0x2eb475287c3074a 0x3036315839b10e2 0x38b42f685170895 0x1802112ce09044a) (w 0x3b5c21f896105c2 0x16042bc85cd146e 0x2eb41c28e4b0a7a 0x1884315839b10e2)))) (w 0xa2f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,9798992004),(4,163),(5,119860593524869),(7,68727597736004),(8,119860593524871),(10,119860593524883),(11,1031448572636569773),(16,92915846799445),(19,515044718053547161499015979150),(22,68009936495049693761577108),(24,136903425990740),(25,118211795525765),(31,108209191496116882018344967),(32,13208332681416278089735),(33,1139537711398584407),(35,139102516093015),(40,828756900778885270),(41,13825794191),(60,8560068465856640852101),(71,68727597604893),(85,16979255381),(86,756688860172288040),(97,101166210342935),(101,33551602663459632861003820),(103,7342691439533838475398),(107,1126024165750661267),(109,117661972979867),(128,9298113831801591341097),(129,954862087519273109),(130,954862087519248519),(131,139104932700348),(138,1139534412461129885),(139,64381941429492603098791988),(140,8120885333),(141,25994340227052891329839108),(149,68727597662259),(152,3394583760612538630152),(154,1771072098453726347272),(162,548888),(163,1139547055904981088),(172,202317388062737),(173,9224371956933029240979),(175,1153060607929073883),(179,3984960646213588557860),(183,126034206426482089140838406),(188,66800826099900788803485832),(189,68009641239055373968752773),(191,262466260059102798556430442500),(195,1153058958460182727),(196,810732055700734004),(197,9335083926778918805640),(205,762603103169222970812621963268),(206,1031448573777354916),(207,125906699329705),(208,153937466613785),(209,1603340847749865477),(210,1711436586065551445),(212,118207298977924),(213,2150190453584401461496005454520357),(219,32644723813277031559536645),(223,1013430327111729287),(224,10773132750418941878276),(225,129757741392005),(232,828761848849604741),(236,810742502202318980),(237,1026919682631073957),(238,1026915284316102788),(239,9187469457735447543973),(240,1026919682631049348),(244,1324083581899038726),(246,70126220951326327857029282),(252,1035923583082487942),(254,828760198239912071),(256,74961259836229473207877752),(257,9187550532977523703905),(259,6247715050468232195055771353137177),(262,1121523316177797284),(270,876630),(271,9150233644883486949438),(272,1806001728584532012),(274,18481982306021637500491606596923100421688557660597059991486530),(276,8120680489),(277,16711999713),(279,1612356293946564646),(281,69219268278169971719422105),(282,102266259734690),(294,71335072983970160288530573),(300,1612464595372122159),(302,10551960975468025602070),(303,14020912673430744506413),(304,981897982156013608),(305,108209708004950944006864902),(306,1648378493358686247),(308,124825649438156246720233486),(309,8560329707623531487385),(310,1071984270167023791),(313,1531393204271358005),(314,4612240021110173220910),(319,552175663795285175241848201241),(321,1657381293090275375),(323,17614238573116594117520286645661917188),(324,1333121018059104264),(325,1540298698364862486),(326,169328347521029),(328,139103322226907),(333,837766848812695697),(336,123709488275606),(340,6789212553379973308468),(347,3394439627833014984716),(348,563006585048571940),(356,626467786062473783474191147161),(362,136904701436071),(382,9298203974172413665476),(384,16711491737),(391,153934379556881),(392,950360688592978068),(397,1139514621251829917),(402,9298280535366078922948),(407,693278461744049969107550175257),(410,14611262516536061296671),(416,9298203974172413575364),(419,117112082473093),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,7896021699202881994838),(428,1459212463857246212),(429,30225949706237499448532996),(440,16711983257),(443,8707894651364685815941),(445,1468220762757849094),(446,32040297760945562395926534),(453,8523427204580276338740),(454,999917328669024391),(456,1035945575865442438),(461,136901278269492),(468,58488181990143066257563435993804423212),(469,15053020595190753755202),(471,923326993851793540),(473,932334193106534532),(475,99517144965255),(476,963854443031330902),(477,981897982155833478),(478,1333088032106160145),(487,65894242622850079749456006),(488,140752589545632),(489,1076480171736342663),(506,202317387915335),(515,131406069620886),(522,959367885968556165),(536,32039670540121858879045636),(537,414377899525873686),(539,1540282755445891091),(546,981902380739747986),(552,841883855432555732500256227353),(569,8265145763751085457574),(570,12986944727638283509791),(579,1139514621721649314),(580,8120606756),(581,186923352809557),(582,124826092304153396034289690),(584,76170591736445543856177300),(585,121510062096436),(587,1004420378876600466),(588,8338914727846705537171),(589,89467521215953768823463944),(590,75566202618122521378521275),(595,123323420585954960468361245),(597,13208359705767049830470),(603,193520556679197),(606,62870489056614781230874760),(609,175942530408493),(610,131407076188334),(627,76170591776987287626850511),(629,1135030266232471708),(632,3088737),(641,127007754363015),(642,123709756727446),(649,123160269340877),(651,1139537714687148084),(652,70126147096801536703266948),(658,6789163011584847675525),(661,1153043564827648207),(671,15436906723),(677,574473397349116151990498689177),(682,1153060607123431581),(691,123709689569486),(692,495455339148984400),(693,136901277679656),(695,70427862038360933298143385),(696,3221430294),(697,118211795779732),(702,8781690632659889864870),(707,122060220833990),(714,1031441426616230041),(716,114859317102700197466578997),(717,68726255484969),(718,1013431975707672733),(719,1387213151184011317),(720,21475344401),(721,1589824000480419869),(722,17614319690372888063741565640026431525),(728,8449568166842102784136),(729,14021128846212858519629),(730,136904298954912),(731,307042076661112988414421516332),(736,454900949316927529),(737,138554371571884),(741,2287612460463764455441),(745,131407076245678),(746,140754468593854),(747,9335097462319832539309),(749,127008023134361),(752,1445715960773869616),(761,6641530511650192507015),(777,1153060607929000084),(780,77380476948896987622334615),(786,77380587539282836839481501),(790,68726725247017),(793,114852565035852490252918852),(795,75264155693709997171663052),(798,9445872513899808006341),(802,1153060608264356014),(804,8412530502476195242009),(805,1878069770264682532),(807,3579082729299831414809),(810,70126220901793330300764310),(821,8744801638765108428936),(822,108211478892374324280942662),(823,1769950938648330244),(824,1134975281656963095),(825,1261146442451050521),(826,1751958533056086060),(827,1823994134176776196),(828,1842008532686258180),(829,7748447747163028619411),(830,229256563753013),(831,68725651447861),(832,563009332754137117),(833,3547445),(834,130856782880831),(835,19948751844240868136501252),(837,3252489),(838,3350793),(839,6678405983748827086872),(840,3318029),(841,3547409),(842,126041880934135517332611125),(843,1153045214095073440),(846,3449113),(848,3514649),(849,3547417),(850,1535786853339668521),(851,3416349),(852,3394583760615424368652),(853,3514653),(854,3547421),(855,3383583),(856,202317522370607),(857,123709488251078),(859,5030347102987121300250046021148697),(862,3252519),(864,3350823),(866,2892073),(867,1771072099553237975048),(868,3547433),(869,14352044320389790793794),(870,14499618272979467206722),(871,1783483730447679532),(872,15089616805076205092868),(873,1819512527466643500),(874,1842030525603495980),(875,14942340130748496445506),(876,3252549),(877,1026943866785669161),(878,194072191664181),(879,1135033011521355909),(880,74957828471584446353129497),(882,3726634145196720463891),(883,13909889992597787615285),(885,1261055727171215367),(891,3547457),(892,3252551),(893,262470492037476332793191866412),(894,3318085),(895,125908511531156),(896,1837514832556367876),(898,9445872513349314060436),(900,756685010740740136),(901,1585335794821365837),(902,1585320401457291293),(903,954843394345042004),(904,1134987379439861884),(905,70126147105799939059515524),(908,22884630576),(909,9297861642867715055701),(910,1076464776895651990),(911,1040455773166313638),(913,62870046267194771252543621),(915,29058572324),(916,17181909221),(918,208915598712883),(919,3689691126247949647876),(920,756671263690522649),(921,21475344431),(922,1603336999258398788),(923,3407913),(926,2150190453584585897409895756611588),(928,53332622934064),(929,1008886589873487968),(932,15385071001765033975876),(933,3449189),(934,3481957),(937,16711983288),(939,4058770141607283261478),(940,544996034964398118),(941,175925014814737),(942,7342632901535245418628),(943,810728206269186100),(945,9150616484390676627576),(948,3022969),(949,3481969),(950,828750302635278469),(952,36573917216993208019787782),(953,120960574595205),(954,127557309071495),(957,123709488251030),(958,1279072877815259165),(962,851279296895164548),(963,1153045213960839328),(965,137454121820307),(966,991280),(971,1013431976714281105),(972,108206535583841319622860898),(973,237502901035100),(974,64381978300462753186365464),(975,141303955152937),(978,122060489285782),(979,16711983273),(984,1044962121035686024),(985,1153058958460002455),(990,1044961021927252132),(991,9298280535365206507668),(994,16913375373),(995,762603103169222970812622249990),(1001,954816453692547156),(1002,20670996533),(1006,1121520016501145624),(1010,68915560935102387431063700),(1017,9445854485756463702167),(1024,7933032305682778603656),(1029,1657393389731881008),(1030,136904701567189),(1031,1139537164663242958),(1034,136901949825159),(1036,815235655193903188),(1038,193528073035870),(1039,1117012568181407864),(1040,139103389237429),(1041,77380440010367345700094126),(1043,1071984270167023831),(1045,7933045819779121856564),(1047,140754199945369),(1048,6641512486804442742833),(1049,815244451555491988),(1050,68726255165481),(1051,896320791397974151),(1052,8191322756459130962063),(1053,1121520016703258676),(1054,887298197302730884),(1055,99517144924293),(1057,3121273),(1061,176480005619765),(1068,139103322169534),(1072,562996686222655517),(1079,563003286044205141),(1083,1116976830361927800),(1085,123710025072775),(1087,140754468700333),(1089,1153060608130384091),(1090,828755250907390102),(1091,3813571725788089097428966604677465285943738412),(1092,9298285049411872227550),(1093,139104932577454),(1094,9445872501804441968788),(1096,1116972980930379896),(1098,8523422683936004055175),(1104,9445872513899338244253),(1111,756652568838610967),(1117,8449568153646822473861),(1122,810740300024102964),(1125,68727665008748),(1126,1139528367697461300),(1130,8523224517304854429828),(1132,756688308402839592),(1134,12618036870511105556559),(1135,23689633814),(1136,436900847075663894),(1137,104465954152598),(1138,1540282755446382614),(1139,14021056788617746849869),(1140,995412629462950021),(1141,3416421),(1142,3023205),(1143,423386198426460182),(1144,3468379737509561810952),(1145,3579060201952221798408),(1146,12618009843414641926169),(1147,118211594543302),(1148,3383639),(1149,3416445),(1150,563009333559525456),(1151,4612235516962065334364),(1152,9445872513899271258321),(1153,1071984270166614182),(1154,140753462083795),(1155,423386199433142297),(1156,51682885181459),(1157,1540282755446104086),(1158,1040435979876712617),(1159,22541666271240),(1160,12987264485961411256360),(1161,186923151450197),(1162,123709488226454),(1163,117112082702469),(1164,138003004956805),(1165,557137400726889464952727216180),(1166,139104932954332),(1167,968372886065676340),(1168,1612349146651205702),(1169,990909030104211609),(1170,17181909161),(1171,122610378547297),(1172,756658070088245288),(1173,139104932823228),(1174,3579091739247999860758),(1175,833250051756556328),(1176,619027450555899340452879679642),(1177,3121461),(1178,2941271),(1179,3416405),(1180,1677860872),(1181,1049422284114919448),(1182,860291444757594268),(1183,1062975421309026473),(1184,8121065517),(1185,70126220694607953212260484),(1186,127008962699433),(1187,1044962122311327910),(1188,3514721),(1189,2892097),(1190,117111143178387),(1191,1873550777609060432),(1192,127008023134358),(1193,3449173),(1194,70125372274994847371280436),(1195,120960574963917),(1196,140754468831420),(1197,122060220317831),(1198,123709487759495),(1199,139103322210492),(1200,120410953269398),(1201,21542379556),(1202,34088417624100),(1203,621503028255454755554388623508),(1204,689132662241525788),(1205,120960574922900),(1206,544994935452770372),(1207,990910129817165981),(1208,11732412986796280234014),(1209,6198795141428650868776),(1210,1585389670891225168),(1211,12581490159535329566772),(1212,959375034605666356),(1213,2891897),(1214,262470492037476332793191841836),(1215,1531292599292977237),(1216,959370087072440467),(1217,968383332164452484),(1218,136904701681871),(1219,3088693),(1220,120960709206164),(1221,104464947290247),(1222,1130504673687732372),(1223,6247244628416751966908546252390444),(1224,21476401200),(1225,1139527817807241364),(1226,9445872513346562334882),(1227,38551364569233921369646901028528226335),(1228,101715093651496),(1229,123709488251087),(1230,8560316187477793636484),(1231,3416373),(1232,1153045214430683343),(1233,29140413784086),(1234,22884556836),(1235,1564793),(1236,101167016362105),(1237,1116976830026424440),(1238,990909029164490899),(1239,117111746961555),(1240,32644723813279780942716964),(1241,1071984270166769833),(1242,1139511872942481556),(1243,12819202210),(1244,3557105700),(1245,3514709),(1246,139104932921528),(1247,9297843613625530097688),(1248,262463237929012188374643032068),(1249,108210888628097960200814670),(1250,991294),(1251,8120606770),(1252,8120680496),(1253,175934209933462),(1254,105016045478050),(1255,66526292648004),(1256,1031448024155627655),(1257,3383655),(1258,116010826121366),(1259,9335052421375286984858),(1260,186922681532467),(1261,139103322153148),(1262,828760199515095190),(1263,1044961022799421573),(1264,2793593),(1265,169333045501988),(1266,1279091020159754252),(1267,12349366422),(1268,4612235510911798231069),(1269,169882936098908),(1270,6778429481),(1271,208915598712924),(1272,1017935026519163058),(1273,117111746961556),(1274,16712007833),(1275,720660063086346385),(1276,2621481),(1277,2621617),(1278,130856783601854),(1279,136901613223960),(1280,1044958823038181538),(1281,986405430476644500),(1282,238717171281461256),(1283,562996686222671901),(1284,2621457),(1285,125906229338245),(1286,959367887847751827),(1287,9335034403677772824780),(1288,124809469681862),(1289,1026913084218187800),(1290,3579091739247999762454),(1291,684600476050317336),(1292,122060220833942),(1293,16712007861),(1294,69521167678161807784345734),(1295,1121484278414360724),(1296,9150598491985956544632),(1297,25502392427),(1298,1031425481885720733),(1299,9298203974172413624516),(1300,76171071437359852419358856),(1301,1139514621721690274),(1302,3449129),(1303,76170886956420413016080517),(1304,32040223973969267557703684),(1305,14021128846213328445476),(1306,101167217803412),(1307,1139538264443338957),(1308,125355601207437),(1309,13134545706772720951337),(1310,124259512500402),(1311,2809904),(1312,137454121795771),(1313,563017030140936284),(1314,7637834838364650610821),(1315,1878047777414750213),(1316,120960574726291),(1317,1116958684795887703),(1318,1013411083308695604),(1319,3579091739247999860806),(1320,1139534965237235890),(1321,1531277205324840989),(1322,7859069664260307075112),(1323,1261144243159359513),(1324,4161183794),(1325,1153060607929049303),(1326,21475344425),(1327,138000387637410),(1328,68727664902206),(1329,68727664902192),(1330,810714459219066905),(1331,1585328099045417054),(1332,567041223198826934165619024005),(1333,828760199112368275),(1334,153941761531912),(1335,193520556818449),(1336,68725181407261),(1337,1711554783766872149),(1338,1787965337157812228),(1339,1135032461698236469),(1340,1603350193733673028),(1341,18791718937),(1342,103366442524836),(1343,136901345706132),(1344,1612349146651058246),(1345,6641584539998488272936),(1346,68725986992181),(1347,1878069769794920477),(1348,1711436585126035539),(1349,14021128846213328445508),(1350,14610298737421724516418),(1351,851279847053607069),(1352,176480005750876),(1353,208915598639187),(1354,5760466798533574741494133942362129),(1355,59380138213393),(1356,18791604249),(1357,20736843784),(1358,1589821251701121029),(1359,12545173125541533229092),(1360,1878047778421514276),(1361,10134429721),(1362,828761849185280148),(1363,136901815607460),(1364,224857241894961),(1365,136901949825174),(1366,9298203974172413362340),(1367,102767254987942251570307154),(1368,486442092244607024),(1369,3481897),(1370,3407920),(1371,127558852591779),(1372,121504424304681),(1373,1044962122311327951),(1374,1013431976714248337),(1375,2621631),(1376,34088081891350),(1377,12987949040801688551486),(1378,1531292598621872157),(1379,1026906480504545308),(1380,140754468847806),(1381,828755250907390100),(1382,153940822007830),(1383,27984830514),(1384,8560320698775009263749),(1385,11807042237937737867281),(1386,968382232652865668),(1387,3579091736498750930966),(1388,1062975419496824969),(1389,3506217),(1390,2891817),(1391,53332622934057),(1392,1540281106178498585),(1393,114860497212376374477234253),(1394,235303877705781),(1395,53332488618032),(1396,21475172369),(1397,136904768397465),(1398,76169374120719644240347284),(1399,119697677108564914904727598),(1400,841883855432596268745663037465),(1401,968389381894381715),(1402,1531292598487629853),(1403,8523427187534893187208),(1404,2150128559605231334346751075393563),(1405,139104060407996),(1406,117657945956485),(1407,70126220789195641760039074),(1408,3121509),(1409,123709756727494),(1410,118210788761747),(1411,14430027923),(1412,1117010915222388856),(1413,954810955395702807),(1414,544757999374593286346489528452),(1415,436899746758729750),(1416,5192920848324896149781944565596316),(1417,1031445275242807444),(1418,16711999672),(1419,69521167673649961417113753),(1420,69521019982594984262156422),(1421,810695765172363287),(1422,6789217068524942598277),(1423,75566055071188231870718099),(1424,22542404493320),(1425,1153060607928934560),(1426,117111747141780),(1427,1044962122310688903),(1428,1135030266232430748),(1429,963853893275656326),(1430,828750302903738501),(1431,208915598884965),(1432,114855811842966642972205093),(1433,1040435979876712623),(1434,1121522215592526022),(1435,1013422629388877957),(1436,810740850853576720),(1437,544987237797478422),(1438,8412399899737007513685),(1439,107602515472442520020607012),(1440,846777897163235461),(1441,8301863581822666064020),(1442,959382182505652377),(1443,1022420481855627428),(1444,968391031027835033),(1445,981902929958592674),(1446,123709488152726),(1447,66498779274584498157027356),(1448,1040432680938946695),(1449,1711436586065502237),(1450,1135011021691650204),(1451,1711436585125978141),(1452,16711950489),(1453,131403989008559),(1454,1153060605177249967),(1455,101167217893526),(1456,76473819184912146277613718),(1457,1612349146651205670),(1458,1031448024021835924),(1459,10330987377042521268232),(1460,1044962121102721159),(1461,137453852549183),(1462,29058646064),(1463,828761848782536854),(1464,1612345298226036774),(1465,9445872480361213501602),(1466,2150158270771006118244577152737324),(1467,954848893111279751),(1468,1153060607123661005),(1469,1139533859148005463),(1470,959382179284066437),(1471,563005484933038128),(1472,140754267390015),(1473,6936836652932083821189573002706948),(1474,2039977),(1475,8120680465),(1476,8560018917463640047748),(1477,123709488152729),(1478,1878069770868924493),(1479,63777626147688221615734916),(1480,5903665252851260653701),(1481,563009332753801245),(1482,69823768085966836678950964),(1483,1139536065151541458),(1484,207265190248496),(1485,21476212880),(1486,8560329680132989329570),(1487,1004420928095289396),(1488,846777897163571333),(1489,1747442840008957956),(1490,4612163455519736479785),(1491,16980582632),(1492,169331569106989),(1493,7674638256169058181253),(1494,1139528365549494324),(1495,3221430280),(1496,139104194666711),(1497,193520556802125),(1498,229253879201845),(1499,140754468716734),(1500,202326179414064),(1501,202326180470832),(1502,1333157309995941929),(1503,15053020599039849799746),(1504,1139540462862303411),(1505,1585320401323122719),(1506,3547177),(1507,991273),(1508,936862535100989575),(1509,24696938544),(1510,8120377352),(1511,1585320401255964703),(1512,153933708468243),(1513,8560316187477793742984),(1514,130307430523052),(1515,9150589481488167305336),(1516,202326179184688),(1517,3547184),(1518,991249),(1519,14430126287),(1520,53332622835760),(1521,139102516822221),(1522,14647975838707683155993),(1523,990909030104211589),(1524,193520556802127),(1525,24696938576),(1526,1067480668794552456),(1527,195729983045699),(1528,1585335794821406800),(1529,25503432811),(1530,15385147562959034818596),(1531,933461196891283961894702514228),(1532,1878069770869022805),(1533,208915598762076),(1534,1585326998728441905),(1535,208915598639163),(1536,208915598639149),(1537,1531292599292960835),(1538,32946955232168386186657838),(1539,103366241058964),(1540,262472305868950137102397882384),(1541,127008492937429),(1542,5679701156808234949999134715813940),(1543,8389361709),(1544,1612345298024325127),(1545,153934379556869),(1546,563016480653590596),(1547,544994935452770340),(1548,9335083949870273822884),(1549,9297848144166145523836),(1550,13209454080476299665487),(1552,66522131382280),(1553,940932357460450251106844975108),(1554,1603340847884836932),(1555,563005484933038097),(1557,8120377366),(1558,1071984270166999255),(1559,959366238378950809),(1560,105006917615652),(1562,108312969494662),(1563,21475319839),(1564,1711543788650594349),(1565,9298285049410932687038),(1566,10920927381589449711621),(1567,127008023158934),(1568,28789907478),(1569,216195324518277128),(1570,1040435979473830023),(1572,130856783429755),(1573,175925082054687),(1575,76170591758968490734878868),(1577,981902380337037398),(1578,3910993502291873857566),(1579,130857119236286),(1580,14430126215),(1581,4160954390),(1582,9335169515514481582200),(1583,238047019081733),(1584,563005485335937092),(1585,9335174022960722018466),(1587,1657393389127729200),(1588,231448875548680),(1589,1585335794821480533),(1590,1585335794821480477),(1591,8560329682881768399010),(1592,1130504673687797908),(1593,436900846270357512),(1595,7859209291242790887558),(1596,860256255083249712),(1597,436900847076155474),(1598,118211795656837),(1599,127557107327109),(1600,68726725247024),(1601,1116968032187777040),(1602,127008492937366),(1603,1044949476047986823),(1604,127557309087877),(1605,8560316187478465282246),(1608,9445872513898734149794),(1609,17181909173),(1610,131407076245695),(1611,1153060608264618190),(1612,936857587298787463),(1614,112713230590085),(1615,14899929223),(1616,8523395679379461947524),(1617,55617266207344130883035289),(1618,64382089111547529435299997),(1619,66526963810396),(1620,66526963794000),(1621,114907086069852),(1622,14646949005897947717636),(1627,8560118005452541853745),(1628,17181909145),(1630,21475205137),(1631,1585320400517718047),(1633,14698602694),(1634,881501563282706316697627066372),(1635,3407993),(1638,1121527164670107874),(1641,139104932864184),(1642,828750302635262097),(1643,16711950520),(1644,1035950524204638342),(1645,1657385143259996197),(1646,6198795139782940852264),(1647,828761847977156741),(1649,1711563579859968068),(1650,14430150791),(1651,122060220809369),(1652,563016480385122333),(1653,66526963810384),(1654,6789217058628868120709),(1656,968382783885197465),(1658,16980582629),(1659,7785255666367503343748),(1660,3579082729299630088214),(1661,1049447026616762533),(1662,4612172463818771496996),(1663,828750302635262087),(1664,123324010841229073163264048),(1666,68915560935102388437680260),(1667,9335178527112722612397),(1668,1261100260479270937),(1669,6198813158030546354216),(1670,1585320400987488287),(1671,2535563671855448907461402672087084),(1672,1121526065091354820),(1673,118211795796118),(1674,6678478045741919027240),(1675,7859128219301800099880),(1676,8486358059002610696360),(1677,8265136760400524206236),(1678,1044962121573073092),(1679,120960574963781),(1680,120960709206212),(1681,9445732866023583219874),(1682,125908847075538),(1683,8449437547608159789189),(1684,118211795796103),(1685,1603340847884836900),(1686,563003285842878486),(1687,544983389372465174),(1689,8120508433),(1690,1126026915805282482),(1691,20736843798),(1692,120960574963845),(1693,7268863942938726662278),(1694,1531277205324726301),(1695,120960574529669),(1696,7859141737249454194841),(1697,175933807181974),(1698,127558852821199),(1700,3579082729299630088217),(1701,1031438677165801605),(1702,16980582553),(1703,887310291930628229),(1704,828755250437603476),(1705,125908377288852),(1707,1044962121572974728),(1708,262474421489161483201370275844),(1709,1062977070777933988),(1710,463924093772226582),(1711,23958298660),(1712,118211594543254),(1713,139104932839614),(1714,17181909223),(1715,117112082899092),(1716,3726683693039764258852),(1717,175926021529617),(1718,140754200355045),(1720,16712007905),(1722,122060220809351),(1723,1387164214124494853),(1724,122060220833927),(1725,118211594215559),(1726,8523224517305122979973),(1727,22817710147),(1729,1153058958997176526),(1730,4612122914325990154262),(1731,139102651064525),(1733,1139528917520195737),(1734,1044962120297414791),(1735,127008962322567),(1736,138003609215111),(1737,123314344747336099095494722),(1738,125908847075476),(1739,1031445275242569881),(1740,968373436022988947),(1741,120960574455955),(1742,125908376780947),(1744,125908376821907),(1746,140751515803838),(1749,936857587298803845),(1750,138554371571901),(1751,968375085223190663),(1752,202317522141225),(1753,828750302635278471),(1754,127008022667411),(1756,13208904638571102101542),(1758,1062977070777794597),(1760,1004416529646256264),(1761,7933032305682778628231),(1762,959381083127947397),(1763,1585320401323089951),(1764,990910129817165977),(1765,125908847091925),(1767,1441282737542160432),(1768,16980582584),(1771,139104060448988),(1775,139104060448981),(1776,33551491928950896100589612),(1777,169328750534692),(1778,108209708004949294739423238),(1779,127008962560169),(1780,981897982155882520),(1781,123709689569415),(1782,1153060608801079458),(1784,6789217068525815013509),(1785,1013431426018943123),(1786,122060220711065),(1787,8449626711987856973988),(1788,123709354033357),(1789,16040902799),(1790,53332421566549),(1791,16711950517),(1792,127558852845743),(1795,4058770140504751734825),(1796,193520556744781),(1797,139104932864153),(1798,1153045214430617760),(1799,20605184100368234344513846969725632540),(1800,1126026365982359730),(1801,1153045214430232721),(1802,139103389237426),(1803,1324083581899038729),(1805,66498779337645340180627590),(1806,462804790350093481308189430282135533568004),(1808,127558852591791),(1809,1157556511042060466),(1810,9150287690829337993309),(1811,69823804902881143901438114),(1812,139104932970718),(1815,122060220211335),(1816,127008694296791),(1817,22885687344),(1818,9187491942194452660248),(1819,274854728797754439354754285584),(1820,20670013493),(1821,9445872513898734256301),(1822,1022438075987951764),(1824,193520556818509),(1825,138001461330070),(1826,9150292209824074612856),(1827,1044948926157881479),(1829,130857387729111),(1831,16711999641),(1833,32038674249289998237229062),(1834,1044949476048052359),(1835,1008926177124515936),(1836,123709689569413),(1837,14899929235),(1838,1387164214124494889),(1839,959382183109771397),(1842,99517547618454),(1843,122060220833945),(1844,8707908163811694452869),(1845,103915929854108),(1847,119687567288493311217205314),(1848,9187334327205899813014),(1849,423386197285658649),(1850,1126030763625906338),(1851,120960574496901),(1852,990909029970133125),(1853,828750302635253896),(1855,66526963793937),(1857,202317387915312),(1858,7859141725702904152197),(1859,136345281011742),(1860,16980582631),(1862,1044962122311188615),(1863,7933059319581075726472),(1864,137454121533523),(1865,968375085693083784),(1866,492749102924242514252317917318),(1867,120960709206149),(1868,999917327125627030),(1869,1135008823070654488),(1870,1450105),(1871,99516943638678),(1872,169328347815977),(1874,1044949476048052369),(1875,2150190453584401461496005454520324),(1876,229254952820777),(1877,97318457409577),(1878,9335083949869669654692),(1879,1711436585126027349),(1880,77380587633868877461971106),(1881,119688268305299409180672066),(1882,1873633792481746969),(1883,7859159753297432559769),(1884,262470492037476332793191866414),(1885,186931137445973),(1886,127008962683044),(1887,262472608100405034161413668908),(1888,202317387923497),(1889,1783483730783207455),(1890,123323420671528301392281666),(1891,15089828501747556081668),(1893,208915598770235),(1894,2150175605558518084890695901233196),(1895,1116958684124225559),(1896,1860047126156582982),(1897,66526292205593),(1898,59485184138905807599756631675460984836),(1899,981897982156111924),(1900,139103724904655),(1901,9297848146915528573052),(1902,1134991228871409788),(1903,1139536613564719249),(1904,391842307055493139),(1905,1585320401323008069),(1906,93091199274969922682601478),(1907,1117018059966947369),(1908,626472924070994128540091711656),(1909,1153060607727730850),(1910,1139534415682830498),(1911,1117016417612955768),(1912,1135026966690889852),(1913,1135030815786934396),(1914,1035947774888738918),(1915,9335065932723052249140),(1917,544996034964398150),(1918,68727597736028),(1919,139102516387987),(1920,7139670654000441053934441030262788),(1921,1116976278525370391),(1922,101167217795220),(1923,233653603762224),(1924,7464813188071975750609224841101335),(1925,108209708004949294739423255),(1926,59243416400319521383055493),(1928,123615875086324775648419849),(1929,2150158270771006118244576347389983),(1931,1134975283939172377),(1932,436896997979709465),(1933,9445872513899338105005),(1935,8560325195776425787526),(1936,2150158273491163044391430960373764),(1938,193520556802065),(1939,9335169517714511872120),(1943,8560320698775479427205),(1944,139102448705566),(1945,1932097572630618143),(1946,262472608100405034158728986628),(1948,423386197285609494),(1949,16711999657),(1950,9335169515514951745656),(1951,8560329707623531487365),(1953,9335047913926496256052),(1954,1044958822367002760),(1955,1153045214564942031),(1956,1540282755714834454),(1957,11275468849),(1959,8265100695865148883040),(1960,120960977641668),(1962,1603389776487833701),(1963,65894242622850078675615876),(1964,1265563178176503830),(1965,633901773896604306773737439446),(1966,9335061429123894853728),(1969,6641530511650326749316),(1970,1153045214564942029),(1973,1612345298226176079),(1974,1012738318503066872746860396548),(1977,990909029164490905),(1978,981899629007347752),(1979,1062975420302393508),(1980,1585320401255981085)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753176 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x307e2ff82e10901 0x2fde3f084b317ed 0x197a614cbcf0ff9 0x188428f84f3134e) (w 0x30ce30287811292 0x219c61985d9067d 0x18143c186f71762 0xe6c4388bad0b8a)) (q (w 0x2d2c23f4c338c56 0x372c5ef8f42988f 0xe6c4388bad0872 0x103c1124c4d8c56) (w 0x13443f0870d1952 0x118c436885f0906 0x218c6198541175a 0x1ddc4e98779126e))) (q (q (w 0x1dfc3b587811292 0x145c4358c4d0c0e 0x1284315839b10e2 0x103c614822498a3) (w 0x3b7c3f0870d1952 0x217c2508c511dae 0x30cc2a0846310da 0x274c3bc893710c6)) (q (w 0x25245ee87a30eee 0x181c3bf876b0f02 0x2f7c28b886b189a 0x18ac1cd8871175a) (w 0x13cc49e865e844b 0x1f841f3870d04a2 0xd7c76f84250c86 0x252443186210b72)))) (q (q (q (w 0x21c462686070f02 0x1802128c62b0736 0xdcc2b1853905be 0x2e7c415865f08f2) (w 0x2eb4619822504a2 0x2f743d1877713a6 0x145c43586070c42 0x946315839b10e2)) (q (w 0x3034194858f1189 0x3b5c5a5865f083e 0x1e0c351881b173e 0x181c3108bdd0f46) (w 0x21c45d68251087e 0x1f8216fc62b0736 0xb7c76f88c594a6 0x24dc4318251085a))) (q (q (w 0x181c5ee87a30ef2 0x18ac1cd8871189a 0x128475d822484a3 0x181c3bc893710c6) (w 0x18ac1cd8871189a 0x38bc72d8002844b 0x2f743d18bad00f6 0xb7e315839b10e2)) (q (w 0x104c20789410b6d 0x211c14a8db10bbe 0xe9c5a5858f0906 0x150440d885f073e) (w 0x181c3bf876b1866 0x21c45d68b9f05be 0x32ac16fc62b0736 0x24dc431844906a6))))) (q (q (q (q (w 0x21c462686070ef2 0x158a529c62b0736 0x10b42f6847906e6 0x103441885e29853) (w 0x1d7c1b382df19ce 0xe1c5a5843f02b6 0x1dfc3b586211036 0x294c25987e1044a)) (q (w 0x1ddc4e98b9f1852 0x30cc28b886b0c0e 0x18ac1cd8871175a 0x2bea418cc4d10c6) (w 0xb7c606831b0a9e 0x330c76b841f0ba2 0x294c25987e11062 0x30cc40d8b9f1852))) (q (q (w 0x1e0c3518863175a 0x2f743d1877713a6 0x145c4358c4d0c0e 0x944315839b10e2) (w 0x39ac32142df844a 0xeb42dc8edf0ba6 0x1e8c128822505be 0x21c428b862117ba)) (q (w 0x112a112c62b0736 0x32544d08c290942 0x2ec442c86630a16 0x2eb4619822510ce) (w 0x274c3bc893710c6 0x21ac62686070eee 0x18ac1cd88710a2e 0x946039839e844b)))) (q (q (q (w 0x21c2107c20f0605 0xb7e315839b0f1a 0xe6c43881251759 0x1a8c53d45178c56) (w 0xe6c55188708a9f 0x145e28b87c30c56 0x20aa418c4f31431 0x21c45d684391b0e)) (q (w 0x2eb2529c62b0736 0x18ac1cd88711056 0x142c4074c0d8a2e 0x2740b68930901f) (w 0x2fdc06080c50636 0xfa420f88390ba2 0x197c2ff843f1dae 0x188440d8b9f181a))) (q (q (w 0x9f428b8a5310c6 0x1e8c14a8847010e 0x2eb442c88670532 0x276315839b10e2) (w 0x37ec13d85030169 0xeb4043809f0182 0x14c239416d884a 0x27c0b680c10cbe)) (q (w 0xca4043842d118a 0x14e21283ad10ce 0x1ff420784a31e25 0x217c279851f0a36) (w 0x21aa0b6ce0910da 0xdcc1c285c51242 0x14c0b684810cbe 0x21644338e09013a)))))) (q (q (q (q (q (w 0x1e8c42389c50652 0xa3c1428299052a 0x274c4a482df04fa 0x1de43bb8781126e) (w 0x894434812d0c1a 0x18ac1cd8871175a 0x145c52988630c42 0xe7c1ee863c80a7)) (q (w 0x3b443bb409d88e2 0x11f4435860706e6 0x2eb4112886912a2 0x18ac1cd88710a2e) (w 0xb7e249890084f7 0x272281c07f19ed 0x21c45d6864d05be 0x1884112862b0736))) (q (q (w 0xe1477d886a813b 0x140c04e847f06e6 0x9ec220843f1dae 0x21a440d85c5080e) (w 0x21c428b8bad044a 0x2b0a04ec62b0736 0x1e8c74a87e10966 0x274c4a489210b42)) (q (w 0x1e0c3bb87810dee 0xe1c281886b0c0e 0x11041948373070a 0x206c23d865f08fe) (w 0x2eb4310822510d2 0x21c428b8a5310c6 0x1f0c04e862b0736 0x25240b6405380a6)))) (q (q (q (w 0x1e343c0832d051e 0x294c431860d138a 0x21c402987fd0a2e 0x3ac2029c62b0736) (w 0x216433189151dee 0x206c02988671762 0x18ac1cd8871175a 0xf9a029c5170c42)) (q (w 0x11f204ec3610146 0x49c174416d871e 0xd8c4d642258566 0xb7e258864e84f7) (w 0x34a228bc0f316f9 0x187c4be404f809e 0x38c67281a88c3f 0x20ac6b380f30c7b))) (q (q (w 0x21ca327c1250872 0x3e408b482b80a6 0x2864066834c822f 0x3b5a41cc5871af2) (w 0x342f948c589a6 0x1164067849e8be7 0x24063138d82819f 0x33941ae811708c1)) (q (w 0xfc61f8897c822f 0x14c3f084b910e5 0x219c5cf84a1022e 0x25044be41178a16) (w 0x1e0c37b8c2504b2 0x1ddc4e9877911d6 0x20e44c449518c1a 0x14c24d6c4391a72))))) (q (q (q (q (w 0x1bec19f4a538326 0x206c25089ac9587 0x17143424117822e 0x21a44908631138a) (w 0x1de447d81171b96 0x21cc303877713a6 0x1a16605886b00a6 0x2a2a462c4c71189)) (q (w 0x30fa545c8eb11f6 0x5ea5bec36515aa 0x5ee0c8800701d6 0x2ec05c8417012d) (w 0x1b4c53a86910152 0xa64196832b1d86 0x2a61f5866c812f 0x2e6090811d0e1d))) (q (q (w 0xf9a05dc39908f9 0x7c1ac424d849a 0x11c5e3885c86b3 0x42c08789c087d7) (w 0x42c0878a74882f 0xcb419586748cdb 0x64c26b8e128e1f 0x112c1e4872e9383)) (q (w 0x17b46b44bf7889a 0x3a32606c44d0be2 0xf842e14c298712 0x3a42ab81d308be) (w 0x1c441b18ebd087a 0x30ce29e8c2913be 0x30b24f8c44313e1 0x1dfc459876b1772)))) (q (q (q (w 0x236c14a860d139e 0x94c0cf8aa710ba 0x156c2ac83530b4e 0x30cc452853d03a6) (w 0x26dc24e49cf8b02 0x9b413c82ec9773 0xc245dc426d83ea 0x4c155853d05da)) (q (w 0x110421e85f7044e 0xb641654bb981b2 0x2ab216cc2ab0612 0x127447183190586) (w 0x10f42fb82270a7a 0x2ee2161c0d90882 0xb0e06982c305b2 0xaac1618a5f0c01))) (q (q (w 0x89c11680130a7a 0x1fd45c9885a8587 0x180430d88cb1146 0x39407480d3139e) (w 0x169c12982cf154e 0x8d40e985d70ab2 0xaac29e81f103ea 0x180216cc2c30026)) (q (w 0x33406982ed0ca6 0x14f416c85770556 0x156412982ce85b3 0x380411a430983a6) (w 0x4c16182d90612 0xd32161c2ab0a7a 0x69c0fb82d993be 0xb0c29e85770aea))))))) (q (q (q (q (q (q (w 0x36c5158930834f 0x385431085cf136e 0x69c155853d0bae 0x15646148c3481b7) (w 0x11141d885c3144e 0xaac29e8a5f0c02 0xd2a06dc0db0586 0xc242ad80351852)) (q (w 0xb0c155853d03a6 0xb6206dc0db034f 0x7d4136857900b2 0xb0c155853d01b6) (w 0x2b441a540db8012 0xd340eb826d8ab6 0x14f42bb857503ee 0xb6606d80090586))) (q (q (w 0x9b613681d70005 0x74c18484550ab5 0xbb432989b70c02 0x9b40fb857900b2) (w 0x2416182ab0a7a 0x3a3206dc2d901b6 0xc642e1426d871e 0x30d41b682cf0ab2)) (q (w 0xd629e834b006a 0xd42ad81d70351 0x2adc0fa81a7046a 0x9b416182ab0af2) (w 0x36c1c2853d01b6 0x36e21f8a50806b 0x75c005836d1831 0x75c1b6855c834f)))) (q (q (q (w 0xbc4535875c83eb 0x12f2161c2ab1416 0x137c32142d9814e 0xc660e98df68613) (w 0x2d421a5c12116a1 0x2a944ee436d8252 0x3dc001438f8556 0x2ac3e540f781ca)) (q (w 0x2ac42744558f92 0x74c756449d909a 0xd62c08034897b 0x1f7a2baca71140d) (w 0x175e426885d140e 0x218c438811910c9 0x228c05588b08ca7 0x24c606081989197))) (q (q (w 0xf941ef83d90499 0x3cc1d943d987c6 0x134c13043df81c6 0x3a43ce43e5898e) (w 0x96c1e2897c8f3b 0x2ffc19f83390c6a 0x305443943c59872 0x1bac53a49cf90d2)) (q (w 0x18a40f64a079826 0xa1414141ed8bea 0x2694226462995de 0x131c269881e934b) (w 0x29ae26a8f5c94a3 0xee2538c5831e7d 0x141c14843b9824a 0x1e7607a879c8523))))) (q (q (q (q (w 0x9aa553c4d31ec9 0x10fc0df426b8b1e 0x1c163338704837f 0x14aa556c44115e5) (w 0x19844ca452b8a22 0x2ade2118b94932b 0xb22273c3fb09cd 0xeb431b426b84d6)) (q (w 0xe3e782838e8593 0x172a31bce350fad 0xf0c70742938526 0xf165fd83c48b97) (w 0x31c05f826f0169 0x2bbe00489b695a3 0x18c2579c22316a9 0x3bb2242c61d090a))) (q (q (w 0x2ac44d4b518a16 0x8e42a34b559152 0x8b42e98e74972b 0xd9c2ad4bb9844e) (w 0x48c3a14bfb8b02 0x16044a34c19823e 0x142c6ba49478a7a 0x30ce0738d9a985b)) (q (w 0x2272626cbe51519 0x3bd2628c0ab008e 0x199c26e8e0d0522 0x31964558c51119e) (w 0x149c0af841d1de9 0x233c3338b7918ca 0x22ac055889d18a2 0x14dc0b9895e82bf)))) (q (q (q (w 0x233c26e866702be 0x233c38288ab18a2 0x22ac0558c51113a 0x149e4d08ef482bf) (w 0x149c0af83ad101d 0x198c0af84dd14b6 0xdbc71e855a82bf 0x13ec6754527839e)) (q (w 0x8b414f4a5b8832 0x11c426422d844e 0xe5c30c429f90ba 0x3bc43d28b030c4e) (w 0x1994285852f0a56 0x18662fb87b28a57 0x199423f87f30d65 0x15b46c147b38a16))) (q (q (w 0x142c32b83ad1ae2 0x1f622b6c7b30cca 0x88c0ed47f396b2 0x1c4432e88230072) (w 0x324c72d82db0206 0xe6429784db07c6 0x1ca45538ef30726 0xec43f9812d0cca)) (q (w 0x16442fb877b19ae 0x142c2b68d911ae2 0x18644cd41db8f66 0x199466b850b122a) (w 0x13ba1c9c4cb1de2 0x11e21ccca190a0a 0x196c2fb86271696 0x142c3328cd705b6)))))) (q (q (q (q (q (w 0x142c42283930732 0x820edc1db0a56 0x2e1442e402191ae 0xe6603f8b908727) (w 0x14ae1ce83db1915 0x1a6c0d68937155d 0xe3a2b6c1391886 0x19cc3ec461985e6)) (q (w 0x18c5c1467396b2 0x17c4153890b1d4e 0x2ea41038c3d0416 0x267c47c8ab31cba) (w 0x19cc34d86990d3e 0x1f6414a889311ae 0x19c41c981b516b2 0x81e4598b590fb2))) (q (q (w 0x11121c9c58b1ae1 0x146419280070762 0x2322003c58b0bf6 0xe6a103c2070726) (w 0x76e0ed82071bfe 0x2d2a103cbc50ea1 0x131c69243b18b3a 0x128459f44458876)) (q (w 0x1ece32882e68ce7 0x17fc3078b19193e 0x46446d460f8b0a 0x1c42411c1db0fe7) (w 0xede1db80f101c2 0x242e7638c5f0e41 0x2372553c07f1835 0x232249acf6b126a)))) (q (q (q (w 0x162c53b4aaf93da 0x1c6c63d4a778fe6 0x4441c787d901da 0xe6c179842f0212) (w 0x208c45f84fb0fe6 0xe6c4c88aaa8e37 0x4745968eda9323 0x26445f287d9031e)) (q (w 0x1ce468684190f6e 0x1fdc54686f70d46 0x12cc257872b11f2 0x1c6c49688e50946) (w 0x232449a881309f6 0x10bc44988d70b16 0x217414a8823117e 0x1fcc53b839b05e6))) (q (q (w 0x1c6c2c288d08e37 0x286c1cd471b8fe6 0x1fca395c71b0fe6 0x1b1a39cc71b13ea) (w 0x79e0f3811300c6 0x1d1422688dd1e01 0x1a64351893711f2 0x2c8409c81b30d36)) (q (w 0x3c82472cdfd085e 0x4cc46e892d9c12 0x24dc35188f90e76 0x24d621787210e2e) (w 0x12bc0868d5d1461 0x24d4226844b17ee 0x27b40f388e500ca 0x234439c87d91bfa))))) (q (q (q (q (w 0x22fc217889311ae 0x217439582951046 0x103c78c881283cf 0x19e239cc823117e) (w 0x1b9651883ab0dca 0x1b9425783cb1561 0x24b409946e59bfa 0x1c8449b86a30e76)) (q (w 0x19439c86e5089a 0x10bc44988d700c6 0x22fc6fe885d052a 0x15b2372c72b1046) (w 0x2c840da88c90a7a 0x1c6c14a842f0dca 0x15b60f3885d0e56 0x79c2b68e4f0fb1))) (q (q (w 0x3b72010c0210fe6 0x2bcc11a41e7907e 0x19ec4c08aa50616 0x1c422b6c43d055e) (w 0xaac41f8aed1316 0xbec0f388450ada 0x2c722b6c021114a 0x54476e85170bfe)) (q (w 0x19ac2ab45178296 0x39bc253466b86be 0x10ec26389228cf7 0x22cc17d83ea8dcb) (w 0x236c26982fb9b92 0x15b4682471183b6 0x22cc1b58711005a 0x2c945b28dc908c2)))) (q (q (q (w 0xb607a884509a6 0x29246a081fd1869 0x248c2ff80f508c2 0x76c17d88da8e23) (w 0x22ca17dc8bf0e22 0x76c46d8e6707d6 0x1b940168ef10a1a 0x3d428b43eb917e)) (q (w 0x61c47b451785e2 0x21142968af312ce 0x2b2c2b688b30a12 0x10e4284838d1a76) (w 0xfac2b688b31692 0x3bc417d84d705e2 0x3d445f86e5005a 0x35445068aa6805b))) (q (q (w 0x4b474d80f5029a 0xf5411680c0830f 0x2bcc1938491016a 0x1dcc0bb8b290332) (w 0x35045528c351472 0x4740908a0b1742 0x3d40f38edd0556 0x4fc0a0802d0a2a)) (q (w 0x1d72016c517030e 0x4fe15580f101c2 0x35420a0c22910b9 0x844598125076e) (w 0xca40a0802d114a 0x22cc09282ab05ce 0x50601688a50042 0x8445981251065)))))))) (q (q (q (q (q (q (q (w 0x61e1db802d114a 0xba20f3c1231b65 0x3a6c0a0422d8556 0x11043bd4141825a) (w 0x183c2b742fb823e 0x61c42281250556 0x22cc575882f05fe 0x236c01688a50042)) (q (w 0x6b467e402d8282 0x11ea0a0c5a9059a 0x20ac2ff8c6b09e6 0x18343c0894905ce) (w 0x21c40fd812d0606 0x8a61148870830f 0x61e1148329030d 0x218c08b88310a35))) (q (q (w 0x18343c08949030e 0x13cc56f418790e2 0x42443181171432 0x112c4858d848453) (w 0x13d427c842f0756 0xf2c1e088fc864f 0x8421789770892 0xede4318865119a)) (q (w 0xf2e431891310c9 0x24dc39d832718d5 0x233401083b70796 0x219442f886d10c6) (w 0x4cc7888138864f 0xeac5df870a876f 0xf2e76284f909ea 0x14f475e8bbd0aed)))) (q (q (q (w 0xa143c643eb8b02 0x217c318863504ea 0x210c4338b5910e2 0x218c25088c507d2) (w 0x219c5ac8871011e 0x2af453287c28893 0x1e0c37b8a090f46 0x1b2c5d145098c0e)) (q (w 0x99c2d285468a2f 0x2cbc19b85e70c3a 0xfbc3c186f71d96 0x3b042d982951016) (w 0x23ec2d4877f0ed6 0xcde303877911d6 0x15b642f886d1056 0xd4c40588ed0a89))) (q (q (w 0x14e42bd84590b8a 0xe2461481f70bf6 0x34fc2c28c330ebe 0x1f8425088630b52) (w 0x7de14a882b0972 0x219a2b7c111121d 0x21c443581f70456 0xe2464341f78ada)) (q (w 0x16a40fb862c8aef 0x23ec67141f79056 0x202a2d2c8eb1056 0x1a7c363876b04ca) (w 0x1ff40338be50cda 0x20ac42f85150836 0x161468e4265852a 0x111c25883268837))))) (q (q (q (q (w 0xca4721865a8d8f 0xa4c57e866509e6 0x44404582d511e2 0x7ec0c987fd0f46) (w 0x17c1b988650f86 0xeac763890e8117 0x37cc2da42938822 0xa4c3d1807b0ebe)) (q (w 0xe9c1c4805f0116 0x1b1c43382c9073a 0xd4c1ab841b10ca 0x150442f886d0b4a) (w 0x1f0c2068585088e 0x23ec2d985a91d5e 0x992045c8eb1056 0x1b5c36587610e2a))) (q (q (w 0x12a425d8eb310ce 0x30f442f886d0962 0x1d9c40583ef0d86 0x1f0c5c987e10116) (w 0x15b443881f70b52 0x99614a882b10d6 0x21ac2b6822b10e1 0xe142798a108527)) (q (w 0x219c1938c6b0406 0x202c2e282650526 0x1f84045873b0ece 0x20ac2d487c31726) (w 0x7dc2c28447052a 0x22e435856d10e2 0x2d6443384b10c59 0x7dc41585a90116)))) (q (q (q (w 0xcd2045c56d10e2 0x2f9476141f797ca 0xa4e5e2876e84cb 0x16a414a808b0bca) (w 0x3dcc431408b9056 0xaa2164c4a10962 0x12e431642d593fe 0x1e8a19ac7e1064f)) (q (w 0xcd4096815905aa 0x15b44388b5910ce 0x1e8a16ac82b0b52 0x219c2d483350552) (w 0x20ac2b6887116b2 0x219c19a82c9152e 0xd4c2b6887116b2 0xb543b388eb184a))) (q (q (w 0x27fc41585a90116 0xaa6096856d10e2 0x20ac42f886d1749 0x25f437e8c228593) (w 0x3b2c16ac3c10da6 0xcfc37788fb066b 0x17240f285648837 0x17945ed876e83cb)) (q (w 0x16a442f886d0836 0x7947b582951056 0x106e045853b10ca 0x106c0d882070a8d) (w 0x6dc16488671076 0x14ec15487c3052a 0xb2641585a90116 0x6c42e385c90669)))))) (q (q (q (q (q (w 0x1d946958ec11016 0x1d544e988eb11f6 0x6dc16482950b52 0x14ec15487c3052a) (w 0x217c415808b0b52 0x2e9443341b790da 0x6dc1038c248593 0x22e415808b0b52)) (q (w 0xc0a0dbcbdb0ea1 0x22e15481fb0116 0x217c43683371499 0x218a045c82b0116) (w 0xb2219ac4b1022e 0x20ac42f886d0116 0xb2658d846c8117 0x162c19bc08b10d1))) (q (q (w 0xdae1b584608837 0x211c045872910d1 0x2d6c68c456d924a 0x15b6332856c8b4b) (w 0x196e23c85fb0681 0x25f2361c3d70abd 0xcd41cd46cb89fa 0x185219ac56d10ce)) (q (w 0xbe44fa847d0c1e 0x9fc1cd46e5824a 0x4ca13fc56d10ce 0x211c3e1827f0452) (w 0x146c3a286a3170a 0xcd4279856d10ce 0x1c2e3d98cb88dfb 0x49417c847d0bfe)))) (q (q (q (w 0xdc443446fd8dfa 0xaa65c288470552 0xe9c378805f18d1 0x21a4249858b067e) (w 0xd74045829508b2 0x1f0c13f88630452 0x15b44338b9f0552 0x1bf42388b85108e)) (q (w 0xe1c0428e948453 0x265a238c47f04ff 0x1d7a37ec3a7081a 0x22c43483671cb6) (w 0x8a45c28847070e 0x2b541b383368e23 0x211c40d871108fe 0x218a388c229170a))) (q (q (w 0x157c019802b0dfa 0x197c2e982230b86 0x17d43d282db0ffa 0xcd440d83251696) (w 0x1d7c1bf856d10ce 0x180c3a98e5b070e 0x22c434865b070a 0x8a43888b85108e)) (q (w 0xef2192c39b0c56 0x218c0d68bf10d8a 0x124c1eb8dcb0abe 0x106404588690736) (w 0x2a5a2fac56d10ce 0xe9c0158ad90b4e 0xc9463f87a30bea 0x196c1c38e5b0ebe))))) (q (q (q (q (w 0xe6c315808b10d2 0x211c19a856d10ce 0x2e1415487c30452 0x2e14423841b0e22) (w 0x10947a88ed68453 0xe8c3d1849307f2 0x218c02f8067074e 0x219c1cd82290d8e)) (q (w 0x1ef2192c41b0ada 0x2eba0efc45903be 0x218a192c325052a 0x1b1c045832512f2) (w 0x8a42b688670736 0x12e457342298ad6 0x8a415487c2864b 0xaa609381a88453))) (q (q (w 0xbb219ac1c71af9 0x2c1c4aa439b9206 0xcd446a441b956e 0x14640d805103e2) (w 0x84c57b824915b1 0x379c2c18c6f0392 0x17c65b456b83e2 0x24341948c211392)) (q (w 0x6243af87c30566 0x162444a8c6f066a 0x206c02881090ad6 0x1460f8822910e2) (w 0xcd61148c2b10e1 0xcd2030c06114e9 0x7ec4cc87c30212 0x2714438456d80a2)))) (q (q (q (w 0x19522c1c3290452 0x160c17645f5870a 0x7c4159856d0b07 0x30a42fe85828adb) (w 0x21922c1c1f10b12 0x1f0c2c1812914ca 0x21c402881fb1332 0x17141cd45838452)) (q (w 0x1dac19e85df0652 0x1e0c3bf81090dee 0x21a42d4860d066a 0x85413e82490386) (w 0x160c3af81c70102 0x21cc2c481f10ada 0x1f0c114887100a6 0x70e0fd80511332))) (q (q (w 0x13cc19ac46d10c9 0x388473a8373070a 0xcd21cdc81b0b9e 0x26cc279847706e6) (w 0xbb408481ed1cea 0x26dc0f88589173a 0xb5219ac81b0386 0x1514207828f050a)) (q (w 0x16a443385df0bba 0xe1429c88690836 0x171457e871f128a 0xe6c11a8305066a) (w 0x23ac47d88f90ed6 0x18343bc87770efe 0x14c439885f10da 0x1444cc822910e2))))))) (q (q (q (q (q (q (w 0xbb408481ed03f6 0x26dc0f88589173a 0x64002881b0386 0x2194697886280a3) (w 0x379c4a28a7106e6 0xbb4084822910e2 0x26dc0f88589173a 0x34d216ac81b0386)) (q (w 0x363c16a875f01b2 0x16245ce82ed03da 0x206c0e189b703e2 0xa6459c821483db) (w 0x1442ef81e104fa 0x17140f688690b52 0x1dfc47c876b066a 0x16240f886090eee))) (q (q (w 0x8a4438805310e6 0x17c5b340518386 0x14404588468387 0x8d452f8a4083c3) (w 0xfac5dd855683db 0x194c14a858106c6 0x1e0c3bf86c90ed6 0x21c402888470c12)) (q (w 0x784434853d0452 0x211c1c5833683c3 0x1ec65583a085ab 0x219c1b38f250f46) (w 0x22c43485810836 0xe140028051108e 0x1834278822910e2 0x160420d88670962)))) (q (q (q (w 0xe14439808b10d2 0x211c114887100a6 0xb54431800500a2 0x19a216ac05103c2) (w 0x31ac43343058c42 0x328219ac4f30a16 0x78416a891f1036 0x14c19a8872866f)) (q (w 0xcdc30687811292 0xcde114887103c2 0xa843e1818710cd 0x247c19b88630c9e) (w 0x211c11481e105aa 0x1b2c635405180a2 0x61e5e78c3715c6 0x61a0f0c12508e1))) (q (q (w 0x12c419f8c39050a 0x1e0c37b885f10da 0x25243bc88fb126e 0x8a443886070f02) (w 0x37ec6e78bde830f 0x2eac05f8ad104fa 0x64c214807b0132 0x3b0c030809685ab)) (q (w 0xb543d18cbd170e 0x217c43687c317a2 0x1a8c37b808f0fc2 0x252419a87830d26) (w 0x21c432986070f02 0x18600c8229088e 0x18409281910731 0x1f8472d8c9f0ebe))))) (q (q (q (q (w 0xcd40c38867011e 0x194c30387811292 0x8a4223887100a2 0x2542030c7fd1056) (w 0x11844348353186e 0x129405489691a4a 0x34346368e410942 0x23e44e989491b8e)) (q (w 0x1e0c3bb87810dee 0x21cc42f886d0c0a 0x13ec1148871175a 0x1ff4431864f10ca) (w 0x184028886b0f86 0x61e142833e812f 0x103c27b84131585 0x45c28d8ca91872))) (q (q (w 0x21b461b81a110ca 0x1a8c37b886310be 0x25243bc88fb0f06 0x14c43986090f02) (w 0x1482029c22910e2 0xb5625c8117878a 0x25c03080530ff9 0x1354776405390ce)) (q (w 0x96c0c28c54812f 0x2ffc61c833f0672 0x266c43286310516 0x1bdc43684a1118a) (w 0x23e43bc88fb0f06 0x25c43986090eee 0x184431805309e6 0xa2e11488711036)))) (q (q (q (w 0x21a429d8d1f1829 0x25c439828b1a4a 0x184431805309e6 0x21c4028886b1036) (w 0x4cc3e1428b8452 0x211c1a9839f0112 0x14ec0458c151236 0x8a44388d2510d2)) (q (w 0xce412d8274866b 0x18c431a885f067e 0x219423283350942 0xa2c1b983f30b0e) (w 0x1de437b86a311f6 0x14443586090f06 0x14c279809710e6 0x21c440d806110c6))) (q (q (w 0x11243f040978452 0xcd628a828b89ae 0x1d7c2848df910f5 0x211c4cc8d5101c6) (w 0x34940c488690116 0x193c43280531cee 0x8a4438806110c6 0x21cc02985150516)) (q (w 0x184431864f175a 0x1a12045c22910e2 0x8a4438899b118a 0x218c285847906e6) (w 0xe7a145c05300c2 0x34941b184931532 0xdcc0e1839e866f 0x21943bb88f90592)))))) (q (q (q (q (q (w 0x18243c186a3012e 0x1f0c11488710516 0x8a44e788708387 0x70a1c5c8690a76) (w 0xcdc1c583531236 0x18443182c906e6 0x21943e1809700a6 0x1ddc47c87830d46)) (q (w 0xa2c5d688730c12 0x8a4438805110d6 0x3cc29240538116 0x206c4238999171e) (w 0x1844318053087a 0x13cc19a85088117 0x181c3bb88f908ce 0x2eb44398865085a))) (q (q (w 0x18443180530872 0xe7a04bc22910e2 0x70e73b83650926 0xa2e1cf83630b25) (w 0x22c6f58e5503f6 0x140c0e181890ebe 0x8a440d809706e6 0x14c21d843d00a2)) (q (w 0xe2a045c06110c6 0x37ac1cf835306c6 0x23e423583730876 0x2eb408486090eee) (w 0x14c216843910ca 0x8a4438805110d6 0x142204bc06110c6 0x1d7c1b2839f0926)))) (q (q (q (w 0x11a4279843d012e 0x1ddc47c846b06e6 0x10e443281090c12 0x8a44388053085a) (w 0x424566806110c6 0x1f0c30487830d46 0x25e11488710116 0x1404083031631)) (q (w 0x13418189d48313 0x206c0c4875f00ea 0x14c21e80510452 0x25c045806110c6) (w 0x1d7414583a48313 0x1442ff881b0606 0x37ac0c482290116 0x14c21d843d0ebe))) (q (q (w 0xe2a0e1c06110c6 0xdcc1cf85b106a6 0x37ac0e18b1b08d6 0x10ec21e842d0ebe) (w 0x1f0c304877711f2 0x2eb4028886b10ca 0x21c404580530872 0x62403088630452)) (q (w 0xbb410782e68387 0xd9478f83390652 0x17fc0c481c3000a 0x14430487830dee) (w 0x18443180530872 0x25c11488710116 0x1f0c2508b4e8117 0x13ec0d08dc718da))))) (q (q (q (q (w 0x2544434409790c6 0x3904252835306c6 0x13ec61b8dc7012e 0x23e44a488dd0ffa) (w 0x1ddc3c086f70d46 0x22c433860b0f06 0x10e44328bad10e6 0x1844318053085a)) (q (w 0x8a4438885f10da 0x116a028c05110d6 0x135c52940538876 0x22e1da890080c3) (w 0x25e283850d18a5 0x22920c4c05b0745 0xbc41c741c38966 0x8a61868234841f))) (q (q (w 0x2f5a04cc0990181 0x38c001428b8a22 0xc36269836a8593 0x14219ac12302d9) (w 0xaac6174337931a 0x22cc01088a486d7 0xe6e287808a8717 0xa1e2c4b10895)) (q (w 0x106e07c83eb81ce 0x189c287815b1305 0xe14128800282b7 0x1cc00142519b6a) (w 0x1e92224c3990292 0x12fc4f544658a1e 0x11de269896a88db 0x4aa249cbe915e1)))) (q (q (q (w 0x682095c2bb0972 0x2c5a278c7830d46 0xc1598db50882 0x4940f388850eda) (w 0x18244c3812a83cf 0x16c026839e8257 0xaa609482a8809b 0x13de3e481190f95)) (q (w 0x142641281191051 0x14963f481190fcd 0x49c58385051695 0x6fc48a80108a73) (w 0x3b2c4be41bf8252 0xb601687d88a8b 0x15b625884b90fcd 0x22aa2c1cb4b0901))) (q (q (w 0x2dec45345cf98a2 0x17862f0833e8c17 0x225a327c0310f91 0x30a2329ce5b0f16) (w 0x344232ac57f0a7a 0x3cbc517836f07c2 0x196a1b7c57f0a7a 0xdbc44b838506ce)) (q (w 0x193432986550006 0x15fc29e82030c8e 0xd40288a851ada 0x344412781ec8ca7) (w 0xdbc1b38bfb000e 0x38043d380090a7a 0x194c23180350afe 0x1a161db83ca8cb7))))))))) (q (q (q (q (q (q (q (q (w 0x1bc437a869d1292 0x227c426869393f2 0xd40288a8510ea 0x1b1e61480028d8b) (w 0x194c32d86c50f16 0x14f410186470f4e 0xa329cd6d0afe 0xdbe29e878b06de)) (q (w 0xd061c283670681 0xdbc1c58e5b0352 0x191c32686530caa 0x35b42bf853d0406) (w 0xd0629e83408ca7 0xd0400381d503d9 0xd429e836717f6 0x15fc70087a70012))) (q (q (w 0x1c1af8de88683 0xacc72d8e230886 0xd41b783410006 0x14f410186470c9a) (w 0x27d43298d6d130a 0x14f461487a70afe 0x27d43ec40078afe 0x189c2218d348683)) (q (w 0x76406c8e708887 0x8342de89b703da 0x110c00a835f1a22 0x15fc29e89851c02) (w 0x178206cc2b3006a 0x2f9440241ed852a 0x2a6a221c8790d46 0x17c421882bd00c6)))) (q (q (q (w 0x2a342218721089a 0x7b4209840f1462 0x641c0800b0906 0x7b62e2889710f2) (w 0x7b41d0840d0bc1 0x355c24e8455052a 0x34440d6802b0b4e 0x17142a0836717f6)) (q (w 0x15fc51b80430406 0xd4028853d000e 0x7b406c800283db 0x14f42bf8c290012) (w 0x36417b89bc81b3 0x10c10e80070afe 0x3661b88007006a 0xd406c87a71dd1))) (q (q (w 0x1e003857f0a7a 0x30d415984411a69 0x3662bf853d04da 0x30a46b2864706dd) (w 0x355a0f6c57f0a7a 0x344412781d90056 0x80e2bf820d006a 0x9b610183670551)) (q (w 0x3621b7c57f104d 0x15fc29e85590c8e 0x119472b40d99ada 0x101c06c83dd1ae2) (w 0x15fc101826d06de 0x17ac56740d9800e 0x27e4101ca630dde 0x17ac317426d852a))))) (q (q (q (q (w 0x156415d85a706df 0x26ec0d686830f26 0x10bc22689a50e42 0xe040f688988703) (w 0x2e9c33288bf114e 0xd4028857f0a7a 0x2fb451341ed9ada 0x764015857f0a7a)) (q (w 0x83401a8d11049e 0x10c33388a6841b 0xd4c0f68ccc8703 0x27d46b68381041a) (w 0x7b601a857f0a7a 0xb9a106c1db117d 0x2441e80030566 0x1c06c81ec8703))) (q (q (w 0xbdc004856a800f 0x30cc0014007800e 0x109c29b40d99a7e 0x187427a88fe83db) (w 0xdbe1b782ba8743 0x1fb21eec0671271 0x109c1304431906a 0x15ae1998b328887)) (q (w 0x1f2c41a80430fb1 0x1a8c197457f8f9e 0x18bc5318795050a 0x2ea42f582a514c2) (w 0x2aa2197c5a90576 0x1e541e5833f1d96 0x267c34189490dde 0x21742d4832f0dc6)))) (q (q (q (w 0x214c3e0884f0086 0x3cec00388571092 0xcbe179805105f2 0x21e441a80431125) (w 0x2aba1e5c0511102 0xbcc17c80510086 0x20d446186928bc3 0xbcc1e580510bc2)) (q (w 0x27b445443cb85f2 0x14400383cb0bc3 0xcbc2bf832f05e6 0xbcc02882f9000e) (w 0x3cec0038a12865f 0xf2e179805105f2 0x15fe17989ed00a1 0x2174542880d1099))) (q (q (w 0x194e406832e8c8f 0x355a080c1011135 0x24dc02f8c0d06a6 0x23240da87371886) (w 0x161414a8101150a 0x3cec00386470ca6 0xf2c19782f300a2 0x142197cb151d12)) (q (w 0x20d445943cb8c92 0x47403b80028b0b 0x63c50f815119fe 0xad4541464781de) (w 0x23ac47d8a328c93 0xca440a46538b52 0x196e41a88b48cab 0x22d4428857f1629)))))) (q (q (q (q (q (w 0x1c79d822b065e 0x8ae4b18ae8800f 0xcbe26d84cb0015 0x202a2bfc41718a9) (w 0x239c4be46c5852a 0x2ac4bf80208d97 0x1bf624282d48dc7 0x1c4615780e9059d)) (q (w 0x116a38ac30712f9 0x3d2217fc2ff0622 0xa645f0471b89ea 0x2ffc2d786fa8e3f) (w 0x23f237dc28f0c6a 0xf4c1d2472b8b5e 0x32022bdc3a30af6 0x47c23d47398532))) (q (q (w 0x1d7e09180028ea3 0x4400a81a9141d 0x6a626c84d50016 0x110a3afc75f1941) (w 0x14cc29b8e0d0a0e 0x47c6504443832a 0x10ec501475f8ebe 0x2a2c59886528ec3)) (q (w 0x2da23b2c8fb0b52 0x16a442947a3964e 0x198477547a594c2 0x38c19a80028f4f) (w 0x1ef672c8c888f67 0x108c20e8deb079d 0xe2459383a2879f 0x1f860058f568f87)))) (q (q (q (w 0x165c46b83270fe1 0x12c02b857a8b2f 0x3f43b9831080af 0x91c053457b97ce) (w 0xeea053c0c5017e 0x37cc26582478022 0x5412343bb89b6 0x7b60c981ec848f)) (q (w 0x1f82213c42714a5 0x123c12340118022 0x188433081070c82 0x13442728246820f) (w 0x133426f824689a3 0x229c542889689bf 0x1f8646f8bf089cb 0x91a3f9c27d018d))) (q (q (w 0x14cc70687fd8a0e 0xf441dd41ed83da 0x2c421e8c6650b6a 0x360c32b83ad07fa) (w 0xfd449045b58116 0x3abc25d8d0f1bc2 0x202e2d486351d96 0x177c2f283c31bc1)) (q (w 0x203629d8c608787 0x1cb647d872d159d 0x34941d3843d079d 0x214240dc363088a) (w 0x1438948239ae2 0x11742818aeb1e3e 0x36841b1858b000e 0x2ac56280208e27))))) (q (q (q (q (w 0x20ae1b28f1e904f 0x39a2417c4e31a7d 0x33c22d48318492 0x22a067c623099a) (w 0x220a311c0070a0e 0x19b40994833899a 0x133c5ef82609077 0x98241ec43909c2)) (q (w 0x2e84028483f8a22 0x211e2fb845c908b 0x34f42598ee308a1 0x217e3e088570fbe) (w 0x151a431c37f1b85 0x213a432c5ad19b6 0x46414f48678232 0x2efc20c86d0853f))) (q (q (w 0x152e1b1854a8da3 0x1c22434c0ad0291 0x10e46b38e5f160a 0xa46e0826090d7) (w 0x2c1462c870910d6 0x21ae21c84790ae6 0x123c435836515a9 0x344c21c8479102e)) (q (w 0x116469c8ad490d7 0x10e440b8d1310d6 0x3ee07d805090d7 0x21b62328d6104c1) (w 0x214c3148cad17e9 0x215442b82f30ea6 0x303c5418a85000e 0x23ec3a286f7153a)))) (q (q (q (w 0x148439f876b0e76 0x18a642e884d0962 0x32401e801b0d0d 0x27940b481330272) (w 0x2bd2064c6a30d5a 0x1c843ca88719526 0x12c442487df0192 0x1bd40c340c990ba)) (q (w 0x114424586a112fa 0x183a0c3c4b1181e 0x50407b8c590252 0x286c155875310a6) (w 0x10640648c9305e6 0x1c42a88170c52 0x213442e84b11506 0x63c17c8cd48193))) (q (q (w 0x2872245c7411e96 0x339c74c847f00b6 0x342c245460f824a 0xa8c2ff8d7b0bae) (w 0x238c17382eb00a2 0x49430784f30ca2 0x2134258800705f2 0x1f0465c87c110ba)) (q (w 0x1cb437740c98192 0x175e0a080508917 0x1ba430e897113d1 0xa141108af912fa) (w 0x303c19c833f060e 0x20e4279851d081e 0x1b4c34880950032 0x282419f8307050a))))))) (q (q (q (q (q (q (w 0x5a433e86ef0672 0x1f7c355894913ca 0x12842708ae5181e 0x215c424835d1a42) (w 0x10e46b383bf102e 0x88632a8338812b 0x14468b838710d5 0x32421c8d67012a)) (q (w 0x1a74684409590ba 0x1f04110884f0de2 0x14422389731a2e 0x31b44f987de8443) (w 0x42430c46298442 0x186446f86288c33 0x217449480510442 0x3462314c095109e))) (q (q (w 0x11842708aed15e6 0x35045528aeb19f6 0x1f044978b251d6e 0x14400386030c52) (w 0x29d2314c0950442 0x44c0868e6f0036 0x4cc09c8c6d13ca 0x2b9434d873b0d56)) (q (w 0x221a32ac4b90cfa 0xcfc2f882a504b6 0xaec26184a50672 0x267c33e88f90dea) (w 0x1a4634d86990d42 0x215442b88491a12 0x1c52374c3bf000e 0x96c27a84f90476)))) (q (q (q (w 0xcfc63689e502d2 0x1bbc39d86ab0672 0x8ee25c867d15ca 0x8ec3ef80ef13e5) (w 0x1f041df88571092 0x2174314884f0dd2 0x16a454b4629812a 0x33e4084838e8dd3)) (q (w 0x24dc39d89108e2b 0x20e642784b10dc6 0x2132439c0ed00a1 0x217404a86291072) (w 0x1f7c37e8c6c812b 0x237433f805101da 0x1bdc47c873b0f26 0x1c8438b89371376))) (q (q (w 0x212421784b10dc6 0x3b6003885510ba 0x1aac29083c702d5 0x8ec33e8ae50e76) (w 0x25cc07787df0972 0x215c42480ed109a 0x143c13040ed90ba 0x29546ba81231ac2)) (q (w 0xe32314c84d0872 0x48c23282610a22 0x14407880e10e12 0x213c31484b10cfe) (w 0x3b604a885d01da 0x11941308511188d 0xfb40c3438d902e 0x23ec3a28bff0a36))))) (q (q (q (q (w 0x1a6c35183c1126e 0x42421981330fc2 0x12c442b8849071a 0x3b43e0809510ba) (w 0xcb40c183a8830f 0x30dc19f8169051e 0x1bbc39d86ab0672 0x1284241867d15ca)) (q (w 0x3e469c87df09da 0x4a468b870900a2 0x145442b8849019a 0x213404a87fb0872) (w 0x10e4436885d030e 0x60e04a8187109a 0x3ce41948aab00a1 0x213c08884fb18b6))) (q (q (w 0x12d433e41878ff6 0x8841c6c69b0d22 0x1c42a88571092 0x88641c884d109e) (w 0x8840998109030d 0x217407687c10306 0x60e209872a81db 0x189c23280d70e11)) (q (w 0x21ac29f8261070e 0x10e437f8bdf06ca 0x25407680c90ae6 0xaac02840c9800e) (w 0x61e37487a081af 0x88659a88531b8a 0x10f4384806f030d 0x2cd4429845d073e)))) (q (q (q (w 0xabe1578050830f 0xd4c003880d10a9 0x2cd44298221030e 0x100425080ed10ba) (w 0x254247826107f6 0x185c2a98d04812b 0x248c23085ff030f 0x180c49782ff0af6)) (q (w 0x61c188422180a2 0x116c2ff84610af6 0x14417fc2f3030f 0xf064578f388753) (w 0xbe40fe443389e6 0x96c261898e8907 0x2c322a9c339067e 0x205c69f850305f2))) (q (q (w 0x290a314c45b087a 0x1f7a348c61d094a 0x212411d86298c52 0x390211dc84f10ae) (w 0x13cc11d84b50dba 0xea442784330f82 0x324076885d012a 0xb7c4ff8714812b)) (q (w 0x2a1402887fb0477 0x254426842f0962 0x32442780ed10ba 0x10bc258823a812b) (w 0xaac0a0423b80a2 0x884250837110a6 0x1c42a8603125e 0x50611d884d00a2)))))) (q (q (q (q (q (w 0xbfa110c4fb11c1 0x1f0430c82210942 0x14411d884d0282 0x88627d8e728283) (w 0x17fc19485a50cbd 0x1bbc22e83390bee 0x31843b282f906a6 0x1f041b888530a76)) (q (w 0x504542884d0442 0x8ee00388550ff6 0x8ec25084b90c51 0x2a1442682210f82) (w 0x15120a0c7fb0282 0xcfc12c8791051e 0x309437787550e9a 0x18d2110c5a90eca))) (q (q (w 0x1a8c47d874517fa 0x8ee2b881330d36 0x32442780950281 0x183a04ac85d01da) (w 0x3cc18640ed85f2 0x235c023889e8283 0x18bc11c89e28557 0x86211cc941067e)) (q (w 0x29ca10ac215058e 0x1dea163c7210f2a 0x272066c0d3019a 0xeec0018247079e) (w 0x24544ae877b08ca 0x60462a42df8012 0xce40998285060e 0x1a8c37b8c0f067e)))) (q (q (q (w 0x5aa0c0c6ad02d2 0xbfe25f82c70d5a 0x142186c31d00a1 0xb3402841c5838a) (w 0x7460e88050859b 0x14218ec8e300a1 0xbcc02842cb8596 0x3d607a805085e7)) (q (w 0x142167c2cf00a1 0xad407f42d185a2 0x396072805081ff 0x142070c0e100a1) (w 0x3c402840e981d2 0xb16162805081e3 0x14207ec0fd00a1 0xbbc02841cb8396))) (q (q (w 0xbc6178805085df 0x142156c2ad00a1 0x7340284317862e 0x74e0e98050839b) (w 0x1420ebc1d700a1 0xad418143a99232 0x76615a81d88607 0x142190c32100a1)) (q (w 0x26d4028431f863e 0x151653e80508867 0x1422d2ca8f00a1 0x2d04028461994fe) (w 0x1b765a280508c53 0x142374caa500a1 0x28ac02846fd95da 0x1cae5b980508e2b))))) (q (q (q (q (w 0x1423f0cb6f00a1 0x2c74028483996be 0x220e5a3805090db 0x142442cc0700a1) (w 0x32940284887922e 0x205640a8050912b 0x142457cc6300a1 0x25bc02848c599be)) (q (w 0x23566cb8050919b 0x14246ecd1500a1 0x366402848df944a 0x238e693805091c3) (w 0x14240cc81900a1 0x37c402847e58fca 0x146615a851891cb 0x142476cc7d00a1))) (q (q (w 0x386c02848f1946a 0x23f6676805091ef 0x1422aac55500a1 0xad4082490198ee) (w 0x40e15a8102820b 0x142481ce6500a1 0xad4735490b9416 0x243e5b08050921b)) (q (w 0x142489ce9f00a1 0x67c028468f8d1e 0x245e6518050833f 0x1423b1c76300a1) (w 0xad4021491993be 0x246e15a893c8087 0x142243c48700a1 0xddc028418b8316)))) (q (q (q (w 0x247e4ca805086ef 0x3d8a491cc9300a1 0x3adc0284925856a 0x1e1615a87849253) (w 0x142496c94d00a1 0x2084028492f9302 0x24d66ff80509043 0x1421c7c38f00a1)) (q (w 0xad41ec41f583ea 0xc6618c805087b3 0x9320d3c1a700a1 0x1e74028424d856a) (w 0x3de07b80508f3b 0x1422f9c2b50be5 0x22ec02842c38586 0x12f625e80509177))) (q (q (w 0x14201ac03500a1 0x31c4028422d845a 0x77e15a81de9273 0x142188c31100a1) (w 0xdac028413f827e 0x24f650d805086d7 0x142016c02d00a1 0x83c028435186a2)) (q (w 0x1c463888050841f 0x152a2bdc57b00a1 0x61c02842b5856a 0x14610a8050830f) (w 0xacc5ce80791285 0x27646bb407983e2 0x7454f421586ae 0x1c44e454b803e)))))))) (q (q (q (q (q (q (w 0x291c16049419146 0x250e3c186830ef2 0x91a4a2c0eb1e19 0x1ec24a6c4cf09c2) (w 0x19723d8c0870b12 0x3cc2182c65f060a 0x2ae47a34951808e 0x1c146f487d90a1a)) (q (w 0x2e143e0862308ee 0x255633287290f9e 0x2e143e088351269 0x258e33287290f9e) (w 0x216440782db1229 0x76c669845512cf 0x1f5c003895512c6 0x6d414a896492ab))) (q (q (w 0x259675486ee92c7 0x258e5c289630939 0xa542d381b71a55 0x243426c815f123a) (w 0x19142ea8107048e 0x6d44b18329176e 0x248c4b3849d16aa 0x19943118729000e)) (q (w 0x1c140dbccd3170a 0x3c9c5a8496383b6 0x164a4b5cbb10b9a 0xe7c06083670536) (w 0x26dc0cb807b0136 0x4541548a010662 0x107434b8403122a 0x9e44b5880f1bf6)))) (q (q (q (w 0x2446588591762 0x236c33186130cc6 0x3714448411592c6 0x100c1cf819700de) (w 0x17dc12385350cae 0x11140048d9d079e 0x354c6ca84d71dde 0x45431587bf06c6)) (q (w 0xb643da429b88ee 0xef40e9837700be 0x28b40d6864b0416 0x169c37786f10aba) (w 0x14b4316829513f2 0x289c2c7885b0536 0x128426b85fb079e 0x36546a98d9d0f7e))) (q (q (w 0x2554004844506c6 0xa6e23b81150c56 0xb6605f808d02d5 0xe7a198c9f910b5) (w 0x1ec420288cf1eaa 0xb663fa88c705b2 0xcc416c8a090f69 0x1e3c37b86ad0e96)) (q (w 0x128452886350f2a 0xb6646385a90a62 0x1d941bbc6ef1411 0x224406a8d42877b) (w 0x189c21d849f06ca 0xe9c2bb81f100f2 0x1ec42c48a51103e 0x3bbc3b286ef0662))))) (q (q (q (q (w 0x207a03cc8c708ee 0x14e23b8a5100a6 0x18d426084ad0441 0x16a4612874d0f22) (w 0x100c482845c8443 0xd4c230839f0a5a 0x233c02983e90442 0x2416c819700f2)) (q (w 0x11dc777888f11a6 0x4543fa829b118e 0xcc43b286ee80a7 0x1ed203cc8c7010e) (w 0x231c03c82d9877a 0x14c21482d880f3 0x45414d88c700f2 0x135c3cb82d880a7))) (q (q (w 0x231c02984771dde 0xa029c1150536 0x100c6e2839f00de 0x65c29a4079920a) (w 0x14347a384d7083a 0x199423b8623048e 0x214c11087de85b3 0x88642b884910aa)) (q (w 0x8841dec84b13f1 0x1e2110c4a106a6 0xb64110845d087a 0x10747a384d71246) (w 0x188c12383e90a1a 0x14c0038665170a 0x14e08a84770536 0x424097867d0d35)))) (q (q (q (w 0x9dc06082ed00be 0x37ec64a85d304e2 0xca41de87a480f3 0x248c5c280790cba) (w 0x1c2da861b0bf2 0x108c1f183ad0942 0x1994315862309de 0x88620e856680f3)) (q (w 0x14bc29a8079032d 0x1e633286230442 0x1fec42789071099 0x40216cc3bd0537) (w 0xa6c3158431097e 0x1e4279850b05b2 0x1e65c286651246 0x4064aa811500a6))) (q (q (w 0x3a8415d81ab0411 0x267c51680670456 0x220446188c10f5e 0x27e441a86ef0de2) (w 0x122c50441ab852a 0x24d40d588530f42 0x2e1408083d10326 0x40608a8955000e)) (q (w 0x6ae08086ef0661 0x99c1f785b312f9 0x8262d486c51d82 0x32c4be835514f1) (w 0x38dc76040cb84ce 0x1a743b5830f0d8a 0x18b437886f30976 0x6ac47d8eaf0662)))))) (q (q (q (q (q (w 0x223c46989550a2a 0x231c2d480531146 0x456080885b022a 0x6ae14c82031411) (w 0x17ac15d89331015 0x1d9c3aa82b90376 0x385c02042038e5a 0x1b3c60886bd025e)) (q (w 0x1e543418e391dca 0xcfc14282030c5e 0xae40dd853b0b52 0x1cb43aa869b0dde) (w 0xab418b82ce8083 0x80e24a81608377 0x14d41108e310115 0x1f147bb422b8a16))) (q (q (w 0x75c07e803908ba 0x942133c92d1122 0x197a128c3851b56 0x11fc2e6857d05c6) (w 0xa6e1c284790bee 0xae624783d5103d 0x1162100cd3f0401 0xe8c1bf84390572)) (q (w 0x309458086328573 0xc3e21c8bde85b3 0xc72182c5cd0609 0x1e142ae431785e2) (w 0x116423085fb01e6 0x207c48d8da48663 0xa44297887f0b72 0xf8e33189db1bbe)))) (q (q (q (w 0xdbe4cf88fb06dd 0xe742f980290699 0x206c6ca843d079e 0xfbe2228d2506c6) (w 0x117669f80e7075d 0x10e400989570a71 0x316474b80028027 0x344a009c0130872)) (q (w 0x266c123448b9932 0x4c26984c70872 0x132426c8b4a8027 0x8f611e8b94892b) (w 0x83a010c0ab0041 0x65447e40ab824a 0x127e29287f4841f 0x9ce4cf893704e5))) (q (q (w 0xebe07580df075d 0x13be42781ad1371 0x157c31c83bd1165 0x225c25083630b16) (w 0x77c308884f09de 0x77e44b858b06c6 0x13be2c781cd0abd 0x22c22b3cb591161)) (q (w 0x353445943018602 0x1d4c45445779162 0x213c2bb862b0b0a 0xee22bec8b10602) (w 0x16d607a838f1216 0x16d445480d70bad 0x22ac07a81870942 0x16d64588301000e))))) (q (q (w 0x175c09d8c7905cd 0xa5400388ab01ae 0x225c2588301109e 0x15dc458857d0b6a) (w 0x22c22bec567114e 0xbe42be88a906e2 0x3534458457d9162 0x213c2c288a88b6b)) (q (w 0x22c41b883010b6a 0x25a40c388968b6b 0x229c25084b90962 0x22c417c83010ace) (w 0x30f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,9798992004),(3,2040039),(4,163),(5,119860593524869),(7,68727597736004),(8,981900731069595794),(9,15101255893),(10,119860593524883),(11,1031448572636569773),(16,8322211925),(19,515044718053547161499015979150),(22,138546787024920),(24,136903425990740),(25,118211795525765),(26,15504023604),(31,108209191496116882018344967),(32,2535563674878353783833531370504217),(33,1139537709519003701),(35,139102516093015),(38,114362363994247),(39,118211795296391),(40,70124191552762044386181172),(41,1013427024348479608),(43,8560329701575210754183),(48,8302034749398522765457),(60,616563056637827092825131425817),(69,140752925212891),(71,68727597604893),(74,1135044006570106920),(75,1013432526067826774),(76,62870636581019528467644549),(78,8707854109071897763973),(83,515044717463179285298995593348),(84,13209409044479287631951),(85,118207768854580),(86,756688860172288040),(92,954847243776589908),(93,1049456924771401865),(97,101166210342935),(100,9298280527665604337704),(101,3969702804967100015449876256326339877921046572),(102,123709487751315),(103,626464763342024317485643481222),(107,1466420),(108,120960574529670),(109,1139534965237276850),(112,84122639949876),(114,86321663205428),(116,117107988783156),(118,9187514498681872384153),(120,84122639835188),(122,117108257234996),(123,86321663098932),(125,117108525670452),(126,117107988668468),(127,5756068780064155664437),(128,9187505493127657062520),(129,954848893111279669),(130,954848892909838389),(131,1139547609889358012),(138,8412728699896892391544),(139,7708187255893969360901993266790466),(140,8120885333),(141,25994340227052891329839108),(149,563016480384786461),(152,3394583760612538630152),(154,1771072098453726347272),(159,7342632892738548441140),(160,1013427027905290373),(162,548888),(163,1139547055904981088),(172,202317388062737),(173,66499000721092221556990084),(175,1139537164662710374),(179,3984960646213588557860),(182,1040449725516660871),(183,126034206426482089140838406),(188,66800826099900788803485832),(189,1013422626637553797),(191,262466260059102798556430442500),(192,15975443376066183536665),(193,68725987049549),(195,64683176616085146330382388),(196,1044942876897771655),(197,9335083926778113228852),(205,762603103169222970812621963268),(206,1031448573777354916),(207,125906699231284),(208,153937466613785),(209,1603340847749865477),(210,1711436586065551445),(211,76473007717344430653481012),(212,1139534415615705294),(213,68726724927505),(219,139104932864212),(221,842263300809064500),(223,123709488201863),(224,10773132750418941878276),(225,9298113844446847803421),(226,95119098552372),(229,92919806599220),(230,125905424130100),(232,828757449729155124),(233,125905692565556),(235,125905155432500),(236,774711505958502453),(237,138555177050236),(238,1026915284316102788),(239,75264081843659110106169397),(240,8191322731717904769169),(242,1612345298024521769),(243,118209849327769),(244,1324083581899038726),(246,9445746396612466548881),(250,8707894651364148551732),(251,6491064351629503754819440832929817),(252,1035923583082487942),(254,828760198239912071),(256,74961518342852483327508600),(257,121508518396059),(259,2924585),(260,4237642542518107394413034388404828984739987497),(262,138555176222816),(263,8301863579623105798196),(266,12545173134338767101957),(270,876630),(271,9150233644883486949438),(272,15101280465),(274,118209849376915),(276,1130507421997170850),(277,140752589611168),(278,101166211055668),(279,1612356293946564646),(281,69219268278169971719422105),(282,102266259734690),(284,114859760166774358537576493),(285,563003285909479446),(286,1603336999258169389),(291,14631420108),(294,4787215711312213236697871265628213),(296,1040449725382819993),(300,1612464595372122159),(302,10551960975468025602070),(303,14020912673430744506413),(304,981897982156013608),(305,108209708004950944006864902),(306,693278460969286710314831962137),(307,5111781307598568864144280559484980),(308,124825649438156246720233486),(309,76473118411317473239703705),(310,68726724927529),(313,229254349103157),(314,4612240021110173220910),(317,1031445275242373267),(319,64987105338097116107686033),(321,1657381293090275375),(323,17614238573116594117520286645661917188),(324,1333121018059104264),(325,1117015317564457080),(326,169328347521029),(328,16980386011),(329,3022889),(333,127008492937423),(335,756672915240050728),(336,123709488275606),(340,14429642884),(341,558512881428783188),(342,12550823988),(343,12013690932),(346,70126147137343278393008181),(347,3394439627833014984716),(348,5030612053289390184435375859105912),(353,8449505093355159363636),(354,103916265185332),(355,237502900961365),(356,959350843269759108),(357,846777896961998900),(358,828760198978109492),(359,846774597487591476),(360,846777896022474804),(362,7708187255893969360900892949757981),(364,37782916823603376103792708),(367,8707876630915104030866),(375,12416524340),(376,12416393268),(377,16711622708),(381,123709487784083),(382,9298203974172413665476),(383,68725181227020),(384,963863239258472534),(385,1116994423688986677),(386,9150625515234062360766),(388,9335178530960543686844),(390,103915459944500),(391,14430150863),(392,950360687451996212),(395,104463873523764),(396,8449626711987856973876),(397,1139514621251829917),(398,104465953898548),(399,139100905906228),(400,139100905775156),(402,563003285104361501),(403,563009333559107613),(407,1013431426018943109),(408,4787215709498566198806902069207093),(410,1040449725516685447),(411,1130504672009945140),(416,1135044010865295384),(419,117112082473093),(421,1040432680938971271),(422,896305396087570564),(423,950348591616016516),(424,7895895596213285339188),(428,1459212463857246217),(429,30225949706237499448532996),(437,117108995465268),(438,1040449723772059783),(439,229256563884085),(440,16711983257),(443,3407889),(445,1468220762757849094),(446,32040297760945562395926534),(448,7268872950136102240388),(453,138552828133500),(454,695760084921420339375214444597),(455,101165137297460),(456,1035945575865442438),(457,16711983329),(460,720662262310944901),(461,140752925188311),(464,4612172460519632625751),(468,138003004563508),(469,15053020595190753755202),(471,7563894739682481840262),(472,557140121105158535093331165341),(473,932334193106534532),(475,15090697708023262289945),(476,84122774044758),(477,123709890871453),(478,68725651185705),(480,6198529394963695075353),(481,7464194160325571712986632149139500),(482,1531292599292960850),(485,8412152194057900466201),(487,8302016733900568805522),(488,136904298463389),(489,1076480171736342663),(492,8449626711985977663541),(494,2751668241),(495,7859245309593845407878),(497,42041865971324218356250803748081696821),(498,8302030245798761267240),(501,959353042293014660),(503,4706086072595375122592780919177269),(504,2150158271677700482952799449350159),(506,202317387915335),(515,131406069620886),(522,959367885968556165),(523,262463237929012188375112933380),(525,117108525670534),(531,8302034753246612136081),(536,8412417927876459175964),(537,1139511871331794996),(539,1540282755445891091),(545,77379554481053723746508840),(546,125909182669013),(548,5903665252851260752018),(552,841883855432555732500256227353),(554,1139528367697231896),(558,66498779315106999467942022),(562,14698602646),(566,1391681012522197021),(568,67103315818233075869073553),(569,8265145763751085457574),(570,12986944727638283509791),(571,123709353992340),(577,1121494174018994311),(578,208915598663771),(579,1139514620916285492),(580,8120606756),(581,7933059332778235560071),(582,124826092304153396034289690),(584,76170591736445543856177300),(585,7140250064340820585500927364603929),(586,9335065932723656384674),(587,1004420378876600466),(588,8338914727846705537171),(589,89467521215953768823463944),(590,1139528367697362984),(591,1117010369560412188),(595,123323420585954960468361245),(597,13208359705767049830470),(603,193520556679197),(606,9335083949869669654580),(609,175942530408493),(610,131407076188334),(616,139103053660317),(623,139103053717710),(626,8265105231898758266933),(627,9298167940976609992911),(629,1135030266232471708),(631,1062975419295539252),(632,207263780560921),(635,963886878691368984),(641,950348592085876873),(642,123709756727446),(644,117661972586617),(649,123160269340877),(651,262470492258846274375257702404),(652,70126147096801535897665589),(658,963886878959804444),(659,70126147137343278460076165),(661,8560316192426536075462),(668,1013428127349883027),(671,15436906723),(674,103366442385460),(677,12545173125540526235653),(679,29059375129),(681,792374716341868812860834463797),(682,1153060607123234868),(692,495455339148984400),(693,127005942497455),(694,954848891298914397),(695,391835709650182152),(696,3221430294),(697,118211795779732),(698,68725181423645),(699,963854441219293270),(701,990909028358987828),(702,963858841211961430),(703,2150098845114984423567428923088900),(705,67103426737417438857805974),(706,9298122839000980299817),(707,122060220833990),(714,1031441426616230041),(715,1134992875185774633),(716,114859317102700197466578997),(717,68726255484969),(718,1013431975707672733),(719,1387213151184011317),(720,21475344401),(721,1589824000480419869),(722,851275997957562420),(728,8449568166842102784136),(729,14021128846212858519629),(730,963854440950579253),(731,307042076661112988414421516332),(736,454900949316927529),(737,138554371571884),(741,2515281262251981731508037960089628),(743,1139537163924217958),(745,131407076245678),(746,140754468593854),(749,127008023134361),(752,1026938368556441641),(761,702645114753835061),(762,8560329699925473673366),(773,1139533865389334624),(775,8486502191233519386777),(780,136900204724276),(783,2535605765745977991584529250631724),(785,140754200305883),(786,77380587539282836839481501),(788,846777894210412596),(790,68726725247017),(795,1013393487095955480),(798,968391028141891716),(802,1153060608264356014),(803,9187437916593593720977),(804,6198669009303070220328),(805,1878069770264682532),(807,136903425425432),(809,229256563826724),(810,2535563673064448505045127094575129),(813,8412724172654006149161),(821,8560320698774472671368),(822,14647012049144898576388),(823,1769950938648330244),(824,1134975281656963095),(825,107602256925265673247678500),(826,1751958533056086060),(827,1823994134176776196),(828,1842008532686258180),(829,8276203673190378826876190141726749),(830,229256563753013),(831,68725651447861),(832,563009332754137117),(833,3547445),(834,7140101464690230811781161137020953),(835,19948751844240868136501252),(837,3252489),(838,3350793),(839,5608481308422950846488),(840,68725987065947),(841,37782843009597785174777881),(842,126041880934135517332611125),(846,3449113),(848,3514649),(849,3547417),(850,1535786853339668521),(851,3416349),(852,3394583760615424368652),(853,3514653),(854,3547421),(855,3383583),(856,202317522370607),(857,123709488251078),(859,5030347102987121300250046021148697),(864,3350823),(865,8560320689428623818916),(866,1657393389731881001),(867,1044962122310762628),(868,3547433),(869,4237604392511168465614293986215336967884095532),(870,14499618272979467206722),(871,1783483730447679532),(872,2150175605558518039840402687705092),(873,1819512527466643500),(874,1842030525603495980),(875,14942340130748496445506),(876,3252549),(877,1026943866785669161),(878,959382182505422900),(879,1135033011521355909),(880,74957828471584446353129497),(881,186923486994517),(882,9187446931490168127641),(883,13909889992597787615285),(884,828760199582089268),(885,1261055727171215367),(891,3547457),(892,3252551),(893,940872212699876090360445288497),(894,76169374120717993496444980),(895,125908511531156),(896,1837514832556367876),(898,1139547610023633044),(900,756685010740740136),(901,9187482952591276712086),(902,1585320401457291293),(903,1751958533391613983),(904,959370085729984564),(905,616563358463458137058183422100),(906,1139514621251829812),(908,22884630576),(909,1540284404982276118),(910,1076464776895651990),(911,53332622835729),(913,62870046267194771252543621),(915,29058572324),(916,17181909221),(917,9445872480361213345844),(918,229256563826741),(919,3689691126247949647876),(920,756671263690522649),(921,21475344431),(922,1603336999258398788),(923,3407913),(924,68726725246993),(926,2150190453584585897409895756611588),(928,53332622934064),(929,1008886589873487968),(932,15385071001765033975876),(933,3449189),(936,999917328870350995),(937,16711983288),(939,4058770141607283261478),(940,544996034964398118),(941,175925014814737),(942,7342632901535245418628),(943,8523395679379461972100),(944,120410818715796),(945,9150616468997178064948),(946,1878118152534990949),(948,3022969),(949,3481969),(950,828750302635278469),(952,36573917216993208019787782),(953,120960574595205),(954,127557309071495),(957,123709488251030),(958,1279072877815259165),(963,1153045213960839328),(965,137454121820307),(966,991280),(971,1013431976714281105),(972,108206535583841319622860898),(973,237502901035100),(974,959348643239198744),(975,141303955152937),(977,1044962122311270535),(979,1139547609822363810),(985,69823399142078709566185604),(990,1044958823239434373),(991,9298280535365206507668),(993,1044962122311172231),(995,762603103169222970812622249990),(1001,954816453692547156),(1002,20670996533),(1006,1121520016501145624),(1008,828756900309024820),(1010,68915560921577844452261940),(1017,7674566190327542120497),(1022,123710025089228),(1024,7933032305682778603656),(1030,563006585048891460),(1031,1139537164663185614),(1034,136901949448244),(1036,689132665597231156),(1038,193528073035870),(1039,1117012568181407864),(1040,139103389237300),(1041,1121523861839151144),(1043,186922815889437),(1045,70126184003809825900249221),(1047,139102516387973),(1048,8560320682279919001733),(1049,1153060608130375893),(1050,68726255165481),(1051,896320791397974151),(1052,101166815035444),(1053,14647975838707012018180),(1054,8154429271608770404392),(1055,8228229759804418359336),(1057,3121273),(1058,846777896961876020),(1059,138003005079700),(1068,139103322169534),(1071,58492928527098742616017172559378890792),(1072,562996686222655517),(1073,968387732492722311),(1074,13578406980197492211757),(1075,963862687354888232),(1076,50780788071050128370204712),(1077,968391031161946152),(1078,6789203547829985910836),(1079,563003286044205141),(1080,14021056788618216644637),(1081,86321931657268),(1083,1116976830361927800),(1085,123710025072775),(1087,140754468700333),(1089,1022420481855488052),(1090,103365100077108),(1091,117112082309172),(1092,9298285049411872227550),(1093,139104932577454),(1094,9445872501804441968788),(1096,1116972980930379896),(1098,64382089098034530724585524),(1104,9445872513899338244253),(1111,9335174022959849553972),(1117,8449568153646620778548),(1122,828750302635139124),(1125,1139547059529613432),(1126,990910129816969268),(1130,1031445275242340404),(1132,756688308402839592),(1134,6198813155830515793960),(1135,1031425481348718644),(1136,968358592548855860),(1137,8449437545957482864692),(1138,6789203554976811491380),(1139,14021056788617746849869),(1140,995412629462950021),(1141,3416421),(1142,118211795263540),(1143,423386198426460182),(1144,101166076821556),(1145,3579060201952221798408),(1146,12618009843414641926169),(1147,66498779337645338905329716),(1148,3383639),(1149,3416445),(1151,4612235516962065334364),(1152,7859209280796557885492),(1153,96217536315444),(1155,423386199433142297),(1156,51682885181459),(1157,125904350126132),(1158,103915594154037),(1159,76473819184907197804101684),(1160,12987264485961411256360),(1161,91269733990452),(1162,123709488226454),(1163,55617007907890002828402740),(1164,1044961022799028276),(1165,860291444220592181),(1166,139104932954332),(1167,1139547607271751732),(1168,1612349146651205702),(1169,17181909044),(1170,5756068781163868618805),(1171,122610378547297),(1172,7859159753297231028276),(1173,139104932823228),(1174,117111142899764),(1175,959370087072161844),(1176,554660008236449403129098764424),(1178,16711950388),(1179,3416405),(1180,1130504672546816052),(1181,1049422284114919448),(1182,16712007732),(1183,1062975421309026473),(1184,116556286443604),(1185,207263646523397),(1186,59243416400322270162124933),(1187,127008962699430),(1188,3514721),(1189,2892097),(1190,121510330744989),(1191,1873550777609060432),(1192,139096341798942),(1193,3449173),(1196,140754468831420),(1197,122060220317831),(1198,123709487759495),(1199,139103322210492),(1200,120410953269398),(1202,176478394687529),(1203,1139537164663185593),(1206,544994935452770372),(1210,1585389670891225168),(1213,2891897),(1214,262470492037476332793191841836),(1217,968383332164452484),(1220,120960709206164),(1225,1139527817807241364),(1228,101715093651496),(1229,123709488251087),(1230,8560316187477793636484),(1231,3416373),(1232,1153045214430683343),(1233,29140413784086),(1235,1564793),(1236,101167016362105),(1237,1116976830026424440),(1238,999920077985456290),(1239,117111746961555),(1240,32644723813279780942716964),(1243,12819202210),(1245,3514709),(1247,9297843613625530097688),(1248,1153045213960446097),(1249,108210888628097960200814670),(1250,991294),(1251,8120606770),(1253,175934209933462),(1254,105016045478050),(1256,1031448024155627655),(1257,3383655),(1258,116010826121366),(1259,9335052421375286984858),(1261,139103322153148),(1262,828760199515095190),(1264,2793593),(1267,12349366422),(1270,6778429481),(1271,208915598712924),(1272,1017935026518900883),(1273,117111746961556),(1274,16712007833),(1275,720660063086346385),(1276,2621481),(1277,2621617),(1278,130856783601854),(1280,1044958823038181538),(1282,238717171281461256),(1283,119996218165282677155110930),(1284,2621457),(1290,3579091739247999762454),(1291,684600476050317336),(1292,122060220833942),(1296,9150598491985956544632),(1297,25502392427),(1299,9298203974172413624516),(1300,76171071437359852419358856),(1302,3449129),(1307,1139538264443338957),(1309,13134545706772720951337),(1310,124259512500402),(1311,2809904),(1313,563017030140936284),(1314,7637834838364650610821),(1317,1116958684795887703),(1319,3579091739247999860806),(1320,9150598491986426708088),(1322,7859069664260307075112),(1323,1261144243159359513),(1324,4161183794),(1325,544988887064502289),(1326,21475344425),(1331,1585328099045417054),(1332,567041223198826934165619024005),(1333,1139532216055480416),(1334,153941761531912),(1335,193520556818449),(1338,1787965337157812228),(1340,1603350193733673028),(1341,18791718937),(1344,1612349146651058246),(1346,68725986992181),(1347,1878069769794920477),(1348,1711436585126035539),(1349,1878069771338817604),(1350,14610298737421724516418),(1352,176480005750876),(1353,208915598639187),(1354,5760466798533574741494133942362129),(1360,1878047778421514276),(1361,10134429721),(1364,224857241894961),(1366,118210788794515),(1367,1135032458744864809),(1370,3407920),(1373,1044962122311327951),(1374,1013431976714248337),(1375,2621631),(1376,34088081891350),(1378,1531292598621872157),(1379,1026906480504545308),(1380,140754468847806),(1384,62871743399174749788635270),(1385,11807042237937737867281),(1387,3579091736498750930966),(1389,3506217),(1390,2891817),(1392,1540281106178498585),(1394,235303877705781),(1396,21475172369),(1399,1564844),(1400,841883855432596268745663037465),(1401,138551150108828),(1402,1531292598487629853),(1404,2150128559605231334346751075393563),(1405,139104060407996),(1406,117657945956485),(1407,70126220789195641760039074),(1411,14430027923),(1412,1117010915222388856),(1413,954810955395702807),(1414,544757999374593286346489528452),(1415,436899746758729750),(1417,1031445275242807444),(1423,75566055071188231870718099),(1424,22542404493320),(1425,1153060607928934560),(1428,1135030266232430748),(1429,963853893275656326),(1430,828750302903738501),(1431,208915598884965),(1435,1013422629388877957),(1437,544987237797478422),(1438,8412399899737007513685),(1441,8301863581822666064020),(1445,981902929958592674),(1446,123709488152726),(1448,1139534415548571810),(1449,1711436586065502237),(1450,1139536064413335652),(1451,1711436585125978141),(1452,16711950489),(1453,131403989008559),(1454,1153060605177249967),(1457,1612349146651205670),(1461,137453852549183),(1462,29058646064),(1464,1612345298226036774),(1466,2150158270771006118244577152737324),(1467,954848893111279751),(1470,1040449725718372514),(1471,563005484933038128),(1472,140754267390015),(1474,2039977),(1475,8120680465),(1476,8560018917463640047748),(1477,123709488152729),(1478,1878069770868924493),(1481,563009332753801245),(1483,1139536065151541458),(1484,207265190248496),(1485,21476212880),(1491,16980582632),(1492,169331569106989),(1496,139104194666711),(1497,193520556802125),(1498,229253879201845),(1500,9224407986828687663266),(1503,15053020599039849799746),(1504,1139540462862303411),(1505,1585320401323122719),(1507,991273),(1508,936862535100989575),(1509,24696938544),(1510,8120377352),(1511,1585320401255964703),(1512,153933708468243),(1513,8560316187477793742984),(1514,130307430523052),(1516,202326179184688),(1518,991249),(1519,14430126287),(1521,139102516822221),(1522,14647975838707683155993),(1525,24696938576),(1527,195729983045699),(1528,1585335794821406800),(1529,25503432811),(1532,1878069770869022805),(1535,208915598639163),(1536,208915598639149),(1537,1531292599292960835),(1538,32946955232168386186657838),(1540,262472305868950137102397882384),(1541,127008492937429),(1543,8389361709),(1545,153934379556869),(1546,563016480653590596),(1547,544994935452770340),(1548,8265109703064537825376),(1550,13209454080476299665487),(1551,999917328065257639),(1555,563005484933038097),(1557,8120377366),(1558,123709488251015),(1560,105006917615652),(1562,108312969494662),(1563,21475319839),(1565,9298285049410932687038),(1566,10920927381589449711621),(1567,127008023158934),(1568,28789907478),(1570,1040435979473830023),(1571,8191336271656999207062),(1572,130856783429755),(1573,175925082054687),(1574,5679337159514505195038022410952729),(1575,76170591758968490734878868),(1578,3910993502291873857566),(1579,130857119236286),(1580,14430126215),(1581,4160954390),(1582,9335169515514481582200),(1587,1657393389127729200),(1589,1585335794821480533),(1590,1585335794821480477),(1593,436900846270357512),(1597,436900847076155474),(1601,1116968032187777040),(1602,127008492937366),(1604,127557309087877),(1605,8560316187478465282246),(1608,9445872513898734149794),(1610,131407076245695),(1611,1153060608264618190),(1614,112713230590085),(1615,14899929223),(1619,66526963810396),(1620,66526963794000),(1628,17181909145),(1630,21475205137),(1631,1585320400517718047),(1633,14698602694),(1634,881501563282706316697627066372),(1635,3407993),(1641,139104932864184),(1642,828750302635262097),(1644,1035950524204638342),(1646,6198795139782940852264),(1649,1711563579859968068),(1651,122060220809369),(1652,563016480385122333),(1656,968382783885197465),(1658,16980582629),(1660,3579082729299630088214),(1664,123324010841229073163264048),(1667,9335178527112722612397),(1669,6198813158030546354216),(1670,1585320400987488287),(1671,2535563671855448907461402672087084),(1673,118211795796118),(1677,8265136760400524206236),(1679,120960574963781),(1680,120960709206212),(1681,9445732866023583219874),(1682,125908847075538),(1684,118211795796103),(1685,1603340847884836900),(1686,563003285842878486),(1689,8120508433),(1691,20736843798),(1692,120960574963845),(1695,120960574529669),(1698,127558852821199),(1700,3579082729299630088217),(1701,1031438677165801605),(1702,16980582553),(1703,887310291930628229),(1705,125908377288852),(1708,262474421489161483201370275844),(1709,1062977070777933988),(1710,463924093772226582),(1711,23958298660),(1712,118211594543254),(1713,139104932839614),(1715,117112082899092),(1717,175926021529617),(1727,22817710147),(1729,1153058958997176526),(1731,139102651064525),(1733,1139528917520195737),(1734,1044962120297414791),(1737,123314344747336099095494722),(1738,125908847075476),(1744,125908376821907),(1749,936857587298803845),(1750,138554371571901),(1751,968375085223190663),(1752,202317522141225),(1754,127008022667411),(1756,13208904638571102101542),(1758,1062977070777794597),(1762,959381083127947397),(1763,1585320401323089951),(1765,125908847091925),(1768,16980582584),(1771,139104060448988),(1776,33551491928950896100589612),(1777,169328750534692),(1778,108209708004949294739423238),(1781,123709689569415),(1782,1153060608801079458),(1786,122060220711065),(1788,123709354033357),(1789,16040902799),(1795,4058770140504751734825),(1796,193520556744781),(1797,139104932864153),(1800,1126026365982359730),(1802,139103389237426),(1806,462804790350093481308189430282135533568004),(1810,9150287690829337993309),(1811,69823804902881143901438114),(1812,139104932970718),(1816,127008694296791),(1817,22885687344),(1820,20670013493),(1821,9445872513898734256301),(1822,1022438075987951764),(1824,193520556818509),(1826,9150292209824074612856),(1827,1044948926157881479),(1829,130857387729111),(1833,32038674249289998237229062),(1835,1008926177124515936),(1837,14899929235),(1843,122060220833945),(1850,1126030763625906338),(1851,120960574496901),(1852,990909029970133125),(1853,828750302635253896),(1855,66526963793937),(1857,202317387915312),(1858,7859141725702904152197),(1859,136345281011742),(1863,7933059319581075726472),(1864,137454121533523),(1865,968375085693083784),(1870,1450105),(1872,169328347815977),(1874,1044949476048052369),(1876,229254952820777),(1877,97318457409577),(1879,1711436585126027349),(1881,119688268305299409180672066),(1882,1873633792481746969),(1884,262470492037476332793191866414),(1885,186931137445973),(1886,127008962683044),(1887,262472608100405034161413668908),(1889,1783483730783207455),(1890,123323420671528301392281666),(1891,15089828501747556081668),(1893,208915598770235),(1894,2150175605558518084890695901233196),(1895,1116958684124225559),(1897,66526292205593),(1898,59485184138905807599756631675460984836),(1900,139103724904655),(1903,1139536613564719249),(1904,391842307055493139),(1906,93091199274969922682601478),(1907,1117018059966947369),(1909,1153060607727730850),(1911,1117016417612955768),(1918,68727597736028),(1919,139102516387987),(1921,1116976278525370391),(1923,233653603762224),(1924,7464813188071975750609224841101335),(1925,108209708004949294739423255),(1931,1134975283939172377),(1932,436896997979709465),(1933,9445872513899338105005),(1938,193520556802065),(1945,1932097572630618143),(1946,262472608100405034158728986628),(1948,423386197285609494),(1950,9335169515514951745656),(1954,1044958822367002760),(1957,11275468849),(1959,8265100695865148883040),(1964,1265563178176503830),(1965,633901773896604306773737439446),(1970,1153045214564942029),(1973,1612345298226176079),(1974,1012738318503066872746860396548),(1977,990909029164490905),(1978,981899629007347752),(1980,1585320401255981085)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753176 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c417c857d10d9 0xb1a2b3c5b501ae 0xca407a889716da 0x159c1dc831d071e) (w 0x22c42da82f9030e 0x15dc180884f052a 0xc064398150830f 0x61c4e283290639)) (q (w 0x4841a888f08acf 0x213a1a8c1cd0ace 0xd460c38351178e 0xe22b3c0ef1aa5) (w 0x39d40ea855d04aa 0xf7c1a685fb0073 0xe7c20183830802 0x17dc6d0850306c6))) (q (q (w 0x13416141d58012 0x160421c81d50722 0x140c1b1839f074e 0x24c212acda10012) (w 0x5242ae81d9002e 0x114c27084d307c2 0xe4402a805914d2 0xe7c1d385810872)) (q (w 0xf64004850306c6 0x10ec0ea801104aa 0x5e2ca85fb1b42 0xe4402c89b705d9) (w 0x216c13688da80ab 0x9342de805484db 0xe440268255002e 0xe7c2c081d50022)))) (q (q (q (w 0x17fc1b18595074e 0x140c21c843b0bf6 0x13b200bcda10012 0x12e41de405587aa) (w 0x236c45e87f503ab 0x15415a858b10b6 0x368421d8017079e 0xf5c2e142558012)) (q (w 0xd8c0ce893f0392 0x2222161c0170bf6 0xd3600883fd07f6 0x95407789f30e26) (w 0x2400b83cf0bee 0xb0c21c8da10876 0x2e1fc800a84ab 0x1edc45f8a5b1025))) (q (q (w 0xf541a642c39166 0x2400b83cf0bee 0x9543018da10876 0x1f1c2f781e4869b) (w 0x1dc21c8cea10576 0xf6642888b71172 0x19f2140c2810505 0x1dc43ef42838972)) (q (w 0x1dac5f582830fde 0xf6430387790efe 0x1dc446844ed881a 0xec27688d710ba) (w 0xad47b9834f0b02 0x5141b1834d1cee 0x2400b83cf025a 0x95612a8da10876))))) (q (q (q (q (w 0xe8c1eb83f90021 0x17ec1b1858f127e 0x368400485030876 0x28dc00542b5802e) (w 0x2e2fd83a30a32 0x137c1eb83310611 0xc2621d85f70022 0x1eaa198c3310c85)) (q (w 0xd36023884f1a66 0x8140f1812100b9 0xa5c57486f1145a 0x216c3da8039069e) (w 0x15740d68439069a 0x17dc19884530bf6 0x181c14b8b988073 0x176023884f0f56))) (q (q (w 0x17943b786f715a5 0x17442d87b5052e 0x107c1fd80390b4e 0xe5c18483fd07fe) (w 0xd8c12a800b0b16 0x103428184390bee 0x368421d8009002e 0x12f473a400b856a)) (q (w 0x441fe83fb1112 0x235407a83d50e26 0x5c1e782b50016 0x17dc2fd843b0872) (w 0x2e6d083630012 0x11c2e78391109d 0xf545f5842b1652 0x274c3c18683081a)))) (q (q (q (w 0x181c3bf876b0eee 0x1fa414188b2802f 0x39fc3db4039914e 0xf6430387790cfa) (w 0x5c1cf838309be 0x91a00bc03b0942 0x11142698deb1792 0xc0398d2506c6)) (q (w 0x17600583471b42 0x1f6a102c41f1791 0x146c27d88130506 0x81426f803907b2) (w 0x181c3bc87811292 0x12840968145002e 0x363200bc0730076 0x123c02a40398b02))) (q (q (w 0x218c23f839f09be 0x9560398123070e 0x2f410c4017802e 0x8cc00b40bd829e) (w 0x1cc01c86dd0012 0x3684001805d04aa 0x2c2b38d25068e 0xbd405e401786c6)) (q (w 0xf5402c805b0856 0x9ac2ca83a31652 0x17412a80730b1e 0x34941a38da10006) (w 0x2f61b1800b0ace 0x204414184fb129d 0xbe445e87f511b6 0x19a40454233830e)))))) (q (q (q (q (q (w 0x123c119875304d7 0x1b741fc84df048e 0x95403980390942 0xd1c6d0800300ba) (w 0x103400b83630ace 0x8ce0058d2507aa 0x22f426f81d511b5 0x2a5215ac85b0fea)) (q (w 0x1cfc356876b0502 0x234c27d851d0e8a 0xfa420f87b51022 0x233c3fa885b056a) (w 0x8cc1d1858b117a 0x1b740968145081a 0x61c03980390942 0xc02e8255002e))) (q (q (w 0x159c69283471b42 0xe605e83630016 0xe7c2c583830569 0x5c05e8039074e) (w 0x3684001807300ba 0xd1c2b383630dba 0x182a005c00b1a4a 0x10ec008401789aa)) (q (w 0x16441b4039887a 0x8ce4db8658817b 0x81212aca4b1161 0xef446d406f80de) (w 0xad62db85e4840b 0x1bd44fc8a091905 0x1f5c02f81390d42 0x3a400143098016)))) (q (q (q (w 0x99a198c6ff11da 0xe7c26a8a510706 0xc241b184450442 0x15ec2ff875c84cf) (w 0x99c496839f1a4a 0xd8c00484450442 0x275422c43478612 0x16e1b1805900b6)) (q (w 0x2402d890108c1 0x16bc143405b86c6 0xc9c192823b0e82 0x2bec03288db0972) (w 0x223c0d685511642 0x151414a88bd11a6 0xedc25b867a8477 0x43434e8949140e))) (q (q (w 0x27e42b886f10dea 0x20e2143c85b052a 0x236c2b887150212 0x216c14a823b064a) (w 0x3ec2c7840d0fea 0x16c23083a3073e 0xd8c0048dcb1162 0x22f4184800b0fae)) (q (w 0x1b84458405b868e 0x2c3eb842d0872 0x16c2508347117a 0x128452587408477) (w 0x22f414a805b064b 0x31641984327868e 0x8ec19388b1068f 0x62c1f08a288477))))) (q (q (q (q (w 0x8ec42d858f09de 0x16e184836300b6 0x14407e81891121 0x36b412482cf0e22) (w 0x2242028c3e10b86 0xb3c38880fd1c8e 0x17f4028863b1e7a 0x163c0e684ef033a)) (q (w 0x1d02028c30906c6 0xa54192418989e6 0x99c02888bd10b6 0x22c421c834680a3) (w 0xbbc143405180a2 0x234c44780fb0fea 0x22c400587d700b6 0x11a202dc0511b96))) (q (q (w 0x10b414a8a4b147e 0x2c4c42d8dcb1162 0x22c4767805100b6 0x2c3eb80511b96) (w 0x62c0e6819c8317 0x1441b1805b1c7a 0xc644db80bc80b7 0x17ec48083830072)) (q (w 0x34946ca839f0bfe 0x16c45e84450442 0xc241b1800900a2 0x16e42d3826c80a3) (w 0xf8c136405b849a 0xc3b9855d0b4e 0xe41c184010402 0x36542fd843d00b6)))) (q (q (q (w 0x163c1cf80511a4a 0x22f42228221074e 0x81202dc3630612 0x216c02d84a109aa) (w 0x111411083a70b1e 0x1441848363117a 0x62e0ea885a80b7 0x6761cf8cc300a9)) (q (w 0x1520c5c18b11b5 0xe141d382b904d6 0x16c28a830906c6 0x60c32a41d58b1e) (w 0x22c40ea819c8477 0x223c1b1818b0476 0xc24469800b0fae 0x236c02d851500a2))) (q (q (w 0x187a0c5c1650942 0x1d045218691050a 0x234c4478c0f1496 0x22c402d88db0306) (w 0x1fd44a683e9061e 0x293a0c1c4a10316 0x236c52588ff0bd2 0x18c79a418b86e6)) (q (w 0x44427d88f315ae 0x216c7708811033b 0xc00c80f90a4e 0x12e425287f504f6) (w 0x169c1b983890316 0x289c2ab81ad0cd6 0xd8c29e85811d7a 0x236c18488d3111e))))))) (q (q (q (q (q (q (w 0x60c6e588b100a2 0x62e00587d700b6 0x23e44e98a8108cd 0x75627c85c706ea) (w 0x216a11dc99f0d29 0x22440ce80f90dbe 0x223c01d800106f2 0x44469688cf11a6)) (q (w 0x1f5c02d88db1022 0x372c458818b0016 0x23ba000c18304f6 0x35220cec4fb0222) (w 0x99e25a85af1512 0x13ec0998f590579 0x1f5c02d88110222 0x60c6e588b10016))) (q (q (w 0x1f5c0888d3700a2 0x372c45888110016 0x389450a426b8306 0x233c46d83790002) (w 0x2c3eb81110316 0x22c402d881109f6 0x16c2000c1831b96 0x6cc78c885b081a)) (q (w 0x40ce8a7506e6 0x31043c98267151a 0x14418488d3111e 0x20440888d5d1a5a) (w 0x60c6e588b111b6 0x233c00587d700b6 0x1f5c484826b0316 0x16c40884fb0016)))) (q (q (q (w 0x60c18dcb1162 0x16c20c1c00b1e05 0x1a8c1b98745103a 0xc240c1813311de) (w 0x60e02d800b0fae 0x62e03281b31641 0x1f5c028818310b6 0x1b5425341838016)) (q (w 0x16c5258182833b 0xdfc49288008307 0x1bfc6e58f3d09c6 0xd8c00c81831162) (w 0x402883090016 0x372c1878f3c8307 0x295c45842678002 0x2c3eb869904ce))) (q (q (w 0x35642098f1884d7 0x204427d88f5086e 0x16c0c188d30e36 0x22c40008043119e) (w 0x14413588f904ce 0x22c4767800b0fae 0x600587d704ce 0x10e31086511921)) (q (w 0x358a02dc2f3123d 0x60e023885b157e 0x399a133cc370ff5 0x29ec150426b8a16) (w 0x1f0430687830d46 0x187437d426b84d6 0x212442b833f0c62 0x1cc4427426d90ba))))) (q (q (q (q (w 0x2cc053427b84d6 0x65407780f300d6 0x205c13d87c107be 0x312053c421075a) (w 0x3160ca84211d3a 0x58413e8227004d 0xeb415980dd067e 0x181c3c186f7076a)) (q (w 0x1dc1d9843d015a 0x108440b80c500d6 0x39d2013c195014e 0x3740b082270626) (w 0xecc056843d0566 0x18c2035c3b5102e 0x5240a882db1892 0x14c4250806b00ee))) (q (q (w 0x9c204840b0166 0xa7c303877911f6 0x29c210826b109e 0x14340304027832a) (w 0x9e210802700c3 0x9b2030c42100c1 0x1de447d87830dee 0x130412d8eb880d7)) (q (w 0x1ac19f89c5186e 0x11c424885715c2 0x1f7c3c186f707d2 0x23e401387c100c2) (w 0x213c14f86070eee 0x2822013c7fb04d6 0x2f743d040618dee 0x3d2a013c02700d7)))) (q (q (q (w 0x3b4c3c687c10886 0x9ac42785290ff6 0x2e6a03bc02707ca 0xe422d40a7957a) (w 0x236201cc3e508ee 0x1bdc1f28077014e 0x213c01386070f06 0x1f54176407784d6)) (q (w 0x295407a80ad009a 0x3b4c1ae87c11cee 0x194428387fb048e 0xf9403b85370a62) (w 0x181c01c87830d06 0x9e135884f004e 0x9e013842900d5 0x205c07a86e913b9))) (q (q (w 0x1cc43e0899901ae 0x146c3398b3a8073 0x242c3fd885309f6 0x23ac01c8109015a) (w 0x6b43c089490ef2 0x1cc43e0836b01ea 0xe601388510c12 0x1a4461b825b1d99)) (q (w 0x8e43c683391c82 0x215c3fd84fb1a1a 0x1a0c37b829f1092 0x25243bc88fb0f06) (w 0x9c42886090f02 0xa0c42840398072 0x982026ccc7004e 0x339c288850f1ace)))))) (q (q (q (q (q (w 0xe4427843901de 0x1de53d8a1880d7 0x3b12053c039109e 0x99c36a80a709e6) (w 0xce419f825b0472 0x1a8c4a4806b0f82 0x18243c187810dee 0x1343ef8cc7133e)) (q (w 0x9c428884910ae 0x213c41e88cc809b 0x31b2026c04d0072 0x1bdc4a482d507da) (w 0x182465487830f02 0x1f7c25c86310c3a 0x9c4288849009a 0x143c06740279086))) (q (q (w 0x205c43583871696 0x9c42e804d97c6 0x9e01c884f0872 0x214201cc4390099) (w 0x216c01c80c90026 0x8842974039804e 0x1c332808b009b 0x2be2035c02710b6)) (q (w 0x5ac0b48259079a 0x203437b86ad13a6 0x303c31a87950f12 0x215c2c588530b52) (w 0x208c00388551092 0x2174013885b0a2a 0x135426b83e90fbe 0x1fec03584a107ca)))) (q (q (q (w 0x60c4a58dc680d7 0x128401c884f0ff6 0x25433088171dd6 0x9c42d806b10a2) (w 0x9c67a885a80d7 0xe41e0884e814f 0x1f02056c06b09e6 0x9c42d80ad1a9a)) (q (w 0x216c0538817115e 0x32e442d40a7804e 0x2cdc07f40ad804e 0x11bc4e0805f06e6) (w 0x1a6c39287a1025e 0x10b421e836f0356 0x4442d481011bf2 0x143428387fb04c2))) (q (q (w 0x1ac2798039109e 0x248c05687c110a6 0x9c42d809510a2 0x216a01cc0a710ba) (w 0x199401c80270e52 0x216c053809510a2 0x162c49e4027804e 0x1260248e528073)) (q (w 0x205c2388465107d 0x21743d08edf024a 0x146c28f84b10832 0x1e044a4870d0fbe) (w 0x213408c884f0c12 0x2a8c3e0406b804e 0xc0c46e8884814f 0xacc70a82e70a9a))))) (q (q (q (q (w 0x11042dd860315de 0x6441d87fa815b 0x2b438440c59092 0x160c216844c815b) (w 0x9840348511003e 0xec1c38961179a 0x1a34013884d102e 0x3762a983208193)) (q (w 0x37457d80c50159 0x2a3476f80a70192 0x128c207885d177e 0x146c28f8c6b0f42) (w 0x1ac3e08a6f1c12 0x1c343ef8119109e 0x1a8c34189371292 0x1e0c3bc87810dee))) (q (q (w 0x213442488570c12 0x16e4130406b804e 0x127448e85110a1e 0x1ac42d80950f4e) (w 0x1272035c027102e 0x2b6013881716a2 0x1f7a062c50b1ec9 0x2174013884d011e)) (q (w 0xe6c4d082608193 0x1e82062c561018a 0x1e0c37b84271412 0x14c206ec85b0c0e) (w 0x28243d081930a16 0x181c3c186f70192 0x2b4062866510b6 0x1bdc50487a10852)))) (q (q (q (w 0x199442d86070f06 0x2b60358851018a 0x213c08c839310b5 0x21340358851015a) (w 0x329c42d406b804e 0x9c42684b1000e 0x1c433885a815b 0x275a062c027109a)) (q (w 0x98411a843f02ba 0x2bec6a2864d0b76 0xc6c312853d146e 0x251c7258277102e) (w 0x1ac42a8581018a 0x2134428870d0fbe 0xd7c29c412f804e 0x1ef43d1839d0e12))) (q (q (w 0x14f440b8e310442 0x10aa0a8c3850b02 0x3dd41fe802b0d86 0x5761b38c890746) (w 0x1c243e183d30f45 0x160429e8b0702ba 0x5760a883851c96 0x2b442e897b025d)) (q (w 0x544428800710b6 0x1ae0358855018a 0x10fc24082e11479 0xe144a3853d09e6) (w 0x208a056c06b02ba 0x1e9c062c58b012a 0x4be03584f3102e 0x3d2c2f18b6b0679)))))))) (q (q (q (q (q (q (q (w 0x69a0aec40d1eea 0x3220b0c5b9049a 0x360c0b0866901ba 0xd9c2fd837f1696) (w 0x1bdc3bf876b02ba 0x216c40b86070f06 0x2b42fb843f025e 0x1f02056c06b09e6)) (q (w 0x42402f807f026e 0x574056847f073e 0x1dfc37b86a30ed6 0x13cc1b386070f06) (w 0x216c21f85f700d6 0x327c1a740ad825e 0x13cc40b8441015a 0x29c23d40ad80d6))) (q (q (w 0x339c03584f3015a 0x1ae03584f3015a 0x1ae035812f10b5 0x24dc3c186a308a1) (w 0x219a053c6090ef2 0x2b6013884d00d6 0x216a06ec39310a1 0x1ac24e80ad018a)) (q (w 0xb6c203406b804e 0x186c2e88e74815b 0x22142d2830d0c62 0x205c72d870903ae) (w 0x213403584a10c92 0x6b424440c5804e 0xf841ed81f50aba 0x396c2fd84e90e12)))) (q (q (q (w 0x4946738465193e 0x9c03584eb093a 0x1a8c49b8450825f 0x1e0c3bc8e09026f) (w 0xfb409787c10c12 0x128442b870d09e6 0x9c28a806b109a 0x12844bd85210fbe)) (q (w 0x249c035412f80d6 0x1e840f087c082bb 0x215c704841908a2 0x1a8c28d83ed102e) (w 0x18243bc89370f06 0x1ac250897b0a42 0x9c426812f02ba 0x1e044a48910825f))) (q (q (w 0x4bc427815d8c12 0x252097c06b0942 0x4be097885b19ea 0x46406ec0dd10b5) (w 0x5860978027109a 0x3241dd88dd0189 0x23ec2858c9f00d6 0x259c42e86090ef2)) (q (w 0x213c0a8839310b6 0x316097885102c2 0x9c42688710fbd 0x136c26582608193) (w 0x60e097885100d6 0x424216849508f9 0x324099844b10ba 0x1a8c03584a1102e))))) (q (q (q (q (w 0x1de447d89370f06 0x9c42687c10c12 0x4bc4288161109e 0x6fc29c87088193) (w 0x1ac40b84db11c6 0x584427812f10a2 0x1d4c42d80c901ae 0x192442e40c5818a)) (q (w 0x1284013884d09ba 0x314097885100d6 0x31406480dc818b 0x3261b880c5825e) (w 0xbc406eca87198d 0x9c42687df018a 0x32642e80c910b6 0x1ac307852303cd))) (q (q (w 0x4bc42880c502a2 0x3260648161109e 0x47c38483671b55 0x98408fc41d122a) (w 0x205c26c84c9092a 0x214406289d100d6 0x3240b0884f025e 0x60c5a5811e8193)) (q (w 0x274406484db0996 0x21440b0884f018a 0x1ae40b806b025e 0x4941cc82fb0e11) (w 0x48c4ae40c58322 0x327413040c5818a 0x13cc3d0875f0536 0x330c40b851b1e4a)))) (q (q (q (w 0x4941cc40c9870a 0x17fc0218c44823f 0x1c243af812302da 0x1de45fc885d023e) (w 0x1ac42988170c1a 0x2134062885110b6 0x2672021cdb5004e 0x1ac0138aad19ba)) (q (w 0xdcc5338920825f 0x2154429811f025e 0x1e044a4877713a6 0x216c06288510c1a) (w 0x546021806b0b26 0x25141c38d0b10d1 0x6b43d080850746 0x25b4695815906a6))) (q (q (w 0x1de4475806b10a6 0x2144306877f0ed6 0x1d420b0c85b018a 0x4bc1c387090882) (w 0x5840a884f3023e 0x10c035859310aa 0x47e6a680948087 0x10e06288510086)) (q (w 0x56419584fd1809 0x1dac2d0875b14de 0x1dfc25186f71292 0x183465487830f02) (w 0x1ac42988490832 0x47c42d8027109a 0x10c0c787fb0f42 0x1b92021c0c510a2)))))) (q (q (q (q (q (w 0x254268837f102e 0x47e02180c510a2 0x164c268837f0a55 0x25245fc80c910ba) (w 0x32a43bc8781081a 0x213408f885b0c1a 0x21440358853004e 0x10e02184a1018a)) (q (w 0x180c1e881750229 0x2d2c14d852b0b26 0x205c26d84cb0776 0x142c021806b004e) (w 0x3a0c06585de818b 0x30dc19e8cbd1d5e 0x1bdc47588fb0ed6 0x18343c187790efe))) (q (q (w 0x217442d87fb0b52 0x198c33287a11e96 0x215c062852f0f2e 0x214c013884d1092) (w 0x216a062c50b00d6 0x19942d485e50ed2 0x38c4148808b10ba 0x103421482211e96)) (q (w 0x1ac429850b018a 0x3dd453d84648117 0x1e0c351878d1e96 0x31602187c10c1a) (w 0x358c71483fd1929 0x216a064c007012a 0x22c42880c9018a 0x1d1403087a0818b)))) (q (q (q (w 0x13cc287851f1eea 0x22c428840d018a 0x1e8405d809880c3 0x106415982d70e12) (w 0x11cc2b4860118b2 0x17146fd827704e2 0x24746f682790b4e 0x41c26883230636)) (q (w 0x18440b84f30a22 0x1c29f86610c2a 0x2545d3862100d6 0x325a030c08b10a2) (w 0x1846b18e29015a 0x1c04a86610c2a 0x322a030c08b10a2 0x1ac013829b0b26))) (q (q (w 0x114204cc37f075a 0x38243bc893710ae 0x1e0c35187811292 0x216c013884d0c1a) (w 0xdec78540ad8f82 0x1b3436087031856 0xfc05684a31b26 0x214c42488570a76)) (q (w 0x1e0c351846300d6 0x2524704877713a6 0x213442d860d0f02 0x2b61f487c1004e) (w 0x2b442a89a70609 0x22c428806110b6 0x95c2bf40ad8086 0x250c71c81330986))))) (q (q (q (q (w 0x1bdc190831b138a 0x18343c186830d46 0x17741fb86cc8177 0x1a436886890a3e) (w 0x124c01e81a30946 0x1e0c3518c2b179a 0x1dac3bc88eb126e 0x1e044a48e090efe)) (q (w 0x31632185a70c1a 0x2b426880bb17ba 0x212440b88570c42 0x1ac013884d10a6) (w 0x22c428806110b6 0x1de2056c0430f82 0x312064c60d17f2 0x2b42888bdd09a2))) (q (q (w 0x32442e86210176 0x22c428806110b6 0x214c424881710ae 0x1f04013884d00d6) (w 0x2dc19f40438086 0x5d4311804c80c3 0x22e08083d10cca 0x215c33280411245)) (q (w 0x8403588531092 0x46442d800710aa 0x10c4278027109a 0x2de0c883d0815b) (w 0x46442d80ad0f82 0x9c4268043109e 0x12c40ae885a815b 0x840568851012a)))) (q (q (q (w 0x2134021884f093a 0x254c5624043804e 0x12fc2d486350f1e 0x1ac4298021015b) (w 0x10c3ef8027109a 0x213c28580ec8177 0x1e2062c0070176 0x1f04021802700d6)) (q (w 0x6dc42e4079818a 0x1e9a03cc02700f2 0x19841cd8c971a36 0x205c27980c5800e) (w 0x2ec4278043004e 0x32603c8851012a 0x205c28d85a3115d 0x2134259809500d6))) (q (q (w 0x32402187df004e 0xaea03cc07910a2 0x113c2f885e908da 0x1d2204acae51376) (w 0x3a941a983730956 0x213442a8593074e 0x1de40358853004e 0x18343bb89d3081a)) (q (w 0x326042807910b6 0x13cc06483851be9 0x25243d0885f0e1a 0x106420786a3126e) (w 0x32a43c187790f02 0x9c42684b30c1a 0x2ec42780430fbe 0x2172064c07910b6))))))) (q (q (q (q (q (q (w 0x1ae035885313de 0x2ec42783fd0131 0x6a4297409980f2 0x198c14880990442) (w 0x2144285806b1762 0x23ec05d884f0192 0x1e442d860d0ef2 0x198c148804c80d7)) (q (w 0x217404cc50b00f3 0x213403584a1097e 0x213c02187df004e 0x9e06488510176) (w 0x1902021c4c90351 0x1ae3108645121a 0x7c2d586790e01 0x256a05dc5490a8e))) (q (q (w 0x2f5432040c98246 0xaa44ee40cb8c7e 0x121c2a28845038a 0xa42b940ed81ae) (w 0x4561fd8365073e 0x9a08fc3b108fd 0x18740d2412f833e 0x15b40e187f682a3)) (q (w 0x5761c286b282b3 0xbcc01381df0bc1 0xa4c01341619ba2 0x27e413986ee82db) (w 0x31ea0c1c91d0942 0xb4c29f84a11d22 0x16fc2dd8e3b09e6 0x17141198e291592)))) (q (q (q (w 0x5b40c185a70bbe 0xbcc310866102c2 0xa5400388291ba2 0x1ca44544161804e) (w 0x229c333802713da 0x199c491416d82c2 0x2e140b68161114e 0x5b6178835082c3)) (q (w 0x23ec3c186f7022d 0x45e3c089490ef2 0x9a0c1c21b004d 0xabc166419f839a) (w 0x49448141a381c2 0x69e1568314834b 0xb2a0d4c5a707cd 0x1f4c44c41b78bf2))) (q (q (w 0x1c60388026837f 0x9a0e1c0d70695 0x18d20e6cb85106a 0x85c01341d78972) (w 0x49417887e083bf 0x361c0678b4a83c3 0x66a067c3870872 0x1a0c19c84c304b6)) (q (w 0x1e343c1803d0dee 0x7d63048bcd1856 0x85e016808f0d1d 0x1eac3da81190f51) (w 0x9365e380268437 0x95e17782f31022 0x1cac4ac824f0a89 0x1fe4331885915de))))) (q (q (q (q (w 0x3b2130c81304ae 0xf2a076c24d0ff2 0x9a126c4630ea6 0x20441268267970a) (w 0x984403825701da 0x16c40840ed9026 0x204c076880512a2 0x144412340ed8ff2)) (q (w 0x84155424d8a1e 0x4600a801084af 0x188a00ac50b012d 0xbc40e140978cca) (w 0x986288829a8387 0x4fa135c86f0041 0xbe4323413f85e2 0x9c60038c3a84db))) (q (q (w 0x2ee213cc0d30931 0xd0c28b42318462 0x7b60c981ec84f7 0x1c7a143c4a50741) (w 0x180c08042938832 0xfe29d803e8203 0x35c14dc9e713b9 0x1ba411481b6853f)) (q (w 0xa7401341b78bf2 0x71e0e380268453 0x9a0e2c1c5004d 0x1644013429d8b1a) (w 0xab62c780268557 0x9a15cc589004d 0x20c01342bd85ee 0x21e04380268107)))) (q (q (q (w 0x9a044c089004d 0x1b4013407d80fa 0x1d603a802680db 0x9a0e5c1cb004d) (w 0xbbc01342cb85ea 0x7ae0f5802685a7 0x9a0f9c1f3004d 0x72401341f183e2)) (q (w 0x73e0e780268393 0x9a040c081004d 0x84c01341ef83de 0x84610880268427) (w 0x7e2013c219004d 0x7ec0ee41f983f6 0x7660fd81d883bb 0xc0a10cc1fb0b25))) (q (q (w 0x12945e141fb83f6 0x156c12781d885ab 0x7c42bc41d98aae 0x181c754877885af) (w 0x35c178892885df 0x23ec242811685eb 0x252429083ed0ef2 0x9ec66242f78f02)) (q (w 0xc163ac88c88607 0xc26165808903bd 0x2f343c1801d0e4d 0xa0fac60903ea) (w 0x235c0fa430d83de 0x1df43fa43139126 0xadc2f886a8862b 0x6e00e801f0036)))))) (q (q (q (q (q (w 0x112c2f885ed1361 0x311a15bc1b50d4a 0xc661da83ad1082 0xc8676f828b08e1) (w 0x39141c381ef19e1 0xb2c0448125029a 0xc9e2078474864b 0x8021a1c0051055)) (q (w 0x10e4271899318b2 0x147c12e83f08403 0x6360c68bcf1582 0x63412ec32d1d7d) (w 0xefc5e7851f0986 0x1bd43a28e390516 0x1a84351899f0d5e 0x234c099869b0d32))) (q (q (w 0x2ad20c6c4f3111e 0xb4c14f43479542 0x6f41ab83470796 0x3b7c11b828f118e) (w 0x2efc3da897d0cf2 0x147c5e78a6f081e 0x4241df888f11a6 0xcb4195810b021e)) (q (w 0xd1e147833e837b 0x7455082d30639 0x105c6098139003e 0x1cec37b86a3068e) (w 0x234c19481bd0e8a 0x7e45e8109111e 0x117a0dec1ef05c9 0x48400143118622)))) (q (q (q (w 0x1f221a3ce7b029e 0xa1a5c7d9008e 0xa1a6c34700e2 0x20c0a7437581be) (w 0x52c6d783748707 0xdd63b68125029e 0x10e462c83eb08c1 0xe466618e568713)) (q (w 0xe5e476892d0e85 0x395a1d0c8e91a7d 0xeb607d89f30ec2 0xe8466184cf02b5) (w 0x3c45a415b861e 0x48408e8002801f 0xb9c19981f88767 0xacc1dbc225076b))) (q (q (w 0x22403980031b6a 0xf06092814d00fe 0x260c23f82f90e15 0x20b422085ff1832) (w 0x49417c814c879f 0x140c1e780eb81d6 0x3aa1e7c82d0882 0xbe41e040eb80fe)) (q (w 0x11f472b8387075e 0x2f7c0758c1908ca 0x3ae45e882d079e 0xa1d7cc9f03f1) (w 0x1eb21e7c08100ea 0x1714119437786ee 0x169c14a88b51c0e 0x2474155858b0aaa))))) (q (q (q (q (w 0x188433084e310fe 0x8ce416820d174e 0xdda1e8c2bd0c2d 0x12844a6867d00de) (w 0x1dd417e85fb08b2 0x73445a858b06c6 0x3ec07c80e70006 0x1e62073c62b117a)) (q (w 0x118207cc755081a 0xa17ec4e106d2 0xda62ff843d0906 0x1bf457981f905c9) (w 0xbc406b82f503fa 0x2be40b441fd81ea 0x52c041819886ef 0x1a0c2cf43d3829a))) (q (q (w 0x181c4e287830652 0x116402a839e87af 0x330c72b8d8706ba 0x27c21ecc30f0872) (w 0xabc62783850a7e 0x260c480833114d6 0x221c1ec838711ee 0xcc61878439105a)) (q (w 0xc3c1ae83950721 0x13e02783968723 0x13a1cacd391249 0x1bba027c3310722) (w 0xd8c2c589f90476 0x8ee1338835116a 0x2e9c39486db0555 0xcc611d88bf0cc2)))) (q (q (q (w 0x3b2c30e81b10785 0x16a459786530c5a 0x1dac37788fb052a 0x222a1c8c9f90de6) (w 0x22d448681b51862 0x19842888729020e 0xa5443088bf018a 0x99c3f58899105a)) (q (w 0x10641a8040818b 0x4942ed81f113a9 0x3a141a341078596 0x3c40e582d0872f) (w 0x1d74694800287b3 0x3f4019861887b7 0x7662fd81d88067 0xede1598127076d))) (q (q (w 0x47415983b505d1 0x1c039807f0e86 0x7ac11a407385f2 0x27744db82b105d6) (w 0xaae15589f48563 0x194c17280f902cd 0xb344db81ad006e 0x16a406b80f111ca)) (q (w 0x20b46e888bf106a 0x1d0c00388b70a76 0x162c45a8121023a 0x1a0201bc2ab13ea) (w 0x21cc44c87eb085e 0x22fc41a85a901ea 0x22d401b814d1ba2 0x1cc15589f50b16))))))))) (q (q (q (q (q (q (q (q (w 0x209a01bc2f90556 0x67c47840738e32 0x1fac4f0882681f3 0x22f407a88731132) (w 0x181445e43b5806e 0x1bdc39943df806e 0x201c19683df0f06 0x11ac1f9846887bf)) (q (w 0x22f44d382ea87c3 0x22621f1c109006e 0xdc45e81190016 0x6c410443e5916a) (w 0x1284188899914ba 0x18d430e81ad06a6 0x21f45978653001e 0x3b2c47585411172))) (q (q (w 0x22641da85a911f6 0x1e0c37b87790232 0xf94302877f0ed6 0x22f4231860b117e) (w 0x7c41f1400f806e 0x25f47b583e1116e 0xb2c1e485e90c3a 0x338c31a862f04be)) (q (w 0x22e443e800f106a 0x23ac3c1868307be 0x3b2c3bb89d311f2 0x16a4302877911f6) (w 0x118c30588bf07ca 0x84a007c037117a 0x3ae20d8c2e5139a 0x316c2b884bb065a)))) (q (q (q (w 0x19fc28084ff054a 0x82608889071346 0x6ce03281b31409 0x162c1b181d908b1) (w 0x11f41c38f4e83b3 0x229c21c8c191312 0x4fc0554037806e 0x26424a8b8a8157)) (q (w 0x131c11042138012 0x1ff212fc5350a66 0x97e3c3825f0a1a 0xc46038807d0005) (w 0x926124824f0305 0xe3a1c3c1c50a89 0xd321dac11d01c2 0xd3606b899910da))) (q (q (w 0xe3c48980f10619 0x842186c999076a 0xce2036c1ef00da 0x4a411643c9882e) (w 0xe1a094c2d303de 0x229a18fc2d3063e 0x4bc0654387801e 0x24310872b063e)) (q (w 0x2aa41d540cb85a6 0x245a1f1c33f07bf 0x4ec1a643e5838a 0xb2c07c830d076a) (w 0xbde17b851a869b 0x1e044a488750ada 0x4942ff89a887d3 0xfae2858ce70596))))) (q (q (q (q (w 0x1f621f6c2cb1d25 0x16bc6f043138626 0x32e33180ca87e3 0x3e21a8c99906a1) (w 0x1f3c09482d3042e 0xb4c07b80f8842f 0x194c44d43f38252 0xb2c09283d687ef)) (q (w 0xfee2078cbe87f3 0xfec19c832b07c5 0x35fc3c186f71c12 0x25245e78779126e) (w 0xff630683e38f02 0xf408d82a7138d 0x1eec0998bcd0a96 0x1a0c351821d07fa))) (q (q (w 0x1de449b8d7f0f06 0x46e1fc84630c1a 0xf420b8b870d0d 0x30ac2618bd10a96) (w 0x1a8c37b8807179a 0x24dc6bf87830d06 0x46c3e6860d0ef2 0x46e1fc8463043a)) (q (w 0x19b4343875b0d9d 0x152c153cbd1021e 0xffe2618e391afe 0x1de437b86a3126e) (w 0x18245e68c2b0f06 0x101e30487830d06 0x46a1fec3fd0f75 0x128475d43eb87d6)))) (q (q (q (w 0x102640780991336 0xab4205c3670b31 0x327c72d87cf0006 0x105e47d87d90e5a) (w 0x118c10e84071025 0x9042a1835a8843 0x250c1608bb50976 0x1a0c3bc867f06de)) (q (w 0x105c21082418f06 0x10243c186830a16 0xfac3068779126e 0x43c034411b8236) (w 0x2f341608c2b003a 0x1a2c30387830d06 0xa3c401801d9d86 0x1bdc4e2878d1412))) (q (q (w 0x1f2444f86070f06 0x46e08d83f900d3 0x182445683e31009 0x464453835b8232) (w 0x182c12088be87c7 0xf8e08d83e287d7 0x8841d383531769 0x2cb41a343f98522)) (q (w 0x64404482cb0813 0xe2c06e8525082f 0x22a4156808907f2 0x101c40240dd8232) (w 0x22b406e83f98f96 0x37630387790232 0xa8c1948b5d0c89 0x1bdc16582bb0672)))))) (q (q (q (q (q (w 0x181c3c186630d06 0x374396838b07f2 0x4643038779115a 0x906120860881bb) (w 0x37608d80dd07c5 0x73c151c0b90561 0x1e3413e81830392 0xab404480090596)) (q (w 0x11472943e39136 0xa3c1958b630e36 0x271412c85d90b96 0x1bdc6868dc70f1a) (w 0x25244e988f90f06 0x181c3bb81d50f02 0x21d444f81651006 0x6fc195819c808b))) (q (q (w 0x226443a889f1006 0xce43c68259051e 0x1e0c37b80450fce 0x1e044a4877713a6) (w 0x22741f188990c0e 0x27140548b74808b 0x8e43c68691186e 0x200c0df8d0d1c82)) (q (w 0x1a0c37b8875113e 0x23e43bc88fb0f06 0x1e044a4877713a6 0x227402288990c0e) (w 0x11606e811b112e 0x67630384f11005 0x1141f1c7c9112e 0x1fca022c11b01ba)))) (q (q (q (w 0x33541a3878d005e 0x28243d48429032a 0x22430387830dee 0xf8c02280dd0596) (w 0x3792017c11b01ba 0x11629d803f06f6 0xb9442281eb0e29 0xc7c4ee8aef0552)) (q (w 0xbc06ec0d705a6 0x564053411b8012 0x1be402288c907e6 0xfec36b8a8d0d7e) (w 0x224c70480ed179e 0x252408d88bf005a 0x1ddc3c086a313a6 0x87401786050f06))) (q (q (w 0x38400140a78232 0x266409483c101e2 0xbde25882f681db 0x25243bc89371806) (w 0x1afc78443478f02 0x19e433b8c2b0756 0xfc60a8eaf06ae 0x22d42d48b8d0a76)) (q (w 0x1a8c08c821d07e6 0x274c3bc88fb0f06 0x18143bf876b0eee 0x23c3f5437b90fa) (w 0x1f344038bd106f6 0xbc05380ed068e 0x29e30287830d46 0x22dc06e834711a1))))) (q (q (q (q (w 0x240178605014e 0x343c11b829e814f 0x24dc6158af10212 0x1a8c37b82590ef2) (w 0x18143bb89d30f06 0xd1e1aa873481db 0x38541da84971ce9 0xb4c06b8621063e)) (q (w 0xe2c258811686f7 0x1be44e185c506f6 0x14ec5e783fb151a 0xd4429f88a9100a) (w 0x21e445688ab1052 0x2524704877713a6 0x2a8c4ee437b8f02 0xeae16980d7063e))) (q (q (w 0x1f2c1d582f70715 0x21e4414802f06f6 0x1e044a48119114e 0x372053c0a70c0a) (w 0x2ac5c542f78012 0x85e00482170157 0x1aca055c0090155 0x2d8c1b985c513fa)) (q (w 0x269c17281e316e2 0x2ac3e880d705a6 0xec210bc50b042e 0x1e5c0c983a50996) (w 0x64e0048429010e 0x18143bb89d3042d 0x28042e98c56842f 0x2428582ad1232)))) (q (q (q (w 0x35c16982e503d6 0x29c17b821686e7 0x27340c14217805e 0x24156812f06e6) (w 0xdce0e5808105a6 0x1140f485c70609 0x19e433787070d76 0xdcc464803f04b2)) (q (w 0x204c0018bd10032 0x234444981291cb6 0x1a8c37b850b0232 0x18343bb89d30f06) (w 0x3a0c36585e4808b 0xdcc00141e99d5e 0xc1628581291cb6 0xb4473a8b5b0b49))) (q (q (w 0x35c07b81d11272 0x1aec1fa826283a3 0x2f4461b866f01da 0x1fb43ed85a9007e) (w 0x640e581d10fde 0x4a41698e5b0006 0x1141828bef011e 0x242858119043a)) (q (w 0x23ac3c186a30dee 0x1dac3bb89d30ef2 0xbdc10b860d0efe 0x18d2022c02f014e) (w 0x3acc0a88a8d0b5e 0x180c5ab849e83a3 0x98e0c88300842f 0x32c1c585a9042d))))))) (q (q (q (q (q (q (w 0x98c08c83511152 0x1de447d80891332 0x7ac2d242178c0e 0xab40cf812f0362) (w 0x1b4a17bc2d301ae 0x3b433b85c710ca 0xfc29d877f0ed6 0x1ddc4e982590d46)) (q (w 0x16a476587830dee 0x23ac53c835711f6 0x201201fc6070ef2 0xbdc454803f17a2) (w 0x1a8c43c88ad05a6 0x149408c86070f06 0x1424065838b011e 0x22ac10b81190f96))) (q (q (w 0xbc08c80a7008a 0x23ec54983c4807f 0xa7a022c4b1126e 0x23e169890307ca) (w 0x25240128c1d04f5 0x1ddc3c08c1713a6 0x14ec60a84a5096a 0x226c77e86070b52)) (q (w 0xbc06e83f3114a 0x226444e889f104a 0xfa430640a7807e 0x2264053811b114a) (w 0x7041fb40a7807e 0x396c001801906e6 0x200c38786b50252 0x1bdc19f89c5051e)))) (q (q (q (w 0x229430387830ef2 0xbc053850b0236 0x9ea053c03f113e 0x30547208d2d0032) (w 0x22940df81090172 0x7544a48433011e 0x181429d87770f02 0x2664439834d1136)) (q (w 0x225c44f8825005e 0x29c01f8899113a 0x3760ce87c8811f 0xfc0538897011e) (w 0x2244cc8262811f 0x225c017808f01ba 0xd32047c03f014e 0x2e418640ed805e))) (q (q (w 0x1b5c35c83030032 0x7544a484b71ef2 0x1de43bb878111d6 0x3b444d86050a76) (w 0x21d444f802f1132 0x1f9c44e80a7112e 0xa8a076c03f011e 0x266441281c50396)) (q (w 0x5340f788188237 0x8420cec9991226 0x197a0eac2e3139a 0x1d5c2e286590a52) (w 0xa640ea82e503c6 0x231410783370436 0x48405c881907b2 0x22942d4811b033a))))) (q (q (q (q (w 0xd3444d853b0196 0x2244cc80ed01ae 0x29c412802f0c06 0x374047803f113a) (w 0xbe01f80a7112e 0x30aa01fc3870f99 0x1f32047cbcd054e 0x17d417640a787fa)) (q (w 0x8742fe80a71546 0x118c15c81f105ae 0x29e0178107070a 0x29c304835b07d5) (w 0x90c5778afe814f 0x2241658309004e 0xd3a05cc1f10572 0x2d343de844100ae))) (q (q (w 0x32e718838502ba 0x2e600480b9005d 0x10c51b80151dd5 0x9041c540dd8cc6) (w 0x46429e8d4501ba 0x2401782b90196 0x21e4047880481bb 0x1e0c35186f7115a)) (q (w 0x2ea410a81190c1a 0x1de434189371c72 0x374454860d0f06 0xae406580b90f96) (w 0x29c08c8009005e 0x29e15c80ca811f 0x32e0f889a705c9 0x37601780d705a6)))) (q (q (q (w 0x13e428f408f811e 0x2405340ed881e 0x23c05c80688237 0x1c7473a406981ba) (w 0x307a047c2230666 0xbac173865f098a 0x1a65e380688173 0x2e206ec21917a5)) (q (w 0x6762fc80b9811e 0x197c176827703f1 0x3a840fb40bd817a 0x2f62ff80bc83ef) (w 0x28da0fbc29503ed 0x313210ac53d0b02 0x85e70483fb179e 0x3aaa120c4a90785))) (q (q (w 0x119408f424384de 0x90c05f411f8a16 0x88400a8534817f 0x90e33182911646) (w 0x49467380bd08fd 0x9be25a8bb2817b 0x65c10c807b1a95 0x137424a8c891db2)) (q (w 0x90c04c82210086 0x327c00184630522 0x942021c50b1cb6 0xdf47b6407b86a6) (w 0x9462078413177e 0x14f41cc85810d8d 0xa8e092831684ef 0x361c12680cf0b0d)))))) (q (q (q (q (q (w 0x1d41cf40cf8012 0x253402a89830006 0x10e44768459125a 0xa9e123835d0012) (w 0x1bdc26183c91855 0xb5e30687830d06 0x1f343ec82830f71 0xe843068c2b0ef2)) (q (w 0x286473381090552 0xa0e034830f019e 0x105423e8e8f1305 0x10e416581250112) (w 0x128469f838885db 0x1f646748ca70f72 0x743ed42f78f9a 0xc4c030812b0672))) (q (q (w 0x118422e84c30272 0x252428f851b0942 0x1e0437b86a30d06 0x118c10e860d0f06) (w 0xbb41ae843918b2 0x13cc00482ed05ee 0xa9c123835d0506 0xc3c30186690736)) (q (w 0x72030c069019e 0x2714147801d8532 0xbdc03088070f1a 0xd7414184f305da) (w 0x19a41cd82a7048e 0x2410e830f019e 0x18623180690c06 0x676004819d05cd)))) (q (q (q (w 0xa0e034801300c1 0x20415681cf0305 0x1a46058282854f 0x260c4d78b4a8507) (w 0x2418783a102b6 0xa0e5e3828282b7 0x4ae09582ef0fd9 0xbaa079c0f30005)) (q (w 0x361c3ec42ef83e2 0x359c69c82c885ef 0xb2621c82f7066a 0x30dc11c825d1389) (w 0x23ec3c186830dee 0x1e044a482d50ef2 0x12841648a230c1a 0x23ec4a4851b0a3e))) (q (q (w 0x18430687790f02 0x91c28584f300d2 0x51414185110a1e 0x97417687ba84bb) (w 0x9765e3800900d2 0x1e744c180550915 0x359c496845901f6 0x9744768d8706ba)) (q (w 0x91c28580690872 0x2414185110a1e 0x42461f806084bb 0xa0c285825d1856) (w 0x117449242c980d2 0x15c04083d508b6 0xe1461f83a3073a 0x15e004835d0872))))) (q (q (q (q (w 0x11f40ad812b0625 0x12846e58c2b0212 0x18343c089490a36 0x97409684f30872) (w 0x143c12382c91b0e 0x20603482830a22 0x1544c1848b0005 0x359c22c892d01f6)) (q (w 0x2044768d8706ba 0x91c28580690872 0x2414185110a1e 0x24176806880ab) (w 0x18415c80568103 0x144428782470102 0x15e03482830a16 0x22fc6e584a10cf9))) (q (q (w 0x3aa445a40619b0e 0x1a4306877900c2 0x154288850f048e 0x15e02b82830a16) (w 0x15402b83ad009d 0x1a4141850b0a22 0x1560e7855e809f 0x204202bc2a514b1)) (q (w 0xffc099406184ce 0x1bdc3518683126e 0x147c63987450e76 0x1a742a581388103) (w 0x1bc4336899f126e 0xf7c19c8ac10dde 0x20202bc057151a 0x18402b84fd081e)))) (q (q (q (w 0x99c4478463043a 0x5bc0dc82be8257 0x43c336899f1dca 0x25f419f85710dde) (w 0x5be2078a8d07be 0x13f40c283df0ae1 0xcac196816f0102 0x12bc251812b00c2)) (q (w 0x99c4478463043a 0x18613383250fae 0x99c03082011145 0x20614e83d080c3) (w 0x1eca095c0cf1145 0x12cc09541b98872 0x246a030c0610fea 0x1984126806b0b7e))) (q (q (w 0x1c48e87a71256 0x99c030412b8012 0x91c29f827880c3 0x35846c38dcb04bb) (w 0x9e621c892501fe 0x34fc0ad8b091a25 0x12e40adc8a30fea 0x18425088db0962)) (q (w 0xa0e1ae824c80c3 0x28ea030c26700c1 0x348214ec1b51abe 0xa0e00489ad0506) (w 0x162c126835f0b31 0x27e437788fb133e 0xa0c25888351136 0x102c00142a58942)))))))) (q (q (q (q (q (w 0x23ec1528c9f1cb6 0x162c4fc86ef133e 0x128414188351136 0x12c425c815b0962) (w 0x236a0adc4a100c2 0xa963fa815b0402 0x4b44c48395187d 0xa720b2c1650872)) (q (w 0x4463845906a6 0x10e41528165119e 0x36a0b2c0610942 0x2aec123896105c2) (w 0x14f42c08215128e 0x233c06dcee7070a 0x856030815b11b6 0x13f402b81850ae1))) (q (q (w 0xa962a7876e830b 0x23a0c2c1851021 0x188418d85710212 0xa942ef408f8012) (w 0x26dc2d385c50172 0x23c6838afb1cea 0x87a047c0090c42 0xa2c0c68edf003e)) (q (w 0x118c4f688c7011e 0x158409681fb0a2a 0x1fd42508811052a 0x228c0ad88db0966) (w 0x6140308165042a 0x18444788d3052a 0x59445184af0946 0xa7400088c6803f)))) (q (q (q (w 0x11640dc88cf06a6 0x228c21c845b1a72 0x7c3eb80610942 0x1dac75082b4811f) (w 0xa5437786f3133e 0x59614a85c08173 0xc820c2c18f13ed 0x2e455f418d8012)) (q (w 0xa4c27984fd017a 0x231c0c687b50832 0x4942b0888f13da 0x36c20dcc8db0c42) (w 0x1bcc05c876b0b8e 0x128c0ad81b88173 0x23c25987f5095e 0x7c3eb8061042a))) (q (q (w 0x2284126401f9022 0x2431087a70cc2 0x6e617c8374811f 0x372c1a985c11181) (w 0x7ee00382951a42 0x1c04789ed1181 0x7ec4a084b30fde 0x56c46880610942)) (q (w 0x34aa0fdc01f000e 0x226c103c1b5040e 0x85648e808f0b4e 0x10e44c48c590835) (w 0x852126c8a5043f 0x856250824d043e 0x34844f683631191 0x2622126c4a1114a))))) (q (q (q (q (w 0xa4e21c8d390c7a 0x128410a812b0499 0x7ec00f815b00c2 0x6e609281b8842b) (w 0x15c196832b02dd 0x2e44fc4057881e 0x235c44980b980ae 0x23241b887d91026)) (q (w 0x5be4f684af0946 0x87405c808f1011 0x23c3e740b988c6 0xa760478880849b) (w 0x353414e80b90499 0x128c25089ed02de 0x4ac0ac40b9895e 0x128410a84470172))) (q (q (w 0x7ec00f815b00c2 0x1860af88b6803f 0x13205cc2bd19a5 0x13633280970a16) (w 0x128414181599132 0x81c45a415b803e 0x18448e808f0b4e 0x7c13384a1000e)) (q (w 0x2428587a680c3 0xeda030c4a100c2 0x2ed2006c007001a 0x1bbc087810b0e5e) (w 0x6cc40389f90ae2 0x8343e68835052a 0x10404088b4811f 0x83425d87cd011e)))) (q (q (w 0x21f445c815b00c2 0x3ac003801f116e 0x378476a4061803e 0x23e71c8ea10576) (w 0x18428583930115 0x3ac0c881b881d7 0x4ac106406180c2 0x372c1ae825c81d7)) (q (w 0x34e449280ff1ac2 0x1c21c8d211312 0x12fc075410b82b2 0x3ae02684a10fd6) (w 0x18400f84a10216 0x10e469c80368217 0x379132 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136354811519096),(1,9798992004),(3,2040039),(4,163),(5,15369674905),(6,1121514517064474665),(7,123155570753623),(8,119860929085644),(9,15101255893),(10,123710025072726),(11,9335047914476721348704),(13,3394583744669888356357),(14,2454434024372717856418692415610905),(15,968339897092644917),(16,8322211925),(19,8560118009300832550952),(22,138546787024920),(23,126458065264680),(24,136903425990740),(25,1121514519010517044),(26,15504023604),(27,75263897403265813794521172),(28,16711983156),(31,123159664394264),(32,309517050156049045878116622361),(33,76473708689113979768995881),(34,229256563794005),(35,139102516093015),(36,32039153918680209994088487),(38,136904298954967),(39,1761401),(40,1117018615964434484),(41,1013427024348479608),(42,8707908163811694125096),(43,17614238560736589261756676583962435609),(45,139104932347956),(46,125909182619801),(48,9187446908946957967413),(52,1736825),(53,77380587543786437540544565),(54,6789194542829217570856),(55,113812608000135),(56,84121834545192),(57,391859900986556445),(58,9195020328),(59,1261129955884572697),(60,139103322226908),(61,1040449725382467653),(62,84121834528808),(64,16711983144),(65,84122371432488),(67,9731907624),(68,10268778536),(69,75264044999740250167378040),(71,59489200056007331516047879807644803076),(74,4612100396326914007069),(75,16711950555),(76,139103322210519),(78,8707854109071897763973),(83,1040455223410442280),(84,13209409044479287631951),(85,123709487783988),(86,563005484597682205),(91,136904298438809),(92,139104932864040),(93,7220787912409712248560916889673734),(94,75566350228105557341052969),(95,515036557656636758719470829609),(97,101166210342935),(98,75263897380746166591553589),(100,122060220342407),(101,1040432680938709032),(102,123709487751315),(103,16980304085),(107,1466420),(108,120960574529670),(109,76473708716135574713835561),(110,614087781132846627121720786985),(112,84122639949876),(114,86321663205428),(115,67707704918541697555562592),(116,117107988783156),(117,616560638417000747524149649461),(118,193520556761167),(120,84122639835188),(121,959350843269857414),(122,117108257234996),(123,86321663098932),(124,1031425479670136872),(125,117108525670452),(126,117107988668468),(127,5756068780064155664437),(128,1121521666641559700),(129,954848893111279669),(130,954848892909838389),(131,127008022667304),(133,9187446906198178897973),(138,8228216247906226192517),(139,113945870621596974534213698),(140,8120885333),(141,127008694263848),(143,8302003196160363438230),(148,118206560108584),(151,125906698272808),(152,3394583760612538630152),(154,1771072098453726347272),(155,1072182108448958264680727019545),(159,896305396557455412),(160,1013427027905290373),(162,548888),(163,1139547055904981088),(168,208915598630997),(174,127008694264018),(176,139104932773974),(178,55529901039657),(179,3984960646213588557860),(182,1031441972680376372),(188,66800826099900788803485832),(189,1013422626637553797),(191,262466260059102798556430442500),(192,15975443376066183536665),(193,8560118009300698333224),(194,707149264204234897),(195,117658012811350),(196,122602056810544),(197,29139809804293),(198,5132063717202294145913484104310904),(201,70125999572398986744700968),(205,762603103169222970812621963268),(206,8486502191233922171030),(207,125905154768936),(208,153937466613785),(209,828752501658509364),(210,118209245290548),(211,9224227824150619832372),(212,8117504253867792105581),(213,68726724927505),(216,574461306762596789910957735976),(217,238717171281371141),(219,9261094283002015547444),(221,842263300809064500),(222,855785096216633384),(223,1008922871139590228),(224,10773132750418941878276),(225,127003861770292),(226,95118829191208),(227,95118829854760),(228,125905692565544),(229,90718635196456),(230,136897587093557),(231,125905155432488),(232,119697676230352540797616194),(233,125905692565556),(234,472950223541132554774550478888),(235,1711436585126076445),(236,75264081870705449968771113),(237,138555177050236),(238,1026915284114505769),(239,8560118003803140194344),(240,968368488757534772),(242,1612345298024521769),(243,118209849327769),(244,4237642539859651407796473772545810763698520108),(245,11745419304),(246,1153045214430208145),(247,11208286248),(248,15503515688),(249,127004801294376),(250,544993833457721369),(251,6491133728861452709946842142728217),(252,1035923583015108649),(254,76170813097348037205196841),(256,9335169512216416460920),(257,121508518396059),(258,9298275971834074013737),(260,309517049565681167479139983385),(262,138555176222816),(263,8301863579623105798196),(264,6789194543930004275240),(265,139103322169497),(267,7140101458947501073163603706896409),(268,1117020816129425449),(269,1117010369560313872),(270,876630),(271,120960709206173),(272,15101280465),(274,118209849376915),(276,97318390079528),(277,140752589611168),(278,101166211055668),(279,1612356293946564646),(280,1126026365579673787),(281,9187487472132413161568),(282,102266259734690),(284,114859760166774358537576493),(285,9187487472130265448501),(286,1603336999258169389),(288,61147023374732768369352574224845635628),(289,139103321718870),(291,14631420108),(292,8744801627218558124072),(296,465523892287833935297345225051994960478212),(298,1117010363385913439),(299,68177841971287),(300,1612464595372122159),(303,140752589594784),(304,15503909071),(305,8301863581822665949236),(306,693278460969286710314831962137),(307,2039848),(308,124825649438156246720233486),(309,53332622893141),(310,1121513415740956817),(311,193522435891277),(312,9298285040065083850942),(313,229254349103157),(314,4612240021110173220910),(315,69823915412192856124866706),(316,42041500865665409272167633937939595317),(317,32039855012066195602448388),(319,64987105338097116107686033),(320,1657381293090267177),(323,563009333559517271),(324,1333121018059104264),(325,1117015317564457080),(326,169328347521029),(328,16980386011),(329,120960709206169),(333,101167016542358),(335,101166613708852),(336,123709488275606),(337,118210251923508),(339,1031425481549848616),(340,14429642884),(341,16711360552),(342,15638241320),(343,12013690932),(344,828756900309024808),(347,3984951634066867134505),(348,15638257704),(350,16711622696),(353,9298167937123553869945),(354,103916265185332),(355,237502900961365),(357,12416393256),(358,828760198978109492),(359,846774597487591476),(360,846777896022474804),(361,12415565864),(363,36573917050352873504972804),(364,37782916823603376103792708),(367,8707876630915104030866),(374,968391028745904168),(375,1040435979876483112),(376,12416393268),(377,16711622708),(378,117110606078004),(381,123709487784083),(382,1031441426414805140),(383,68725181227020),(391,14430150863),(392,84122438541352),(394,85842883480326750083964959),(396,9150584977888606601336),(398,104465953898548),(399,139099831173160),(402,9150553420801753677864),(403,1585320401323024415),(407,1013431426018943109),(408,1121519466812538933),(411,1130504672009945140),(416,1135044010865295384),(417,8560325195777566638213),(419,1603336999258464333),(421,5608368711287790272536),(423,950348591616016516),(428,1459212463857246217),(436,9187437931436732219524),(437,117108995465268),(438,1040449723772059783),(439,229256563884085),(440,16711983257),(443,47189744013587044651344906969912959005),(448,7268872950136102240388),(449,6789122479188201316392),(451,123159664861280),(453,138552828133500),(454,695760084921420339375214444597),(455,101165137297460),(456,563006585048678441),(457,16711983329),(458,544758000333796956032067608629),(459,959367886438342792),(468,138003004563508),(471,8486502191232848289833),(473,10268893316),(474,101165338615860),(476,84122774044758),(477,123709890871453),(478,68725651185705),(480,118209849270420),(485,8412152194057900466201),(487,9799016488),(489,67706635002884023475404840),(491,101165137076277),(492,6936804518167793008680),(493,64987621946021917253320836),(494,2751668241),(495,32039854985043497655418929),(496,1540278906820091926),(502,968361891083649064),(503,4706086072595375122592780919177269),(504,309518561534693502997133475884),(511,3791562296360821910171568758065473161472958473),(516,828750302903738504),(523,123705595469864),(525,117108525670534),(536,8412417927876459175964),(548,5903665252851260752018),(552,841883855432555732500256227353),(554,1139528367697231896),(562,14698602646),(571,123709353992340),(582,124826092304153396034289690),(584,76170591736445543856177300),(589,89467521215953768823463944),(591,1117010369560412188),(603,193520556679197),(616,139103053660317),(623,139103053717710),(626,8265105231898758266933),(627,9298167940976609992911),(635,963886878691368984),(641,950348592085876873),(642,123709756727446),(649,123160269340877),(671,15436906723),(674,103366442385460),(681,792374716341868812860834463797),(693,127005942497455),(695,391835709650182152),(696,3221430294),(698,68725181423645),(701,990909028358987828),(706,9298122839000980299817),(715,1134992875185774633),(717,68726255484969),(718,1013431975707672733),(721,1589824000480419869),(722,851275997957562420),(729,14021128846212858519629),(737,138554371571884),(743,1139537163924217958),(746,140754468593854),(749,127008023134361),(761,702645114753835061),(773,1139533865389334624),(788,846777894210412596),(790,68726725247017),(795,1013393487095955480),(805,1878069770264682532),(807,136903425425432),(809,229256563826724),(813,8412724172654006149161),(824,1134975281656963095),(826,1751958533056086060),(828,1842008532686258180),(829,8276203673190378826876190141726749),(830,229256563753013),(831,68725651447861),(833,3547445),(834,7140101464690230811781161137020953),(835,19948751844240868136501252),(840,68725987065947),(841,37782843009597785174777881),(846,3449113),(848,3514649),(849,3547417),(851,3416349),(853,3514653),(854,3547421),(856,202317522370607),(859,5030347102987121300250046021148697),(866,1657393389731881001),(868,3547433),(871,1783483730447679532),(874,1842030525603495980),(876,3252549),(881,186923486994517),(883,13909889992597787615285),(884,828760199582089268),(885,1261055727171215367),(891,3547457),(895,125908511531156),(898,1139547610023633044),(904,959370085729984564),(906,1139514621251829812),(909,1540284404982276118),(913,62870046267194771252543621),(916,17181909221),(917,9445872480361213345844),(918,229256563826741),(923,3407913),(924,68726725246993),(926,2150190453584585897409895756611588),(933,3449189),(937,16711983288),(945,9150616468997178064948),(946,1878118152534990949),(949,3481969),(954,127557309071495),(957,123709488251030),(965,137454121820307),(966,991280),(971,1013431976714281105),(973,237502901035100),(974,959348643239198744),(975,141303955152937),(979,1139547609822363810),(991,9298280535365206507668),(995,762603103169222970812622249990),(1006,1121520016501145624),(1010,68915560921577844452261940),(1030,563006585048891460),(1031,1139537164663185614),(1034,136901949448244),(1039,1117012568181407864),(1040,139103389237300),(1043,186922815889437),(1047,139102516387973),(1048,8560320682279919001733),(1049,1153060608130375893),(1050,68726255165481),(1052,101166815035444),(1058,846777896961876020),(1059,138003005079700),(1068,139103322169534),(1072,562996686222655517),(1081,86321931657268),(1083,1116976830361927800),(1085,123710025072775),(1087,140754468700333),(1089,1022420481855488052),(1094,9445872501804441968788),(1098,64382089098034530724585524),(1117,8449568153646620778548),(1125,1139547059529613432),(1135,1031425481348718644),(1136,968358592548855860),(1137,8449437545957482864692),(1139,14021056788617746849869),(1141,3416421),(1142,118211795263540),(1148,3383639),(1149,3416445),(1157,125904350126132),(1159,76473819184907197804101684),(1161,91269733990452),(1162,123709488226454),(1164,1044961022799028276),(1165,860291444220592181),(1166,139104932954332),(1173,139104932823228),(1175,959370087072161844),(1178,16711950388),(1179,3416405),(1181,1049422284114919448),(1188,3514721),(1189,2892097),(1190,121510330744989),(1193,3449173),(1198,123709487759495),(1199,139103322210492),(1202,176478394687529),(1203,1139537164663185593),(1210,1585389670891225168),(1214,262470492037476332793191841836),(1217,968383332164452484),(1220,120960709206164),(1231,3416373),(1235,1564793),(1237,1116976830026424440),(1245,3514709),(1247,9297843613625530097688),(1248,1153045213960446097),(1250,991294),(1253,175934209933462),(1254,105016045478050),(1257,3383655),(1258,116010826121366),(1261,139103322153148),(1270,6778429481),(1276,2621481),(1277,2621617),(1280,1044958823038181538),(1284,2621457),(1291,684600476050317336),(1296,9150598491985956544632),(1297,25502392427),(1302,3449129),(1309,13134545706772720951337),(1314,7637834838364650610821),(1334,153941761531912),(1338,1787965337157812228),(1340,1603350193733673028),(1346,68725986992181),(1347,1878069769794920477),(1349,1878069771338817604),(1352,176480005750876),(1354,5760466798533574741494133942362129),(1361,10134429721),(1367,1135032458744864809),(1376,34088081891350),(1379,1026906480504545308),(1384,62871743399174749788635270),(1389,3506217),(1390,2891817),(1392,1540281106178498585),(1394,235303877705781),(1396,21475172369),(1399,1564844),(1401,138551150108828),(1402,1531292598487629853),(1404,2150128559605231334346751075393563),(1406,117657945956485),(1412,1117010915222388856),(1413,954810955395702807),(1414,544757999374593286346489528452),(1415,436899746758729750),(1423,75566055071188231870718099),(1429,963853893275656326),(1430,828750302903738501),(1435,1013422629388877957),(1438,8412399899737007513685),(1441,8301863581822666064020),(1445,981902929958592674),(1446,123709488152726),(1448,1139534415548571810),(1449,1711436586065502237),(1450,1139536064413335652),(1452,16711950489),(1467,954848893111279751),(1470,1040449725718372514),(1471,563005484933038128),(1472,140754267390015),(1476,8560018917463640047748),(1481,563009332753801245),(1483,1139536065151541458),(1491,16980582632),(1503,15053020599039849799746),(1504,1139540462862303411),(1507,991273),(1509,24696938544),(1511,1585320401255964703),(1512,153933708468243),(1516,202326179184688),(1518,991249),(1522,14647975838707683155993),(1527,195729983045699),(1528,1585335794821406800),(1529,25503432811),(1532,1878069770869022805),(1535,208915598639163),(1536,208915598639149),(1540,262472305868950137102397882384),(1543,8389361709),(1545,153934379556869),(1555,563005484933038097),(1557,8120377366),(1558,123709488251015),(1562,108312969494662),(1563,21475319839),(1566,10920927381589449711621),(1567,127008023158934),(1573,175925082054687),(1578,3910993502291873857566),(1582,9335169515514481582200),(1587,1657393389127729200),(1589,1585335794821480533),(1597,436900847076155474),(1601,1116968032187777040),(1602,127008492937366),(1611,1153060608264618190),(1615,14899929223),(1628,17181909145),(1630,21475205137),(1633,14698602694),(1641,139104932864184),(1644,1035950524204638342),(1660,3579082729299630088214),(1664,123324010841229073163264048),(1679,120960574963781),(1681,9445732866023583219874),(1685,1603340847884836900),(1692,120960574963845),(1695,120960574529669),(1703,887310291930628229),(1708,262474421489161483201370275844),(1709,1062977070777933988),(1710,463924093772226582),(1712,118211594543254),(1717,175926021529617),(1731,139102651064525),(1733,1139528917520195737),(1756,13208904638571102101542),(1758,1062977070777794597),(1762,959381083127947397),(1763,1585320401323089951),(1765,125908847091925),(1768,16980582584),(1771,139104060448988),(1776,33551491928950896100589612),(1777,169328750534692),(1782,1153060608801079458),(1796,193520556744781),(1797,139104932864153),(1800,1126026365982359730),(1802,139103389237426),(1806,462804790350093481308189430282135533568004),(1811,69823804902881143901438114),(1816,127008694296791),(1817,22885687344),(1820,20670013493),(1826,9150292209824074612856),(1837,14899929235),(1843,122060220833945),(1850,1126030763625906338),(1851,120960574496901),(1852,990909029970133125),(1857,202317387915312),(1859,136345281011742),(1872,169328347815977),(1879,1711436585126027349),(1881,119688268305299409180672066),(1882,1873633792481746969),(1889,1783483730783207455),(1891,15089828501747556081668),(1893,208915598770235),(1895,1116958684124225559),(1897,66526292205593),(1904,391842307055493139),(1909,1153060607727730850),(1911,1117016417612955768),(1919,139102516387987),(1923,233653603762224),(1931,1134975283939172377),(1933,9445872513899338105005),(1938,193520556802065),(1945,1932097572630618143),(1948,423386197285609494),(1950,9335169515514951745656),(1954,1044958822367002760),(1965,633901773896604306773737439446),(1973,1612345298226176079),(1980,1585320401255981085)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753176 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xde01b80130061 0x1fb2075c4a101d5 0x3ac01b410f839a 0x7c25080610216) (w 0x30b420d845a806f 0x22f425088a30872 0x29b2030c037003e 0x396c3da82df00ce)) (q (w 0xdbc34e85a70f2e 0x236c4fc86ef0de2 0x22f2075c50b0132 0xdc250801f16a2) (w 0xd9c02a410b8012 0x6ac46385a7055a 0x396c3da80030082 0x29c3cb8c9f119e))) (q (q (w 0x142c075810b11b6 0x22f425087d700c2 0xdc44788d3003e 0x49408f40418012) (w 0x10402ac0090322 0x10600f8037117a 0x10e4150839508b5 0x1e446d84bf1146)) (q (w 0x7c45e84a10a16 0x18601b80410fea 0x228a03cc1950705 0x26446d84bf1cce) (w 0x1043fa80610a16 0x128400f8037117a 0xde4a48216803f 0x9e2020c9bf0f91)))) (q (q (q (w 0x262422c8d3916fa 0x672030c0090872 0x6043cd40a785de 0x446380cf11b6) (w 0x3ae3eb88d3003e 0x6c39086830335 0x11441478285007a 0x103c19f81330272)) (q (w 0x382429086ef0d36 0x3ac45185a304e6 0x1f5c44788d3003e 0x146c27980768037) (w 0x1e543c986a31292 0x236c46385a90c6a 0x22f400f82010002 0x14845e78056807b))) (q (q (w 0xffc09c40579c12 0x1a8c34189370266 0x15c3a2873b0dee 0x1fd401e88a31022) (w 0x223c469801f0036 0x2c2200dc8bd0fae 0x2d2c6b08479022a 0x361c03084cd09be)) (q (w 0x4463883511b6 0xf600484390036 0x804463883511b5 0xf600d803d0002) (w 0x7da030c5a7056d 0x1d1437b86a30d06 0x228c408807780ae 0x223c469801f007a))))) (q (q (q (q (w 0x6e00d88bd0fae 0xf648a8505048d 0xa9c2af88310b85 0x2411a40eb855a) (w 0x45600485a48217 0x1caa08fc0090e29 0x245c4412b8012 0x56e004834e82b3)) (q (w 0x348a0afc0091129 0x246f6416f8012 0x66e0048e268303 0x243a0cec0091ce9) (w 0x2458641b98012 0x7ee0048a0083ef 0x140a02dc00900b5 0x2477542018012))) (q (q (w 0x85600489cc840f 0x4fa10bc00904fd 0x241f7413f8012 0x93600487a6846b) (w 0x6da12ec0091305 0x240f041b78012 0x9e600483da83c3 0x6c20eac00903a9)) (q (w 0x2415841b18012 0x10e004804284ff 0x842004c00905d9 0x8a40e3808705c6) (w 0x259c0cb89150006 0x203c64f8e5b15de 0x198c42c811b0456 0x5fa043c01b0a16)))) (q (q (q (w 0x5ac1838023079a 0x1bbc355833902d2 0x2a1c5728299050a 0x234c6078861012a) (w 0x1fd4043802391b6 0x6c00988a3003e 0x25626e8098810f 0x203204cc0870036)) (q (w 0xdfc463839f06a6 0x64c4678a21055a 0x10a4285811b0f2e 0x1bbc50487b51906) (w 0x7c04c88db0cfa 0x233a043c0870036 0x10c043409983ca 0x4c45187f50046))) (q (q (w 0x812011c01f0036 0x6c04a8087003e 0x38c188401b8046 0x9240e4855e8047) (w 0x2562888318810f 0x2d405084250181 0x6641148095103e 0x41413f84650446)) (q (w 0xb2c0f38009029a 0x2600d81250112 0x3a842f781e506ed 0xefc40883270576) (w 0x25242328095103e 0x1bd44e986a7133e 0xa5419f86ed0dde 0x7c46781250012)))))) (q (q (q (q (q (w 0x22f43fa888f11a6 0x41c00d40098036 0x113c206807a8143 0x10b445184f30a3a) (w 0x24dc4a48c3f190a 0x1bbc37a81250bb6 0x22f400480a113f2 0x309a004c01b003e)) (q (w 0x29c46387b50652 0xfb416582ad032a 0xe9c10988db0a16 0xd84211877b0402) (w 0xf44ae82fb0006 0x84c46d83bd024a 0x26004801b003e 0x231c73382fd0515))) (q (q (w 0x362c07788db106a 0xf6004801b1146 0x1ee00483250035 0x58c051832302f9) (w 0x2f4118825d15de 0x494232847f1cb6 0x2b7428e40a18c42 0x282051c41909e6)) (q (w 0x119440f80c91c8a 0x256092809518ba 0x6340c2821701b9 0x25405187b5010a) (w 0x111c004801f11b6 0x22f4092807b007a 0x7c03d83bd0036 0x2600d800900aa)))) (q (q (q (w 0x6e00480db00f5 0x16041af8dbd0c95 0x18b446386ef0b4e 0x6c46d883513f2) (w 0x7c1308cc3103e 0x2603d8009070a 0x6e29082730e75 0x1dd201ec2670011)) (q (w 0x162c4a6841b09ce 0x1566e583630dfe 0x378203dc44102b5 0x169c2f285df0826) (w 0x2560d681af0abe 0x199411581750205 0x252026c101009a 0x5a4160815502ae))) (q (q (w 0x1bcc353899f0ed6 0x204c4fc82950dde 0x1c46888930fee 0x14541b18055077a) (w 0x15639486610b16 0x224c45280771025 0x179c0f2827480ef 0x23ec4a48631064e)) (q (w 0x1bbc37a880313a6 0x27e444e88750dda 0x15403b8a850c5a 0x1c39486610f3e) (w 0x1de1de8aae80ab 0x104c09b4095819e 0x6c3a2873b081e 0x220444d880900ae))))) (q (q (q (q (w 0x175416d847e8037 0x6a02bc37f0a22 0x118c10e89f912ca 0x196a00dc055012a) (w 0xef410640558026 0x25600d87290cc2 0x226426880611239 0x259c02b88b5018a)) (q (w 0x1c06786611ba2 0x22d2030c0950036 0x83402a8835009a 0x6e04a801b00c2) (w 0x19842c583bd0681 0x325a026c01b0e52 0x19846e880570312 0x1343e788350fb2))) (q (q (w 0x13600d8295000e 0x142c080808b0205 0x1343e680130726 0x2400f803d0036) (w 0xf600483710037 0xaac17c8dd100ed 0x2400f801b007a 0x227454288d08013)) (q (w 0x7e012827a8037 0xf605285bd07cd 0x1360048f391161 0x22c43eb82551d9e) (w 0xe3409940558012 0x186004825480af 0x81c08884f30099 0x22c433184d51022)))) (q (q (q (w 0x15445e87d70012 0x16a41b78eb4809b 0x1f5c4588001118e 0x13602688db0012) (w 0x13445186b70041 0x2445888d3111e 0x38c079404d8fae 0x3bc41781f680ab)) (q (w 0x92c5e0407789c6 0x7bc03682e9049e 0x7dc13f80550452 0xb2c0448e7710ee) (w 0xbac0f7805480db 0x1ba04ac2cb07a6 0x302037c05508ae 0x10040ce82290136))) (q (q (w 0x21dc6e28403080a 0x3cf420f806f029a 0x1884165808900da 0x1b403b819880db) (w 0x1b604482cb072e 0x2be430e84350919 0xcb436a8413177e 0xce461b83270a3a)) (q (w 0x1e243c986f71292 0x12e40eb8c0f0f2a 0xcfc2508a9080df 0x1ed443b82991cee) (w 0x1fd4077818f029a 0x22c4469888f00de 0xe5c40880610012 0x236c2d480890596))))))) (q (q (q (q (q (q (w 0x231c026851500da 0x446389ed0002 0x413588a28003 0x600488b100c2) (w 0xa6a030c11d0621 0x39dc2ff887f10ee 0x17426a8b970cc6 0x128468f8a8a80db)) (q (w 0xca419d8c270dde 0x1540f789d505d6 0xa641658089029a 0x2e0461340558b52) (w 0x3bbc250852d108e 0x4ec0a08e7706ca 0x1b446d805510ee 0xe5c46381950f6a))) (q (q (w 0x22f404482cb00ba 0x113a02ac04d0002 0xd4c6a783811c66 0x21e156808680df) (w 0x7c454a8f6b119d 0x1e2417586ad13a6 0x18d4194832d0f2a 0x21c46385a9184e)) (q (w 0x1ed4082829900de 0x223c13f8079029a 0x8425f842f11a6 0x1fd416580891022) (w 0x13400088bd082e 0x15445180091162 0x73c7a280ea80df 0x2be203cc2ad06ce)))) (q (q (q (w 0x309c048832d1d06 0x16a4469888f0532 0x2b442028722810f 0x1ed4214839f032a) (w 0x2341e68353010e 0x1dac0b58169089e 0x1e3c3c886ad12a6 0x231c2d486350f2a)) (q (w 0x1bc43b812100f2 0x10bc01084bf1022 0x1fd402a88a31196 0x244588089082e) (w 0x1341658001117a 0x231c02e88a280ab 0x3bc43b844880df 0x236c465882f1dfe))) (q (q (w 0x1ba043c04d0012 0x2232037c83510c2 0x198c02e806d0286 0x17645e88cb028e) (w 0x17446d806f1179 0x1340008055052e 0x1763fa87b50012 0x51c46d829500dd)) (q (w 0x1343fa805d032a 0x17600088bd00aa 0x9dc2f780990f8d 0x4f415d8ea10076) (w 0x231c469888f1c8a 0x267c37689d3106a 0x26ac2048ae90dde 0x64402a80870f6a))))) (q (q (q (q (w 0x13400088bd00ba 0xb6c5ec865e80db 0x26ac204806d0292 0x88420e8627163e) (w 0x1dac14b8531081a 0x1543da8ae90de6 0x13402e81910b3a 0xef2037c001117a)) (q (w 0x37c036408d8942 0x126a036c05d009a 0x524224805f0566 0xf443b8aef00da) (w 0x3bbc211817b06be 0x1bc4516808d00de 0x231c3da829715d2 0x1740c88087106a))) (q (q (w 0x13400088bd00aa 0x3914059817880bf 0x21dc1b38a4480db 0x6441dd806d0292) (w 0x31a036c0850852 0x27c1af803d017e 0x21403687971dde 0x20d4463805f0852)) (q (w 0x15402e8191010e 0x600088bd009a 0x22cc01ec3bd04cd 0x12e4000800902c2) (w 0x400481611166 0x1f6400588c8809b 0x176133800080ab 0x4347638a750cf5)))) (q (q (q (w 0x230202fc4b70226 0x36e2036c7d10016 0x2f2c02f83450692 0x2524160813903fe) (w 0x274c4cf869d0ed6 0x1bbc37886f30dea 0xa544fc85710dda 0x413380070316)) (q (w 0x2e9c65c893a80bf 0x27b432780550cc2 0x84000826700be 0x12e401e404d809a) (w 0x2b1a01ec04d0002 0x1fdc13386610e52 0x1343498266809b 0x1fda026c7f10fc6))) (q (q (w 0xdc408782f91ba2 0x1fa4000804d0f72 0x226201ec03d0012 0x2445380210662) (w 0x8ec44c404d8002 0xf43f5804d0aea 0x61c3e5403d8002 0x6540418396809b)) (q (w 0x3440698e1480bf 0x14bc66c8e7901fe 0x1c1441985f30442 0x14fc705800909aa) (w 0x400386670e52 0x27b45aa406f807a 0x24394826700de 0x428a820d0cce)))))) (q (q (q (q (q (w 0x15d444d406f807a 0xef425082348107 0x1b4460812d0b16 0x23a036c835000e) (w 0x274c4cf84ad0982 0x6cc37686ef077a 0x230c440863713f2 0x1b433287291972)) (q (w 0x20d414a803d0002 0x20a036c05d00de 0x1bc03688350726 0x1b6000803d00ba) (w 0x43a041c6d906b1 0x1bc00082bd0ea6 0xe4c218408580da 0x1b4042806f007a))) (q (q (w 0x584459403d8002 0x2c3c206877480db 0x1be1b187bf0836 0x18843308f5b0499) (w 0xf4271882f03b2 0x21602e80010012 0x23e43b3871b1a01 0x19e40b2874711d6)) (q (w 0x3b8409a80650176 0x764464853b036a 0x8406c8d3f0076 0x23446ae8893052a) (w 0x162c037403b800e 0x1d3c799881280cb 0x3b8409a80630176 0x194464853b036a)))) (q (q (q (w 0xf401d84a109c2 0x234444982950042 0x4004806d000e 0x18e69f81d88077) (w 0x1b404286710075 0xee02e80090002 0xf401d82330001 0x116c69f83688077)) (q (w 0x20c761406581de 0x23ac6b5820b1476 0x1d1439d86f70d92 0x128440984fb0a3a) (w 0x59c2d585ad00ca 0x8413687b70832 0x235c14a800900da 0x6d4000800711a2))) (q (q (w 0xfc04287d900aa 0x2401e805d0076 0x1bcc2e28f068077 0xc8c2d389f90302) (w 0x198414a892b123a 0xec0df8f3880df 0x24000806d0042 0x1b4010803b1616)) (q (w 0x1152041c0090002 0xec45280830062 0x24000806d0042 0x2e426e806e8063) (w 0x401e803103b6 0xee71c8c548063 0x22a4037c08d00c5 0xf400080090b0a))))) (q (q (q (q (w 0x1ffa041c0310c56 0x252451186850342 0x1bc437a88fb0d3a 0xc404189f90dde) (w 0x39c3df408380ba 0x20d445a806309c2 0xc402e80830c56 0xfa041c001007a)) (q (w 0x2022042c04d142e 0x20c04240878016 0xc441a80870012 0x13401f84fb00ba) (w 0x1f3a042c0090106 0x1472037c83500de 0x128420c8ae91296 0x2c13680650f5e))) (q (q (w 0x17441a808500de 0xfc018803d0002 0x6aa037c0090106 0x5c43d7835d0352) (w 0x14c4e0822110f6 0x199404b808b04be 0x4b402e8063106a 0x135c00080d90062)) (q (w 0x1f3a041c03d00de 0x73402e806300ca 0x135c00080310106 0x22da031c03d00de) (w 0x2c2c02b401b8036 0x18c5428875113e 0x1c315801b0062 0xc4031800909ca)))) (q (q (q (w 0x824403401b8002 0x6c43e88b91132 0xc4031800909ca 0x18c32780008037) (w 0x6c004803f150a 0xe4c44d40098062 0x7b439487ae8037 0x19fc25083dd0cca)) (q (w 0x20d4031803d0036 0x24000803100ba 0x6c05b86368037 0xf4000805d106a) (w 0x1a42000c0090062 0x173c468400989ea 0x158c02485648037 0xf60f582e48063))) (q (q (w 0xd2a024c1f50001 0x13c45540578232 0x18e02788b280bb 0x21e2032c04f114d) (w 0x13c454406f809e 0x2165e380008107 0x122043c2570439 0x4231808700de)) (q (w 0x1be12b88ac8093 0x4e4402828d05ad 0x18243c186830d46 0x40378001008e) (w 0x124034804710f2 0x246c03540498002 0x14bc00a847702e6 0x198c12182530442)))))))) (q (q (q (q (q (q (q (w 0x5c6eb895f0522 0x13c034860b008e 0x3c5c03140158002 0x356a00bc0010092) (w 0x16a40414049855a 0x3b2c0d685a70092 0x23ec3c186831bc6 0x403486090ef2)) (q (w 0x315400e80008093 0x1e3411c825b0092 0x1bdc00b83391446 0x1de447d87830d06) (w 0x147a00ec0010c12 0xea024c4f90152 0x1e3411c8ed304b6 0x23ec00e83391446))) (q (q (w 0x1e0c3bc86f70d06 0x21400b80010c12 0x1f2c0278000802f 0xd8c373401d802e) (w 0x118c27b872d0f9e 0x1de400b81190696 0xee000801d0c0e 0xec156872d0f9d)) (q (w 0x4641a586070ef2 0x2f1c00b8001003a 0x2f743d740178002 0x7630387790e5a) (w 0x53a01dcbdd0f6d 0x8e00b814b0046 0x1660f980590af1 0xb2c0f889fb004d)))) (q (q (q (w 0x430487830dee 0x9e15c80170112 0x5c1cb80610045 0x45c25a85528047) (w 0x1bdc00b812d028a 0x2fcc07687830d06 0x1de43c088fb1292 0x402386090012)) (q (w 0x17c005801c8013 0x400483870596 0x63c1614009802e 0x204a00ec001002e) (w 0x12dc11e897d0656 0x1fdc7bc878d0672 0x51428a8049003a 0x23ac29d8017025a))) (q (q (w 0x1e044a488f90ef2 0x6c3c186f704b2 0x9c303877713a6 0xea00dc001008e) (w 0x8c00d838700be 0x2404380550596 0x40238017025a 0x12844ba865e8013)) (q (w 0xc473b85c50bb2 0x201404a832b0772 0x1e3419c828f0652 0x54310851500ee) (w 0x274c4a482591166 0x1ddc3c086f70e5a 0x14ec30387830ef2 0x22b400580890106))))) (q (q (q (q (w 0xb2c000802700ba 0x9c01780170012 0xf5c00040098002 0x2400b81250596) (w 0xab40d84001810a 0x4bc16980d7033e 0x30c61540098002 0x9e2005c1eb138a)) (q (w 0x220c2ac400d801a 0xabc07482cc802b 0x7bc00440178002 0x40b687ca8013) (w 0x5c00480028037 0x67c06b82d31176 0x1e0c37b89f90002 0x2600080510c1a))) (q (q (w 0x417980d70019 0x401c8008801b 0x974091847c8013 0x92400a40178006) (w 0x40cf8183048a 0x762ff847a802b 0x448c807b0c01 0x9e35080368047)) (q (w 0x2b6a017c02100d9 0x41664027804e 0xde000831c8063 0xb4201cc001059d) (w 0x407d403b8002 0x12600080e0808f 0x3c2028c00101d1 0x416240558002)))) (q (q (q (w 0x17e00080fc80bb 0x35a030c0010381 0x40e940638002 0x1b600083a880d7) (w 0x452037c0010a89 0x431440778002 0x20e00086e880f7 0x4aa042c001023d)) (q (w 0x441c40878002 0x23600088828117 0xf2a047c001066d 0x40af40918002) (w 0x25e0008814812b 0x237a04cc0011089 0x4470409b8002 0x28600088e2813f))) (q (q (w 0x23b2051c0010fc9 0x448540a58002 0x2a600081b8814f 0x1d8a059c0011225) (w 0x402d40b58002 0x2de000892e80b7 0x24d205cc0011041 0x41c740bb8002)) (q (w 0x2fe000879c817b 0x8b201ac0010069 0x409f40c18002 0x316000836a8187) (w 0x1c42016c0010059 0x407240c78002 0x34600082f08193 0x21ca069c00105e5)))))) (q (q (q (q (q (w 0x407a40d78002 0x36e000857a81b3 0x83a06fc00101ed 0x40dd40e18002) (w 0x396000819e81c7 0x69a073c001036d 0x40e140e98002 0x3b600081ca81d7)) (q (w 0x782077c001053d 0x416940f18002 0x3d600081c481e7 0x68a07bc0010349) (w 0x409740fb8002 0x3e600080f881fb 0xf6207fc00105e9 0x413141018002))) (q (q (w 0x41600083b48207 0x7f2083c001063d 0x4094410d8002 0xce0008032821f) (w 0xa8a055c0010155 0x83446d40018002 0x45604088a28227 0x45e1c5802f1195)) (q (w 0x22f208dc0691145 0x17ec011406580ca 0x25743bd801d0bee 0x22c200ec50b055a) (w 0x3c032402380d2 0x1a43eb411d8f9a 0x48603488bc823f 0x1e0c08486f71395)))) (q (q (q (w 0x3cc03186091856 0x29c07d80028247 0x47a07dc0f301ca 0x4a608780fb0012) (w 0x18c05080c90005 0x1a2050c0f301f2 0x2408a80c98012 0x2c2401481d4822b)) (q (w 0x2140f5808b05ca 0x39403180c911b6 0xa607980f901fa 0x13cc641801502dd) (w 0x1cec1568c6b1e4a 0x22f43fa84b3008a 0x18ac33481290246 0x28407980630052))) (q (q (w 0x2d4a00ac115021e 0x24dc47d8af50bd2 0x3cc3a980148117 0x286004811a802b) (w 0x33458483cf00f1 0x20407980f9003a 0xa431581290246 0x21200ac0150102)) (q (w 0x45c1c5801b0016 0x3cc07e80090042 0x842005c115002a 0x1c40f781bd042a) (w 0x3cc072806301f6 0x2bbc0de401d81fa 0x3e4031809b01be 0x78c117402981e6))))) (q (q (q (q (w 0x16bc6f08b2b05d2 0x2ffc31886351802 0x26ec3aa879302a2 0x2ddc41384bf0116) (w 0x22c400e8029093e 0x24064888f119e 0x3cc07c803500c6 0x20408a800b002a)) (q (w 0x5606987528017 0x1ac037401d8142 0x34407b80f1010a 0x118c10e80268053) (w 0x1f5c005888f003a 0x204406488db0052 0xa606480090242 0xccc57780851e35))) (q (q (w 0x1884014866310b2 0x8ba014c0c911b6 0x2ffc0a8863507e2 0x1bbc4e988fb16a6) (w 0x1fd40f1833b0dda 0x26c0598329046e 0x34443b800101e2 0x204401387d7014e)) (q (w 0x87400481210962 0xa54447801d08c6 0xd406488cf0052 0x10443da40278016) (w 0x1fd42e385e30f2e 0x223c25084bf1d66 0x1ae379876b052a 0x2c405788e71c39)))) (q (q (q (w 0x1cf42e482690502 0x1ac6078bff0d9e 0x15046098be517a2 0x223c00e8463043a) (w 0x1f5c2858035119e 0x24dc37680c90156 0x1bc434e86ef11f6 0x9c19e86f30ed6)) (q (w 0x204400582950052 0x27e400540718192 0x2f940358c0e80f3 0x1e4378869d04ca) (w 0x740148463043a 0x2c01a88cf111e 0x9c05587d70a16 0x32440880710192))) (q (q (w 0xca40394027802a 0x21dc06b82e70fea 0x47c05a80a701a2 0x18c004811b0232) (w 0x2c14a80270036 0x1a408b401b802a 0x23ec3b581e88053 0x2f940e84035926e)) (q (w 0x23e447d869d07c2 0x44437686ef0de2 0x223c46989f9085e 0x46c01180290232) (w 0x2c00d80270012 0x9c4024009802a 0x24743400b8012 0x7e2004c00b003a))))))) (q (q (q (q (q (q (w 0x54004400b95e6 0xc2c0ee80c68013 0xa4c04f8203044e 0x26400140158012) (w 0x17c001401b816e 0x3b4018401d80a2 0xebc060402780be 0xa606880f7190a)) (q (w 0x36a028c0910f95 0x77202fcb2d02ee 0x15c3eb406b8106 0x1c606b8b4280af) (w 0x89405481f11c21 0x2640018441024e 0x18c079810f020e 0x1ac01840738012))) (q (q (w 0x2c00d406b8012 0x18c003809705ca 0x1ad4030400b81a6 0x3cc065401b8cea) (w 0x13c3e5406180c6 0x1e64a6821e809f 0x9c04183b904fd 0x1a4079806301b2)) (q (w 0x23c3c5404f809e 0x25405f80818006 0x269c17281eb03de 0x22e03180f3004e) (w 0x13c04581190235 0x13e00485610a7e 0x3cc03183330079 0x7600e8080807b)))) (q (q (q (w 0x740f78aa305d1 0x14fc013803d012a 0x13c07980630ac2 0x1ba027c0690012) (w 0x12c57780f503aa 0x740f782e905ca 0x3cc0318027012a 0x214039401d807a)) (q (w 0x3b4584827e804f 0xea025c0f301ea 0xf7a037c0df00ee 0x5a427e83c702aa) (w 0xcec6358bcf17e2 0xbfc377873b0d5a 0x11625f8045058e 0xca4022877b00c9))) (q (q (w 0x2c2400180370882 0x1fd4408888f11a6 0x3cc087804b00de 0xf4011802711b6) (w 0x14fc027801d0236 0x1ac201bc0090ac2 0x55411f801b1bc2 0xc540b4816b0a8e)) (q (w 0xd54356874b0ed6 0xb643ca878f0f22 0x223c46985a90c6a 0x12fc40888c70a76) (w 0x43c025806f0fea 0x8c01388db01e6 0x13c00e811b007a 0xdc00c85610a7e))))) (q (q (q (q (w 0x2240a6401b8012 0x2cc0f780030092 0x532013c0f310ee 0xde079807d00aa) (w 0x38410d85a90e71 0xdc0848cf9023a 0x20442178463118e 0x40403b87f5097e)) (q (w 0xf43eb80f3004e 0x7408d801b0042 0x242b0853f009e 0x3d40f7806e804f) (w 0x3cc03180ef05d2 0x3b2c1204037807a 0x1bbc37988fb0ed6 0x2dfc01085a90676))) (q (q (w 0x8dc07a821104fa 0x1d4172832915de 0x223c079806303de 0x46c463801b0042) (w 0x13c2b0853f003a 0x3a408540458012 0x39c06a80f515de 0x114595800300de)) (q (w 0x118c01e8077006e 0x6c01380f3025a 0xdc05687f4806f 0x7408d8021118e) (w 0x6c2b0853f009e 0x24c34340378012 0x4c42358d5906f2 0x234c088831502a6)))) (q (q (q (w 0x1c5c47c842f111e 0x1c84356816b02d2 0x843fa84bf104e 0x3b403780191022) (w 0x3cc01e8037000a 0x14fc027801d0236 0x24013801b0ac2 0x661878078800b)) (q (w 0x2429f801d00d1 0x77c0d8807a8037 0x7c4079806301da 0x6e030801a803b) (w 0xecc03e81d50201 0xae400e402781e6 0x233c0f882e90552 0x16200ec0f300c6))) (q (q (w 0xec0468b2b0572 0x2bbc07a8027003a 0x233c0f882e905ca 0x1400d80f300c6) (w 0x7415c81b0803b 0x7c41728aef01ea 0x18c079801b119e 0x254c3714005800a)) (q (w 0x1200dc6350f1e 0x16a400d400584ce 0x3dac00f8d2a8037 0x5a00ec5a914f2) (w 0x10e400c80a5002a 0x17c0354015800a 0x2f200bc0ff021a 0x18c023806b15fa)))))) (q (q (q (q (q (w 0xcc0064019800a 0x1f7408d400d800a 0x28c1a18158803f 0xce5e38004804f) (w 0x80406c80d1004d 0x2e43eb82190f16 0x18c02d8621019e 0x9e00280090a7e)) (q (w 0x18c06c80d1002d 0x12e45bf4017800a 0x6400587b90652 0x1f343eb80d3001a) (w 0x9c01680170f9e 0x360048005052a 0x214248851304e1 0x30d402f806d15de))) (q (q (w 0x5403580830ad6 0x34408280ff01d6 0x1c3eb80d9018a 0x140318033001a) (w 0x34327811a801b 0x1746698056801b 0x198c4ed888d01b2 0x5a00ac009005a)) (q (w 0x1f5a00bc5610c56 0x13400a80170176 0x5e00680330026 0x2d6446387650e6d) (w 0x9e004800501b2 0x9c3eb80070fa1 0x4c0268015002e 0x3400f800d0066)))) (q (q (q (w 0x229c06788be801b 0x4e00280090122 0xca440981111581 0x236c06980190016) (w 0x118c019812d052a 0x56002800d0026 0x1414a81110ae1 0x4c00a805b1022)) (q (w 0x942009c00d0066 0x1bac633826f003a 0x1a743b58949187a 0x23e44e988eb145a) (w 0x1bbc37886f30dea 0x16a404882870dda 0x564fc8009000a 0xa5446988c7111e))) (q (q (w 0x1400680130066 0x2fbc34240178012 0x1bd4475869d1292 0xca419e86ef0de2) (w 0x34c00c85970016 0xa540488463002e 0x4c315800d025a 0x22da005c009000a)) (q (w 0x21f445e80070722 0x4c019800b116a 0x21a005c009000a 0x14c33189db00ba) (w 0x4b401985150226 0x9ea009c00d0016 0x194c3b580251d06 0x130437786f31516))))) (q (q (q (q (w 0x1fd431689f9095a 0x231c02985a9008e 0x4b414a803311a6 0x14009800b001a) (w 0x2e00580bb0012 0x4e005805b0235 0x226400980151149 0x226c44f800d052a)) (q (w 0x24002800b10ea 0x2e005811b0176 0x14004809100c9 0x17942d98c08801b) (w 0x2a009c5a91d06 0xdb406e4015888e 0x30c02480031356 0x1f5c06883c100aa))) (q (q (w 0x1a403188b1001a 0x3600a8009000a 0x20446e38bf90e75 0x842588069118e) (w 0x3400a80090016 0x3600a8069117a 0x38c41308b370021 0x1b12008c15d070a)) (q (w 0x3b2c75782891bc2 0x23ec516876b068e 0x1bbc37886f311d6 0x2c002853b0b52) (w 0x1a6c01a869e802f 0x30dc6258cbd04ca 0x1ed40338017067a 0x8640fd832f0f2e)))) (q (q (q (w 0xc44788d3119e 0xa542858c9f1cb6 0x16a45c987f51022 0x1a405587d7118e) (w 0x5400480050016 0xe4129819a802f 0xc407182dd013a 0x884123832f0056)) (q (w 0x98400885fb169a 0x5c0ae83851c62 0x16a45c987f501be 0x396c00180430226) (w 0x142c03180ab193e 0x1a40068515118e 0x2400a80050016 0x1c403f83b28007))) (q (q (w 0x15ba008c0d10206 0x4a00bc00500ce 0x23ac47d876b15c2 0x1bb437786f311f2) (w 0x1414a801713f2 0x443eb88110027 0x145444788c711a6 0x2403481170046)) (q (w 0x127a008c00b002a 0x45c2d480111726 0x3403488c70006 0x2400a800b000a) (w 0x432880288007 0x60028cb9024a 0xb43e780410b35 0x402d84630122))))))))) (q (q (q (w 0x60048015000a 0x21f445b83910225 0x180c0038001116a 0xc004800500b6) (w 0x31ea000c0030176 0x61c217880909f6 0x401784b10c06 0x1e004800b0006)) (q (w 0x12c4301801b030d 0x2c0018001005e 0x180c0c3800f000e 0x22a2003c0030002) (w 0x1c00088b5167a 0x142006c00b0012 0x6a002c0050012 0xc000802f0962))) (q (q (w 0x1600080050016 0xfc4538013100d 0x3400288b910fa 0xc000802f000e) (w 0x2ec00140018016 0x2 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h16 h27 h28 h30 h32 h36 h44 h52 h56 h58 h59 h64 h79 h91 h100 h108 h122 h123 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753176 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3968 u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1001,(R u101 Z1995 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u100 Z183 100),Z4087,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u56 Z1189 56),(R Z2222 u123 123),Z3337⟩,⟨Z507,Z1440,Z2400,Z3641⟩,⟨Z736,(R u100 Z1797 100),(R u100 Z2676 100),Z3863⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3991,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2046,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z289,Z4119,Z289,Z289⟩,(R (R Z1232 u96 96) u120 120),Z2329,Z3437⟩,⟨(R u91 Z546 91),Z1545,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3715⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1867 100),(R u101 (R u85 Z2742 85) 101),Z3900⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4012,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1083 21),(R u121 Z2106 121),(R Z3207 u122 122)⟩,⟨⟨Z402,Z4141,Z402,Z402⟩,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z2349,Z3506⟩,⟨Z597,Z1659,Z2541,Z3762⟩,⟨Z904,(R u37 Z1906 37),(R Z2802 u120 120),Z3922⟩⟩,⟨⟨⟨Z146,Z4037,Z146,Z146⟩,(R u21 Z1140 21),(R (R Z2169 u108 108) u122 122),(R u127 Z3291 127)⟩,⟨Z488,(R u91 Z1381 91),Z2373,Z3568⟩,⟨(R (R Z668 u69 69) u79 79),(R u100 Z1751 100),Z2594,Z3824⟩,⟨Z934,(R u101 Z1939 101),(R (R u56 Z2883 56) u64 64),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3973 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z1999 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u100 Z187 100),Z4092,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u32 Z1193 32),(R u37 Z2285 37),Z3352⟩,⟨Z512,(R u85 Z1475 85),Z2413,Z3661⟩,⟨(R Z747 u16 16),(R u100 Z1801 100),(R u100 Z2683 100),Z3873⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3998,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1064 85),(R u100 Z2055 100),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z305,Z4125,Z305,Z305⟩,(R Z1256 u27 27),Z2335,Z3454⟩,⟨(R u91 Z558 91),Z1553,Z2471,Z3721⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1880 37),(R u56 Z2764 56),Z3907⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4020,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1106 85),(R (R Z2138 u44 44) u58 58),(R u127 Z3240 127)⟩,⟨⟨(R u1 Z417 1),Z4146,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1336 u122 122),Z2358,Z3515⟩,⟨(R Z613 u108 108),(R u37 (R u1 Z1678 1) 37),(R (R Z2565 u52 52) u58 58),Z3776⟩,⟨Z922,(R u37 Z1910 37),(R u56 Z2813 56),Z3929⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4042,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1154,(R (R Z2193 u44 44) u59 59),(R (R Z3316 u96 96) u120 120)⟩,⟨Z495,(R (R u91 Z1391 91) u123 123),Z2377,Z3610⟩,⟨(R (R (R Z694 u10 10) u16 16) u30 30),Z1755,(R (R Z2619 u52 52) u59 59),Z3828⟩,⟨(R Z957 u27 27),Z1958,(R u57 Z2924 57),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3978 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1036,(R u56 Z2021 56),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z261,Z4098,Z261,Z261⟩,(R u56 Z1198 56),(R u101 Z2307 101),Z3378⟩,⟨Z519,(R u85 Z1488 85),(R u127 Z2425 127),Z3668⟩,⟨Z816,Z1817,(R u100 Z2693 100),Z3877⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4002,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1069 85),(R u57 Z2070 57),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z320,Z4130,Z320,Z320⟩,(R u121 (R u91 Z1274 91) 121),Z2341,Z3463⟩,⟨(R (R (R Z587 u10 10) u16 16) u44 44),(R u127 (R u91 Z1592 91) 127),(R Z2483 u108 108),Z3746⟩,⟨Z896,(R u101 Z1891 101),(R u56 Z2768 56),Z3912⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4025,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1110 85),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u127 Z3247 127)⟩,⟨⟨(R u65 Z440 65),Z4152,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1340 u122 122),Z2365,Z3522⟩,⟨(R Z617 u108 108),(R u101 (R u65 Z1704 65) 101),Z2580,Z3783⟩,⟨Z926,(R u37 Z1915 37),(R u127 Z2852 127),Z3933⟩⟩,⟨⟨⟨Z175,Z4047,Z175,Z175⟩,(R u85 Z1159 85),Z2207,Z3321⟩,⟨Z499,(R u91 Z1423 91),Z2381,Z3616⟩,⟨Z708,Z1763,Z2636,Z3833⟩,⟨(R u91 Z971 91),(R u37 Z1962 37),(R u57 Z2928 57),Z3955⟩⟩⟩,⟨⟨⟨⟨Z35,Z3983,Z35,Z35⟩,Z1040,(R u56 Z2031 56),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z284,Z4115,Z284,Z284⟩,(R u56 (R u32 Z1202 32) 56),(R u101 Z2316 101),Z3432⟩,⟨(R Z533 u27 27),Z1533,(R (R Z2457 u16 16) u44 44),Z3708⟩,⟨(R (R Z827 u79 79) u96 96),(R u100 Z1854 100),(R u37 (R u21 Z2716 21) 37),Z3895⟩⟩,⟨⟨⟨Z87,Z4006,Z87,Z87⟩,(R u21 Z1077 21),(R u121 Z2093 121),Z3198⟩,⟨⟨(R Z374 u16 16),Z4135,(R Z374 u16 16),(R Z374 u16 16)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2345,Z3495⟩,⟨(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z2488,Z3758⟩,⟨Z900,(R u101 Z1898 101),Z2796,Z3918⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4029,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1130 21),(R (R Z2164 u108 108) u122 122),(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨(R u65 Z447 65),Z4159,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u91 Z1372 91),Z2369,Z3559⟩,⟨(R Z644 u5 5),(R Z1734 u36 36),(R Z2589 u122 122),Z3789⟩,⟨Z930,(R u101 Z1935 101),(R u56 Z2869 56),Z3938⟩⟩,⟨⟨⟨Z179,Z4083,Z179,Z179⟩,(R u85 Z1170 85),(R (R Z2217 u108 108) u123 123),Z3327⟩,⟨Z503,(R u91 Z1430 91),Z2387,Z3620⟩,⟨Z715,Z1785,(R Z2644 u123 123),Z3859⟩,⟨Z985,(R u101 Z1985 101),(R u121 Z2941 121),(R Z3962 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3970 u79 79),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1010 u28 28),(R u101 Z1996 101),Z3052⟩,⟨⟨Z184,Z4088,Z184,Z184⟩,(R u32 Z1190 32),Z2276,Z3339⟩,⟨Z508,(R Z1446 u96 96),(R Z2406 u63 63),Z3644⟩,⟨Z740,(R u100 Z1798 100),Z2677,Z3864⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3992,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1060 85),(R u100 Z2048 100),(R u121 Z3137 121)⟩,⟨⟨Z291,Z4121,Z291,Z291⟩,Z1235,Z2330,Z3439⟩,⟨Z547,Z1546,Z2465,Z3716⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R u100 Z1868 100) u108 108),(R u101 (R u85 Z2745 85) 101),Z3901⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4013,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1103 85),(R u121 Z2109 121),(R Z3209 u122 122)⟩,⟨⟨Z403,Z4142,Z403,Z403⟩,Z1325,Z2353,Z3509⟩,⟨Z603,(R u37 (R u1 Z1666 1) 37),Z2560,Z3763⟩,⟨Z906,(R u37 Z1907 37),(R Z2803 u120 120),Z3923⟩⟩,⟨⟨⟨Z149,Z4039,Z149,Z149⟩,(R u21 Z1141 21),Z2170,(R u127 Z3293 127)⟩,⟨Z489,(R u91 Z1384 91),Z2374,Z3569⟩,⟨(R (R Z670 u69 69) u79 79),(R u100 Z1752 100),(R (R Z2615 u52 52) u59 59),Z3825⟩,⟨Z936,(R u101 Z1940 101),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3974 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z2000 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z188,Z4093,Z188,Z188⟩,(R u56 Z1195 56),(R u37 Z2287 37),Z3353⟩,⟨Z513,(R u85 Z1481 85),(R u127 Z2414 127),Z3663⟩,⟨(R Z748 u16 16),Z1808,(R u100 Z2687 100),Z3874⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3999,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1065 85),(R Z2061 u120 120),Z3158⟩,⟨⟨Z308,Z4126,Z308,Z308⟩,(R u121 (R u91 Z1265 91) 121),Z2336,Z3456⟩,⟨(R Z560 u79 79),(R u32 Z1556 32),Z2475,Z3724⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R Z1888 u5 5) 37),(R u56 Z2765 56),Z3908⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4021,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1107 85),(R (R (R Z2140 u10 10) u44 44) u58 58),(R u127 Z3241 127)⟩,⟨⟨(R Z429 u10 10),Z4148,(R Z429 u10 10),(R Z429 u10 10)⟩,(R Z1337 u122 122),Z2359,Z3517⟩,⟨(R Z614 u108 108),(R u101 (R u65 Z1692 65) 101),(R (R Z2567 u52 52) u58 58),Z3778⟩,⟨Z923,(R u37 Z1911 37),(R Z2832 u63 63),Z3930⟩⟩,⟨⟨⟨Z172,Z4043,Z172,Z172⟩,(R u85 Z1156 85),(R (R Z2194 u44 44) u59 59),Z3317⟩,⟨Z496,(R (R u91 Z1392 91) u123 123),Z2378,Z3613⟩,⟨(R (R (R Z697 u10 10) u16 16) u30 30),Z1756,Z2623,Z3829⟩,⟨(R u91 Z967 91),(R u37 Z1959 37),(R u57 Z2925 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3979 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1037,(R u56 Z2025 56),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z262,Z4099,Z262,Z262⟩,(R u32 Z1199 32),(R u101 Z2310 101),Z3399⟩,⟨Z521,(R u85 Z1493 85),(R Z2430 u79 79),Z3670⟩,⟨Z818,(R u100 Z1847 100),(R Z2695 u120 120),Z3878⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4003,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1073 85),(R u57 Z2074 57),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z333,Z4131,Z333,Z333⟩,(R u121 (R u91 Z1277 91) 121),Z2342,Z3467⟩,⟨(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44),(R u127 (R u91 Z1597 91) 127),(R Z2484 u108 108),Z3749⟩,⟨Z897,(R u101 Z1894 101),Z2770,Z3913⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4026,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1111 85),Z2150,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z441 65),Z4156,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1368 91),Z2366,Z3524⟩,⟨Z619,Z1712,Z2583,Z3784⟩,⟨Z927,(R u101 Z1932 101),(R Z2855 u120 120),Z3934⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4048,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1166 85),Z2209,Z3322⟩,⟨Z500,(R u91 Z1424 91),Z2382,Z3617⟩,⟨Z709,Z1765,Z2639,Z3835⟩,⟨Z972,(R u37 Z1969 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3984,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1041,(R Z2033 u36 36),Z3105⟩,⟨⟨Z285,Z4116,Z285,Z285⟩,Z1214,(R u101 Z2317 101),Z3433⟩,⟨(R Z538 u27 27),Z1536,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3710⟩,⟨Z830,(R u100 Z1856 100),(R u37 (R u21 Z2719 21) 37),Z3896⟩⟩,⟨⟨⟨Z88,Z4007,Z88,Z88⟩,(R u21 Z1079 21),(R u121 Z2096 121),Z3204⟩,⟨⟨(R Z378 u16 16),Z4136,(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z2346,Z3500⟩,⟨Z592,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R u57 Z2490 57),Z3759⟩,⟨Z901,(R u101 Z1901 101),Z2797,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4031,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1131 21),(R (R Z2166 u108 108) u122 122),(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨(R u65 Z450 65),Z4165,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1373 91),Z2370,Z3563⟩,⟨Z651,(R Z1735 u36 36),(R Z2591 u122 122),Z3816⟩,⟨Z931,(R u101 Z1936 101),(R u56 Z2875 56),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4084,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1171 85),(R (R Z2219 u108 108) u123 123),Z3328⟩,⟨Z504,Z1434,Z2389,Z3632⟩,⟨Z719,(R Z1787 u36 36),(R Z2645 u123 123),Z3860⟩,⟨Z989,(R u101 Z1986 101),(R u121 Z2942 121),(R Z3963 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3971 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1997 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u100 Z185 100),Z4089,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u56 (R u32 Z1191 32) 56),(R u37 Z2278 37),Z3341⟩,⟨Z510,Z1447,Z2409,Z3645⟩,⟨Z743,(R u100 Z1799 100),(R u100 Z2681 100),Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3996,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1061 85),(R u100 Z2050 100),(R u121 Z3138 121)⟩,⟨⟨Z293,Z4122,Z293,Z293⟩,(R u57 Z1242 57),Z2332,Z3445⟩,⟨(R u91 Z548 91),(R Z1547 u96 96),Z2469,Z3718⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R u100 Z1869 100) u108 108),(R u101 (R u85 Z2746 85) 101),Z3904⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4014,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1104 85),Z2112,(R Z3210 u122 122)⟩,⟨⟨Z404,Z4143,Z404,Z404⟩,Z1326,Z2354,Z3510⟩,⟨Z605,(R u37 (R u1 Z1672 1) 37),(R (R Z2562 u52 52) u58 58),Z3764⟩,⟨Z920,(R u37 Z1908 37),Z2806,Z3926⟩⟩,⟨⟨⟨Z155,Z4040,Z155,Z155⟩,(R u21 Z1142 21),Z2188,(R u127 Z3296 127)⟩,⟨Z491,(R (R u91 Z1389 91) u123 123),Z2375,Z3570⟩,⟨Z671,(R u100 Z1753 100),(R (R Z2616 u52 52) u59 59),Z3826⟩,⟨Z943,(R u101 Z1941 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3975 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1019,Z2011,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z247,Z4094,Z247,Z247⟩,(R u32 Z1196 32),Z2299,Z3359⟩,⟨Z516,(R u85 Z1482 85),(R u127 Z2416 127),Z3665⟩,⟨(R Z749 u16 16),Z1809,Z2688,Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4000,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1066 85),Z2064,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z309,Z4127,Z309,Z309⟩,(R u121 Z1268 121),Z2339,Z3458⟩,⟨Z565,(R u32 Z1561 32),Z2477,Z3733⟩,⟨Z883,(R u101 Z1889 101),(R u56 Z2766 56),Z3909⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4023,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),(R (R (R Z2141 u10 10) u44 44) u58 58),(R u127 Z3245 127)⟩,⟨⟨(R u65 Z434 65),Z4149,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1338 u122 122),Z2361,Z3519⟩,⟨(R Z615 u108 108),(R u101 (R u65 Z1698 65) 101),Z2574,Z3780⟩,⟨Z924,(R u37 Z1912 37),(R u127 Z2849 127),Z3931⟩⟩,⟨⟨⟨Z173,Z4044,Z173,Z173⟩,(R u85 Z1157 85),(R (R Z2195 u44 44) u59 59),Z3318⟩,⟨Z497,(R (R u91 Z1393 91) u123 123),Z2379,Z3614⟩,⟨Z699,Z1757,Z2626,Z3830⟩,⟨Z969,(R u37 Z1960 37),(R u57 Z2926 57),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3981,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1038,Z2026,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z270 u5 5),Z4100,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u56 (R u32 Z1200 32) 56),(R u101 Z2311 101),Z3401⟩,⟨Z525,Z1496,Z2435,Z3689⟩,⟨Z821,(R u100 Z1848 100),Z2700,Z3879⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4004,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2076 57),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4133,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1288,Z2343,Z3488⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R Z2486 u108 108),Z3752⟩,⟨Z898,(R u101 Z1895 101),Z2771,Z3915⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4027,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1112 85),Z2152,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z443 65),Z4157,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1369 91),Z2367,Z3525⟩,⟨Z621,Z1729,Z2586,Z3786⟩,⟨Z928,(R u101 Z1933 101),(R u56 Z2862 56),Z3935⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4081,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1167 85),Z2211,Z3323⟩,⟨Z501,(R u91 Z1428 91),Z2383,Z3618⟩,⟨Z710,Z1782,(R Z2641 u123 123),Z3854⟩,⟨(R u91 Z980 91),(R u37 Z1970 37),(R u121 Z2939 121),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3989,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1052 21),(R u100 Z2042 100),(R u57 Z3111 57)⟩,⟨⟨Z287,Z4117,Z287,Z287⟩,Z1220,(R u101 Z2320 101),Z3434⟩,⟨(R u91 Z541 91),Z1543,(R (R Z2459 u16 16) u64 64),Z3712⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u100 Z1865 100) u108 108),(R u37 (R u21 Z2720 21) 37),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4008,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1080 21),(R u121 Z2100 121),(R Z3205 u122 122)⟩,⟨⟨Z399,Z4138,Z399,Z399⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2347,Z3501⟩,⟨Z594,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u121 Z2516 121),Z3760⟩,⟨Z902,(R u101 (R Z1904 u69 69) 101),Z2798,Z3920⟩⟩,⟨⟨⟨Z139,Z4032,Z139,Z139⟩,(R u21 Z1132 21),(R (R Z2167 u108 108) u122 122),(R u127 (R Z3262 u123 123) 127)⟩,⟨Z455,(R u91 Z1375 91),Z2371,Z3564⟩,⟨Z654,(R u100 Z1749 100),(R Z2592 u122 122),Z3820⟩,⟨Z932,(R u101 Z1937 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3942⟩⟩,⟨⟨⟨Z181,Z4085,Z181,Z181⟩,Z1182,(R (R Z2220 u108 108) u123 123),Z3331⟩,⟨Z505,Z1435,Z2391,Z3635⟩,⟨Z722,(R Z1788 u36 36),(R Z2646 u123 123),Z3861⟩,⟨Z990,(R u101 Z1987 101),(R u121 Z2943 121),(R Z3964 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3972 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1998 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u100 Z186 100),Z4090,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u56 Z1192 56),(R u37 Z2284 37),Z3351⟩,⟨Z511,(R u21 Z1461 21),(R u127 Z2411 127),Z3651⟩,⟨(R Z746 u16 16),(R u100 Z1800 100),Z2682,Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3997,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1062 85),Z2052,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R Z298 u69 69),Z4124,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1245 57),Z2333,Z3452⟩,⟨(R u91 Z554 91),(R Z1550 u96 96),Z2470,Z3719⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u100 Z1870 100) u108 108),Z2753,Z3905⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4017,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1105 85),Z2117,(R u127 Z3239 127)⟩,⟨⟨Z405,Z4145,Z405,Z405⟩,Z1328,Z2356,Z3512⟩,⟨Z612,(R u37 (R u1 Z1677 1) 37),(R (R Z2563 u52 52) u58 58),Z3775⟩,⟨Z921,(R u37 Z1909 37),(R u56 Z2812 56),Z3927⟩⟩,⟨⟨⟨Z158,Z4041,Z158,Z158⟩,(R u21 Z1144 21),(R (R Z2191 u44 44) u59 59),Z3302⟩,⟨Z492,(R (R u91 Z1390 91) u123 123),Z2376,Z3608⟩,⟨(R (R (R Z692 u10 10) u16 16) u30 30),(R u100 Z1754 100),(R (R Z2618 u52 52) u59 59),Z3827⟩,⟨Z946,Z1957,(R u57 Z2923 57),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3976 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1024,(R u56 Z2019 56),Z3096⟩,⟨⟨Z258,Z4097,Z258,Z258⟩,(R u56 (R u32 Z1197 32) 56),(R u101 Z2304 101),Z3375⟩,⟨Z517,(R u85 Z1487 85),(R u127 Z2420 127),Z3666⟩,⟨Z814,Z1811,(R u100 Z2689 100),Z3876⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4001,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1068 85),(R u57 Z2067 57),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z317,Z4128,Z317,Z317⟩,(R u121 Z1271 121),Z2340,Z3460⟩,⟨(R (R (R Z586 u10 10) u16 16) u28 28),(R (R Z1579 u27 27) u63 63),(R Z2482 u108 108),Z3742⟩,⟨Z894,(R u101 Z1890 101),(R u56 Z2767 56),Z3910⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4024,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),(R (R Z2142 u10 10) u58 58),(R u127 Z3246 127)⟩,⟨⟨(R u65 Z437 65),Z4151,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1339 u122 122),Z2362,Z3521⟩,⟨(R Z616 u108 108),(R u101 (R u65 Z1703 65) 101),Z2579,Z3782⟩,⟨Z925,(R u37 Z1913 37),(R u127 Z2850 127),Z3932⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4045,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1158 85),(R Z2196 u59 59),Z3319⟩,⟨Z498,(R u91 Z1422 91),Z2380,Z3615⟩,⟨Z700,Z1758,Z2630,Z3832⟩,⟨(R u91 Z970 91),(R u37 Z1961 37),(R u57 Z2927 57),Z3954⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3982,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1039,(R u56 Z2027 56),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z272 u5 5),Z4114,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u56 Z1201 56),(R u101 Z2313 101),Z3427⟩,⟨Z530,Z1532,Z2437,Z3707⟩,⟨(R (R Z824 u79 79) u96 96),(R u100 Z1850 100),(R u37 (R u21 Z2710 21) 37),Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4005,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,(R u57 Z2080 57),Z3187⟩,⟨⟨Z372,Z4134,Z372,Z372⟩,(R (R (R Z1309 u10 10) u28 28) u30 30),Z2344,Z3491⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R Z2487 u108 108),Z3756⟩,⟨Z899,(R u101 Z1896 101),Z2778,Z3916⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4028,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,Z2161,(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨(R u65 Z446 65),Z4158,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u91 Z1370 91),Z2368,Z3536⟩,⟨Z622,Z1732,(R Z2588 u122 122),Z3787⟩,⟨Z929,(R u101 Z1934 101),(R u56 Z2863 56),Z3937⟩⟩,⟨⟨⟨Z178,Z4082,Z178,Z178⟩,(R u85 Z1168 85),Z2214,Z3325⟩,⟨Z502,(R u91 Z1429 91),Z2386,Z3619⟩,⟨Z713,Z1783,(R Z2642 u123 123),Z3858⟩,⟨(R u91 Z982 91),(R u37 Z1972 37),(R u121 Z2940 121),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3990,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1057 21),(R u100 Z2044 100),(R u57 Z3112 57)⟩,⟨⟨Z288,Z4118,Z288,Z288⟩,(R (R Z1230 u96 96) u120 120),Z2325,Z3436⟩,⟨Z542,Z1544,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3713⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u100 Z1866 100) u108 108),(R u101 (R u85 Z2736 85) 101),Z3899⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4011,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1082 21),(R u121 Z2102 121),(R Z3206 u122 122)⟩,⟨⟨Z401,Z4139,Z401,Z401⟩,(R (R (R Z1313 u10 10) u30 30) u58 58),Z2348,Z3505⟩,⟨Z596,(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z2537,Z3761⟩,⟨Z903,Z1905,Z2799,Z3921⟩⟩,⟨⟨⟨Z141,Z4036,Z141,Z141⟩,(R u21 Z1133 21),(R Z2168 u122 122),(R u127 (R Z3263 u123 123) 127)⟩,⟨Z486,(R u91 Z1379 91),Z2372,Z3566⟩,⟨(R (R Z665 u69 69) u79 79),(R u100 Z1750 100),(R Z2593 u122 122),Z3823⟩,⟨Z933,(R u101 Z1938 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3943⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4086,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u32 Z1187 32),(R (R Z2221 u108 108) u123 123),Z3333⟩,⟨Z506,Z1436,Z2395,Z3639⟩,⟨Z723,(R u100 Z1796 100),Z2675,Z3862⟩,⟨Z992,(R u101 Z1988 101),(R u121 Z2944 121),(R Z3967 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
