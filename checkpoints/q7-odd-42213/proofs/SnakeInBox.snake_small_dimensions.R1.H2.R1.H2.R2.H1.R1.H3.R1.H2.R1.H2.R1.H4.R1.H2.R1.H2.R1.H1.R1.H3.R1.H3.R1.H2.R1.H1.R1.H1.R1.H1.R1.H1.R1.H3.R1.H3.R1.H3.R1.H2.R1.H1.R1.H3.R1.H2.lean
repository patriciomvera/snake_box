import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2596662 : Store4 := (node (node (node (node (node (lf 548871) (lf 1433763) (lf 186922681647124) (lf 3375413)) (node (lf 110512261111941) (lf 101716973740197) (lf 140202833862875) (lf 3375473)) (node (lf 117108525670533) (lf 11953832472922519257092) (lf 1639370194860736556) (lf 116558702215196)) (node (lf 1335331) (lf 1053962173398220994) (lf 2089087) (lf 15436636262))) (node (node (lf 4630585349) (lf 12684992677) (lf 122609976533143) (lf 3440961)) (node (lf 44533509398537) (lf 136901614280857) (lf 1153045214564843680) (lf 3539321)) (node (lf 5838659603) (lf 47833655336967) (lf 1076488969238724782) (lf 13422362659)) (node (lf 11611218085) (lf 7449747535) (lf 3195139) (lf 139651399532616))) (node (node (lf 4764803079) (lf 16040452239) (lf 1794261) (lf 3162443)) (node (lf 14161207443) (lf 4094009373) (lf 1612345298024710182) (lf 13087408144)) (node (lf 101715094462613) (lf 127008023044231) (lf 2056403) (lf 98967321215016)) (node (lf 96218610196615) (lf 53331750412361) (lf 3293455) (lf 15772418144))) (node (node (lf 40133852209157) (lf 1466419) (lf 69825498701915) (lf 3318163)) (node (lf 83417800140907063963435012) (lf 2621488) (lf 128108608430249) (lf 13087473688)) (node (lf 10478020865789331144716) (lf 936859236700815496) (lf 16712007864) (lf 117659824472116)) (node (lf 101716168335497) (lf 123709085524113) (lf 3227941) (lf 101716168335497)))) (node (node (node (lf 1335429) (lf 1925307) (lf 14295916741) (lf 3506485)) (node (lf 110512261243017) (lf 846777897163571364) (lf 140202699612375) (lf 3482023)) (node (lf 1237015) (lf 14295834821) (lf 8523735143) (lf 10469859356)) (node (lf 811043) (lf 7315497029) (lf 210015244632158) (lf 1925315))) (node (node (lf 78582687194285503361908741) (lf 3288719399) (lf 122060220711062) (lf 3547567)) (node (lf 114910844690577) (lf 136351858360472) (lf 15906709701) (lf 3383707)) (node (lf 5838659591) (lf 98530627489893313900199942) (lf 7315529777) (lf 14362001443)) (node (lf 12148121765) (lf 7449731087) (lf 3293443) (lf 14227955796))) (node (node (lf 11208302727) (lf 3288719377) (lf 1843413) (lf 3359055)) (node (lf 46730922074131) (lf 12685107381) (lf 128108608413863) (lf 123154966773776)) (node (lf 6789122479188201341064) (lf 1646665) (lf 1728691) (lf 116559507521576)) (node (lf 783718705347707014) (lf 5436448841) (lf 3277077) (lf 15772467302))) (node (node (lf 40134926016521) (lf 483379) (lf 6510338135) (lf 3473761)) (node (lf 99516071190675) (lf 581699) (lf 136904835670185) (lf 123155503644696)) (node (lf 1279055281468375052) (lf 647245) (lf 2089211) (lf 15772057652)) (node (lf 128105521225897) (lf 5839167571) (lf 3309863) (lf 128105521225897)))) (node (node (node (lf 1597575) (lf 4094042157) (lf 1761367) (lf 3424567)) (node (lf 24740957888517) (lf 846777897163456660) (lf 1843297) (lf 3391859)) (node (lf 1677910023) (lf 117111747289221) (lf 8523735087) (lf 11274616867)) (node (lf 1859747) (lf 1679557) (lf 1148555359906676926) (lf 17047249022))) (node (node (lf 13221601413) (lf 11142328842871013425166) (lf 1827035) (lf 3293511)) (node (lf 7674638256168252850312) (lf 11585104750433446281242) (lf 129757943185572) (lf 3506559)) (node (lf 117657878806662) (lf 127007486189767) (lf 202317387923504) (lf 15435874339)) (node (lf 3154452519) (lf 16040730831) (lf 3416479) (lf 123159664394326))) (node (node (lf 13355901063) (lf 3288670225) (lf 1843357) (lf 3490133)) (node (lf 29139004497941) (lf 12685058205) (lf 1044962122311188646) (lf 136349106503696)) (node (lf 828750302635278472) (lf 44535120437257) (lf 3080313) (lf 11275165736)) (node (lf 22542605918217) (lf 5436416017) (lf 3473689) (lf 16644923512))) (node (node (lf 110510650499207) (lf 12550824083) (lf 69825364451415) (lf 3359079)) (node (lf 117110136283283) (lf 1630403) (lf 876643) (lf 136349643374616)) (node (lf 157236471218198) (lf 876623) (lf 16846119099) (lf 13423370312)) (node (lf 8560118005452542083208) (lf 14698586323) (lf 3506473) (lf 8560118005452542083208)))) (node (node (node (lf 1089541) (lf 7315365933) (lf 1540282755446358038) (lf 3391803)) (node (lf 112710479126669) (lf 20804059158) (lf 193520556818512) (lf 3424633)) (node (lf 47830433718279) (lf 1630279) (lf 140203773452463) (lf 548899)) (node (lf 29139809902597) (lf 1679501) (lf 17249018081) (lf 126457259802696))) (node (node (lf 7231862348606289805445) (lf 12819226791) (lf 14967070931) (lf 3424585)) (node (lf 1812111379) (lf 4094124085) (lf 1892455) (lf 9663963152)) (node (lf 1261021641035644936) (lf 127007083520135) (lf 811091) (lf 16643981347)) (node (lf 56627600613383) (lf 13893165199) (lf 3383707) (lf 136353804124246))) (node (node (lf 22541666164743) (lf 97318524493969) (lf 1679517) (lf 3424599)) (node (lf 46732801155093) (lf 21475328048) (lf 15638257865) (lf 10939990040)) (node (lf 10404369013426366930962) (lf 1477224663142154248) (lf 141303956185273) (lf 12080144436)) (node (lf 1333091880732508168) (lf 123709085573265) (lf 3522845) (lf 1333091880732508168))) (node (node (lf 84122371432581) (lf 1387141674136125476) (lf 6376054863) (lf 3539303)) (node (lf 99516071190661) (lf 46734412161093) (lf 1925347) (lf 92369446043676)) (node (lf 123705863938201) (lf 1925325) (lf 17248919741) (lf 14362894422)) (node (lf 10994736881380318609442) (lf 14698569875) (lf 3260715) (lf 10994736881380318609442))))) (node (node (node (node (lf 9518817198302440767492) (lf 1532079) (lf 1531270608053633044) (lf 3391797)) (node (lf 92919001391241) (lf 103916265447589) (lf 123710025162959) (lf 3408241)) (node (lf 117110136283269) (lf 117111747322053) (lf 1941709) (lf 117658213859356)) (node (lf 303139) (lf 1679437) (lf 1720444884832075870) (lf 876611))) (node (node (lf 2483200005) (lf 15906218149) (lf 122060220809414) (lf 3473729)) (node (lf 10035389090457605750796) (lf 136901614182553) (lf 1859683) (lf 3219847)) (node (lf 188423) (lf 56629748359175) (lf 1144045712696787118) (lf 13423108168)) (node (lf 99517145063557) (lf 6375989319) (lf 3227907) (lf 117661971955796))) (node (node (lf 2617434119) (lf 1450033) (lf 14698586269) (lf 3244363)) (node (lf 1220629) (lf 33538661785629) (lf 1612349146650951718) (lf 109960827043856)) (node (lf 101715631349911) (lf 7896134315035445444742) (lf 2056371) (lf 11274838056)) (node (lf 127005338443943) (lf 5436465225) (lf 3457297) (lf 136354475212896))) (node (node (lf 40134925950981) (lf 434227) (lf 6510338139) (lf 3375457)) (node (lf 83418980732527781374738436) (lf 21475328048) (lf 16712016073) (lf 109961363914776)) (node (lf 1279038238836817932) (lf 1044945627757707400) (lf 140754200363192) (lf 123157382692916)) (node (lf 101716705222821) (lf 1008921229322191048) (lf 3309861) (lf 101716705222821)))) (node (node (node (lf 1597573) (lf 1053944579064430754) (lf 117112149942421) (lf 3522869)) (node (lf 7379454317793297612932) (lf 846777897163571348) (lf 140202699579599) (lf 3506545)) (node (lf 1677910035) (lf 117111478853765) (lf 7449927759) (lf 15771861020)) (node (lf 1351843) (lf 14027432133) (lf 1153061709118554334) (lf 16643981379))) (node (node (lf 10000343173) (lf 7449485359) (lf 999917328870719638) (lf 3178821)) (node (lf 6493974569610265067656) (lf 1531963) (lf 15906709669) (lf 3408255)) (node (lf 118207768879251) (lf 98531217785703672605851654) (lf 202317522370640) (lf 14362632278)) (node (lf 12148056197) (lf 100949364644900102929432590) (lf 3326211) (lf 15772319828))) (node (node (lf 13355786375) (lf 401455) (lf 15101239453) (lf 3375445)) (node (lf 46731190509587) (lf 12685107357) (lf 127008828350631) (lf 126453501706256)) (node (lf 720660063086346376) (lf 44535120453701) (lf 137454121795762) (lf 117659019165736)) (node (lf 1035923583015338118) (lf 6510223437) (lf 3375385) (lf 136354877866086))) (node (node (lf 40134926082057) (lf 417811) (lf 69825498701903) (lf 3490145)) (node (lf 117108257235091) (lf 680003) (lf 1925227) (lf 126454038577176)) (node (lf 10805813397) (lf 745549) (lf 2056411) (lf 136351522422836)) (node (lf 6789194545579406164104) (lf 6107603027) (lf 3375401) (lf 6789194545579406164104)))) (node (node (node (lf 1335443) (lf 7315267629) (lf 52232641470535) (lf 3473719)) (node (lf 9887797121270329483268) (lf 20804157478) (lf 193520556818512) (lf 3252619)) (node (lf 204823) (lf 13758931077) (lf 69826438291535) (lf 11275624488)) (node (lf 1351717) (lf 15906480325) (lf 17249067257) (lf 116561655005256))) (node (node (lf 11074183301) (lf 11879702695) (lf 1794259) (lf 3342663)) (node (lf 7674638256168252833928) (lf 12819341499) (lf 127558517031076) (lf 3539327)) (node (lf 1253401) (lf 113812943986823) (lf 1007715) (lf 15436374118)) (node (lf 56628003282983) (lf 14027448463) (lf 3449251) (lf 126458199326806))) (node (node (lf 13356032135) (lf 401449) (lf 1745101) (lf 3539285)) (node (lf 46731190542357) (lf 12684992669) (lf 1071984270166769830) (lf 139647641436176)) (node (lf 828750302635262088) (lf 1477224663142154308) (lf 3080313) (lf 15771959336)) (node (lf 26940786647049) (lf 6510223377) (lf 3490073) (lf 17046683755))) (node (node (lf 92919001325703) (lf 837768498751226002) (lf 6376087639) (lf 3424615)) (node (lf 86321931657349) (lf 1728707) (lf 1007723) (lf 139648178307096)) (node (lf 157236471218190) (lf 12175328519692063703106) (lf 17249034477) (lf 14227767363)) (node (lf 8560118009301034107016) (lf 14295916691) (lf 3522857) (lf 8560118009301034107016)))) (node (node (node (lf 872488965) (lf 11879686309) (lf 1540278906820018198) (lf 3277117)) (node (lf 1171471) (lf 170427658059798) (lf 23623114832) (lf 3449251)) (node (lf 5838675991) (lf 47834058006599) (lf 131407143362735) (lf 1597475)) (node (lf 10773096719422698307588) (lf 1695823) (lf 141304291852512) (lf 13422649416))) (node (node (lf 1105927) (lf 11745419407) (lf 15101288661) (lf 3457353)) (node (lf 1812127763) (lf 4094124061) (lf 61029808136231) (lf 10939924496)) (node (lf 153933305790472) (lf 127008023109831) (lf 811059) (lf 16644333688)) (node (lf 6912598055) (lf 16040845519) (lf 3178761) (lf 139652339056726))) (node (node (lf 40133852209159) (lf 97318390276241) (lf 1008926177527169180) (lf 3473751)) (node (lf 46731190509573) (lf 21475328048) (lf 15638257833) (lf 92369177608216)) (node (lf 1286173) (lf 1477224663142137864) (lf 17181909224) (lf 13087703092)) (node (lf 1333091880732491784) (lf 123709085556937) (lf 3490079) (lf 1333091880732491784))) (node (node (lf 110510650499205) (lf 1387141674136125460) (lf 8523604055) (lf 3244397)) (node (lf 117108257235077) (lf 42336097181701) (lf 2056427) (lf 98966515908636)) (node (lf 123705863938193) (lf 1695939) (lf 2105533) (lf 15033172035)) (node (lf 1433773) (lf 8043744303020015894674) (lf 3309867) (lf 1433773))))) (node (node (node (node (lf 1106053) (lf 1925295) (lf 1531270608053633044) (lf 3424565)) (node (lf 110511187435657) (lf 101716973625493) (lf 140202833862871) (lf 3441009)) (node (lf 6641530511650192507012) (lf 13758963909) (lf 1941677) (lf 123155772080156)) (node (lf 319523) (lf 5436448837) (lf 210015244730478) (lf 1925187))) (node (node (lf 4630683653) (lf 8707709976289488437388) (lf 122060220809366) (lf 3506497)) (node (lf 10035389090457605750792) (lf 101716906541208) (lf 1892579) (lf 3416479)) (node (lf 5838659591) (lf 56630687948871) (lf 7449976881) (lf 14227767331)) (node (lf 12148088997) (lf 5302181903) (lf 3252619) (lf 123159530176596))) (node (node (lf 4765048839) (lf 3288719401) (lf 1794205) (lf 3293515)) (node (lf 15944596496403) (lf 11658617006051033448476) (lf 13208364209366475784230) (lf 116557896908816)) (node (lf 101715094462601) (lf 8486430125394151096454) (lf 1859795) (lf 13087604776)) (node (lf 127004935774343) (lf 6510223439) (lf 3522833) (lf 139653010145376))) (node (node (lf 22541666230281) (lf 3959857203) (lf 53332690001999) (lf 3408225)) (node (lf 83418980840616371454885892) (lf 1597507) (lf 16712016041) (lf 116558433779736)) (node (lf 1279055281468424212) (lf 1044949476249747592) (lf 8523833435) (lf 126455917625396)) (node (lf 101716168319113) (lf 1008921229322190992) (lf 3211559) (lf 101716168319113)))) (node (node (node (lf 1204359) (lf 1417261) (lf 14295802005) (lf 3359031)) (node (lf 24740957921293) (lf 828761849185206420) (lf 1008928926708973774) (lf 3539313)) (node (lf 1677910035) (lf 13490495621) (lf 7449927727) (lf 136349911810076)) (node (lf 1368227) (lf 1712333) (lf 1153061709118554302) (lf 16644595832))) (node (node (lf 11074084997) (lf 3154436111) (lf 1794139) (lf 3211591)) (node (lf 7674566190327676371080) (lf 4094124083) (lf 15637979301) (lf 3441023)) (node (lf 118207768879239) (lf 98531217821735768159698950) (lf 202317522370608) (lf 15033172003)) (node (lf 6641602578041397330052) (lf 14027448519) (lf 3350935) (lf 136353669906516))) (node (node (lf 11208351879) (lf 3288703017) (lf 1843405) (lf 3391829)) (node (lf 46732801122323) (lf 103915996946589) (lf 1071984270166999238) (lf 9664552976)) (node (lf 828750302635278484) (lf 40136939708425) (lf 2039929) (lf 123156577386536)) (node (lf 1384489) (lf 6510223433) (lf 3408153) (lf 139653412798566))) (node (node (lf 79791760605864921497911300) (lf 12550840499) (lf 6510338127) (lf 3514795)) (node (lf 99516339626131) (lf 811075) (lf 893035) (lf 10201423896)) (node (lf 6936696433977169445004) (lf 876621) (lf 2056379) (lf 139650057355316)) (node (lf 8560118009301034123428) (lf 5704933395) (lf 3424553) (lf 8560118009301034123428)))) (node (node (node (lf 1597587) (lf 4094009381) (lf 52232641372183) (lf 3506487)) (node (lf 86321394720901) (lf 20804157462) (lf 23623114846) (lf 3375481)) (node (lf 5838675991) (lf 14295801989) (lf 69826438291503) (lf 12080021539)) (node (lf 29140078370853) (lf 13758931085) (lf 17249067233) (lf 117661166649416))) (node (node (lf 13221666949) (lf 11879702671) (lf 2056411) (lf 3375433)) (node (lf 1204243) (lf 12819325107) (lf 129757540286628) (lf 83572547584016)) (node (lf 1261021641035644936) (lf 127008023060679) (lf 1007699) (lf 1335403)) (node (lf 2751782919) (lf 14966972615) (lf 3514795) (lf 14362173526))) (node (node (lf 7305658333200028598407) (lf 3288670225) (lf 14295867549) (lf 3359063)) (node (lf 29138736029701) (lf 851282596235411612) (lf 1071983720075411622) (lf 85772107743256)) (node (lf 3959660571) (lf 12101424440460528091144) (lf 3080313) (lf 136350717116456)) (node (lf 1333091880732508196) (lf 123709085573321) (lf 3522841) (lf 17047576702))) (node (node (lf 110511187370119) (lf 1482805) (lf 8523604059) (lf 3457383)) (node (lf 99516339658901) (lf 1859779) (lf 1941739) (lf 10469269532)) (node (lf 157236471185422) (lf 1695949) (lf 2105595) (lf 14228676692)) (node (lf 385069) (lf 14698602707) (lf 3195179) (lf 385069)))) (node (node (node (lf 1409359877) (lf 12685025453) (lf 1540282755446259734) (lf 3375425)) (node (lf 9961593105863934074886) (lf 101716973658265) (lf 15101321377) (lf 3473785)) (node (lf 188435) (lf 56630151028807) (lf 140203773255855) (lf 1335363)) (node (lf 10773132750418740527108) (lf 5436465223) (lf 3162371) (lf 15772221512))) (node (node (lf 1543577607) (lf 16040452263) (lf 1843419) (lf 3490121)) (node (lf 10134659219) (lf 4094074925) (lf 1612349146651181126) (lf 92368640737296)) (node (lf 153933305774088) (lf 118211393151111) (lf 679987) (lf 17046683683)) (node (lf 6912532487) (lf 16040714383) (lf 3211529) (lf 126458870415456))) (node (node (lf 40134925950983) (lf 97318457409704) (lf 1826911) (lf 3490135)) (node (lf 46732801187861) (lf 2621500) (lf 136904835915977) (lf 98966247473176)) (node (lf 33537051025429) (lf 110514274869385) (lf 140754200363192) (lf 109963242962996)) (node (lf 101716168335525) (lf 114912724066449) (lf 3522847) (lf 101716168335525))) (node (node (lf 92919001325701) (lf 1387137825643986964) (lf 8523604047) (lf 3309933)) (node (lf 117110136316053) (lf 46734143692805) (lf 1941613) (lf 13087506460)) (node (lf 123705863905425) (lf 1794255) (lf 1941693) (lf 15033983072)) (node (lf 1417379) (lf 1744981) (lf 3326251) (lf 1417379))))) (node (node (node (node (lf 1204357) (lf 1532067) (lf 186922681532436) (lf 3473717)) (node (lf 110512261177481) (lf 103915996881045) (lf 140202833862863) (lf 3457393)) (node (lf 7822122132367603810436) (lf 112713432342661) (lf 1957999) (lf 126454307012636)) (node (lf 417827) (lf 7315529805) (lf 210015244730462) (lf 1597547))) (node (node (lf 4630814725) (lf 1433647) (lf 118211594469526) (lf 3522881)) (node (lf 10035389090457605734408) (lf 136351858458792) (lf 15235326117) (lf 3359103)) (node (lf 712727) (lf 56630687883271) (lf 7449747505) (lf 14228414548)) (node (lf 11342749829) (lf 7449862223) (lf 3260675) (lf 126458065109076))) (node (node (lf 10134560903) (lf 3288719401) (lf 15101239501) (lf 3342667)) (node (lf 29138736029715) (lf 103916399665309) (lf 131407277777095) (lf 117657408552976)) (node (lf 101715631349909) (lf 8486466157489704943750) (lf 1859763) (lf 109962437656616)) (node (lf 127005338427527) (lf 53331750395977) (lf 3178773) (lf 15435915366))) (node (node (lf 40133852274697) (lf 3557187603) (lf 69825498701911) (lf 3440993)) (node (lf 86321931657363) (lf 565315) (lf 15638012073) (lf 117657945423896)) (node (lf 1279055281468424204) (lf 1044949476249731208) (lf 8523833403) (lf 12080472116)) (node (lf 128104447385737) (lf 1728595) (lf 3227943) (lf 128104447385737)))) (node (node (node (lf 1335431) (lf 3288703013) (lf 117112082825364) (lf 3408183)) (node (lf 42333143965709) (lf 846776247694688404) (lf 1144037465621479630) (lf 3359091)) (node (lf 47830433718291) (lf 14295867589) (lf 8523735119) (lf 139648446742556)) (node (lf 1466531) (lf 15906513101) (lf 1153061709118423230) (lf 17046683715))) (node (node (lf 13221568645) (lf 7449468967) (lf 6376087579) (lf 3227975)) (node (lf 7674638247921714299016) (lf 8254890043) (lf 129757943185604) (lf 3473791)) (node (lf 83573018345606) (lf 118211393167559) (lf 202317522141232) (lf 15033720928)) (node (lf 1368103) (lf 14966989007) (lf 3391749) (lf 139652204838996))) (node (node (lf 11208417415) (lf 401453) (lf 15101173917) (lf 3473749)) (node (lf 15944596496389) (lf 12685058221) (lf 1071984270166999206) (lf 15771762704)) (node (lf 828746454143238280) (lf 44535120453641) (lf 3080313) (lf 126455112319016)) (node (lf 26940786663461) (lf 53331750363153) (lf 3424537) (lf 16643981419))) (node (node (lf 84122371432583) (lf 12148170899) (lf 8523620447) (lf 3539297)) (node (lf 117108525670547) (lf 1614019) (lf 909419) (lf 15771828248)) (node (lf 6375530511) (lf 745551) (lf 17114816731) (lf 13422362691)) (node (lf 8560081976655523119240) (lf 14430150867) (lf 3457321) (lf 8560081976655523119240)))) (node (node (node (lf 873787397950718084) (lf 7315234853) (lf 1540282755446358086) (lf 3522871)) (node (lf 95118293082253) (lf 170427658059798) (lf 193520556818512) (lf 3408249)) (node (lf 1677910023) (lf 7822338331541218279556) (lf 140203773452495) (lf 12080930868)) (node (lf 24741763391493) (lf 1941709) (lf 141304358969569) (lf 123158724870216))) (node (node (lf 13221798021) (lf 16040468655) (lf 1794203) (lf 3408201)) (node (lf 1543675923) (lf 1548349) (lf 129757942939812) (lf 85771570872336)) (node (lf 153933305790484) (lf 118210990497927) (lf 1007667) (lf 1925283)) (node (lf 6912548903) (lf 16040714439) (lf 3547567) (lf 15772336214))) (node (node (lf 1122313) (lf 401425) (lf 1745053) (lf 3408215)) (node (lf 46730922074117) (lf 12819316910) (lf 16712016103) (lf 10200834072)) (node (lf 6107144219) (lf 1477220814650114056) (lf 3080313) (lf 139649252048936)) (node (lf 1333088032240467976) (lf 114912858284177) (lf 3293467) (lf 139654620758136))) (node (node (lf 110512261111943) (lf 33538661720085) (lf 69825364418639) (lf 3506535)) (node (lf 117108525703317) (lf 1613893) (lf 1958123) (lf 10940022812)) (node (lf 88521223381137) (lf 1679555) (lf 2105581) (lf 14362001475)) (node (lf 483373) (lf 14430134419) (lf 3244331) (lf 483373)))) (node (node (node (lf 2483101701) (lf 15906250925) (lf 12617996332616565440534) (lf 3408193)) (node (lf 113261375774854) (lf 136901614280873) (lf 17248821409) (lf 3506553)) (node (lf 5838659603) (lf 56630687899719) (lf 1144045712696983758) (lf 1597603)) (node (lf 99517413531813) (lf 6376005711) (lf 3187075) (lf 136352864600136))) (node (node (lf 2617319431) (lf 16040583343) (lf 15101288605) (lf 3539273)) (node (lf 12013723795) (lf 4094074909) (lf 1612349146651181094) (lf 98965710602256)) (node (lf 88520954929301) (lf 127007486173319) (lf 1666398938913718322) (lf 17046986878)) (node (lf 88859811084653856798556166) (lf 1712209) (lf 3293453) (lf 15033262176))) (node (node (lf 22541666164741) (lf 97318457409680) (lf 53332690034775) (lf 3539287)) (node (lf 46732801122309) (lf 21475328048) (lf 136904835915945) (lf 10201096216)) (node (lf 33537050976269) (lf 1044949476249747652) (lf 17181909176) (lf 116560312827956)) (node (lf 101716705222823) (lf 123709085556881) (lf 3178789) (lf 101716705222823))) (node (node (lf 110511187370117) (lf 1387141674136010772) (lf 123710025195735) (lf 3285391)) (node (lf 99516339626117) (lf 46734412128261) (lf 7315497005) (lf 109961632350236)) (node (lf 123156108116120) (lf 1794243) (lf 140754267504828) (lf 15435874371)) (node (lf 1925293) (lf 186922681647172) (lf 3457327) (lf 1925293))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c323ecc31f082d 0x199a3edc2bf08ae 0xa423eec5cf0d36 0x3fe07f87df8346) (w 0x161a3f0c3e90831 0x1fc00b47e38a6a 0x11a420e47e580ea 0x1fa606c827a8fcf)) (q (w 0x122c21147eb84c6 0x1fbe35486548fdb 0x1aa430647f18c6a 0xa543fac5cb0fe7) (w 0x1fde06c8263026e 0x16123fcc11b026d 0x69414747fb8a12 0x162a205c5490816))) (q (q (w 0x1fbc2e547fd8a82 0x200629b82948fff 0x1ab430a88038b0e 0x196432e85b30b6a) (w 0x201e29e8418900b 0x49c404c2630529 0x20361f484009017 0x106a407c6a90d4d)) (q (w 0x204e1f48811824e 0x49c23d88050831 0xcbc214481587d2 0xc2c20748178906) (w 0x4543f348198206 0x206e11c81ca8fcf 0x1a5240ec29f0ac1 0x207e2a986a70d52)))) (q (q (q (w 0x208632a86a90c95 0x198a411c6a50c3d 0x209e35388258d52 0x1a3c29f48298932) (w 0xa843aa468f8b72 0x164c2ad482b853a 0x181634d8604905b 0x196a417c33700a9)) (q (w 0x1802418c6750d12 0x1a9432648338fe6 0x1bc241bc665106b 0x12ba41cc6e309c6) (w 0x209432a483b89ce 0x20fe19a84d0907b 0x1894420c66d0cd5 0xb7c422c4991087))) (q (q (w 0x208e4118602908f 0x109a424c841092d 0x14d42c1484b866a 0x1daa427c417109b) (w 0x20ae41587410546 0x10a2428c5690afd 0x1aa430e4853866e 0x215e3f9861c90ab)) (q (w 0x216e17088598526 0xa4a116c22d0525 0x98c13e485d8c1a 0x2186354868090bf) (w 0x1eba431c85705c1 0x1a7a432c76d01fa 0x19ac433c5530b6a 0x17ec330864490d3))))) (q (q (q (q (w 0x1e7a435c1f906e6 0x9bc145486d8abe 0x5a438c0f110df 0xea4427487381e2) (w 0x13a42b043a5874a 0x213e19b80168753 0x17f60fc85ad0bf9 0x21d630186a50d2d)) (q (w 0x105a43bc85f0aa6 0x11541c048798fc6 0x210c17044438886 0xd9243dc49908ab) (w 0x180a43ec3630716 0x1e3400b487f8d4a 0x19b4304478d8e76 0x20dc24d46098ca2))) (q (q (w 0x215642a86a68ca3 0x101a440c82305c5 0x164c2ae46518ca2 0x221614f855c9107) (w 0x7c2427c2f1109d 0x1a62443c18b031a 0x222e31088898d36 0x223e170888d8aa2)) (q (w 0x100c448c8350d2d 0x11fc42948938aa6 0x19c6354867090a7 0xe0244ac5650b0d) (w 0x14f42014897888a 0x17ee2fd81f89133 0x14bc430c8610d4d 0xe441c0489b8b12)))) (q (q (q (w 0x22442a7489d8862 0x22863f18418913f 0x5a451c85705b9 0x10d42a580bf062a) (w 0x63420783910702 0xcc25948a58f3a 0x229405e8017006a 0x22961f7818d084a)) (q (w 0x12ba439c10310e5 0x10c41c083970722 0xd0c3c988a50f3a 0x132c264805305e2) (w 0xfc42298380914b 0x10d621a854a914f 0xc0c00b838104de 0x21cc453840f0616))) (q (q (w 0x22a61c68366914f 0xfcc1c087e50606 0xc2420747e587e2 0x1f9617887e51157) (w 0x22b607d80eb002d 0xb8a3f2c2f10fca 0x94c42d48af84a6 0x22ce27e84b09163)) (q (w 0x15c1b348b58326 0xc5420748b7877e 0x22b444e840e9173 0x1d7a44ec3ef084a) (w 0x152a456c6e50542 0x4ac13988bb8aea 0x14c244ec3ef113a 0x161a45ac1d5116a)))))) (q (q (q (q (q (w 0x42429b842508ba 0x183435382990526 0x22f6170861d0b72 0x54a451c8a30525) (w 0x1a6c31048bf81e6 0xcc43f248c18bda 0x1f962648053031a 0x152a461c3090965)) (q (w 0x63445345718ae2 0x231629e827a914f 0x75242ec5b910b9 0xbc422148c78326) (w 0x1ab432e88788887 0x184430a85b30b6a 0x196243cc4670526 0x105c35686598d36))) (q (q (w 0x14f4465c5871193 0x21e623388790a6e 0x199c466c69b0c71 0x234624c88cf86b2) (w 0x1842469c5690b15 0x235635686118d36 0x1ad246bc127052d 0x1a4c2d148d980d2)) (q (w 0x237600185f711b7 0x237e0c681cd0391 0x21e2470c2cf0415 0x17b2471c1af0632) (w 0xb2447045ed8d36 0xc46d864291c3 0x209430648db86e6 0x11a414d8499104b)))) (q (q (q (w 0x16e4306829691cb 0x23a6131827891cf 0x18da475c467082d 0x1bca476c64d0d4a) (w 0x6bc18c859310f2 0x23c6237849891df 0x984478885d0cc5 0xe041fa856b0a96)) (q (w 0x1bbc26581af05e2 0x1bcc47786e70676 0x12ba42ec3cd0b26 0x23d617b88f38a06) (w 0x16d434285f11169 0xd4c31c863d0b66 0x140c258463984a6 0x18e436d81dd116b))) (q (q (w 0x13240d783190ac2 0x15b42a546398996 0x98c14948f784e2 0x217447a863891f3) (w 0x18e61e684cb0992 0xb2e16582d30415 0x27a169c459112d 0x209c2c3485d8476)) (q (w 0x16aa44bc46f0932 0x6340e445ab8b5a 0x197247ac0530b5b 0x23f630a88fb8cda) (w 0xc062cf862b0601 0xa92315c3730c82 0x3b443746418502 0x21be07f801701db))))) (q (q (q (q (w 0x1b8c19a88ef0dcd 0x37420046398c72 0x23fe17b84b291df 0x156a480c5030701) (w 0x18e631c89038992 0x105a482c84305b9 0x208c16e490787d2 0x23e2484c27b1047)) (q (w 0x126a485c5b90c1a 0x20f424a490d879a 0x244612982e0921f 0x18d42dc86550fcd) (w 0xc641e6806b06b2 0x23f647e82968cab 0x244e08d8263083a 0x17c448ac66d0c79))) (q (q (w 0x94c1e681d906b2 0x17562db85d48be3 0xf4c24c4917827a 0x246e06986fa9233) (w 0x16942d1c5a30005 0x247e2378494923b 0x1d2a490c9110e8d 0x4ea491c8791222)) (q (w 0x199448f492580ca 0x15c61fa8570923f 0x101a493c0370359 0x16dc2f949298186) (w 0x185e2db86168be7 0x9bc00b492b8526 0x24be0e1820a925b 0x1ac498c3cd06b1)))) (q (q (q (w 0x24d606c885e9267 0x7e22dbc5b70c15 0x1ac2f8460b91ba 0x24de1e6835291bb) (w 0xa4a49cc5f703f1 0x190c1b9493b8a76 0xb34163820a8c87 0xa2c0d1892c859b)) (q (w 0x1a24343492d8522 0x14c449ec6690d0f 0xfdc47b493f8936 0x69c0d080170416) (w 0x250e2bb84b09283 0x23743ab81c31282 0xbc42c987d50f42 0x14c0d7818d0632))) (q (q (w 0x156c19a84cb0992 0x77432049418992 0x1d1c12988bc8c83 0xe5404580ae928b) (w 0x22e25780370716 0xe5618c88dd1289 0x22f412b808b0d79 0x72411d8233072a)) (q (w 0x152c27d856b0702 0x1324029818d05e2 0x19044a0833b0996 0x18e40d7833503ba) (w 0x8ee06986fe8117 0xfdc00b8037095d 0x14c0c682f10116 0x2402045c4cb0992))))))) (q (q (q (q (q (q (w 0x13d42b9854b07ea 0x132c17886410116 0x2482045c9030676 0x22c2b0439590b2) (w 0x36413e408b8992 0x190608987f68ae7 0x16742cf85df0335 0xadc45148598006)) (q (w 0x18ee344863a917b 0x36448d49018ba2 0x2486480813c9237 0x250a476c8ed0805) (w 0x161a4a2c4cb0992 0x1a9c4a3c2930a6e 0x252e2dc89498c1a 0x25124a6c4990cc6))) (q (q (w 0xafc45149458116 0x1d7416982630dfe 0x19424a7c1af0f3a 0x23fe1e6891b11fe) (w 0x1da42bf82631179 0x23fc16984f509f6 0xbc44a28885129e 0xcd426584c9035e)) (q (w 0x22e04586390676 0xb4e1e6846f1299 0x18841704885835e 0x18e44428940917b) (w 0x1ac03386bc910b 0x1ac490893091ff 0x24c63ee849a9243 0x14142584941827a)))) (q (q (q (w 0x12cc17b8402928b 0x25460898298929f 0x18744a9c5b90c1a 0x1d1c12982e112ab) (w 0x18e419a81af110a 0x1fd409e408b8116 0x4ea442c0d911f2 0x17324abc2990fea)) (q (w 0x16740014959906a 0xa7c437459f8b3e 0x16d430a829890df 0x1a242f7495b8cba) (w 0x16724afc5d112bb 0x106a180c0030602 0xfa408d87f90ffe 0x1ffe47e841a8b3b))) (q (q (w 0x25862008959026d 0x258e0c181870ae5 0x4ea4b2c113052d 0x3642ce4967822e) (w 0x7c2d149698632 0x18042fb89350b4a 0xaf412585b903f2 0x183408681170572)) (q (w 0x22143fb88a310b6 0x173a2d1c2630526 0x17de31085a58d36 0x168a442c2e1026e) (w 0x25a43bb87290f6a 0x21e43b645a3835e 0x25a60d783190ec2 0xc643f3811512b5))))) (q (q (q (q (w 0x23aa4adc639035e 0x126a475c467121e 0x187c33282e10a4e 0x10042c2864d0b62) (w 0x1eec0d782930a6e 0x34c045895b0b26 0x1936353860d0c72 0x6bc326853d0525)) (q (w 0xf2c315464d8c1a 0x841a8846b08c2 0x4f420384950936 0x16e42e5864b0cc6) (w 0x1ddc31c80d30c9a 0x256c2c987bb0f6a 0x2554491464d8116 0x193438182d110de))) (q (q (w 0x168c4b4895b0f76 0x63418c82f10b26 0x18e40458053035e 0x168e2b4858c8117) (w 0x22e264808b0ab5 0x2292326c0610279 0x1e8c19a833b05a6 0x1ebc0d7831910f2)) (q (w 0x22e04589030b26 0xb4e13982090701 0x22ec1c880bf0882 0xb4c2a546a7881e) (w 0x2f42ba84530882 0xcec1f784250d4e 0xb4e265818d05e2 0x1a9e3a588dd0f29)))) (q (q (q (w 0x230a437c5270931 0x2532452c4cb0992 0x1d72487c6ff079a 0x187416e82bf079a) (w 0x243c4a4894d0b72 0x229422b81af08de 0xa94264856103ba 0x16e604584c90ac2)) (q (w 0x43408b824f10b1 0x4dc09e82e3003e 0x180c2e7862504fe 0x19ac2d885b30b6a) (w 0x237424c86650cce 0x1c3c06882bf079a 0xcd419d87a10886 0x6bc18c89130f76))) (q (q (w 0x110e3ea878f0e7a 0xb4c2d8c4690f75 0x1db4045844308ba 0x18e448185b90b26) (w 0xa7c470892c85a7 0x229a221c18d0386 0x23743d085b38662 0xc643ea84430eae)) (q (w 0x21cc2c984cb035e 0x110e178818d00a6 0x132c02982f10b65 0xe4422083808b67) (w 0xbc41a183ef081e 0x14f432a83948b6b 0xc640e686a711d6 0x16cc2da833b035e)))))) (q (q (q (q (q (w 0xbc40c6805310e6 0x240c04582d30886 0x8140e443958c72 0x14c0c681cd072a) (w 0x1a9c233894c872b 0x1d1c2da83cd0676 0x6bc18c87530b66 0xbc40c6805310e6)) (q (w 0xb4c2218395103a 0x18e426489030116 0xb4e18a84b28117 0x4ea1cac53d0835) (w 0xb82221c2e30bee 0x35409e45b38c3a 0x16e623484988b6b 0x12622e7c109052d))) (q (q (w 0x195620e8639907a 0x19ba335c9010275 0x241424d46a7922e 0x2641f14859879a) (w 0x21ce0bb80ab0162 0xb84452c8430935 0x1d7446ec3cd114f 0x94c43c8761066a)) (q (w 0xa8441585930eda 0x22c18c854d035e 0x13242ad84c90ac2 0x19561e686549203) (w 0x140c45a8927095d 0x6b418b84b2921f 0x15ac2a58273000e 0xe02489c90f0702)))) (q (q (q (w 0x243e487891307ea 0x244e30686a90bd5 0x80c102889d121d 0x156c15181c903f6) (w 0xbc40c6833b0ac2 0x22c26584c900a6 0x1d2a265c90104ea 0x20c058489d90f2)) (q (w 0xb8412182570d8e 0x1c0c0bb86c68163 0x228c17082bf04ae 0x1834354861d0162) (w 0xeb4471826311f2 0x14c17883430772 0x132c480808b035e 0xee613188b08163))) (q (q (w 0xc640d780b1113a 0x2392058c4cb1202 0x1e8413183cd024e 0x24040d785930f76) (w 0x132426580b10ab6 0x197423489068163 0xc6447c86150cda 0xee2265c7af0f76)) (q (w 0xc6444e8901035e 0x72410287e50996 0xa8c2c98053031a 0xcd4264855b0ac2) (w 0x6bc04589010162 0x2c61f784248117 0xee6352860f11f1 0xb8a264c25705bd))))) (q (q (q (q (w 0x241424c44cb84a2 0x1f9615085608c1b 0x9ea44ec1ab0519 0x215c14c48339066) (w 0x16643e248e385c2 0x180a472c9030116 0x174409d43b98772 0x7642f7c5ef0d12)) (q (w 0x9ea480c06b0c07 0xfbc20749059102 0x240c2c988e4920f 0x240e089895691cb) (w 0x1ac0ec895f0279 0x245e03581d8921f 0x12f2491c4e30ac5 0xa22493c41b0a72))) (q (q (w 0x87c2bf85430436 0x24b62848582843f 0x55e0aa815710d5 0x13424a4c69b0d59) (w 0x108a4a6c4d7094a 0x109a4abc3f508fe 0x2084200495b87ee 0x19436149698fc2)) (q (w 0x20c420d496b80d6 0xedc291496d8986 0x25c629c84c092df 0x15824b9c7f106ad) (w 0x1a6c342497589ba 0x25e6339852d12ef 0x12fa4bdc6810a5d 0x208420d497992f2)))) (q (q (q (w 0x20861f4831f101a 0x14ec33686770981 0x14cc25e465d8cba 0x106c32e87fe92fb) (w 0x25fe1a7852e8cbb 0x19ca4c0c4e30f41 0x1a2433a49499292 0x22fe03f88be8ceb)) (q (w 0x5324c1c4ad081d 0x15824c2c1510056 0x3d4148498789ae 0x262e4b8841a9313) (w 0x10644c6c7ef0d29 0x26461f4898f8a9e 0x153c448c8910801 0x265627e84b49327))) (q (q (w 0x72611c804f0391 0x13424cbc5090f4d 0x219c31e49998096 0x219e4c6854e8c7b) (w 0xa224cdc0fd081d 0x151c146499d8a8e 0x26861f7899a933f 0x55a2d5c5ab0005)) (q (w 0x2360b28169011a 0x13520abc4850851 0xc7c32e4165894a 0x1eec3d083e91347) (w 0x21542c449a58f5e 0x269e34a854e90ab 0x1a624d4c33906c9 0x1a662a7852f12ee)))))))) (q (q (q (q (q (q (q (w 0x4c24bbc4850849 0xd5a098c007000a 0x18a431348ed91da 0x142418f896c8c4f) (w 0x26ae4a4858892db 0x26b618f85090986 0x25a2339c69b0ce5 0x18a42ee469b87d2)) (q (w 0x136026885c8bbb 0x9ca0e4c18d0391 0x13dc28f4273831e 0xd1e17883468a3f) (w 0xd12290c4f70a41 0xbc41a1434585e2 0xfee17983fa8687 0x72a18bc2ef062d))) (q (q (w 0x13dc29141cb831a 0x6b60c581ac8a47 0x25ba40dc18d1035 0x13b4280485d89ee) (w 0x6fe0c281be8a03 0xcb2194c2e90651 0xba4195432d85d2 0x66e0c1819a8657)) (q (w 0xa620cec1830339 0xb3c10f4969824e 0xe9623b83a4843f 0xa2d4c5a90005) (w 0x169c00145a18b42 0xa62d780288007 0x7e22d3c5f503f1 0x17fc11841f98bf2)))) (q (q (q (w 0xac630c82b08463 0xdca2d7c64506e5 0x19241d543738c8e 0x14fe348853e8757) (w 0xa21d5c6a90755 0x1a9415840298d4a 0x14fe352853e8563 0x8c22e1c6890b85)) (q (w 0x19b42e942318d12 0x176e33685da8ba7 0x17122ecc6290bb1 0x1a8c2d045c58c52) (w 0x169e35185a68b43 0x179a2f0c6930bc1 0x1a4c31745e78d26 0xe33f80028beb))) (q (q (w 0x16fa0fcc67f03f1 0x19842e045bf8cc2 0x175e33085d68b83 0x16a22fcc6610c61) (w 0x19842d745a98cc2 0x17fe3c480168b5f 0x5a1bdc37b002d 0xbbc00b42f385e6)) (q (w 0x186638d801685df 0x5a314c787002d 0xbc400b42e585ca 0xbd617a801685e3) (w 0x5a1bbc377002d 0x1d1400b437f86fe 0x18c63b880168c5f 0x5a322c775002d))))) (q (q (q (q (w 0x1de400b46478f22 0x19863c080168c93 0x5a336c6e1002d 0x1d6c00b467f8efa) (w 0x1a4636080168d13 0xe0200bc6fd002d 0x1c7c1c04015802a 0x2e00583808d27)) (q (w 0x1a4a008c0110701 0x1cdc2ff43818e6e 0x6060c086188bff 0xb9230cc7350c51) (w 0x64417a42e58e3a 0x18a6389862e85eb 0x1912317c7230c61 0x1cfc32346318e4e))) (q (q (w 0x191e39586488c8b 0x19b2324c7330cc1 0x1cbc33f46618db2 0x19fe38b86888cdb) (w 0x5a344c6bb0d21 0x223417140178dee 0x202c42b82d88d23 0x99c132860a8d27)) (q (w 0x9fc13d819904cf 0x4400a878c8c17 0xa52351c7d10016 0x185c14a46a5824e) (w 0x21d413d46a98d66 0x1b0613185510d77 0x1b862a9888b05b9 0x1d9237ec2bf0d21)))) (q (q (q (w 0xb5a38dc75d063e 0x15a4469858f047e 0x1cde28487648e3f 0x1a4a3a2c257111d) (w 0x20cc4054693857e 0x20143f0475b84c6 0x1dd615f82dc8ee3 0xa223bcc2610529)) (q (w 0xfac46d477d8066 0xf341ad478187da 0x4f44ac84068f0f 0x17cc0ed478981a6) (w 0x215e22e842a8f23 0x21fc41a889904f5 0x222e2b4858e90eb 0x2252446c10d1239))) (q (q (w 0xf2c1b9489588c2 0x33c09e48db878a 0x26be231849492df 0x26c6283845d0b15) (w 0x26ce0c2818303a9 0x14024dac5d50d19 0x125233ec5af0cfa 0x209e2308895104e)) (q (w 0x4344dbc26b0529 0x26ee23084949373 0x42e064810b026d 0x20d440787e30801) (w 0x26f624a86650cc6 0xa524dfc4890d45 0x1fcc20089c18a7a 0x4dc2e685cb106a)))))) (q (q (q (q (q (w 0x64c14749c38226 0xb140fc861a938b 0xe00185c883f3 0x1622162c1b70981) (w 0xccc1b045c988de 0x271e19787ec8c37 0xa4a4e4c0c50b51 0x4432249cb8a6e)) (q (w 0x14aa4e6c7d50016 0xf2c24d49cf89fa 0x274e02c896693a3 0x275627684ef0a55) (w 0x4ea446c1171119 0x44c14a49d780d6 0x276e407880293b3 0x277633786630c2e))) (q (q (w 0x16124efc2690a7d 0xb9c1ff49e18456 0x8ac2c449e385d6 0x8a44e589e093cb) (w 0x279e19a842293c3 0x63427b823d11c1 0x27ae29d84c093d3 0x75a4f6c2290531)) (q (w 0x3924f7c1850306 0x35c09e40038006 0xe9c25e40e580be 0x175435049f18746) (w 0x27d62aa813b13e7 0x160a04ec09d02e9 0x161a4fbc4f309de 0x27cc2ab49f98ace)))) (q (q (q (w 0x27f619a84cc93f7 0xbba4ffc2b705b9 0xfbc4254a01806e 0x4f44af81da9407) (w 0x28060c58a0092bf 0x424502c45d0851 0x281618c8a04940f 0x159c2c24a098212)) (q (w 0x155433a869c9417 0x283e00a82f0941b 0x191a508c5f50c85 0x1edc00a800b0022) (w 0xb8446081d89427 0x285e31382dc942b 0x126a50cc3ef0855 0x188416e48cf919e))) (q (q (w 0x17dc09e4a1b8b4a 0x287e4078588943b 0x1a8a42ac85505c1 0x276a510c459088a) (w 0xfbc4f349db8fe6 0x288e319832893cf 0x289608483190851 0x274c08580e51239)) (q (w 0x28a617b8356944f 0x16ba515c6170cf1 0xa62516c46b08c2 0x20d42014a2f8fea) (w 0x1f5400a89cc9463 0x28ce50f8662939b 0x125251ac6b30b11 0x164c42848439086))))) (q (q (q (q (w 0x28e631382e0946f 0x270a51dc25310f5 0x62c1444a3d81a6 0x150c1464a3f831e) (w 0x290e3ee84989483 0x15142684a45827a 0xcdc5074a478856 0x1fcc14a4a0f865e)) (q (w 0x3c41784a498c3a 0x20661f788189497 0xc1e1ee830706cd 0xe02526c3d706c9) (w 0xbd4178818f086a 0x133411e85ac949f 0x169445e4a5189a2 0x4244ee849894a7))) (q (q (w 0x2956211842708ba 0xd7a183c07b060d 0x16ca52bc365005e 0x6dc4714a5993b6) (w 0x2976078840e94b7 0x100252fc1b71429 0xa2a530c495106e 0x8fc290477d8efa)) (q (w 0x299644588d314c7 0xbca1cbc397146d 0x11bc42a4a6787ee 0x29ae1d8852294d3) (w 0xb82536c2d70b21 0x179c0df42498492 0xc6421145e79272 0x27c64f8849894df)))) (q (q (q (w 0x7ba538c0450651 0x6ec1494a739036 0x22340de829694eb 0x29de2fd89390b52) (w 0x27c41d0839d0979 0x27c643484948743 0xba417383530edd 0x29ee236849894f3)) (q (w 0x278a53ec4890845 0x23942674a7f913e 0x2a062c088e5899a 0x131e26383b70689) (w 0x1282541c8410d3d 0x16642af4a8587aa 0x2a262cb855e950f 0x54a4c9c3e91325))) (q (q (w 0x14aa545c07f01f2 0x1244cc4a8d8d0e 0x125441e84189333 0x153c5418498951f) (w 0x1e40a94a91879a 0x2a561e985309527 0x158254bc07505e5 0xbdc4ca4a9989c6)) (q (w 0x10941da8344932b 0x12f254dc3f7084e 0x162218ec50b063a 0x2a7e2378a9d8a12) (w 0x2a86297893d0935 0x1f62551c1270fc1 0x12ac2bf497192e2 0x133404584ce8957))))))) (q (q (q (q (q (q (w 0x2a963f784188117 0x2a9e26b84a5095d 0x109a554c2f709fa 0x3c43144aab87de) (w 0x14d45524aad8206 0x225e24c88970cc6 0x2a9626b84a50115 0xeaa557c50f0b05)) (q (w 0x1fbc287831b074a 0x20c425e43a5901e 0x2ac641884c08757 0x249a430c8610a55) (w 0xd62493c7ef0ce2 0xfa44b64ab38c6a 0x6140c3829292db 0x2ade08d841a956b))) (q (q (w 0x2ae617582e910ce 0xb9c17580d91125 0x227e44f83fe9127 0x154c55dc7f30d29) (w 0x98c55fc295157b 0x2b0e252854a9583 0x2802562c5d5026d 0x2b1e148828b04de)) (q (w 0x2022564c0d1026d 0x28e432f4acb8236 0x11ec402841e9473 0x2b3e0698406959b) (w 0x156a568c4671009 0xba449b4ad389c6 0x141c552493785ce 0x2b5e2348a8e95ab)))) (q (q (q (w 0x1a3c4d34ad9824e 0x2b6e0848ac08d1f 0xcc628b83310999 0x2b7614e81a50521) (w 0xbb417582af13bd 0x277e128888e855f 0x49c17582e91599 0xbac174841a959b)) (q (w 0x5400582e495bf 0x2b8e186836095c3 0x29fe53f84490ee5 0x6b2572c0dd04f5) (w 0xba41624ae78446 0x13645284ae985da 0x2bb619a836295d7 0x2762577c5e10335))) (q (q (w 0x154c3508af18c2e 0x8440fc4af384c6 0x34435d42af855e 0x1aee1318553057e) (w 0xbac1ff8835123d 0xa8c1d4491f85ce 0x2bd630b86a48753 0x21ea57bc2a10ef9)) (q (w 0xf4c12b887b88de 0x2bee1ec84a095f3 0x109a2b1c4e50ac5 0xa2a57ec425076a) (w 0x2b343c74aff8542 0x98c4ec4acd8b26 0x2c0e27287429603 0x156a582c5931115))))) (q (q (q (q (w 0x20d45674b0789ba 0xe442074b098c3e 0x2c3619d87ec9617 0xb82524ca4905b9) (w 0x6dc47c4b0f84a2 0x1fec4a484bc9623 0x252617682e90a12 0x2c02589c4d70ab5)) (q (w 0x165c2ad4b158c2e 0x2c6626b877e962f 0x2c6e21180510849 0x244219ec33d0851) (w 0x2ba433c8b1d8c4e 0x135c3bf84e50e86 0x166448f877a963f 0xfbc58d491f8ab6))) (q (q (w 0x5c42ed86149643 0x12f22edc11313b2 0x164c3c785091356 0x42591c2ed05d2) (w 0x109c21483af07ea 0x124027836510fa 0x2c9e2c98b12964b 0x2ada535ca6b06c9)) (q (w 0xa321abc3570fe2 0x298c2c747f1834a 0x24ac33c458f8b16 0x252426285371653) (w 0x6dc17682e90a12 0x252618484ae898b 0x158243cc1b710f1 0x2cb61518b2b89ca)))) (q (q (q (w 0xa2a31ec63d126d 0x24de4cd85490af6 0xaba597c2bf04f5 0x1c6417082dd13da) (w 0xabe30b86270f06 0x1a3a55fc537157d 0xce41b1468f84c6 0x2cce15f86c09663)) (q (w 0x2b7a59acabd1015 0xd824c6c553131a 0x1a8256fc3db060a 0x2b1259bc55315ea) (w 0x2b162aa86a10226 0x214e40b88530021 0x2b82506ca0d15d1 0x28343a14ae18022))) (q (q (w 0x1e145704a0d8efe 0xcf6096833c95c3 0x4b419b8adf10a5 0x139c506485380ea) (w 0xfcc4554a0d89b2 0x2ce625284b295bf 0x1dd259dc113026d 0x2cf62a986a10c4e)) (q (w 0x156a59fc07f15c5 0xa942cc8b4189ca 0x94c52c4b438abe 0x93c12985e6968b) (w 0x600087830e32 0x1d6414f84c50e85 0x29fc2ad878a8bcf 0x19e430b89508e33)))))) (q (q (q (q (q (w 0x1b7c3a181b715d2 0x1d625a3c2a1053e 0x2ba433c861711f2 0x1e2c5448b47036e) (w 0x1c643c78b0314fe 0x1e2a574ca7f0f16 0x2c0e38c8a7f09ca 0x185c5818b110e85)) (q (w 0x2ba428484bd0cf2 0x1e2c2f382ed05d2 0x14ba2f3cae914fe 0x157a1e8c25707a2) (w 0x2c6453f878b0bce 0x179e53f878b0e32 0x179a38cc007025d 0x179e53f878b0b32))) (q (q (w 0xb9253fc3f51635 0x137c2b04ae981d6 0x19dc48a8a789607 0x23343104677897a) (w 0x2d1e151855e9633 0x14ba58fcb1f0ab5 0x2b3458f4b4984a6 0x25345928a50959b)) (q (w 0x1e1414f84a5164b 0x2d2e26e8777066a 0x149c51ac6171469 0x277452c82950932) (w 0x279c425845d0212 0x98c48f877307de 0x179c3bd8b4b0eb2 0x137458f85930f1e)))) (q (q (q (w 0x2776566877712ea 0x2c92425c3f71095 0x1294592c4dd066a 0x108c22e8b229697) (w 0x13a448f877307de 0x27743bf84c50e86 0x1ddc58f85930f1e 0x11045704b23959a)) (q (w 0x1dcc2298b23065e 0x13143a184e9123e 0x2b343bb89dd0efe 0x131658f85930f1e) (w 0xbb417485090ced 0x92c000829285db 0x1614505852f0a6e 0x185c407868b15aa))) (q (q (w 0x29e431f8635122a 0x1dbc1e682ed0efe 0x1e3c26285e70ef6 0x1622000cb1f0b26) (w 0x42414a44c59052 0x4f445b849a8cef 0xaba45bc8ab0186 0x1dcc4498acf0226)) (q (w 0x1a5c41a86a105ce 0xabe000878b0aa6 0xabc18483ef116d 0x1a8434f85d51082) (w 0x2ae42a98a0d0eee 0x179c3bd863d0ede 0xd8a157c0010f16 0x3ac1bd8075141a))))) (q (q (q (q (w 0xcbc18488ab01f6 0x1dec38e863d0ede 0x1b7c000878b0bce 0x110457083ef055e) (w 0x2ba4455489388a6 0x1514199802d116f 0x12bc25b835f06ce 0x1d4574491f8612)) (q (w 0x15141b188ab005a 0x247c25784b7075a 0x1ff445b402d8612 0xebc1d8807500fe) (w 0x22de184835f06c6 0x22dc1da83b70b15 0x23ac3c748b78ad2 0xba40168577116e))) (q (q (w 0x1ddc31e876f05d6 0x114c2208ae11126 0x43c585e70ef6 0x1dbc50682af0dbe) (w 0x1e2c2f3877b0c7a 0xfbc455402d8002 0x1d41d78360855f 0x12522f3c12d0852)) (q (w 0xd14211463d88d2 0xb444f87728dbf 0x43c582e705d6 0x1a8431389fe8003) (w 0x6bc0ec402d8aa6 0x227e1fa84249127 0x22de2598ae7095d 0x3ac56f48eb8a8a)))) (q (q (q (w 0x277603a8150923f 0x157a506c47b082d 0x3a41464a798b26 0x12142c54ab9834a) (w 0x2b7e168828e959b 0x18c2570c807052d 0x1eac008800b002a 0x3a407c863095cf)) (q (w 0x10941a08a6695d3 0x9b41444a678852 0xdc0d64b1f834a 0x2d3606187f09647) (w 0x2d3e06680df0b55 0x2c00880150cc1 0xf6c0084b518dde 0x201c14a4b5387aa))) (q (q (w 0x1fbc3f9811b16ab 0x99e133827a96af 0x263a53ec3f514f9 0x106a4c7c3e9022a) (w 0x185c3f78297008a 0x2d6609486a10d2a 0x2d6e30a88fb0fc1 0x1c425aec80b024e)) (q (w 0x61c0c282a31162 0x61c0c2892a9163 0xf34042872096bf 0x19bc48c84990d72) (w 0x119c458814f16be 0x1ae404187109233 0x24625afc25704a6 0x285438849198186))))))))) (q (q (q (q (q (q (q (q (w 0x2d8e0c28a1496c3 0x1cc03e8a9b0301 0x1c4254dc08909be 0x15c2b08a9b16c6) (w 0x30c458814f16be 0x22c448c87289163 0x246627287109163 0x22c645885930e79)) (q (w 0x22c645885990e59 0x61454dc86312d1 0x60403e8b6096c7 0x6145b187290256) (w 0x2d7e5af804700ae 0x1cf4396846f1689 0xa8c38885930b32 0x5dc12b86b8968b))) (q (q (w 0xb8416e82bf0dea 0x61414c87f30c3a 0x1c844d687308d73 0x26b60c283a909be) (w 0x94c17088c11365 0x1cb423789ad0e22 0x164c2cc85610e7a 0x2d7c35c81529183)) (q (w 0x1c4235cc109168a 0x228c12982b70fbe 0x4b4095818114b2 0x1cb423788c10e52) (w 0x6142c985990e7a 0x1c541508109030e 0x60606188b10d72 0x219c20c881f0fc5)))) (q (q (q (w 0x27ec09b46b988f6 0x219e4078a9e8fbf 0x27ba458ca1b026d 0x138c390806b0bde) (w 0x233e1e688ce9183 0x26b62a989f30279 0x106235cc1150d71 0x19409e484d909a)) (q (w 0x27ce55e829293df 0x1ce24fdc187030a 0x1ce250dc9fb150e 0x286c15089fb93f6) (w 0x26ce12989b29437 0x12fa5a2c9f30e71 0xa4c28486130cea 0x155455d829696bf))) (q (q (w 0x2d125b0c187030a 0x2d160c381850b32 0x286c36b811316c1 0x1ce45a2855a96c3) (w 0x138c39c4b4596c2 0x17aa5b1cb4516c2 0x1c8403581d712a6 0x1b5c0c1818516c6)) (q (w 0x1ce45a289191436 0xa7c2b1491996c2 0x23f647e84188ac7 0x25124a9c7f31569) (w 0x25744d94a1b8352 0x235c2b187110c26 0x28ea46bc187030a 0xf342f888c11412))))) (q (q (q (q (w 0x1b5c271872100d6 0x235c394855f0542 0x6142b187110ab6 0x1ca64fd89190e5a) (w 0x27ea460c3d30935 0x1c42394c7290b26 0x155c39c829f1366 0x184c3f9895d0d2a)) (q (w 0x235e25289fc8e73 0x2d7a39cc7391569 0x6260c48187030a 0x1c424fec6131569) (w 0xf3429782531606 0x27f434389750e42 0x1cb456a89190e5a 0x62439889fb1232))) (q (q (w 0x626394873d0e72 0x261a390c9ab097d 0xa842af47298542 0x1cc646a85848e5b) (w 0x215a39cc393062d 0x157239ec1090632 0x210431e48578b2e 0x26ae47385ea9233)) (q (w 0x17aa316c62d0655 0x1c444d9890b9216 0x9f40c086d68e23 0x1c540c1818712c6) (w 0x16642ad41818312 0x26ce044814a8307 0x27f622e83bf0931 0x1bd2504c31906c5)))) (q (q (q (w 0x61445182bf08ae 0x61e0c48715030e 0x1c9237ac9530c01 0x60637a81870302) (w 0x258c36b8b470e21 0x1c940c48715030a 0x6060c086f5030e 0x23e20c2c12b1095)) (q (w 0x6044fd4187957a 0x62607e8ae88303 0x19f236bc29d1571 0x11dc1d2467d89da) (w 0x1bd6272881c874b 0x1b5a388c467112d 0xf0c1d246d784de 0x1d5404386d0874b))) (q (q (w 0x1d5403b878c8e2b 0x207605e895a8e4b 0x212e0c080cf1391 0x225e4b588d90dc5) (w 0x234a180c1810601 0x46c34d48a38b2a 0x1fcc3f78ae091b3 0xab6156829292a7)) (q (w 0x8ac49dc93b097d 0x256e18f84bc8457 0x19124b1c11b0271 0x126a4e4c12d0256) (w 0x106a4fdc54f1506 0x40c5254ab5863e 0x10ae1fa842a9497 0x2ae6090826b052d)))))) (q (q (q (q (q (w 0x6042cf85c701c1 0x2a4e07c8a9281c3 0x2af609580e90299 0x22822d8c46f0b61) (w 0x2d160938ae988f6 0x3825afc59311a5 0x38608d81210252 0x2d86114822f0a5d)) (q (w 0x19f2557c535155d 0x2d8e295852f0426 0x10a2414c8291259 0x10a25b2c04f00a6) (w 0x255a5b3c0470096 0x11c42c14b69866a 0x2afc2c245838aca 0x2db6319832a96d7))) (q (q (w 0x4ea3f4c2650fd1 0x6040464b6f822a 0x182e0c0860a811b 0x16822cfc1810b3d) (w 0x6043c045a18302 0x16ae0c085aa8f03 0x16a248ec1811239 0x6042fd45a98302)) (q (w 0x17f60c085fc8bf7 0x169a49cc1811271 0x60443545a78302 0x7e60c081f890d7) (w 0xa513c181144d 0x60444640038302 0x29de0c08a76911b 0x2d3a133c18104cd)))) (q (q (q (w 0x3bc31441818302 0x2d3e1e6884681df 0x2dc607380f30f19 0x17a62d485e9037d) (w 0x235a5b9c8410929 0x16a42fd48d789b2 0x11bc42182dc96eb 0x2de606c890896ef)) (q (w 0x1aca5bdc1af03d5 0x167c2dd4b7d942e 0x16a42f145bb80da 0x74c00f8b7f8336) (w 0xf3444d41d38ae6 0x2e0e1e6852e9703 0x16225c2c45f14c1 0x443364b8788ce))) (q (q (w 0x2e263e080150016 0x18aa5c5c5ab06e5 0x14ec25f4b8d879a 0x1a5430b8671052e) (w 0x2e3e2aa81b70d42 0xac5c8c38d06c1 0x24ba5c9c3031616 0x2d9c417492f831a)) (q (w 0x2dfa417c12d16ca 0x2d9613c827b0046 0x2e560fd820305a9 0x2e5e0e2834109a1) (w 0x2e66232845f0c85 0x2e2a572c2bf15c9 0x30c42f4b9b85f2 0x133c02984cc973b))))) (q (q (q (q (w 0x190c2fa832a973f 0x264609389908657 0x54a5d0c1270cb9 0x7620a9c151017a) (w 0x142434c49139226 0x2e8e30b8b108d33 0x25225d2c1b712a1 0x25263ce84f909ea)) (q (w 0x64c3ce84e30961 0x13e427a81d5122e 0x2ea63f98ba4974f 0x54c0a8812d0bfd) (w 0x16ac2858a228bff 0x1632511c4bf0982 0x256a5d5c4f709f6 0x3443854bad8a76))) (q (q (w 0x2ec626b87c8975f 0x1a543f7880f1689 0xc642694b458aa6 0x2ed608d841c9767) (w 0x2db25dbc1af12a1 0x115c3854b6d8b56 0xa5c29e8ab69773 0x12c459184ae9777)) (q (w 0x13e427a81ff1647 0x119c0938a58977b 0x119c08d8a58977f 0x3cc07382f094b3) (w 0x251a5e0c1770296 0x1a8434a8617101e 0x2ada5e1c553128f 0x1a8430b811b1382)))) (q (q (q (w 0x2ee24e0c6950fde 0x13ec5664bb9857e 0xaf42fe4acd89ee 0x14245344bc58572) (w 0x6dc4f58292978f 0x1a5433886a10c2e 0x25c618f897093d7 0x262e19381291315)) (q (w 0x15fa5e4c06b03b5 0x2f2e27a84fb056e 0x12c213bc27705c5 0x2e9a5e6c4f909ea) (w 0x94c17086210bda 0x1ab432c8aa2974f 0xa8c1508bbc979f 0x19c44ad4bbd8ac2))) (q (q (w 0x126441486630a66 0x20a62338509079a 0x2b4440386a90b11 0x14245e8c4670236) (w 0x13dc04587c917a7 0x1bbc2c987d509f2 0x156c2cc87c1177a 0x1f24414894897ab)) (q (w 0x1f5427c84f70116 0x156c2cc87c10b26 0x152c1408bcc9293 0x13ec4a487b707de) (w 0x24225e6c56109f2 0x2ee41308457175e 0xfbc2a58bbd0dde 0x1edc5e6876909f6))))))) (q (q (q (q (q (q (w 0x2e9a4a4c4f91292 0x1f2414f8753036e 0x13dc2cc87c10116 0x15845de86ef09f2) (w 0x74c09e4ba78ab6 0x189c2ea85b705c2 0x10941f384010ca6 0x45c15e89bd08ba)) (q (w 0x1fdc4848109021a 0x2e9c3b480d904c6 0x1eac2c987d50f0a 0x1f045de86ef1292) (w 0x2f543db855b0b32 0x6dc08d896c83a7 0x252627281d28f0b 0x25b61e684670925))) (q (q (w 0x1d4a4dec0830d9d 0x1f525d3c1d309ca 0x210c1714baf88de 0x2ef627181d29087) (w 0x214422e82b7108d 0x13d427b859316be 0x1e741e68ba704a6 0x2ebc4244847977a)) (q (w 0x1f242848b830d16 0x1e741e68ba704a6 0x135c42387d5177a 0x201c354484783a6) (w 0x201e464892c8d53 0x1ab429c867312b5 0xc7c284892d100e 0x211c54387c0900f)))) (q (q (q (w 0x1fcc5888bb0908f 0x2432424c2db0c3a 0xf9c20048c98d4e 0x2ebe0358a5e974f) (w 0x135c27187c90f3a 0x74c4a4875304a6 0x94c424479d8dde 0xa843a987691796)) (q (w 0x211c2ac879d0546 0x119c5da41d383a6 0x1e7651386428ab3 0x1c2a1adc06b06b5) (w 0x17f446d470b88a2 0x21260da891c908f 0x14d42c249499272 0x223c3e84a2787fe))) (q (q (w 0x1d4c1298bb183a6 0x43c08c85aa976b 0x155c5ab8694821f 0x2ef60e987d10dde) (w 0x2b325e5c5111271 0x10c0df4acd8b2a 0x169c2f28947157e 0x161c2c489f90a12)) (q (w 0x13ac2a98695101e 0x74c3e88bb5039a 0x2b343ea824b049e 0x1f045d88bbd0f6e) (w 0x2afe028834289d7 0x14aa566c24f05b5 0x13aa109c52f0426 0x155c34f8841092a))))) (q (q (q (q (w 0x1c2a275c1d30fa2 0x92c2fd4bb181a6 0x1c2e15f870a976b 0x1a842ea8bb11675) (w 0x1bbc0e987d10a9e 0x11243d546ef8f82 0x166a377c7c10dde 0x13dc27d857f14da)) (q (w 0x117427a8209040a 0xb7415b849109d6 0x1f442ab86a10c4e 0x13d425a44eb83a6) (w 0x13ac37744f589f2 0x10401f8bba89d7 0x1142d546ef8236 0x6fc2d385e48f57))) (q (q (w 0x17964be87fa837f 0x276c4d3497d8a12 0x74c5a287d0934f 0xa7454985fe94db) (w 0x1b3c3a9817d0106 0x74c3e8874504a6 0x1a8431382e109d6 0x1f4453687b70aa2)) (q (w 0xc5c27a45ff83a6 0x5f43a286ce89eb 0x1b3e0e987d109d6 0x1da40e98b350fa1) (w 0x52a536c7c10bfe 0xb6c0618257137a 0x42431384eb0d82 0x15443508617052a)))) (q (q (q (w 0x1c2c13181d30fa2 0x1c2e36785ff0ed2 0x135419a8bb909e9 0x26143e482db035a) (w 0x1d4c1538b1104a6 0x13dc0ff86cf0e16 0x13ac31384f906f2 0xa5408488f9035e)) (q (w 0x1f442a886a10c2e 0x17fc3b4826303a6 0x7fe3e08a6d0f6e 0xa621bcc2d71755) (w 0x16541bc44eb835e 0x25a21bcc209040a 0xde43e044f5836e 0x12fa0ffc1ff0faa))) (q (q (w 0x142449683798a66 0x11a40938b5489f3 0x1a5430b85ff8fde 0x24e2367c5570d42) (w 0x6f44c5470b95de 0x1da607d814e8ea7 0xb6c47c81cf04f1 0x73e31386170b6e)) (q (w 0x7fa3dbcb730d3d 0x74e0e987d113e2 0xd823e0c2630ced 0x86429847c9877e) (w 0x2b9429e88ee8fa3 0x13dc27d8590925b 0x1f5416b81d308ba 0x74c104820508de)))))) (q (q (q (q (q (w 0x20d449641d383fe 0x37c48e41ff8b6e 0xe9c1cf852e840b 0x13de08a87de8413) (w 0x223a27dc5951115 0x114438347d584a6 0x75a4c2c7bd125b 0x2e945b6498b808a)) (q (w 0x185c5b789d300d6 0x263c20d83a30baa 0x35c0648115131a 0x1a8434a87ef09ee) (w 0xc024c6c3e90aaa 0x20324c7c021069a 0x129457549bd906a 0xc0401d83270e9e))) (q (q (w 0x29b618c87430e8e 0xe2403682570a61 0x16844c785bd070a 0x1d0c5b78041069a) (w 0x1a7434386a10baa 0x106c4c980c901ae 0x155434a87ef022a 0x20d41ff898d07d2)) (q (w 0x1b61f485550d2e 0x1ba41a6c4510da9 0xbf418d8b8a8b43 0x65415e827e8b7b) (w 0x263e28284b4931b 0x93612682471271 0x2bae3cb84510dfd 0x16f20aec15d05b1)))) (q (q (q (w 0x262a2dec2f90642 0x262e092841b0082 0x106a577c91d0cf5 0xb0c13f4b3b824a) (w 0xc8459d42c3832a 0x48609089b696ab 0x82a4dbc2530a61 0x74c165420b83a6)) (q (w 0xb360e982cc8597 0x2a470c1d311c1 0x74c008400b83a6 0x560e980148023) (w 0x214a507c1d3141d 0x74c592485383a6 0x2d2e0e98b4a964b 0x24ba5a9c1d316a5))) (q (q (w 0xe1424d41d383a6 0x9400085ab06e6 0x67610b819c925f 0x2c33f421783aa) (w 0xf6c1ea89cc96df 0x54008864896e7 0x1b436d4ba58016 0x98c5ac406d8faa)) (q (w 0x27445c641818302 0x1a7c42082e713f6 0x445b74b598a9e 0x543144b6f802a) (w 0x9b438f4b8d8016 0x6023f8c7f11757 0x1bbc48e418187d2 0x1b74064888d0276))))) (q (q (q (q (w 0x1a842ea86170302 0x2e641b986950fde 0x9422f8465070a 0xe604a80388303) (w 0x4ec2d580410835 0x43e1f480c9021e 0x27ec087838506e5 0x1a543f786a10baa)) (q (w 0x20d41ff802513c6 0x264c1f4854f0d2e 0x278e0228298821f 0x25a409087ab0835) (w 0x11cc3d5c373024e 0x151c2594bb188f2 0x136c59c4bb9851e 0x2eee10782da9673))) (q (q (w 0x17ea5dec27916ca 0x1d8a5e6c2b9057a 0x2d425eac6e901b2 0x2f5e4518517089a) (w 0x43a4f1c9e316d9 0xa3a087c46508be 0x2d623bcc2d10ef2 0x20d41ff8401004a)) (q (w 0x11941f485550d2e 0x12ec4b44b5988be 0xe141c489e30a56 0x1a8430b87ab0b7a) (w 0x1a7434386950fde 0x20d41ff8401004a 0x10541f485550d2e 0xc9c55a830093c7)))) (q (q (q (w 0xdac2168bd70dd6 0x1bcc22e841513c6 0x100401286950fde 0x155434b883507fe) (w 0x440886e907d2 0x168406586950fde 0x1a5c41a840116b2 0x14021b5c3e90aaa)) (q (w 0x14ac127812915de 0xe7c1d382090836 0x32c1b583690746 0xffc0128b590b42) (w 0x20d43f786870802 0x155434b86950d3a 0x2ee21b5c00107d2 0x1e5c0d282d109ce))) (q (q (w 0x141c45143a78e0a 0xe141c483a70a56 0x185c22e87ab0b7a 0x1a1c34a87ef0d42) (w 0x100401280c30d3a 0x1a5c41a83ff05ee 0x2adc23983e90aaa 0x1a543f7810f0002)) (q (w 0x20d420080c901a6 0x43e1f485550d2e 0x1c3c08d81a50ef1 0x2ada1d3c6a10c2e) (w 0x34c1d3810f0746 0x20d43f784010186 0xdac2aa86970d2a 0x24ba036c06d07d2)))))))) (q (q (q (q (q (q (q (w 0x106c0908299008a 0x1194000827501c2 0x1fbc350861708be 0x9434f88410d2a) (w 0x153c34b883507fe 0x106a070c99307d2 0xe14094862b0642 0x38406589fb125e)) (q (w 0x1fbc22f84650002 0x9434f88410d2a 0x153c34b883507fe 0xc02070c99307d2) (w 0x1282087ca6d1676 0x95c35e817d07c2 0x43c1c283890a62 0x1654000845d0e8e))) (q (q (w 0x14bc1278500821f 0x19ec45185070a56 0x204c1a58321123a 0x1a1c34a87ef0002) (w 0x43c17c85550d3a 0x1d3422886f90196 0x11743ea83e90eae 0x1a7434386950fde)) (q (w 0x1a92087c0250aaa 0xa740d2828d04c2 0x15543508617021e 0x20d420083ff0186) (w 0xfa407085550d2e 0x60424d406d80da 0xffc34f88410002 0x155434b88350802)))) (q (q (q (w 0x37436e40e187d2 0x1144087c91b0daa 0x20d420080e117aa 0xfa403685550d2e) (w 0x424504841a81c3 0xd2e3a286be8303 0x1d8c070836b82fa 0x26ca1c4c06d08d2)) (q (w 0x60604484e70302 0x6043ae82f91761 0x43ea87410712 0x1a543f786a10c2e) (w 0xffc01282f70186 0x155434b88350802 0x202c07083e900da 0x1b62aa86a10c2e))) (q (q (w 0x5e40be87450d6d 0x5dc3a286c881c3 0xe260d28b388303 0x19b21d3c2fd0805) (w 0x1b4a20ac0e701e6 0x15c3e4442d8e8a 0xd8a239c13d0932 0x1b44c8450189ce)) (q (w 0x1f436b868880db 0x14022dec0730106 0x445c645018112 0x9c15e8b7e8cf7) (w 0x1de6286852e8d6f 0x1b8a3d5c24b111d 0xbf45cd47c9822a 0x32406b85aa9023))))) (q (q (q (q (w 0x18ae173862a9237 0x7c2497c5110b09 0x1b24c8c1c509b6 0x8540cd406d968a) (w 0x256c1c487c69327 0x1b43a884f109de 0x100a4adc2f70faa 0x9418049e3969a)) (q (w 0x13dc28086ec8603 0xdb420d83190602 0xbdc13587ef0f06 0x9844f1895b0f36) (w 0x20d427884f30a7e 0xfa43ea87510d2e 0x1d9c2a786950ce2 0x25a2180c12700da))) (q (q (w 0xc04094841b008a 0xfa43f786a10c2e 0x1c22094c54f0d2a 0x30c069828f05a2) (w 0x98414e86ed09ee 0x13c41f484f30a7e 0x4a42aa8697034a 0x1b43ea87510ece)) (q (w 0x13cc1f4868e8253 0x1b6094806d09e2 0x1bc2094c85d099d 0x2ad2180c70d01a6) (w 0x139442b436d9062 0x1c3c06986f28a7f 0x1c1406986e88d1f 0x20c640884028f07)))) (q (q (q (w 0x23ec33a86b109f1 0x137c2ae46b18cb6 0x256e0d0894490af 0xfa420189590ff1) (w 0x278e5588ab692b3 0x2586378830112c1 0x28262338ad10fc1 0xadc16883011161)) (q (w 0x9640f548b18de2 0x13240d286d10b7a 0x189c30b829b035e 0x26f4307429b8cbe) (w 0x2aca4dec9d90b7b 0x1bc2536c3a50636 0x30c07a8261137a 0x26f616882910512))) (q (q (w 0x98423d829b0fc1 0xa4414682b711c2 0x1a6a14dc1a50e76 0x1b414d80c308f6) (w 0x2ac622686a28537 0x16543f884870902 0xccc27383648fe3 0x2084351879f07aa)) (q (w 0x26443e5843d089a 0x30c07c878d00e6 0x69414d87d70fe2 0xa2214dc06d0dae) (w 0x16f4458829504c2 0x6944de829b0602 0xb444c4429b80da 0x1f0c1f48ad68fe3)))))) (q (q (q (q (q (w 0x82a14dc06d0536 0x49c14d4821928a 0x2c7c4ce88208537 0x7c40f9823311c2) (w 0x69404484e71043 0x3d416682909163 0xa44164871e859b 0x2626313868c928b)) (q (w 0x25b24c8c507099d 0x221c4104837906e 0xd439c4821834a 0xa6a01ac4b30962) (w 0x1bbc09d429b9656 0x1ce618c8ab68ddf 0x221e28681bb097d 0x524dec17d0d7d))) (q (q (w 0xb82559c43f089e 0x20543b649899312 0xa6c3b5853f15df 0x198c4b6453f80da) (w 0x2a8a58fc75d0fde 0x273a551c76d08ce 0x273e5528aa70a0e 0x2a8e3b68b1f1545)) (q (w 0x25d43b28bcf1539 0x220c3b68aa308ce 0x1d8c036876b09ca 0x236a14dc29b0a7e) (w 0x2d842f4453f9236 0x2c7e01f85ba9547 0xadc14780c311b1 0x189c14a826105ba)))) (q (q (q (w 0x46c3f0865f0c2e 0x294e529813a9677 0x25825a6c8150fad 0x1bc408d83e908a2) (w 0x2dfe03687c316b3 0x2dfc0d284691675 0x20ac14f806d0de2 0x2cee0e6806d0536)) (q (w 0xc865aa832112e5 0x246c1b9831b06ad 0x1ce218dc3e90642 0x2c5c3b643218fde) (w 0x2054036876b09ca 0x2d021abcb3b0ec6 0xd5c504876d0b26 0xa6c41586dd0236))) (q (q (w 0x1b459d876b039a 0xd5e28b88a28537 0x185c33a8bad0529 0x196e55a865f0cb6) (w 0x2dba39cc3330021 0x4e24b9c43d089a 0xeb41a34b3b80b6 0x134a5a0c36306ce)) (q (w 0x16dc5de4b7f8a0e 0x18143424b8d8c4e 0x2e6e15189868c0b 0x72a304c60915c9) (w 0x7cc0f881cb8466 0x2ec657a865e975b 0x1f625aec46916b9 0x14aa31cc3cd0c72))))) (q (q (q (q (w 0x14cc1d54aa99552 0xeae403831f0fb2 0x202a5dcc50908ce 0x4dc2e58bcf8fe6) (w 0x2f6606c8bd7822a 0x2e2a409cbb11025 0x2dfa5d8c327064a 0x2d6c3524b7f8632)) (q (w 0xb825edc46916b7 0x49c5ed4bdd84ae 0x9f415e819a97b7 0x20d42004bdf84f6) (w 0xfa414a860f17c3 0x21145ee4be384c6 0x1adc2b9484587a6 0x2ac235bc0d904f6))) (q (q (w 0x95c54a4ab1887a 0x204e18f8812952b 0xa6c06e84510e19 0xa6c5f1806d0f86) (w 0x2d7414d4be5824e 0x1f125f2cbe517cf 0x164c2cc8be9902a 0x92c5344beb97ca)) (q (w 0xae42d485fb0a22 0x14465bb8125057a 0x2a925f6c6630b71 0x2f9c5f54bef90ba) (w 0xe94000883097cf 0x12643328663106a 0x20c61f48b85079a 0xeaa5c2c64b07fd)))) (q (q (q (w 0xa8c54343ab8a12 0x2fc63e286f317d7 0xa8c54488570f79 0x1bac26f855a90af) (w 0x204a42bcbf110ae 0x13a43714bf184c6 0x204c2af855b0546 0x2f945ed826310ae)) (q (w 0xa6c131881517ce 0x253a409c29b17b2 0x1acc27c48578326 0xfa441b840089f3) (w 0xdf4218858e906f 0xeec445494f88b6 0x12aa5ecc5690b1a 0x12ae1488aff0a86))) (q (q (w 0x150e3b28bb90ec5 0x197609381b70cb9 0x253a4d2c1271349 0xa841cb84ab01ea) (w 0x2e0a255c4d70ad2 0x6bc4a6494f8d0e 0x257420b81d70632 0x75e30086070fde)) (q (w 0x204210ac2150e15 0x11ec5ad460785ce 0xb0e161860a8e17 0x182e13181270e15) (w 0x1c2e18681ab0965 0x133a57fc04f09a1 0x69c59c4b5b8a32 0x23c0464b39861a))))))) (q (q (q (q (q (q (w 0x4a4268408d82d2 0x2c008862e811f 0x264c3f54169802a 0x74c5ad47eb926a) (w 0xc1447949358416 0xa9444186f291e7 0x2c8c11084b09327 0x10045d1865296b7)) (q (w 0x140d64bb987d2 0x2c8c10d84b097b7 0x1d6e15f875a8437 0x21e25bfc1af16fd) (w 0x2d743b54879863e 0x2fce29085a297cf 0x2cc056823504b9 0x8d62d48bcc815b))) (q (q (w 0x2c5c26b8bb90f31 0x2d7456987970f42 0x164c5ae87c484bb 0x97612e8bf58b32) (w 0x2baa5fbc4510e1d 0x3745ae855b09c6 0x20b212ecbf504ba 0x2fd63ab8aeb89c6)) (q (w 0x1baa12ec25d0e8e 0x2fe62838509154a 0x29a212ec60b04b9 0x235454e460b97f2) (w 0x141c5344bfb9622 0xe1c33e4bfd954a 0x1d721c3cb490a5a 0x4ea5ffc25d15a6)))) (q (q (q (w 0x94c52c405980b2 0x1acc29d892a9803 0x2bba390c5890e42 0x97612e8bff0b26) (w 0x1a2e34588410b71 0x203231cc3e90c71 0x1ef2304c2630c12 0x2fca495c4511772)) (q (w 0x18243834aef97b2 0x2ee65d1865e8c13 0x182216ac2b305a9 0x203432986171622) (w 0x49c55a46099256 0x11441f487bd1772 0x20345f88706901b 0x2d74589860901ba))) (q (q (w 0x2036228874c8c13 0x2d74406875b0df1 0x114437c475b8c12 0x18243a6875b01ba) (w 0x94c534460996ba 0x1a1c4c683868eb7 0x94c329864f0b6e 0x193e23d83aa870f)) (q (w 0xc5c45b480d8f7a 0x245a4c6c0051257 0xc642f9894d035e 0x1ac20188ed0ca6) (w 0x2d761318ae491db 0xafc4404bb98e0e 0x25b2440c7071772 0x1a2c5a4445588aa))))) (q (q (q (q (w 0x16643e28aa50a0e 0x16c431c468b8b26 0xf34208868b0f9a 0x18e62c985990f8a) (w 0x257a345c2531135 0x23b417b84b30326 0x129426b825300d6 0xfa45f086829137)) (q (w 0x15c3c886528d07 0xbdc0c980b30806 0x2c8c10d8177012e 0x13f43648aa70962) (w 0x2d2429683d1077e 0x135c12983e90d06 0x75c13f421b894a 0xbdc1a884b30326))) (q (q (w 0x160a0ebc4a509ae 0x100c43a83870d56 0xfa434583c303ae 0x14b4302827e83af) (w 0x2a9c25984fd0326 0x11c41c3840305ee 0x1c1415f81d708ee 0x135c3bd82530436)) (q (w 0x75e1f48837094a 0x17cc41a885703a9 0x6bc506865f0cae 0x141c26684cf0632) (w 0x129444d86e903ae 0x18e441b825309ae 0x20dc40683e90b32 0x75e31c859907d2)))) (q (q (q (w 0x25ea10dc25308a9 0xe1e1e183a50a1e 0x13f433e820d1645 0x94c5a4852d0792) (w 0x83450f8680841b 0x83612983870002 0x2e140ec805d1021 0x105c32f87ef0be6)) (q (w 0x13342678319035e 0x3341f4820d0a0e 0x129412983870002 0xd3c449894c841b) (w 0x1a1c20b8b490632 0x1ab435785f30cb2 0xe1e12985830d66 0x141c26683191195))) (q (q (w 0x12941068565070e 0xfa41d587bd09ae 0x75c23d821b0f7e 0x75e30485990c72) (w 0x20c2106c24b1799 0x1d44388811f024a 0xf342c9875708ce 0x75c30485990e9a)) (q (w 0x3342888710823f 0x1d341e6811f01be 0x75c3a887430eae 0x47e30485990b26) (w 0xd243b2871b0cb9 0x164c3a083e91626 0x49612e811f0eda 0x2ff20ebcb570b95)))))) (q (q (q (q (q (w 0xfa4248854304a6 0xe1e2cc8b128437 0x47c3a0821b0ec6 0x86c32787648437) (w 0xfa412e811f024a 0x1f0a092cbe7023f 0x1a4c386421b88a2 0x94c3b581250436)) (q (w 0x12d2092c11f0eaa 0x1a1c4db421b862e 0x105e1318904874b 0x1e02215c4890855) (w 0xba45b642eb85d6 0x11de14e88b088ab 0x2ec2195c2e90655 0x6ec11542e985d2))) (q (q (w 0x14461e18a6c8457 0x2b5a076c2d101d9 0x16645834543822a 0x181615089748b07) (w 0x2562304c3e915b1 0x2ae4195845505fe 0x253452881af0076 0x117c2e583190fe6)) (q (w 0x23643fc859d08ca 0x160c30287c50de6 0x135c25c87a10fa6 0xbc452842ff894a) (w 0x4400a800b0702 0xcae252844508b2 0x2b0c0c782b50415 0x116c21884331116)))) (q (q (q (w 0x14642c98569072e 0x10ce26b84a51502 0x10cc304872f11c1 0x2a0428c8a1b07fa) (w 0x5a2219c4d7094a 0x1c8c4708397087a 0x14641958433160e 0xbfc2c98a810a2e)) (q (w 0x258a17fc4d7094a 0x94c48b432b80d6 0x2adc18c894d035e 0x172c2e887ef12ba) (w 0x1f94379432b8656 0xfa426b832b0867 0x1d5a17fcb2705fe 0xbfe08f82ff164e))) (q (q (w 0xfa43fc8be10b99 0x160e2f681d48657 0x1e84271832b0865 0x181620889a48867) (w 0x1d5c0db84330692 0x4da219c3fd0f9a 0x2b4c3714639945e 0xbfc21985930656)) (q (w 0xa8453c464f823e 0xbfc219864f0caf 0x2294171464f823e 0x12ac12983cd056e) (w 0xa8454488830f7a 0x12ae2c983fd0dd6 0x19660db831f1741 0x10cc1f4832b0956))))) (q (q (q (q (w 0x2a2456c874c8657 0xc7c2ce86db0542 0x10cc327832b0e9e 0xbfe08f83e905fe) (w 0x1c82195c39d08a9 0x205417f439d8a12 0x119c56a8b8085ff 0x4844c586068867)) (q (w 0x1a0430b85f30fde 0x181a255c3e90d1a 0x1fcc3f7812116aa 0x26dc1a881db0bd6) (w 0x12cc27e81930956 0x94c1f482f7095e 0xd46518861e8243 0x4f217fc81305fd))) (q (q (w 0x11ec54e44ab80ce 0x193e1db8abe8b3b 0xbfc3b5812717c5 0xf6c1ea800a8cbb) (w 0x1a2e17f8b4c8d07 0x1062260ca2b0981 0x11a412983e91472 0x1aae09382ff0eaa)) (q (w 0x258234dc1270d35 0x169c316471187d2 0xb040da81b70362 0xb644b4841b0576) (w 0x192c31386170fde 0x1a6c23c84010ca6 0x1aac3e184510e1a 0x1f3c3aa8253024e)))) (q (q (q (w 0x1bc22d3c3e905fe 0x1cec08d862d88ee 0x1c6e17f865d0f3e 0x1e7c39d88d90c59) (w 0x11a42d382ff0cba 0x1c8647385ca8c5b 0x169c228871b0e21 0x18b617f862d0f86)) (q (w 0x169c316873b08ed 0x11de32e82ff0f3e 0x1a8c1ab86590f95 0x1a6c22e843d089a) (w 0xfa43aa86ab0f86 0x2f9423b868b05fe 0x121c54242ff85fe 0x1f0c2ca879f1562))) (q (q (w 0xa240a3828e88ef 0x184c4ae81d50326 0xd5c3e581b712d2 0x94424e8bab1562) (w 0x51e2ca817d0da2 0x2822128c24316f5 0x14ec3ff449d8236 0x85a2d3c11b13c6)) (q (w 0x178c337893f0be6 0xba42d489d10796 0x253210bc5a7064e 0x1bca0e3c339038e) (w 0xfa4547462d902a 0x20f44e846598236 0x246c22a8373156e 0x197606480d707d2)))))))))) (q (q (q (q (q (w 0x274c52883210b95 0x1f34252865d0076 0x196422f846507d2 0xc8600087570fa6) (w 0x117c19081b7042d 0x1f4c12989810cb2 0x32408d8a090eae 0x9d41a483e901ae)) (q (w 0x9745f4862d0002 0x243210bc2ff0692 0x1ac09d85d50cde 0x46c50487570f42) (w 0x1bac129843284bb 0x1b8c36d86f310f2 0x20d41ff425d84ba 0xc6c1e4835b0c6e))) (q (q (w 0x1ef426b84a50242 0x1dc43c2851108e2 0x1d343e2806b0236 0x97437487970f7e) (w 0xbfc1f482170002 0xd244c087e48243 0x486090811f102a 0xf3410bc253114d)) (q (w 0x20543ab87a104bb 0x4865a6812117d2 0xc6e36c80d30ded 0x1c7a190c9190c49) (w 0x22945ee435b8b26 0x231c147443387a6 0x23f44a982610bd6 0x135c28b8a8088cb)))) (q (q (q (w 0x9b44e24471894a 0x11744ae835b03aa 0x6dc14c84650c26 0x11645c484710f7a) (w 0x1e0c08d82d1088a 0x94c06183e90dd2 0x1d3417f81250cae 0x48609086090f86)) (q (w 0x1be211dc23b0dc5 0x268a1adc6db01a6 0x20543474465836e 0x144609082ff08a2) (w 0x1d5c3e681b70c09 0x248c4c3881507fa 0x4842cc85110542 0x541fd4511823e))) (q (q (w 0xe5c136843d0a96 0x286c28c88e10416 0x129426b84711502 0x34c37543fb8ad2) (w 0x49c23283fb130a 0x104418d835b0476 0x114424883e907fa 0x2a2211dc59915a6)) (q (w 0x144411d83fb8542 0x47e09082ff023e 0xb5a11dc0dd0e0d 0x2e5457785118566) (w 0x6dc23c84548bd7 0x25a420c841b036a 0xb6430e87f30fde 0x5740b8441b856e))))) (q (q (w 0x47c5ac812082bb 0x11dc20d814682e3 0x5720a3c1270922 0x1f8432f86270bba) (w 0x11741ab8ab082bb 0x51c23287cb02ba 0x1c3409380db0196 0x48417f83e908a2)) (q (w 0x1d54129812502e2 0x32e08f8b4d023e 0x1fea08fc6870c25 0x2d5c30e412186f2) (w 0x1694377412585c2 0x187431087f30fde 0x28f 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,207993875794555023565875363844),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(20,126033025614159698469126149),(22,1548409),(26,8560307180278673342613),(28,59243416400319521383055493),(38,13825794191),(44,1261030437330010119),(54,8120885333),(69,9187550532977523703905),(70,5760466794301891623963564903137297),(71,9371990951566763212966),(78,708183308432400696630166290438),(86,62870489056614781230874760),(88,122060220833942),(101,92367030509653),(112,1013398437113045020),(114,1261054627659587589),(118,101167217746067),(119,64381498707634834069553192),(127,6936804533563372576901),(133,153937332346899),(135,810733705034899477),(143,3023159),(144,14094924830807067254822),(146,51682885369881),(148,76775349875234925918404774),(152,14362534021),(163,1445703310819639303),(169,828750302635253896),(171,1148541614467629206),(178,130857387475110),(180,981897982156275784),(192,8264866510883817201760),(193,16712007905),(194,1040449724912705683),(195,8120606758),(196,815235655193903188),(205,1315075283132653572),(206,1315111018065862660),(214,810742502202318980),(223,262474118076930293647676858374),(227,1121523314298577031),(228,105014636109975),(229,126455716831366),(231,1950091627557437481),(233,1040433780048076967),(235,154487692648473),(252,32038784983802034472189980),(255,1950287892530503709),(258,119989023840511190087385094),(260,202316515500080),(261,102266259734690),(262,1819512527668027441),(265,202317522141229),(266,32038784983798735534596100),(267,6510215209),(269,71334962240459722636689540),(271,1153022671824756909),(277,1612459097813557295),(278,170427658133519),(280,15680227885003563122702),(282,262463237855265752722788368388),(285,8486204891529061244949),(292,21475221521),(294,1783483730447704105),(296,6789163017631221293095),(302,6510157865),(307,51177427936563469212387987540404125700),(313,102266662445202),(315,1441181021038223381),(333,92914571714612),(342,170428396429350),(343,118211795820692),(344,15385134029617613914138),(353,51177427936563469212387985891740778502),(354,1612345298024710185),(357,103915527094429),(358,55617266207344130883035289),(361,1044959372659425413),(362,860291444757594268),(370,80273342496835),(372,262474421489161483201370275844),(373,32039670540121858879045636),(374,900789751375331395),(375,887298196832829572),(376,896305396087570564),(377,950348591616016516),(378,124804368744580),(384,9150287705672744869909),(387,1044947826981871749),(395,954875284611965060),(397,734172511369601045),(398,1612345298024783945),(400,21542740055),(404,12027664488512367419398),(405,30830597097011191943839748),(406,12027736550504854511622),(408,9408884439714182586569),(414,999917328669024391),(417,963883583378350214),(418,1035941177416278150),(419,1035945575865442438),(421,98965711167540),(422,123705258901528),(424,1445702215133593620),(427,1148544913673797839),(429,6198808653876867432469),(437,8301845569623179599924),(438,13245226163519336554518),(441,15053020595190753755202),(443,923326993851793540),(444,1612356293946564646),(445,932334193106534532),(447,986377388634980484),(448,119860593524899),(451,16711999713),(452,127006747828393),(458,1540278906014556182),(459,140204444328124),(462,69825901346854),(464,13209454080476299665487),(466,233653469315113),(467,12544168821175697440773),(468,136902687924377),(469,4685936917166730920009),(476,20737073190),(488,202317522083857),(509,1148554809278111897),(517,7859263343236157448361),(522,8264848494286016135264),(523,32988905996308),(533,1148538315932745878),(534,139647641436281),(537,794641),(538,124259512500402),(545,270242367599198216),(554,30830486416546749686530052),(568,140204444541135),(569,7140101487663216031230540560670740),(590,572010484829167641),(597,1261048029516038161),(608,1400676115538296870),(610,572017632325910608),(611,1076488417469587590),(612,21475328017),(613,175925887311889),(629,20805115926),(634,170431215231017),(635,66526292156436),(636,15939599238177552580646),(637,140202833854654),(640,905332389907341465),(648,12819341486),(655,139654017630414),(656,131407076245678),(657,139654017433774),(671,2150175605558665681361281499701254),(673,53332153090073),(684,12618144956902162350105),(689,140754199945385),(696,1017933926738911410),(697,11363577184513824161817),(705,1896041834153820196),(711,9445881521098660233422),(718,210015244574807),(719,1751936540138848260),(720,83569326391320),(721,140754603065534),(722,3449113),(723,3800421137436423536665),(724,1823994134176776196),(725,1842008532686258180),(726,95668787273862),(727,14942340130748496445506),(728,139652338819167),(729,3375152),(730,1261037034399662085),(731,3547445),(732,193520556761168),(733,178283314408939000453610389508),(734,170979897286676),(735,3318029),(736,3318031),(737,3481873),(738,3547409),(740,210015244632161),(743,170434436153382),(745,3514649),(746,3547417),(747,3318043),(748,3547421),(749,51680402161689),(750,3547423),(752,3252517),(754,14094924830807067254854),(755,64987400661665223802036359),(756,252559716987521837668862312452),(757,9445881510100792148124),(758,3449129),(759,163279154626568),(760,3578997151558109806600),(761,3547433),(762,3252551),(763,2629913),(764,3318087),(765,1819512527466643500),(766,1842030525603495980),(767,227069955678295),(769,1771072099553237975048),(771,262470492295739760873408970758),(773,9187163165676215336984),(774,53332622835772),(776,3449143),(779,3547447),(780,80273342496875),(781,7674777890300112208007),(787,3547457),(788,756685010740740136),(789,32039854985043498058162180),(791,900800198816596040),(792,954843394345042004),(796,20892398829588),(797,3481929),(798,23623114839),(800,5704687641),(801,14610298737421724516418),(802,1143994578694602878),(803,963850593599782998),(804,1035908187637710950),(806,1261048029516038149),(807,1076477972109123735),(808,436895898468384788),(810,3579091736498281168918),(813,4058747614811979849750),(816,684627416702812184),(821,180871340670984),(822,1008886589873487968),(824,3383655),(825,3449191),(826,3481959),(827,20804984882),(829,981897982156013608),(830,4021795574921199894572),(831,810728206269186100),(833,1013429776953188485),(835,3481969),(836,657604719426961424),(839,9371648634557662142485),(840,8120664112),(841,47832312971293),(844,572023680042401840),(849,1117012568181407864),(850,20804460594),(851,194065480187912),(852,1725066680080195606),(856,1544804498089426982),(859,51177002013391246151768800441105793030),(860,69827109249049),(861,66524010487833),(864,66524480446484),(871,8120967255),(875,99517144965267),(879,69521425950599287018160262),(880,991292),(890,16711590057),(894,66524010643485),(901,1044959371854258309),(906,9150490359409638965264),(908,83573018247301),(912,154484739457046),(914,74960817064825511073480744),(916,136904701288601),(918,140754199945369),(920,170982581944430),(923,1035926878865449012),(924,981896882443313287),(926,968389374981496855),(930,991249),(937,1612476689999912967),(941,69826371133481),(948,7859141721854412128389),(954,21475270685),(956,1657381293090275375),(958,846777897163571333),(961,8264843990133075779605),(963,1477234008990973960),(964,382843353668198408),(966,1116972980930379896),(974,5679337159514763458467752835358745),(981,991279),(987,25300836446),(992,20804984885),(996,900803494196871191),(1000,1657368647431487533),(1002,991273),(1004,12618036868861838114889),(1005,1117009813629804597),(1006,2892057),(1007,66522131382292),(1009,210015244501075),(1010,136904768397465),(1011,1540284404713701401),(1012,11363577188362718978073),(1013,93098061391700600899706884),(1014,1148536116574019782),(1015,3383639),(1016,828761848245624985),(1017,3383607),(1018,2547993),(1019,46732801155094),(1020,153937466564628),(1021,210015244730471),(1022,1153061708313116883),(1023,3210102802481169088534),(1024,20804755478),(1025,1720545490481430550),(1026,188574767759382),(1027,4686022490507923087433),(1028,20804182038),(1029,20804460597),(1031,3383679),(1033,11342110805),(1034,8523538517),(1035,1013428127551529110),(1036,968391031363379333),(1037,126456656355462),(1038,118210788761747),(1039,3137657),(1040,1044936280767799432),(1041,2531388),(1042,2892087),(1043,8523620443),(1044,572013784035156041),(1045,833250051756556328),(1046,17114800360),(1047,8191322753158112985223),(1049,1400652473018236948),(1050,3416405),(1052,1049422284114690072),(1053,1062973770363863209),(1055,8560329705974398525606),(1056,3514721),(1057,53332622671920),(1058,6510329873),(1059,262472608100405034161413668908),(1060,14647012054643396198404),(1061,14942159953224739758086),(1062,115465033918161135642271766),(1063,7933005284632488460420),(1064,140754603049148),(1065,1013428127148482695),(1066,69826371108912),(1068,6510157884),(1069,3355836454),(1070,139654017376430),(1071,169328347742228),(1072,210563859578960),(1073,2547760),(1074,9371635122109512581172),(1075,227057674805345),(1076,2891897),(1077,262470492037476332793191841836),(1078,1153031468118638664),(1079,1585328098240086065),(1080,959370087072440467),(1081,4543769842966944693432111093366920),(1083,66524010545172),(1085,69825498578992),(1086,1044947826982305928),(1087,3416373),(1088,8486204891529061244976),(1089,140204444549304),(1090,26389956968468),(1091,196819494387759),(1092,3449209),(1094,1787965337627713540),(1095,991280),(1096,207263646760980),(1098,210015244525659),(1099,900803498021822473),(1100,1531270607113969684),(1102,828761849185075333),(1103,122060489285782),(1104,14094852773211955453974),(1105,140203706294494),(1107,6510215216),(1108,1044947826982289544),(1109,117112082866324),(1110,9187433413538822389784),(1111,21475328041),(1113,127558516768877),(1114,127558517104804),(1115,8560307171481238175876),(1116,117112082432133),(1117,141302412492978),(1118,3440688),(1119,7416419867934143488133),(1120,23623114769),(1121,1044959372659728548),(1122,1387154318989631508),(1124,436889297707237384),(1126,3449161),(1127,53331213467656),(1128,3579091732649990471688),(1129,140754603065566),(1130,3137847),(1131,130857387614409),(1133,15053020599039849799746),(1134,6510157872),(1135,95668719894569),(1136,103915996954786),(1137,3221536790),(1138,9187550532977523703934),(1140,169328817643556),(1141,8560239617486827618436),(1143,1531270608053510173),(1144,193522570109008),(1145,127558517104841),(1146,109413085282471),(1147,124258908332179),(1148,20804182054),(1149,3514711),(1151,756683907134595081),(1152,2693440830086247030806),(1153,2550341640),(1155,118211795779732),(1156,32988906012692),(1157,19931766822),(1158,23623114825),(1159,2693440830086247030804),(1160,2621481),(1161,1400645875143065608),(1162,3514697),(1164,28790497367),(1165,15089819494548301324294),(1166,1787965337157812228),(1167,117111478493331),(1168,3578997151558109700116),(1170,1261030437330010129),(1171,15237506057473788264470),(1172,186926976639044),(1173,574472490359563005641641754756),(1174,126458937524252),(1175,210015244730415),(1176,18858385488),(1177,12101501001654193168409),(1178,631419546256495266526410383522),(1179,77681343106022018926190740),(1180,1783483730447679532),(1181,1612459098283761702),(1182,3023201),(1183,59380138115120),(1184,436893145997934600),(1185,141302815277220),(1186,77380661294714143546572948),(1187,207266465431590),(1188,2150098843603384418182525842767876),(1189,227057674731558),(1190,136904701427878),(1191,1914090321282146352),(1192,20804059161),(1193,1860038328989302806),(1194,21542256665),(1195,123709756727494),(1197,127558516842665),(1198,3481897),(1202,170427658059801),(1203,153933305675783),(1205,900799093062967305),(1207,1261023840260128773),(1208,108211478892378172974243878),(1209,123708884025396),(1211,1148541614467727510),(1212,4058770141607283261478),(1214,1720571878760570950),(1215,13577299074346180280329),(1216,1144051210187161672),(1217,1049455825259896980),(1218,126450683084828),(1219,16711999672),(1220,3022896),(1222,574472490359563005641641754759),(1223,124257968693412),(1224,1044962122310926447),(1225,75264192371001169462411288),(1226,124255820685381),(1227,1035944471051493460),(1228,1044962122310688903),(1229,959382182505652377),(1230,1022420481855627428),(1231,1022418282630906004),(1232,968391031027835033),(1235,69827109306390),(1236,8560329696077853819015),(1237,163280832479254),(1238,66522131365896),(1239,23623114843),(1240,1153061709117513823),(1241,7416352313939464470676),(1242,3023129),(1243,202317387923497),(1244,20803952659),(1245,193522570109019),(1246,8301845569623179034640),(1247,77078171589914098054824056),(1248,207263780880409),(1249,5704458260),(1251,1148536116574019785),(1252,9371914347487110922366),(1253,20804755494),(1254,1144034165945630846),(1255,13577925161564192383056),(1256,23623114829),(1257,153934379556871),(1258,24696938576),(1259,1261048030589820950),(1260,20804157465),(1261,227057674731542),(1262,7416419867933875028103),(1263,8120508433),(1264,1720545490481061935),(1266,1720444882952527919),(1267,1040453574143418569),(1268,131404324577447),(1269,207264854622249),(1270,170427591024662),(1271,1261030437329993745),(1272,8120967262),(1273,8120582182),(1274,66522131382280),(1275,210015244607582),(1276,210015244501051),(1277,8120967248),(1278,193529013477473),(1279,2621629),(1280,108312969494662),(1281,1040449725718405270),(1282,118207567093831),(1283,118210788319255),(1285,210015244632123),(1287,65894390187793823386845316),(1288,12064648055249806393410),(1289,981902380337037398),(1290,26391030841352),(1291,3547196),(1292,999917329072046230),(1293,127558516908205),(1294,176473294143496),(1296,136353267556472),(1297,59485042142226403696183686003423232004),(1298,122060219670551),(1299,14094843766013774438468),(1300,1477288984572379144),(1301,2941239),(1302,122408425186410819356295234),(1305,194072326029406),(1306,170982581846110),(1307,140204444582076),(1309,53332622835753),(1310,5704491033),(1311,103366442524835),(1312,1130504673687797908),(1313,154487894032464),(1314,3579091732646768836616),(1315,70126220933327874010955926),(1316,4026941462),(1317,7859209291242790887558),(1318,8560221605838304977032),(1319,63476206507170135196876932),(1320,8560329705973257404550),(1321,26389956968456),(1322,7933045816477029769296),(1323,1044949476249747589),(1324,572010484828864537),(1325,56628070391830),(1326,959382182505652371),(1327,56628070391816),(1328,436900846606368788),(1329,131407076245695),(1330,1153061707776245966),(1331,8523395679379461947524),(1332,69826371133488),(1333,76775608134141813517041800),(1335,122060220809287),(1336,12027664488512367419431),(1337,574473698510493251341944684678),(1338,170431214927919),(1339,421967749342159459622477478531062644752388),(1340,17114800312),(1341,193520556703823),(1342,140202431144134),(1343,122060489285767),(1345,3088737),(1346,9445746397715132653728),(1347,16711950520),(1348,140204444491960),(1349,7416419879479216906373),(1350,233653603762256),(1352,66526963810377),(1353,6789217058628868120709),(1354,202317388062737),(1355,63778253305456582278062212),(1356,16711753912),(1357,5838864422),(1358,210015244574814),(1359,210015244574817),(1360,60479649742896),(1361,7464179298092780476264407829102596),(1362,136905171460193),(1363,136905037242564),(1364,13577925161558420881477),(1365,118211795796118),(1366,7859128219301800099880),(1367,1720444882952806479),(1369,123708883837075),(1370,12618036865013211799574),(1372,170430141087763),(1373,3088695),(1374,7932928713543084351635),(1376,8120606742),(1377,137454457340082),(1378,8120377364),(1379,7268863942938726662278),(1380,1261037034668236822),(1381,170430141210649),(1382,21475328045),(1383,1531270607113789465),(1384,1544804497686716438),(1385,17181909193),(1386,136904700715105),(1389,10134429749),(1390,846776247090618516),(1391,815249400096071828),(1392,12618969113984703447062),(1393,936859236700323973),(1394,1387155418031472669),(1395,981901280825409620),(1396,1720563082667417622),(1397,17114800329),(1398,8560329699926145007752),(1399,1153061707775983790),(1400,29058547737),(1401,8120606745),(1402,29058850866),(1403,9187325324955051303045),(1404,8523620369),(1405,9445746397715132317841),(1406,118211594543254),(1407,8560329705973257265287),(1408,20804182041),(1409,136904701313193),(1410,140204444467390),(1411,140754200355017),(1412,1445702214193750041),(1413,117112082899092),(1414,1148544913002610895),(1415,21475172369),(1416,170431214952489),(1417,17181909223),(1418,29058572313),(1419,140204444549345),(1420,2695489),(1421,122060220809351),(1422,3547177),(1423,178283314409033577145766584324),(1424,122060220833927),(1425,8707908162161353261224),(1426,9187519004480523280552),(1427,17114800359),(1428,24092491814),(1429,16711614633),(1430,16711491737),(1431,1387137825643929620),(1432,8560329692229227577479),(1433,66524010487828),(1434,8120885301),(1435,8120885298),(1436,127007083274373),(1437,10330505457795518857223),(1438,8120606749),(1439,936859236700463237),(1440,70126184003803232857030790),(1441,1153058408905474200),(1442,8523817047),(1443,140754199847065),(1444,202317522141225),(1445,1121523315238314152),(1447,436900845800882224),(1448,981897982155882520),(1449,1013429776953188487),(1451,227055460081689),(1453,8707908162161957306536),(1454,169330495365149),(1455,140204444598494),(1456,202315508604967),(1457,111225234093610052337893442),(1458,6247145584145743035067464222392326),(1459,122060220211335),(1460,1040455223679312073),(1461,1720444884764966934),(1463,981897982156111924),(1464,9150292209824074612856),(1465,9371959419221405409406),(1466,262463237744553761983627837444),(1467,8523620412),(1468,382838957232504857),(1470,3137596),(1471,1044962114592628775),(1472,4685968444013859643440),(1473,1657385142522028080),(1475,1720444884026662999),(1476,1008926177124515936),(1477,262470492037476332790507159556),(1478,1072076023511010966559896256518),(1479,544996034963906582),(1480,923348437818704008),(1481,7859258844035449143429),(1482,103915929854108),(1483,8560329705974398263431),(1484,119687567288493311217205314),(1485,136904701190297),(1486,169334790332452),(1487,1071984270166999175),(1489,238051180060713),(1490,1035947774888738918),(1491,186931137388564),(1492,227056063684633),(1493,1153061707239039155),(1494,70126183868677649702387846),(1495,463910897015136281),(1497,1071984270166507591),(1498,1819512527466668076),(1499,20805115929),(1501,175925887344677),(1502,6491133664182224201560955526725638),(1503,69825498636336),(1504,492749102924242514252317917318),(1505,69827109306406),(1506,1842030525804879918),(1507,69825901371440),(1508,10920801280799883427865),(1509,14610393324560650289196),(1510,1819512527668027438),(1511,27716673589),(1512,572017632325853209),(1513,572013784035155993),(1514,8264952076524132671509),(1515,47832312782868),(1516,140754602811582),(1517,810742502202318983),(1518,2621457),(1519,93098061247583763556368388),(1525,136904298537113),(1526,226505905594448),(1527,9372067512758616572001),(1530,1121506819409166376),(1531,139653077254172),(1532,9187163165677155262488),(1533,572013783833550889),(1536,572010484828807193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596662,get4 s2596662 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596662 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57628a8a3514e9 0x1e82065c8130195 0x34c38341719106 0x92c2fe42ff8dd6) (w 0xce4178441b849e 0x32e03680ca88cb 0x2d9223bc0df0469 0x12ba23cc1f70572)) (q (w 0x1816184855b0aee 0x19ea304c3191451 0x4da316c44108a6 0x45424c86378fba) (w 0x291232bc3cd08d2 0x18f232cc06b079a 0x1ac353465d8fba 0x1a2e03589ac8cbf))) (q (q (w 0xb8234dc4570da9 0x1152106c2dd041a 0x136446143a38746 0xc3c25a46a7894a) (w 0x197409b46ab8a06 0x110422986a28cbb 0x12940d382d28ddf 0x1c6e22887008e23)) (q (w 0x2ed4170471f8892 0x17ea3b8c2bb0582 0x8323c0c2bb0582 0x99413d47858b52) (w 0x141c5d989c08f23 0x46c4078b6b0aa6 0x13ae08d87f309d6 0xd9a3f0c11b1581)))) (q (q (q (w 0x2dfc426480d87c2 0x9fa2acc55912a6 0x1562408c2bd1776 0x119c08d87ef101e) (w 0x1564416876c8ab3 0x60c3b181370b96 0x46c5eb876b09be 0x94c44244f789ee)) (q (w 0x13dc5eb87410236 0x204e1c1886a89ef 0x105a418cb350de1 0x1b7220bc2bd049e) (w 0x20de27b88319062 0x162234dc2bf0d35 0x1aca41ec46717f2 0x1ba4131883d15ea))) (q (q (w 0x13dc41b83870dba 0x215e26f882c907b 0x1bcc42b84d71325 0x13de27b8837107a) (w 0xe04008801505dd 0x19ba41bc315061e 0x162053c0a70b8a 0x23ec57440598232)) (q (w 0x202430b86b30c2a 0x136c27541198236 0x1d02275c54f0d2a 0x4643b584eb0faa) (w 0x9de13b81da89d7 0x1fbc2338ad51099 0x21bc52c45c5901e 0x228241ec46717a2))))) (q (q (q (q (w 0x119c4048ad111aa 0x12642e2866290af 0x20f22e2c467079a 0x1d7426e85590cc6) (w 0xe1c3b1811b0b8a 0x1c1208cc11909d6 0x1c7c3d244eb8892 0x34422b84ea8ab3)) (q (w 0x344065855909ee 0xf1422a44eb89ee 0x276441285b888ab 0x156627583cd04c6) (w 0x4ec24c804108a9 0x175425c84690fce 0x210434a87ef0d42 0x35408a85530d3e))) (q (q (w 0x13dc2758559018e 0x16ec02087e688ab 0x172c12988fb0276 0x21145ab81250c2a) (w 0x46c131846913b2 0x3542ac84550f16 0x49627584f7018e 0x9de31385f304ed)) (q (w 0x1f1448c86151595 0x115609283870232 0xf34275ca430275 0x156608a846900d6) (w 0xf3424c8af10cdd 0x1c1413184690dfe 0x11542c98b0708ae 0x49427b80d1070e)))) (q (q (q (w 0x1041a7832a824b 0x210409d87e70932 0x2b2c30a85d311f6 0x45422887a508d2) (w 0x12e406581250e02 0x13dc06380d501a2 0x153c541890c8083 0xcae2298b6e824b)) (q (w 0x10406584490ebd 0x1d8c367876a88ab 0xcaa22ac04108aa 0x11c45b7432b8882) (w 0x4643b6844108a6 0x104065875f08aa 0x167c2e380e28233 0x13fc5e540e38002))) (q (q (w 0x9341e485310a5e 0x46441844558c86 0x1bcc093885689ef 0x46436e83870dd2) (w 0x6c447c44ff89ee 0x11a434d860c8b73 0xe1c37483cd0dba 0x13fc2c98b070dc6)) (q (w 0x46406586e509ee 0x94c12b86bc8233 0x13541de805489ef 0xafc5244055867e) (w 0xec4008433f84c6 0x2cd43e1438b8716 0x1716224876309ff 0x94c1708bcf0c39)))))) (q (q (q (q (q (w 0xe1c3b18b9b0e9a 0x1d7a2e2c1190b8a 0x17143d680cb166a 0x17143d283870196) (w 0x1fcc2ff45c58196 0x9ac05c85da8b8f 0xd6633583588173 0x1ffc14b85390981)) (q (w 0x169e2d3853d0983 0x169a2edc26916e9 0x17fe0db85a78236 0x18360db831f0b4d) (w 0x1a4a335c8331595 0xe0417947e784a6 0x75e0eb87f88fff 0x2ad21abc48706ad))) (q (q (w 0x209609386a50a7a 0xb72243c4870941 0xf1c24d48318f02 0x91612282e09067) (w 0x1aa4450483d9062 0x18f2354c127100a 0xeaa31ec5c70cc6 0x1c5a1d5c8070a6a)) (q (w 0x94c3484807947e 0x215e1998362908b 0x21be36787d50e99 0x2e3a354c47b0d51) (w 0x6c0b048758a12 0x17642ea80cf027a 0x21e602f896e82c3 0x1e0239cc73906c1)))) (q (q (q (w 0x27dc16e888f13ca 0x16bc3b882dc8f03 0x22427383668ee3 0x27443b8488b8612) (w 0x226e08d8ac89127 0x12f2450c4e71041 0x230a209c5390826 0x46437548a589ce)) (q (w 0xc2423283629163 0x62c3888089123e 0x102c2a544658d4e 0x15a449a82c904da) (w 0xd1c22980108593 0x222c2208363075a 0xbca1a3c3090112 0x644452440b8016))) (q (q (w 0x27ac2ab48c38316 0x11ee23d83aa918f 0x155c350861709e9 0x13d636787bd0e9a) (w 0x13d210cc21905c5 0x11243a644f58892 0x219437948cb8d9e 0x239e22487bc91b3)) (q (w 0x23b609b884b1061 0x3f414e802d0521 0x2cd43748763034a 0x23f622486cf09ea) (w 0x1aec482c4570e09 0x1ae43e246bb8d9e 0x241647689048d73 0x46c3a985a70376))))) (q (q (q (q (w 0x189c36787bf0ef6 0x19c43f786a10baa 0x245e18f85570d2a 0x229425188871209) (w 0x46c3a989170f2e 0x175431387bf0ef6 0x1a5433887ef0d42 0x1aec3b181a50aae)) (q (w 0x99423c46bb8d9e 0x13d422486ba88f3 0x13d636788e711fa 0x1b8235dc54714a1) (w 0x19342d4477b8576 0x15e45ad464d9096 0x38e05b80e29097 0x239e3678b350ec5))) (q (q (w 0x1b5c41080730cd9 0xb2435c46d7853a 0x239c1c486d70dd2 0x21bc26d871112b6) (w 0x13d425286cf0e5e 0xe2618a84b48593 0xe22164c4490591 0x8dc0f743898356)) (q (w 0x104c515829489eb 0x121421144138a7a 0x1b5e1e689d48d73 0x108a3b4c07f0ed1) (w 0x1664569482187de 0x239e26b84cc90df 0x23f627884ef0979 0x4da482c8c50801)))) (q (q (q (w 0x6c44a4491781b2 0x248e06e89089233 0x12fc0c984a30961 0x25264ae867503aa) (w 0x23d626788f50999 0x2b124a9c59514c9 0xe94311495981a6 0x257e04f80aa874b)) (q (w 0x25860c781910a95 0x258e3af80cb0ec1 0x19e36280670f25 0x25a616480cb0c61) (w 0x284a4b6c32f0845 0x120c4b6496f8a06 0x25d652b82f292db 0x225e47f88970e8d))) (q (q (w 0x2b9a47fc4831509 0x13524bdca130196 0xd124c5c4230a8a 0x2bea4c9c3ad0022) (w 0x10e424749a38906 0x162221cc429084e 0x101a4d2c46b0a1e 0x175406b813d0042)) (q (w 0x270633288350cde 0x271628b833b0999 0x278e09d801d026d 0x239a27dc48509f5) (w 0x8417548e7894a 0x4f42038401007a 0x2aec4f642eb826e 0x2dd24f2c88f0aa6))))))) (q (q (q (q (q (q (w 0x278c09d8269007e 0x17544f282950532 0x154c35086171372 0x279640f89e0807f) (w 0x108a4f6c5490845 0x2dda4fbc2f105e6 0x135c2594a09857e 0x195618f8654941b)) (q (w 0x1fbc49389b10839 0x19ae131866a883b 0x249e06582c90f49 0x26c60c6819109a1) (w 0x2dba50fc72b066a 0x258a514c48b0912 0x1922517c7610592 0x63426a4a318a12))) (q (q (w 0x2c945184a358322 0x3c00480130546 0x2bac39f8a990322 0x19d435981209463) (w 0x6dc58886130c2e 0x19fc59286491473 0xea431481910542 0x2a64009800f0012)) (q (w 0x28c65758a310e7e 0x7b45d6808304bd 0x6340c5800f03fa 0x1cca0fec4e50402) (w 0xb5c577425f964e 0x12e410382010b26 0x15ec144420784be 0x62c0c782a10e5a)))) (q (q (q (w 0x14244a7861284bf 0x18a43248b1104a6 0x2400984e5130e 0x2a1c2b0872f001e) (w 0x18bc12f867f0e7e 0xb5e0098009001e 0x8040c68bef1299 0x2c4408f8b48947f)) (q (w 0xf3451f86490a12 0x1cfc00780090026 0x7644bf84c2823f 0x184c4ae86750d0e) (w 0x192428481b71622 0x47c39785991626 0x97c33f873f04a6 0x3c00482a30c52))) (q (q (w 0x18bc10382d70026 0x3c00480131462 0x7f615181fc823f 0x18a2103c73b0972) (w 0x19fc28482071472 0x4c004800f04be 0x11744b842078e76 0xc7c261850716be)) (q (w 0x19d447d8aeb0c5e 0x1cac58886130c2a 0x19fc1038645023e 0x4c0db873b04be) (w 0x47e36c800f0012 0x12e408f81fd0e25 0x18a208fc73b0db2 0x20b409441fd84a6))))) (q (q (q (q (w 0x47c39984d7129a 0x8040c8818d0e76 0x4a61f78960823f 0x7bc103c24305c1) (w 0x189c0c6818b0106 0x1a1c1e886890d42 0x3c00480130d3a 0x97c488862884bf)) (q (w 0x4c00486a10c4e 0x133c283854f001e 0x243178191031a 0x97e3998013001e) (w 0x1caa16bc4db0e25 0x3c004872b92d2 0x1aac52748fb8026 0x18c41f781910316))) (q (q (w 0x1aae00780130012 0xd4a094c5690251 0x94c1e68531132a 0x2400984db0c52) (w 0x24540c8818b001e 0x154c34e86870d3e 0x844409838092bb 0x1b8421e877b13ca)) (q (w 0x11d42288017111e 0x3c004801308fa 0x185c19d87350e3a 0xe9a23ec5530d42) (w 0x189c3c085a901b6 0x203c34b88350d42 0x1bda1d3c5530d2a 0x4741d3877b88a2)))) (q (q (q (w 0x1f8c4a389db0086 0x203c4ae872f08fa 0xc6438e85530d2a 0x1ccc51a833b0d56) (w 0x24317825f11f6 0x228a1d3c013001e 0x2a44397447d890a 0x11f44ae872e8d57)) (q (w 0x243178a350632 0xe9c3228013001e 0x3c004873311f6 0xb5a1d3c25f0026) (w 0xb5e39783cd1692 0x2daa3c0c45d0b11 0x1e043f1c4290212 0x1cfc2ab8695101e))) (q (q (w 0xe9c283825f098e 0x121435544c7801e 0xe341c046ab88ba 0x16540be843d0942) (w 0xf4434486ab05ae 0x145c2a7869d0d0e 0x4c004862f098e 0x97c1d3800f0a0e)) (q (w 0x24009872b0e66 0x1a9c318425f801e 0x4c26c8a1f00da 0x1ccc0c5800f0012) (w 0xcd451a425f84be 0x4c4b4811e85af 0x5a1d3c00f0012 0x2431884570eea)))))) (q (q (q (q (q (w 0x1a84313800f0026 0xb414744c78aa2 0x63c26387170312 0x18a20c4c00f0316) (w 0xa3415b829d108a 0x1b640c5818f051e 0x3c0048717023e 0x22440c444c78026)) (q (w 0x15a44b083e70aa2 0x154450289468d57 0x1912395c1b7118e 0x201c0a0872b0d56) (w 0x24323825f005a 0x1aae0618013001e 0x1c4c14e802d100d 0xe9c26387170d56))) (q (q (w 0xb0a263c6d9023e 0x1cd438e82bf01ba 0x1aae28184b48587 0x1cae244848b0701) (w 0x97c31481b7030d 0x1cce009800f0012 0x1b0415f84590ded 0x16a40de88f88f03)) (q (w 0x201e39a871d179a 0x5dc041809912bd 0x80412182570d12 0x2b9437b873306ea) (w 0x154435085b704c6 0x1b6408f84c70312 0xb6c009800f0012 0x33406f88070c4e)))) (q (q (q (w 0x185c1318a750f02 0x131c0c485510d42 0x1cce36c811f04be 0x1e06395889f0701) (w 0x201e0a689b3054d 0x21aa409c6e1023d 0x203c38e889513a2 0xaf434f88410d2a)) (q (w 0x1a8430b8a750572 0x1bdc228872f0aa6 0x1cd4131825f057e 0x131c36c811f1026) (w 0x8160668204908b 0x10941f388918802 0x2b0447c8109037a 0xe6c42286450e56))) (q (q (w 0x24e434b88350e3a 0x154c350861714ea 0xaf4131825f0312 0x1ccc40982b90e6a) (w 0x1b6408f83a70c8e 0x3c0048013098e 0x211428985c88313 0x2b0408487810e7e)) (q (w 0x1cbc2a98695101e 0x204c15f86f708a2 0x191c399825f098e 0x3c0048013074e) (w 0x47e0c4811f0db2 0x6260de83230985 0x1c4a12fc3ed0801 0x117421143a789ca))))) (q (q (q (q (w 0x131e22e8a6e8987 0x2d22289c3ad0689 0xf341d382531312 0x26245c143a78a0e) (w 0x24cc58c82e08db3 0x7f436c46f784a6 0x62c1d384b283fb 0x29941ba83170322)) (q (w 0x1cfc2c98b5f0252 0x11a4323845d0692 0x2400981250e76 0x18a21d3c46f001e) (w 0x135426f83190dee 0x3c0048013099e 0x1bde08f8191031a 0x2400984df03f9))) (q (q (w 0x20b442e41fd801e 0x1bdc28381fd1362 0x49439d8201074e 0x1624416873e874f) (w 0x7f637b850703fa 0x14ac1ba84fd0435 0x6440c585070a42 0x86e00483490402)) (q (w 0x2d7c39589ff072d 0x1f6432381290436 0x1cfc2b4896107ce 0x1a1c0fe8649153a) (w 0x19a431387ef101e 0xe9c24c866f0cc6 0xf3400780090026 0x18a20fec1250e76)))) (q (q (q (w 0xeec4f3421b8c1a 0x11744f842d785ae 0x21d44618712874f 0x19241d384290212) (w 0x7f4391832f05ae 0x25a432381290e7e 0x4a600780130012 0x114c09484410701)) (q (w 0x3c00980090f1a 0xc6c56f87168253 0x62c0c780c301b2 0x284419442d78266) (w 0x12f218dc7350e3a 0x2b12194c4bf14e2 0x4a4393811f05ae 0x3c00980090f1a))) (q (q (w 0xa7c60086288253 0x2441685610e7e 0xe06094800f0026 0xe9e26e8119143d) (w 0x95c0f780870d11 0x3c00480130486 0x1c4c274818d0316 0x4a40fe872304a6)) (q (w 0xe9c1c08a1e8def 0x4a40fe872309ba 0x2bac39143818266 0xc6a094c12903fa) (w 0x12f425f83cb008a 0x14242998b870a5e 0x1cfc44a89a50ff6 0xe0432481fd0252)))))))) (q (q (q (q (q (q (q (w 0x1a1c30e880f0ce2 0x4c37b82e10c46 0x11608f800f0012 0x25342678b1710b9) (w 0x8040c8818d09ae 0x1cba094c0450e5e 0xb0a0c6c0450892 0x6cc0dc85cd10fe)) (q (w 0x4a4324890f027a 0x1ac129867f05ae 0x1c9c2ad84e50c52 0x1664569862f031a) (w 0x3c00480450e5e 0x1cbc3bd811f0026 0x11443974191808a 0x255416c41b9808a))) (q (q (w 0x6e4083828f056e 0xa7c31481b704a6 0x1924543818d0322 0x4c08f81330252) (w 0x62c0078009031e 0x41a022c0450e5e 0x62c0c7828f031a 0x24009811f0266)) (q (w 0x3c022878d005a 0x41e0dc80090026 0x47c0838af30cfd 0x4c00480450f1a) (w 0x13543244009801e 0x207c54e400f835e 0x2424289f68027 0x41e2618a90808b)))) (q (q (q (w 0xad42c9856304e5 0x1a1c29585070b1a 0x152c27e890d0cd2 0x41c3518a370b26) (w 0x15a417982f105ea 0xdec0228b89079a 0xadc004837f06ee 0xb84129862905ba)) (q (w 0x4a6274882c820f 0x210421189fd06c1 0x4a43c685570d3e 0xbbc0838169010e) (w 0x2f7434482f305e2 0x2e2417082530c52 0xdfc1bb837b008a 0x21c1b140458012))) (q (q (w 0x98433b8426820f 0xbcc17882f50a96 0x18743f985690012 0x154c3c64045808a) (w 0x2a74283800e8253 0xbc417a88551296 0xb8430e880f0012 0x62e22e89f6801f)) (q (w 0x19140048253001e 0x16c2ed418d808a 0x4ec4f189b9052a 0x62a0c7c5a50c22) (w 0x137c266418b8012 0x162454e85070c92 0x64600482f105ea 0x6e62138109031d))))) (q (q (q (q (w 0x6e40b484e9020d 0x92c34481910d5a 0x62c0078257049e 0xb9430c818d0c52) (w 0xdec17882ef06fe 0x191400482f306ee 0x41e094800f808a 0x142454e8a0716d5)) (q (w 0x93c089803e8253 0x1a84313818b85c2 0x1e341728619020e 0x269c322400f801e) (w 0x2fac3144107808a 0x276c30e82e104a6 0x42424781070d46 0x191417982f1084e))) (q (q (w 0xddc0078b51008a 0x1174004837f06f6 0x16a2007c00913ee 0x148a022c0c901ae) (w 0x41e26884cd047a 0x63632185f50651 0x184c30b867509f1 0x6e626b81068323)) (q (w 0x29420fec4d714a1 0x11244bd420189ba 0xdfc1bb837b001e 0x138c45b42c38012) (w 0x73413a82ef05ea 0x1b3c3c642d78012 0x2e240078a1305ae 0xdfc1bb837b0586)))) (q (q (q (w 0xdec1bf81690012 0xf92161c00906ee 0x139c1af8363010e 0xdfc0b482f105de) (w 0x18a4004837706f6 0x140408242d78586 0xbbc20782d70896 0x9d40b482f305e2)) (q (w 0xddc1bd82c30c52 0x3c4bd800906fe 0x241bd837706fe 0x164c26e858e820b) (w 0xefc322835f0ad2 0x125424d845d08ce 0x2e243fc85d50cde 0x266c22480c30cc2))) (q (q (w 0x25a44bd86a3081e 0x284c17982f105de 0xdec1bf8169001e 0x41433f800906ee) (w 0x5a614f8b02820b 0x15a42c9845d0b1d 0x2e2441486450caa 0x192414f811b150e)) (q (w 0x18c44cd866102d2 0xbbc17982750536 0xdec0078a13020a 0xa6e004837f06ee) (w 0xbd410d81fd0c91 0x266c330829b05e2 0x284c08282ef05e6 0xdfc1bb837b001e)))))) (q (q (q (q (q (w 0xddc007897b0012 0x7f6004837f06f6 0xdec00780cb1425 0x86e004837f06ee) (w 0x2e2214dcb9b0231 0x46c32a42c38892 0x163c330845d05af 0x19142b48593168e)) (q (w 0x7f414d86491052 0xddc1bd800f1426 0xb0c082800906fe 0x241bb837b06fe) (w 0x284a161c21b0c62 0x18a400b800f0fce 0x7f4161837b0cfe 0x18c4225837f06ee))) (q (q (w 0x192200bc0090436 0xbd432288290372 0x2e240078a1305e2 0xdfc1bb837b002e) (w 0x163a082c1050012 0x164c45b84d7091a 0xb0c00b81050ad2 0x3c17782f503fa)) (q (w 0x5e004837f06f6 0x284c00b89690f19 0xdfc1bd8377001e 0x120c58d40178012) (w 0x6e623f8b1a820b 0x66a0fec0fb081d 0x99413c827b01be 0x3e4323421b8572)))) (q (q (q (w 0x37444c42c381d2 0xb6641a887f15ca 0x24da172c9830521 0xa8439687e5095a) (w 0xc6e256856085eb 0x1db43d7886505e9 0xdde326883085eb 0x1eea1bfc1a50ed9)) (q (w 0x103c1f383ef0a86 0x2a1c18d87c50de6 0xa0e3eb8283050e 0x13aa0edc5ef03b5) (w 0x16a441e428780d6 0x2e44e989e30006 0x2d5c0eb861d0b96 0x44c3c787d308d2))) (q (q (w 0x129c45d855a8007 0x1eec1f7840f095a 0xbd437987af0006 0x1db414282810eae) (w 0x2e61298b828007 0x1f5c30689810ac1 0x75c4c387cc83af 0x19620ebc7570fae)) (q (w 0x19140618b2108ba 0xfbc0d582e51302 0x75c43887bb0ac2 0xa0c00187570de6) (w 0x1f5c3b682f506fe 0x1ac0ed40038f5e 0xfbc3dd811b04a6 0xa144c081931306))))) (q (q (q (q (w 0x1bcc0c18757150e 0xbd41bf80030f8a 0xe3d787d70eda 0x21fc30f88af0ead) (w 0x34415f819304fe 0x75e22b86f30e1e 0x2aa141c30911d5 0x22aa055c0b30766)) (q (w 0x94c0ea42838506 0x94c48581d4850b 0x1b620eac757036e 0xc243d082e584a6) (w 0x1f345528aa70a0e 0x64c0d6822303aa 0x13020eac75704ea 0x1c3a17ac1b7063e))) (q (q (w 0x1fcc30e84570eea 0x103c1f787bb0d4a 0x98c0ea80fb006e 0xc6e22487c483ab) (w 0x2cb43eb81d703aa 0x1c8409d41d58fae 0x9fa0ebc05b037a 0x64c1bfc2bf1046)) (q (w 0x115c38786f301a2 0xe3d7800303aa 0x4ba0eac0d106fd 0x205c1b080bd008e) (w 0x10ec50789cd16e6 0xa1bfc73f088e 0x281c09b43818aa6 0x217c46c43a788e6)))) (q (q (q (w 0x1ebc15780c30326 0x191419b83a68767 0x1f145ce876d01e2 0x21041d9813306fe) (w 0x1a8434f85d50b6e 0x30c18481930702 0xce3d782af0066 0xcc3d0868b0005)) (q (w 0xdfe06181a50eae 0x1bcc1bf88770ed9 0xdfe06180030326 0x217c43f86970701) (w 0x64c061837f10ca 0xe9e22487ae86ff 0xece34f89150f0d 0x118c170822b10d5))) (q (q (w 0x1f3438782bb0582 0x1b4c533817705ba 0xe7c1e783c708ba 0x19c4420849b092a) (w 0x1a5434f86270c2e 0x1cfc0a583810d42 0xdc4e4878f0fa6 0xdfc3d083ef081e)) (q (w 0xe9c3e287af0066 0xbdc1d98380806f 0xdfc3d083ef081e 0xe9c3e287af0066) (w 0x20da01bc03700ae 0x299c2138431076a 0xeec21143a787de 0x31c3b643b3899a))))))) (q (q (q (q (q (q (w 0x1d5c32181a5123a 0x1ac02d83c708c6 0x4ec4f1849b092a 0x1a8434f85d51082) (w 0x1e3c3e983810fbe 0x42400180330f42 0x1d5a1dac0370de6 0x1db44fa81a500d6)) (q (w 0x64c225870f03aa 0xed41e089fa83ab 0x1e8408481d50f8a 0x1bcc3d780030066) (w 0xeec2144037806e 0x281424941d5876e 0x245442083cd06a6 0xbdc3d083810d3e))) (q (q (w 0xfbc20780370066 0x1ebc18d87af06fe 0xde02d89668067 0xc6e02d80430275) (w 0x27d21bfcaff14a1 0x29721c0c05b022e 0xb243d743b587e6 0xe00180330f76)) (q (w 0x7f2019c4a51419 0x115c38741fd8616 0x7fc332430b857e 0x129447241ff8cde) (w 0x98c0688908878f 0x11fe131890888e7 0xf92246c12b084d 0x11bc26243e5875e)))) (q (q (q (w 0x283c197800a891f 0x13c06089748927 0x41c0ea83b30762 0xcd455284a5129a) (w 0x129e05e82ae8183 0xeca256c577154d 0x10c41d38b6f0842 0xfbc2ad84ad061e)) (q (w 0xc3e38884a50e2e 0x10a21d3c44912c5 0x120c19e84a10a26 0x1afc0348a5e8843) (w 0x1d743b2842102fa 0x1a4489442184a6 0x50c4d186bf0532 0xe9c4b984210212))) (q (q (w 0x138c3ae8253150e 0x1d945a38741036e 0x1a62cc855b1626 0x19fa04fc241013d) (w 0x19fa120c12d0256 0x15141f9837f00a2 0xdfc455864e80a3 0x2a9426b84a500a2)) (q (w 0x2e6c03487630482 0x22a2120c8b900a3 0xedc5b783430622 0xfbc1f8837f0116) (w 0x15840a282410a8a 0x145cd80690ec6 0x156a028c4d700a2 0x13f41d2414589d2))))) (q (q (q (q (w 0x17ac1e6885105c2 0xa9403484570ec6 0x138c3a0875d04a6 0x157c2ad84d709ca) (w 0x11745a742418b26 0x138c2c7875d04a6 0xdd41c88aa7096e 0x164c28885a28623)) (q (w 0x156c26b852086ff 0x1244188845b06fa 0x15c0028a728623 0xbdc1c88789062e) (w 0x256c25b86dd094a 0xc443a084e5165a 0x164c2b482d5043a 0xdfc15b8aeb0ebe))) (q (q (w 0x90451b815b172a 0xe445538aee843b 0x2c145ec848916de 0x258c2c98b95043a) (w 0x8760ad8a370482 0x2dbc245851d16bd 0x1bec22c82cb088a 0x258c38b8a37043a)) (q (w 0x2a34334421d8482 0x2d7c28383cd0936 0x1d7427e85031452 0xc46120896315d6) (w 0x2d7c159823f0415 0xb5457742b3960a 0xe4455384590b26 0x87411082b31452)))) (q (q (q (w 0x9044b18717146e 0x28a422c8b950622 0x28dc10e82210566 0x9044b187170622) (w 0x2c5c27282a4843b 0x8743b18069150e 0x278c5ee85ba843b 0x1b7408989b90276)) (q (w 0x1d743ac87410752 0x1b740de89508443 0x185c2ea882b0442 0x215435982530c4e) (w 0x3043b28737153a 0x1c5c2a684e31532 0x11bc3ae83fd12c6 0x632060c21d0eda))) (q (q (w 0x1d8a0c6c9d10742 0x3063ae80c110de 0x1a43b187370eb5 0xa943a0821d0eda) (w 0x1a45df87628443 0x906129821d0eda 0x1d84501814100a1 0x1d7415282210482)) (q (w 0x1463a080c10ebe 0x6dc358819115c1 0x8860db839c8323 0x1463ae80511531) (w 0xc24220849306c5 0x18745ee86bf010e 0x1b74089846f13b6 0x114c0c183a90ec6)))))) (q (q (q (q (q (w 0x1d7c10e876d0e2e 0x1d74060805109d2 0x2f441a386dc8483 0x14427481828567) (w 0x2f4c36e42d58eba 0xc460e6854d1056 0xb543b187370565 0x13a412087610536)) (q (w 0x1d74060875f00a2 0x1d92028c21d0eda 0x8743b68829130e 0x20a43b640c180a2) (w 0x2e02120c051043a 0x1d94552850704a6 0x119c02887410482 0x1d92120c21d0eda))) (q (q (w 0x304120829b0622 0x1db2060c21d0eda 0x1441e6821d091e 0xa6e284848e8483) (w 0x1db402882b3879a 0x24c425542d5843a 0xbdc4e74311879e 0x19a441a8687159e)) (q (w 0xb543b2890d0cca 0xdfe37d8051079a 0x134c40e804f025d 0x241c195833b15fa) (w 0x2254449439d87de 0x18ec313880f0cd2 0xc641a9863f0c6a 0x143c1ce82f714aa)))) (q (q (q (w 0x1d7c1f782410a0e 0x1d9c3ac813306fe 0x1d9410e876d09be 0xf34060876105aa) (w 0x2e6c36e86fb00a2 0x7e21a9c2d50eca 0xb74156824f0496 0x7e6313861705c2)) (q (w 0x35c533830f0ebd 0x1844f1813d0212 0xc6c12585e90032 0x17540fc82e11372) (w 0x1d6438b86270c2e 0x1b740e680510ece 0x1d841a9815b1736 0xb543b284df0182))) (q (q (w 0x30433788f08183 0x1441e6821d0eda 0x2e639b80b88183 0x24ea0fccad50481) (w 0x1a02120c6170ce6 0x8743b680b910ce 0x1d9402880c10e82 0x16645a1405183f2)) (q (w 0x146028876300d2 0x1a649283d31485 0x243205cc2691231 0x90435640c18cbe) (w 0x126a0fcc5850d66 0x29fc1a2421d8c6e 0xef404f424194fa 0x18402d891c813f))))) (q (q (q (q (w 0x1d8c1df89fa85ab 0xc3c1ec834a861f 0xc6c4b9830e8637 0xeb43fe87ec861f) (w 0x1443b5431b8762 0x203c2f2430f861e 0xd4e284834b8ce2 0x1cda1bfc0250c55)) (q (w 0xd7a1cec50711ae 0xe9622983090926 0x14e41ff837f0801 0x5a0c6c9d1031a) (w 0x13c05f86bb1672 0x2dbc1fa842b0a96 0x1364268851711e6 0x28bc19a88d7094a))) (q (q (w 0x2fe2b480510ed6 0x1d8c4fd8527111d 0x141c1ce876d08fa 0xdfe028876b145e) (w 0xcaa1cec4930851 0x1dac51783ef138e 0x26bc0c6432b80a2 0x1d9c3ac89fb078a)) (q (w 0x1d7c1bf83490822 0x1a543388697106a 0xcac2a8869f1082 0x1dac51780bf0eca) (w 0xc6425e418d80a2 0xf9c29c8423074f 0x1d144de810e8753 0xea447f84510802)))) (q (q (q (w 0x13ec2ca848514c6 0xdfc0c6876308fa 0x1a5c41a875f145e 0xcac2a886950ce2) (w 0x1443b580bf0eca 0x136411e84d0817f 0x147c2918335094a 0xcd41a98764831b)) (q (w 0x162422e87e30632 0x1db42a78695101e 0x1dac517837f017e 0x20042c240bf80a2) (w 0xdfe24289528657 0xffa03fc07f152d 0x136c5cb43a985f2 0xc3c25043cf894a))) (q (q (w 0xf9e1a08426861f 0x109418c845d11a1 0x281454e4421884e 0x1d72255c80f06a6) (w 0x84417044ad824a 0x130e01f84c18dc2 0x13562ab86a10c4e 0x29ea275c56f0b1d)) (q (w 0x231447744f98782 0x20d433785b701ba 0x14cc4bc45018cca 0x256a288c50903f2) (w 0xca289c4a509b6 0x7840f284d106ba 0x4ba0f2c4a509c6 0x1214211815707ee))))))))) (q (q (q (q (q (q (q (q (w 0x35400f8876825f 0x6bc4c8435d8b6a 0x4e228ec1d90a5a 0xb4c177451f912e) (w 0x6ac00b42d38966 0xfd421a42d385a6 0x2c18986aa85df 0x32c37344358356)) (q (w 0x32c3a545218dca 0x6a44c745278e92 0x150e41b84ae8353 0x3ae07580fb06f5) (w 0x3ee21d84470cf5 0xf1a2a5c53713e5 0x9bc00b43c789ae 0x15be14881ab0516))) (q (q (w 0x1c422c6c48312e5 0x139c232458f89b6 0x6e61fa81b888cb 0xc6a246c3f70919) (w 0xcec1d9431b8916 0xd1e23283468767 0x75a232c1330a3d 0xb9c35b41d7822e)) (q (w 0x168e00580168a3f 0x4f409d81171235 0xc3425942d585aa 0x4b433645b589b2) (w 0x136441f45db8256 0x153443645e5894a 0x17a62cc875d0542 0x16122f7c4851635)))) (q (q (q (w 0xb243d345f596fa 0x42452946118196 0x18ae16487488c33 0x1282317c72d00a1) (w 0x165c56946318636 0x18de1c684a08c6b 0xeae1d584130cb5 0x94c28884fd1291)) (q (w 0x124a209c509036e 0x119c0c84511889e 0xe4455341918236 0x24745cc84948c7f) (w 0xfac1f686068c8b 0x2772324c4070802 0xfdc4bb464f825a 0x269444946558256))) (q (q (w 0x189c4078841112a 0x155c35086950d3e 0x135608984d48cb7 0x135232dc0010cb5) (w 0xccc1b2465f8002 0x14340d984be8cdb 0x14360db81f88367 0xa520a3c11b028d)) (q (w 0xe563f987ef072a 0x64c4a686090065 0x17b40ec8bc9035e 0x22f40ecc06b119a) (w 0x19ce58e866e8c13 0x19d619b80851781 0xdb416246778852 0xbd617a853b0a7a))))) (q (q (q (q (w 0x1a121b6c4e31105 0x2a942838b4903b2 0x190a0ecc253079a 0xb56085837305aa) (w 0xb521e0c3c10931 0x19fe4d7883309f2 0x12b21d4c5350751 0x1443b58763017e)) (q (w 0x12b60d785e4817f 0x6dc4f58a250531 0x28ba342c6a10c2e 0x2fc028876b08fa) (w 0x1a2e08b8b3a8d13 0x1a960288a2f0ed5 0xfa275c37d09d5 0x1d643b386e10582))) (q (q (w 0xc3a355c0510ed6 0x1bec35586dd06d6 0x1443b58595090a 0x11443b680bf0d4a) (w 0xedc4b9430f817e 0x10a405f876d0d12 0x1a94242830f0212 0x10a2187c0bf0eda)) (q (w 0x28bc05f81090b1a 0x262a1b5c0510ed6 0x141c39b8299035e 0x185c05f8b6b0b1a) (w 0x155434a880f0d42 0x1443b5830f145e 0xcec4b9436b86d6 0x1443b580bf145e)))) (q (q (q (w 0xd2c34a40bf86d6 0x1d941b583190aae 0x1dac05f830f0e6e 0x1134509405180a2) (w 0x152c0fc40bf887a 0x9a4158430f836e 0x11a414342698ace 0x53404182a68563)) (q (w 0x122c4df414d8296 0xdae09683e68697 0x13aa05cc26b0171 0x1aa43d143e78912) (w 0x16361ae888c8a97 0x6ec118c9e10461 0x227a28ac22d0a2a 0x193c00b46898912))) (q (q (w 0x1aae5458abd0d4b 0x241a358c39f0935 0x1b43d746b7958e 0x1b438046bb8f76) (w 0x1b457346bf8e06 0x1b43d346dd9426 0xac1bd46f78f66 0x184630887b28df7)) (q (w 0xbba388c9270f61 0x7ec591471784e6 0x2aa43c3471d8a46 0x12940458507079a) (w 0xae43f4408b89ae 0xfe61fc8ac28e43 0x22e31d86870115 0x1ec2189c3130015)))))) (q (q (q (q (q (w 0x1ec208cc1190b32 0x3fc00747238196 0x3fe14f80ed05a2 0x28da395ca2d0419) (w 0x131c1ac472d89fa 0x1ac2108109050e 0x4541584287879a 0x8f40248a6a8563)) (q (w 0x126252894d0402 0x1c5a100c0cb0f75 0x140c49589cd000e 0x7ec101851b1646) (w 0xdd44c64421894a 0x129442e852314a2 0xff426b83c70842 0x108613a81cd0402))) (q (q (w 0x1d5c5cd86410de5 0x210433f44218842 0x10843948050898f 0x1e840ec87c48e2f) (w 0x7661c387170de6 0x14410083cf01fd 0x3fe0ec87570842 0x1ac09e808b0ba1)) (q (w 0x108402886f50eae 0x1f1407f868f0f42 0x22e38b86f3070e 0x17940f281c314d5) (w 0xcd41e38a991696 0x22e100808b09ba 0x3fe13780f1051d 0x76608d82b70885)))) (q (q (q (w 0xc25284d71285 0x2fb2045cb130116 0xd921e3c3cd0b8e 0xe2e1b184d30716) (w 0x20b4045869b16ed 0xa7c26f80510dca 0x60c37444218546 0x261c26f82a30842)) (q (w 0xff45cd85208843 0x235440444438842 0x109c22e81090b12 0xf3424744d38846) (w 0xbbc15a8b048a43 0x140c31f42b58912 0x11c449a82b516a2 0x144c252844309be))) (q (q (w 0x15b41388ac2856b 0x9f4091847684e3 0x185c2db880904f2 0x289a238c2630002) (w 0x141c23886530d66 0x74c10584cf044e 0x280405a83f704e2 0x22d4553819305ee)) (q (w 0x1bd402884df0a06 0xf3c25286ed0842 0xad404585130886 0x11bc3744477823e) (w 0x2d44359843d0b12 0x89c28d850708e2 0x9c40e9820b099e 0x69c33080b507ee))))) (q (q (q (q (w 0x14421084df0326 0x110c1e784a50dda 0x47c15a808b0a26 0x9c40e985e488e3) (w 0x144c00383f7062e 0x82c27a84ce800f 0x2a9437441d383a6 0x14d42c284510a0e)) (q (w 0xb6435983ff0daa 0x23e43078617106a 0x74c101808f035e 0xbdc0038661005e) (w 0x22c23b84710066 0x12941e78513056a 0x47c22183fd09be 0x1e37a80510842))) (q (q (w 0x23e408481af148d 0x2e6c00341d39012 0xad60968016800f 0x12216cc7230f49) (w 0x135c25288f510ba 0xa5405c82988843 0xe1c37440b98002 0x73e13181ce8887)) (q (w 0x11c63f2880b00a1 0x129425884fd0a39 0x81413e819303a2 0x10c49c84570f4a) (w 0x202447c85b90e0a 0x98c15f82b9057a 0x1efc00087e500a2 0x1a1c2db85f30c2e)))) (q (q (q (w 0x135c35982530d5e 0x218c23841d18e9a 0x94c431447189ae 0x98457b44778e9a) (w 0x176c404829500a2 0x2c53344df8212 0x2c8c22e8503113e 0xcec28381fb0b12)) (q (w 0x12944a684cf011e 0x1f9402888f9035e 0x1ec423b84df09ae 0x22c15b81d108e2) (w 0x2a9a0e8c74d04a6 0x299c1898b890a06 0x74c26f833b113e 0x1f942ad80511096))) (q (q (w 0x16220fdc4d7094a 0x1712238c1af1322 0x23e223bc4d70fca 0x7ec028845d08e2) (w 0x135c23b87b10fca 0x203c3f9808b094a 0x74412982db0c3a 0x47c0038b270e9a)) (q (w 0x98c491411f8886 0x25ea0fdc2bf03a3 0x2c0088015001e 0x299a007c44d0892) (w 0xe1c08f42b5856a 0xe1e35b8050823f 0xad615a812b14cd 0x26a2221c10915f9))))))) (q (q (q (q (q (q (w 0x1d6c36d44719332 0x2a9428380070116 0x22a23bcb27023e 0x141c08f8b270eb6) (w 0x137c290874689bf 0x47c593808b000e 0x137e08f8aa50a0e 0x135c25287e50e39)) (q (w 0x23cc302897a89eb 0x2a945a58049076e 0x137408f8007094a 0x13d226fcb2709be) (w 0x137c1be8b270aee 0x2c4c003811f154a 0x115c381400788ee 0x11de0b48b4a823f))) (q (q (w 0x5c2b5826f07f1 0x23cc0e3851b12f6 0x1294552870b0842 0xb6426e882d02d2) (w 0x71e583859908ee 0x12626e804911cd 0xb662838bb7099d 0x1421fcc68314ad)) (q (w 0x2d4c20541c7838e 0xb4a205c3db07aa 0x241f9854509ba 0xce44cc83628843) (w 0x137e00587fe88ef 0x151420484770841 0x24525442189ba 0x108419c8309081e)))) (q (q (q (w 0x1242c98b068843 0x1440e3842102d2 0x11c027838a8093 0x71e00885a2809f) (w 0x12c420482811585 0x12942ba8577154e 0x1444c38b1309ae 0x2acc21f81c68503)) (q (w 0x540e3438b889e 0x274c4e88b8a838f 0x210423589b901ca 0x189442a87f30b4a) (w 0xb84283861d0c42 0x1e5c1298aa5104e 0x43cd87470f26 0x94c30440e5800e))) (q (q (w 0x156c2cc80e5000e 0x1440b480490502 0x102626b882d0116 0xf345528507091d) (w 0x22c07284090e9a 0x135c2ad8599105a 0x1440b480490502 0x396089813a8093)) (q (w 0x14f429a87310529 0x145c24588d282d3 0x4600884de8503 0x11ca204ca330929) (w 0x2f6c2d64421857e 0xedc28d894d03ba 0x2b0a0eec04904ea 0x150a227c3f10ad6))))) (q (q (q (q (w 0x9ce139844f12de 0x71a138c3f304e1 0x6fa1f9c44508b2 0x174c09c444f8572) (w 0xae448444738c2a 0x110422981c6891f 0x137e58a86b289bb 0x135c27ac3b309b9)) (q (w 0x2c4c08c83ef094a 0x12413a80070266 0x11045768a128233 0xc2447981e503ba) (w 0x12413a80410d4e 0x135c25280070266 0x9ca0f2c513130e 0x148c1a18203001a))) (q (q (w 0x191a006c4a5020e 0x23c10581c504e2 0x9d4020800d0a36 0x2400381330092) (w 0x163c28984d7094a 0xfbc27a400d83ca 0x261c55282a5001a 0x2c4c2c984a509ae)) (q (w 0x9d400381330232 0x14843c9400d8092 0x9d402087a3031a 0x22c00381330092) (w 0x1e945528507105a 0x22e00684d70306 0x174c05780670275 0x185400b803106ca)))) (q (q (q (w 0x42401981e103be 0x7744a681d307ee 0x7541dd83b1077a 0xf3c045833b0766) (w 0x1e941528aa50a26 0x129426b89870306 0x9d4020800d0f46 0x3600381330092)) (q (w 0x6bc0df8227011d 0x190400640318972 0x71a003c0070092 0xe8c20c400d87b6) (w 0x27bc3ee88c08067 0x12614f80508083 0x98c09a87f513b1 0x71c5a9866c80cf))) (q (q (w 0x57442384c48117 0x6dc14240af8a12 0x2d040028282820f 0x1c207807f0fca) (w 0x1648f830909c6 0x466359867912f9 0x4ee003848109d5 0x6ec4438a2b12c9)) (q (w 0x74e26f85c882bb 0xedc46941dd8a12 0x22aa0efc48b0fda 0x1df402840f781ee) (w 0x79619785e683c3 0x3ba101c46f0f6d 0x1b431540ef8202 0x2e4c40e86288203)))))) (q (q (q (q (q (w 0x2e42138c3ef1616 0x2aac1818271008e 0x9c61f789c70cf6 0x112437c865b0e99) (w 0x9ce3ab875108ae 0x9c61398a7d04e1 0x1a5430b880f0655 0xcbc13842738d42)) (q (w 0x3d607a805084e3 0x9061be84890481 0x142137c26f00a1 0xa84028419f833e) (w 0xa1614480508507 0x142144c28d00a1 0x3f4028428b8516 0xa36147805081fb))) (q (q (w 0x142147c29100a1 0x3c402840e981d2 0x3e607c805081e3 0x142081c10300a1) (w 0x68c0284291853a 0x9b613680508347 0x14214ec2c700a1 0x6ac02841a5834a)) (q (w 0xa7e13a82a48357 0x6b2150c275054d 0xb4402841ad84ea 0xa9e1678050854b) (w 0x142163c7e500a1 0x268402842cf9336 0x87e10f805085a3 0x142181c8e100a1)))) (q (q (q (w 0x2674028432b913a 0xe8e4cf80508687 0x1421d9c9e900a1 0x2b7402843bb955a) (w 0xf6e13a88ea879f 0x142207c81900a1 0x292c02844199526 0x135e13a8bd48903)) (q (w 0x43a26fcbab00a1 0xb34028410f84ea 0x13ae4a28050859b 0x14227ac7f100a1) (w 0x286c02845038ac6 0x3b607680508a27 0x17aa28dc70b00a1 0x2284028451d84ea))) (q (q (w 0x148e13a88b08a43 0x201a1c4c38900a1 0xed4028454384ea 0x158e4388050876b) (w 0x142169c2d300a1 0x15bc0284435886a 0x6a60d480508ad7 0x1422b6ca4100a1)) (q (w 0xb0c028456f8d56 0x53613a814c8587 0x14207fc0ff00a1 0x14f42b9405187f6) (w 0x86010801f0806 0x9d63d680070f4d 0x21da1fdc4a50b69 0xe2201c0df0332))))) (q (q (q (q (w 0x34c3ef403981e6 0x174431d87868aeb 0x14e425f458f827a 0x11cc14b45a38802) (w 0x6ec125885a88e7 0x28b44e089d08b5b 0x2f3415c85a9015e 0x2de40868117082e)) (q (w 0x2be3fb882701b2 0x9ca20bcad30f29 0x1c0a2dac5550226 0x17163d8842108a2) (w 0x35403082fb0b1d 0x26e45058a7710d6 0x11ac13187f3101e 0x14241e684c508c2))) (q (q (w 0xbec331890c85f7 0x14242d686d9049e 0x32c3d942fb84c6 0x1474181446184ea) (w 0x22c1b084a910a2 0x10f4242812f16ce 0xdfc1db83d506ea 0x8fc004859508a2)) (q (w 0x32045c4fb08fa 0x44c52d400d87aa 0x45452d412f84a6 0x14763d184a984a6) (w 0xa76136829d0519 0x13641af833905a5 0x22aa19cc3b5094a 0x12c24082d30a8a)))) (q (q (q (w 0xb4e1da835f06ce 0x16421afc26d0415 0x145c270898b0392 0x15142a084290662) (w 0x1e7a0e4c3350846 0x172a1dac7b9055e 0x280c09a87cb1752 0x1cec1bd8725008e)) (q (w 0x3c2240c0570226 0x15c015848100ce 0x124c1d783610226 0x30c20684530d46) (w 0x10c43dc879f0e76 0x271a1dac3b500cf 0x129c40b440d87de 0x56223843b002a))) (q (q (w 0x22ac1b08b670df5 0x124c24183ef0612 0x10ec00481c7001a 0x124a00ac015088e) (w 0xb12240c43d089a 0xb1633882930a76 0xa22253c18d11ad 0x145e4f684290286)) (q (w 0x18c220cc17d0831 0x20d4482458f890a 0x48c14b45c790fe 0xaf40df41b5836a) (w 0x176e2db8479171a 0x12da08fc2bf023d 0x1da22f3c4e7034a 0xee457241318262)))))))) (q (q (q (q (q (q (q (w 0x1c3d981b704c6 0xde21dcc7a30e06 0x7e41bcc5371652 0x6dc54487bb0a12) (w 0xee20fcc0070f66 0xa0c3a5844908a2 0x14320fcc74b03f2 0x7e43dc43b98a12)) (q (w 0x1ee20fcc7b917d6 0x8843d9450d965a 0x14343a587b9000e 0x17ae0fc87b108de) (w 0x2c44083819d136d 0x1fcc2f686870bc6 0x187431086230b52 0xb84031805d023a))) (q (q (w 0x94c0db8a1511c6 0x1c3d98777079a 0x1d2c0fc87b10f72 0x1eec2c984170a1a) (w 0x1e8a02ec7b90bd6 0x424471419d96ba 0xa9407a828a83f3 0x17ae2848a388a1b)) (q (w 0x53a0c3c22f030d 0xa54363810900de 0x984137864713be 0xa3c145874b0356) (w 0x154c3508617079e 0x944447406f80ba 0x1cc14282610526 0x154c3508617034a)))) (q (q (q (w 0x1be03782c300ba 0x1bc3a587d500b9 0x80c2a9406f856e 0x946137828a8407) (w 0x1be03786e100b9 0xccc17882a10261 0xc241b0836709c6 0xfbc48f807f1116)) (q (w 0x15f414641318012 0xbc409881ab0712 0x15142a4833301d6 0x247c004807f06c2) (w 0x114c00840eb8612 0x3ae48f80eb07e2 0x99a005c3ad0015 0x6540cc853b0366))) (q (q (w 0x1de2098c27f04f6 0xeb40084195848e 0x139c41d8363071e 0x1fc1f885450612) (w 0x666075891f0012 0xd8c1ed88f30015 0x95437e400b8a8a 0xb243a587030d8e)) (q (w 0x18743f98b108367 0x1f2c36887db0996 0x115c1f781b30eaa 0x138c26c84dd07ae) (w 0x3ac03f83090016 0x66448f83f10012 0x1740db8a9a8017 0x1d5436882550f96))))) (q (q (q (q (w 0x1f1412986988367 0xefc4fd874d0f7a 0x99e284830e848f 0x18840c981b70b05) (w 0x1b1c58784b504a6 0xb2430885770e96 0x13640d982470b16 0xf5c1d683af06c6)) (q (w 0xe3400280110762 0x102c0cc800b01fa 0xfc41f7807f01d6 0xc2400485410a8a) (w 0x47c0984005923e 0x275416486110e96 0x19c435085b7077e 0x154434e86870d2a))) (q (q (w 0xd8419984dc8017 0x2e01d800b0023 0x10ec2238b530e71 0x247c00b80750612) (w 0x186a075c00503fa 0x4c626e811f87ae 0x1d406180010015 0x66626c8b308017)) (q (w 0x2c0d9c1e509b9 0x79627383468017 0x66445582cf0016 0x247c00b81b300ea) (w 0x2e184800503fa 0x247c00b81b303c9 0x796184800503fa 0x232123c3ad09b9)))) (q (q (q (w 0x17643438195057e 0x11a424b866f0cd2 0xe6c1eb86d10f9e 0x1f2c386875509ba) (w 0x91c1b184e30f86 0x30c1678001077e 0x17403a81991156 0x5c07581b30016)) (q (w 0x1407b81fd123e 0x1d400881e50612 0x7f4184891f002e 0x11243884005800a) (w 0x462338b568017 0x213203ac071023d 0x1b42046c7ef101e 0x132438a40eb8866))) (q (q (w 0x174c31282bf115e 0x1c3402b80d1027a 0x3de00286f108ae 0x95c39281d901fd) (w 0x1d5438a8081034a 0x47e02b80050de2 0x65631288411181 0xf4c0af80a71181)) (q (w 0x94c0ca84c90082 0x57e4e88644814f 0x6560e682a90ac5 0x210443c805902bd) (w 0x22bc31086250b4a 0x1e3405a8195056e 0x29c368807b00e2 0x15c3e7878b023e)))))) (q (q (q (q (q (w 0x1437884570e1a 0xcbc377405981ee 0x1ee41a480670852 0xabc00286f1017a) (w 0x2d9a038c0590f72 0xac0388017076a 0xd2402c87b9055e 0x1f0a015c0050de2)) (q (w 0xae01580598892 0xabc20780f1002d 0x1f2c254875480e3 0x1ee4169833909ce) (w 0x2421d8015001a 0x3600286f10612 0x2ae424d83cb05d1 0x189422f87f31082))) (q (q (w 0x94c45788430c3a 0x26ac083407b836e 0xa3c145819304c2 0x180c02f807b056e) (w 0x46c12985ff036e 0x136419884dc80f7 0x29643e587d7094a 0x1f0c12987cf00f6)) (q (w 0x1ee00286f1001a 0x1043c681310da1 0x1ec061810301e2 0x343e1802b0612) (w 0x10a2006c0050de2 0x1f2c03381b703f2 0xabc03883370332 0xd24129800d0f72)))) (q (q (q (w 0xac00286f10612 0x342908754801b 0x215c3c6400d8056 0x1bbc14680ff0206) (w 0x179c45285470afa 0xac18484e7034a 0x3400282a88083 0x26d409a400d8082)) (q (w 0x19412a81090a5e 0x1d5436884290a12 0xefc1eb83af0f96 0xd8c1b084d909ce) (w 0x1bbc206832f0fae 0x1bc418482af0186 0x1972015c02b000a 0x1ee422b870d01a2))) (q (q (w 0x1bc400680590056 0x14240464041800a 0x454020406788ce 0x14378802b0f72) (w 0xc94193809c8057 0x5a4359841f0bba 0x49c284859d100a 0x1d1c2fd85c117ea)) (q (w 0xaec16082570496 0x11a416e82e1078e 0x1d54003874f0ea2 0x4043a540418592) (w 0x23623789f880f7 0x1dc204ec1091431 0x20cc548846d08c6 0x1a8434f86271082))))) (q (q (q (q (w 0x1d1c3a187510aae 0x115c37c84490e9a 0x1d2c138862c814f 0x1be2053c0a71196) (w 0x2d607783bb1412 0x1d5400382b30e9d 0x137205ec747014e 0x1d5c2c980ef83be)) (q (w 0xfbc224874d017a 0x1d5205ec0a70eaa 0x3de05380f195d6 0x3dc3ab80b51155) (w 0xfbc05e80150e9a 0xc2403a862c816b 0x1d5c2848a6909ee 0x1d3c00a80f70e9a))) (q (q (w 0x29c3aa80b5000e 0x1d1c1e684c480eb 0x1c3a7850900ea 0xfbc05a8b1b08ba) (w 0x3ea03ac0a70eaa 0xfbc03a874d020a 0x122c26e4075816a 0x2d458d80750eae)) (q (w 0x49c19f407587de 0x1d2c1908040814f 0x106224874d00ea 0x10602084570df1) (w 0x14b203ac2b90f21 0x1d2205ac24f0432 0x23a205ec0410196 0x6e41a240f7841e)))) (q (q (q (w 0x4943aa40fb92ae 0x4060fd862e81ff 0x1be402087490b32 0x18dc2c7867a8207) (w 0x416003859707ce 0x1af423289b507a1 0x19ec21489a30212 0x1d5c28487471326)) (q (w 0x1284003874f020a 0xdf407d41058c6e 0x166408240fb800e 0xd6c020852701f6) (w 0x1043a481030db6 0x40e020852681f7 0x10c40818483001d 0x10451e87488207))) (q (q (w 0x45615f847e820b 0x1d2408281010db5 0x3ec24f86f90082 0x1b843aa40fb8206) (w 0xf4324410181f6 0x1a5c2ea8835027a 0xd6c2a987df0d42 0x1043a487510db6)) (q (w 0x113421e867b0736 0xf63a380fb0eaa 0x18a42a4814303c1 0x19540ef81d50b1e) (w 0x120c19e847d0b2a 0x141c0d781648207 0x4a45b582990e9e 0x1b43a584290212))))))) (w 0x1a5440786a10c2e 0x1043a487570aa6 0x20b 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,139649050722388),(2,14295834777),(3,2040039),(4,163),(5,117662039351392),(6,1117009819066105908),(7,15101280462),(8,1860056471602651161),(9,69827109380190),(10,123709488275657),(11,9798992004),(16,841892317138354110433968857093),(20,126033025614159698469126149),(21,136353737678968),(22,1548409),(24,42207694957195732521859120074718502918),(25,56826565841011078508630176460699648004),(26,8560307180278673342613),(27,153936527040519),(28,59243416400322270162124933),(30,8301935645464219287592),(31,4464589483685049475094),(32,14295564328),(34,14942245541958624911366),(36,136901614182452),(38,13825794191),(39,70126220915305778919956615),(40,1148554809277882420),(42,69823804943402543954854023),(44,136353737015392),(46,117658012811350),(51,15237582618668124790806),(52,3579091711206292111377),(54,8120885333),(55,963871485595402292),(56,968391031362994228),(58,169328750534676),(61,117659019452456),(63,7785431311701242953865),(69,9408875429215654715544),(70,210015244525627),(71,9371990951566763212966),(78,999917329072046103),(79,16040190086),(83,5838905373),(85,7637744768020833730696),(86,62870489056614781230874760),(87,21103644623548494239570626123737186329),(88,122060220833942),(90,202331615248429),(92,11437458731452430729220),(94,11275001896),(95,123709421109334),(96,436889298781020180),(101,712789),(112,1013398437113045020),(113,25388475337674377253666820),(114,18790686728),(116,84122639949876),(117,136349106503777),(118,101165607051316),(119,1153061706769539282),(120,1148528417173340200),(122,86321931657268),(123,1387141674136117293),(124,84122639835188),(125,9187491968585953411112),(126,117108257234996),(127,1116985073074774056),(128,8301935645464218533928),(129,5172571586936254982332186769129512),(130,9371945897424654901288),(131,162734633459748),(133,153937332346899),(135,702645110458195989),(138,3557007380),(140,237503035269190),(144,14094924830807067254822),(146,8120967241),(151,6912548889),(157,1153061709051338971),(162,140754200109225),(163,176477454934023),(166,74959304463343812181368885),(169,828750302635253896),(171,1148541614467629206),(174,463924641044750361),(176,15975150599754777567237),(180,69826371018774),(184,9187523493784418500680),(192,8264866510883817201760),(193,16712007905),(194,1040449724912705683),(195,66527902998575),(196,1612349146650976263),(197,1441218408326119449),(198,1144045711421718729),(199,1042377552306031876766913732630),(200,4685936918815998025753),(205,1315075283132653572),(206,11364158236279345422365),(207,95119098552372),(209,92919806599220),(210,11342749748),(212,124257968693300),(213,11074052148),(214,774711505958502453),(218,170427658084359),(223,262474118076930293647676858374),(227,14631420108),(228,9408879931166014693577),(229,126455716831366),(231,238048294379561),(232,46733271146525),(233,572017632325574681),(234,131406069620886),(235,463910897149222919),(237,1771072098453726347272),(238,572013784034877465),(239,1153061706769514703),(255,194069506990109),(256,139652339056725),(257,8523817057),(258,14647097636781151133702),(259,2621617),(260,202316515500080),(261,102266259734690),(262,222122824515637),(265,202317522141229),(266,32038784983798735534596100),(267,6510215209),(269,93098061391703900307161128),(270,436893145997950996),(271,1153022671556288564),(272,69825901346857),(277,1612459097813557295),(278,170427658133519),(280,1052364497245899774079332040718),(282,262463237855265752722788368388),(285,8486204891529061244949),(288,1148544363515273416),(290,21475221545),(292,21475221521),(294,1783483730447704105),(296,846777894948724788),(302,6510157865),(303,186922681139219),(307,69827109380137),(308,1878070867628875802),(310,12550823988),(311,12013690932),(313,207266465562646),(314,116556286443604),(315,15975119085003753037832),(320,1153061707843297487),(321,136901614051380),(322,846777896962129972),(323,7933045760948068229145),(324,828760198978109492),(325,846777896961998900),(326,846774597487591476),(327,846777896022474804),(328,101716168220724),(333,69825901371472),(334,842263300809064500),(335,101716101103669),(338,12684861492),(339,12684992564),(342,170428396429350),(343,118211795820692),(344,3579060207452598640665),(345,69825901371465),(346,8523395679379461972100),(354,15238406777398121275430),(355,136904768167988),(356,14295179351),(357,103915527094429),(358,55617007907890002828402740),(360,968391031027605556),(361,70125556787483128968265780),(362,5679337159514763458467753305325593),(363,3800466180030908145689),(364,11438026287822232477721),(370,60479649685545),(373,841883855432524203454439301140),(374,900789751375331395),(375,124259512541362),(377,950348591616016516),(378,3800421132488621236246),(381,314468810313172545982133870617),(383,8486204919017993052181),(384,9150287705672744869909),(385,103915527094324),(387,1044947826981871749),(389,1144031411796680757),(392,436889297707237393),(393,119860593467525),(395,954875284611965060),(397,1153061706769506511),(398,1612345298024783945),(404,886463599641378489965073776712),(405,828760197904244788),(406,12027736550504854511622),(408,9408884439714182586569),(414,999917328669024391),(417,1022420481855488052),(421,9408956492909435781240),(422,123705258901528),(424,1445702215133593620),(425,227057674805318),(427,140203236532431),(428,2951807853050911178760),(429,6198808653876867432469),(430,1261074419674193925),(431,806240002354987060),(437,1040449725516685447),(438,140204444295352),(441,15053020595190753755202),(443,53174799168551011043756972159742918662),(444,67627347927078),(445,932334193106534532),(447,1148544363917926606),(448,66525352632327),(451,64987621964039613358063668),(453,15101182109),(458,227054990180374),(459,140204444328124),(462,67103426737414140121596054),(464,13209454080476299665487),(465,1022418281489924148),(466,70125741286455661330768034),(467,1612398075388420194),(468,1531291498975961161),(469,4685968447311924764694),(473,131404324462644),(476,69827176489001),(480,1585320401457242185),(483,6510272585),(488,202317522083857),(498,1008928926104912016),(499,1153061707776221399),(505,1687709),(508,8560302679977648242821),(509,127007083233413),(513,544982287713116165),(516,69826371133534),(521,1914157393504952361),(522,8264848494286016135264),(523,1153058408166506568),(524,8301863579623105798196),(525,224857241894961),(526,1022615853111144877463259627542),(528,3557007385),(533,1148538315932745878),(534,139647641436281),(537,794641),(538,1017933376378675252),(540,9371954913972309246102),(545,118211594543127),(551,2150187976193165593699170983927814),(554,65804250032556289356926093745115840553),(560,1035945576267448422),(568,8560329705973928763527),(569,1844845557902167146504),(571,8560329705973458960519),(572,93089723346285693870686214),(573,69825901289545),(574,140203706294487),(576,1013428127148859554),(579,9445881507353288368288),(582,118210788794515),(583,32439150198804),(585,8043748802220925706402),(590,572010484829167641),(595,1144041313375207625),(596,56630687637529),(597,1860104853671370855),(598,127008023060519),(608,21475827757),(609,11806461201007570526230),(611,1062237182425375939430101565465),(617,7933045816477029875765),(618,66527567560729),(619,8264825944947502260245),(622,1745102),(623,1153061707239022644),(629,77380661294714142405591092),(634,828752501926993972),(636,193520556695625),(637,140202833797310),(639,1117015859333357621),(640,1589817401732931613),(641,140754199846964),(646,828760198508388404),(648,68010121102123462600966301),(649,127558516842548),(650,128462463042712374295805999),(651,549710364511162460422177718324),(653,1044959371853865012),(654,7896161283299176947737),(655,6247192628587318973648626002313222),(657,684603224292237336),(659,117661972627496),(671,2150175605558665681361281499701254),(673,74960817127884703157878837),(677,117661972291668),(684,436896997510029337),(693,846777894948618292),(694,1130504672546816052),(695,7933005276386017091636),(696,1017933926738911410),(697,11363577184513824161817),(698,544982286102372374),(710,119996218318405065291014167),(711,9445881507353758130336),(719,1751936540138848260),(720,83569326391320),(721,108211405136932023195451412),(722,3449113),(723,463918595072901145),(724,1823994134176776196),(725,1842008532686258180),(726,6912622639),(727,14942340130748496445506),(728,139652338819167),(729,3375152),(730,69827109437465),(731,3547445),(732,170427859460137),(733,178283314408939000453610389508),(734,170979897286676),(735,3318029),(737,3481873),(738,963823102587215897),(739,1878047777884643348),(740,210015244632161),(743,170434436153382),(745,3514649),(746,3547417),(747,3318043),(748,3547421),(749,589386673846978772531648840443060801388550),(750,3547423),(752,3252517),(754,127008023060646),(756,9187491968584946090036),(757,69825901010985),(758,3449129),(759,1148541614467727495),(760,3578997151558109806600),(762,69827176546364),(763,2629913),(764,3318087),(765,1819512527466643500),(766,1842030525603495980),(769,1771072099553237975048),(771,262470492295739760873408970758),(773,9187163165676215336984),(774,463918595274252313),(776,126458199482470),(779,3547447),(780,83016349327368),(787,3547457),(788,756685010740740136),(791,140754199715892),(794,140204444491977),(796,20892398829588),(798,794711),(800,5704687641),(801,14610298737421724516418),(804,102762605759835960454053894),(806,1002816059322052934992117514246),(807,7933005276386017091719),(808,436895898468384788),(811,436896997509898260),(812,3579091728799551922196),(815,8121040921),(821,391846156487041044),(824,3383655),(825,2891817),(826,532374972757682964120619630737),(827,549710364621833915466157047953),(829,981897982156013608),(830,4021795574921199894572),(831,871594416375427377095636434969),(834,1697979119738609705),(835,3481969),(836,140202431144086),(837,1261048029516038151),(839,9371648634557662142485),(840,8120664112),(841,47832312971293),(849,1117012568181407864),(850,64987179224154252015452292),(852,1040471),(856,193520556826703),(860,1148541614467727558),(861,1144031967324389497),(863,963886878959804444),(864,66524480446484),(871,8120967255),(875,202317320953929),(876,60479649685552),(878,8043744303019680432249),(879,69521425950599287018160262),(880,991292),(891,1035945576267456614),(904,123159664599136),(906,9150490359409638965264),(908,83573018247301),(909,123709285892124),(911,15100182556),(912,1387155418434150425),(917,792320012448562785433919438901),(918,140204444188781),(926,968389374981496855),(930,991249),(937,1612476689999912967),(952,96717976684280812919078941),(954,21475270685),(961,8264843990133075779605),(962,96717976576180674074034180),(963,1477234008990973960),(966,1116972980930379896),(974,5679337159514763458467752835358745),(981,991279),(992,20804984885),(996,900803494196871191),(1000,1657368647431487533),(1002,991273),(1007,66522131382292),(1008,66526292385817),(1013,93098061391700600899706884),(1015,3383639),(1017,3383607),(1021,210015244730471),(1025,1720545490481430550),(1028,20804182038),(1030,8560302670631463428232),(1031,3383679),(1032,1441321209106374676),(1034,8523538517),(1035,1013428127551529110),(1037,126456656355462),(1040,122060220833990),(1042,1540401503775940681),(1044,572013784035156041),(1046,17114800360),(1047,8191322753158112985223),(1048,1819630178432040989),(1049,193520556679241),(1050,3416405),(1052,1049422284114690072),(1056,3514721),(1060,14647012054643396198404),(1063,7933005284632488460420),(1065,1013428127148482695),(1068,6510157884),(1071,169328347742228),(1072,210563859578960),(1073,2547760),(1076,2891897),(1077,262470492037476332793191841836),(1079,16711950537),(1081,4543769842966944693432111093366920),(1083,66524010545172),(1085,69825498578992),(1086,1044947826982305928),(1087,3416373),(1088,8486204891529061244976),(1089,140204444549304),(1090,26389956968468),(1092,3449209),(1094,1787965337627713540),(1096,119998431765573120817537030),(1097,871606505633623526136498110493),(1098,210015244525659),(1101,1261055727976554521),(1103,122060489285782),(1105,140203706294494),(1107,6510215216),(1108,1044947826982289544),(1110,9187433413538822389784),(1113,127558516768877),(1114,127558517104804),(1119,7416419867934143488133),(1120,23623114769),(1124,436889297707237384),(1126,3449161),(1127,53331213467656),(1130,3137847),(1131,130857387614409),(1133,15053020599039849799746),(1134,6510157872),(1135,95668719894569),(1137,3221536790),(1142,6491064351629503745803994167164934),(1144,193522570109008),(1145,127558517104841),(1147,124258908332179),(1148,20804182054),(1150,196819762864198),(1152,2693440830086247030806),(1153,2550341640),(1156,32988906012692),(1158,23623114825),(1159,2693440830086247030804),(1160,2621481),(1162,3514697),(1163,1261054628464893974),(1165,15089819494548301324294),(1166,1787965337157812228),(1168,3578997151558109700116),(1172,186926976639044),(1174,126458937524252),(1175,210015244730415),(1180,1783483730447679532),(1182,3023201),(1183,59380138115120),(1184,436893145997934600),(1187,207266465431590),(1191,1914090321282146352),(1192,20804059161),(1196,66526157971481),(1205,900799093062967305),(1206,1013428127752904905),(1216,1144051210187161672),(1218,126450683084828),(1227,1035944471051493460),(1234,210015244525647),(1238,66522131365896),(1239,23623114843),(1244,20803952659),(1245,193522570109019),(1249,5704458260),(1250,9408884439714182652111),(1252,9371914347487110922366),(1253,20804755494),(1256,23623114829),(1258,24696938576),(1259,1261048030589820950),(1260,20804157465),(1270,122060220711091),(1272,8120967262),(1280,108312969494662),(1285,210015244632123),(1290,26391030841352),(1291,3547196),(1294,176473294143496),(1296,136353267556472),(1297,59485042142226403696183686003423232004),(1299,14094843766013774438468),(1302,122408425186410819356295234),(1307,140204444582076),(1309,53332622835753),(1316,4026941462),(1318,8560221605838304977032),(1321,26389956968456),(1323,1044949476249747589),(1325,56628070391830),(1327,56628070391816),(1328,436900846606368788),(1332,69826371133488),(1338,170431214927919),(1339,421967749342159459622477478531062644752388),(1340,17114800312),(1341,193520556703823),(1342,140202431144134),(1343,122060489285767),(1347,16711950520),(1354,202317388062737),(1356,16711753912),(1358,210015244574814),(1359,210015244574817),(1360,60479649742896),(1361,7464179298092780476264407829102596),(1365,118211795796118),(1367,1720444882952806479),(1376,8120606742),(1378,8120377364),(1380,1261037034668236822),(1382,21475328045),(1385,17181909193),(1389,10134429749),(1393,936859236700323973),(1397,17114800329),(1401,8120606745),(1404,8523620369),(1406,118211594543254),(1408,20804182041),(1410,140204444467390),(1412,1445702214193750041),(1414,1148544913002610895),(1415,21475172369),(1416,170431214952489),(1418,29058572313),(1421,122060220809351),(1423,178283314409033577145766584324),(1429,16711614633),(1431,1387137825643929620),(1433,66524010487828),(1434,8120885301),(1435,8120885298),(1438,8120606749),(1439,936859236700463237),(1442,8523817047),(1444,202317522141225),(1454,169330495365149),(1455,140204444598494),(1456,202315508604967),(1457,111225234093610052337893442),(1460,1040455223679312073),(1464,9150292209824074612856),(1467,8523620412),(1473,1657385142522028080),(1487,1071984270166999175),(1489,238051180060713),(1490,1035947774888738918),(1491,186931137388564),(1495,463910897015136281),(1502,6491133664182224201560955526725638),(1505,69827109306406),(1506,1842030525804879918),(1507,69825901371440),(1513,572013784035155993),(1518,2621457),(1519,93098061247583763556368388),(1531,139653077254172),(1533,572013783833550889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596662 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc6419d83530e9d 0x1d5c2a98695020a 0xadc15f803d0206 0x10f433d84830202) (w 0x1d54036874b089a 0x1043a486f901f6 0x3ee0d5828c807b 0x202201ec4510079)) (q (w 0x131a080c8f90086 0x40e350869f0baa 0x1d1c01e81250e99 0x14ac49e890c820b) (w 0x28dc5af84fd0a0e 0x122c1e681050eaa 0x111422c82a50cf6 0x1d2c01e874d0e8e))) (q (q (w 0x41602087490196 0xa9c02b817f0159 0xe641c68397027a 0xf9c337845b0baa) (w 0xc4435e8007121a 0x1b6c020874906b6 0x1d1c3a685930c5e 0x1d24065874b007a)) (q (w 0x1d3407f81050082 0x2432056c747007a 0x3fe020874903fe 0x8fc29582cb0e59) (w 0x1d545828b5f0a0e 0x19a444486870a9e 0x122c1e6890d0cce 0x1be422284590cf6)))) (q (q (q (w 0x1d3438980ad01fe 0x32c3a58747007a 0x1d3a056c0410e92 0x153c3aa8007153e) (w 0x198c333880f1112 0xf43a683cd11e2 0xf605687570e8e 0xb72056c2050c91)) (q (w 0xe1417540ff9612 0x11bc2044105880e 0x1d54003874f0a12 0x138c163411f8406) (w 0x189c23188928253 0x126c1cf85530d42 0x1d4437c8869092a 0x3ec31441318e86))) (q (q (w 0x19ec24689ed067a 0x111422c82a50926 0xf402087130a4e 0x1254098845d01ea) (w 0x3ee2a9869f1082 0x254417080a1163d 0x41406480d701ca 0x3ec36d8495073e)) (q (w 0xf41a487430ea2 0x1a842ea86170c4e 0x1a7c4208697106a 0x126c02087490aa6) (w 0x2862a9869f1082 0x1a2421484590925 0x1d5c01e87130f82 0x1a8430b8131023e))))) (q (q (q (q (w 0x117403d80a10aa6 0x154c34f8841092a 0x286494828c80f7 0x47c3ab807b01e1) (w 0x15d43aa407b807a 0x19ec40b810910de 0x1144226843d0df2 0x2f43a580410e92)) (q (w 0x1b6c01e807b0e9a 0x4ac59f86288083 0x120433d83d5102e 0x214c389844d087a) (w 0x1d2c03d874d0082 0xa3201ec03d017a 0x10f400740418186 0x19241cd81c6801f))) (q (q (w 0x1bc203dc44d087a 0x1c5d240bd90de 0x43432640f18d46 0x41318bbc81f7) (w 0x46c28483aa823f 0x19c440781208263 0x2a6437141218a12 0x1a5c41a8a26826b)) (q (w 0x167a0afc695101e 0xa540b2c10d022e 0x1eba0bfc7eb0bbe 0x20543dc41958402) (w 0x185c2db817e8333 0x1ae20bfc5530d42 0x98c0bf41ab866a 0x94c09085b282ff)))) (q (q (q (w 0xf20d9c0070f66 0x253c2e841a5834a 0x2484487813d0976 0x105a0dcc25300d6) (w 0x164c12981131202 0x1ecc0db81b30f76 0x153402e86e7000e 0x164c0a281b3807a)) (q (w 0x11240ce8702828b 0x210448687b108a2 0x2024307861510fe 0x1b9c0a287950226) (w 0x164c281854d00ba 0x21842c241458366 0x6cc0248b2a833b 0x1740e986e68367))) (q (q (w 0x5143dd85090a9a 0x5160d980070f66 0x2be13185ad015d 0x1b9c0d981450b89) (w 0xf20a2c54d00ba 0x151402a41b383e6 0x7662a3828a80ab 0xa220f0c5490515)) (q (w 0x9420f2c0e904de 0x213c21340e981d2 0x4ac096878c83e7 0x12c0f0842683f3) (w 0xf2025c12d029e 0x1aa43e241e19656 0x1ce039803c83f7 0x1eba0fec47b0f79)))))) (q (q (q (q (q (w 0x139401e41ff94f2 0x7c60f8803c8403 0x124a107c185002d 0x16ea10cc4530882) (w 0x1f7c4d6810d022e 0x8e01180e2848f 0x38e17185f713ad 0x1afa128c0070f65)) (q (w 0x71a138c7030592 0x29ea13fc4890916 0xaf45e2886b11b6 0x40e081854e8517) (w 0x118209dc5970275 0x122c0e442a18c22 0xe603c80388393 0xe9203cc0090569))) (q (q (w 0x7dc10d42a78012 0x8606b802083ef 0xf206bc2a30079 0x67c01e421b84b6) (w 0x96e274803c833f 0xf2151c4db0079 0x138401e42b589ce 0x96612c803c8587)) (q (w 0xf20f4c1e90079 0x21c01e40838106 0x226044803c810f 0xf203ec07d0079) (w 0x68c01e407780ee 0x7060e0803c8347 0xf20e1c1c30079 0x68401e41c5838a)))) (q (q (q (w 0x69e0d3803c8343 0xf2040c0810079 0x79c01e41e383c6 0xa46148803c83cf) (w 0xf2024c0490079 0x7ac01e41ed83da 0xf60f7803c83d7 0xaa20d6c1cd0359)) (q (w 0x73414f41ef839a 0xa7e0d284b2839b 0x12bc25982230359 0x35e06b8560835b) (w 0xd8a0d6c2c7035a 0x7c13e42238112 0x16a209cc0d50272 0x1f1a022c04504be))) (q (q (w 0x1e7a12fc7cf000e 0xdf41ba873b073a 0x11641a586768553 0x2a7c36881090fae) (w 0x185c4078bdd052a 0x1cec34686810c4e 0x81413e42cb84c6 0x6f401e89390326)) (q (w 0x90c12782b9035e 0xb8416e8a7511f2 0x98c31386170b6e 0x69c186803884fb) (w 0x11641a5867703f2 0x9f43598a9f0fae 0x1f3c39d8089056a 0x218c58840398f16))))) (q (q (q (q (w 0x2a5436842cf84a6 0xe616582cf0072 0x1b92165c3c514f5 0xe9c21442e38592) (w 0x1614084845d0a66 0x1a8430b88090026 0x154434a880f0ce2 0xaf456640138a12)) (q (w 0xbc6041815085d3 0xec42388a57002d 0x235c26c84a5031a 0x2b6c2a1418d866a) (w 0x80406b430f8a9a 0xc460e68a9881af 0x2060408077002d 0xc86213887d07ee))) (q (q (w 0xc96035825314bd 0xc9e12986930f61 0x296a077c3ef01dd 0x1fcc162432f84a6) (w 0x90c01e42c5836e 0xc5618a82d08667 0x3e409f854903e5 0x7ce074828f050a)) (q (w 0x11e19b80471555 0x1c120c2c1850319 0x6143de4339965e 0x30c20a8338867b) (w 0x8d608e82348673 0xcfe342845d128d 0xdac1a080550871 0xcae07c832a80ab)))) (q (q (q (w 0x68e07c81a3051d 0xa621a2c1a50511 0x1240db84130c26 0xf21a3ca9909c6) (w 0x90c0d7825b0326 0xb8447c8b110ae6 0x98c31386170b6e 0xd4e255861c8697)) (q (w 0xd16148826f0689 0x72e0d981cb03e1 0x1e921adc2010ab9 0xa0c53c43618196) (w 0x115c193870486cf 0xd8406b841106ce 0xf2433e41fb83f6 0xd8607e8360864f))) (q (q (w 0x96013802510bd 0x1f40f381e5002d 0x7ec27f402780e6 0xa241308b3683cf) (w 0x7ec3e181a50522 0x1f0c3ea81e706c2 0x96c2b041e783f6 0x192426f804083f7)) (q (w 0x2d740c481a50606 0x2b8c00b40418012 0x1fe1fb882f00fe 0x1fa140c281001d) (w 0x3c1de81df0636 0x24240848508fa 0x12142f786de80ff 0xa262d7820c83bf))))))) (q (q (q (q (q (q (w 0xc6e27c8833135e 0x68404b821b0449 0x14140d084b0812f 0x1cc03e80168343) (w 0x1e5433f87a28437 0x40c3d142258eee 0x1e6a081c7770f2a 0x79c3d843618dae)) (q (w 0xdd620d837286cf 0x1a8431380010635 0xc6e2aa869f1082 0x26bc1bec2b90515) (w 0x1e643708a7513a2 0x185c13180010636 0xd8434f88410d42 0xc6e2aa869d0d0e))) (q (q (w 0x1f421c2c1250f25 0x9420343898422 0x20d435085b701be 0x24e206fc5550d2e) (w 0x167c48e85df03ee 0x6f440482e9023a 0x29d4313800111f2 0x1a842db80df0c2e)) (q (w 0x1ef40fbc2630aaa 0xc6e18d87bf0f4a 0xffa1c6c1a503d5 0xa4c08e853d0c0e) (w 0x1cc1c681af0532 0x68c07480170076 0x26bc27c8243056e 0x189c14882e10dc2)))) (q (q (q (w 0x1a5c41a86a10c2e 0x1a1c1b0869f1082 0x162a01dc5570d3a 0xe8443540e98ada) (w 0x6bc14982ad0a76 0x90c12786e1071a 0xb844e889af0f56 0x1a8430b86270002)) (q (w 0x1a7c42086950ce2 0x155c34e868706c2 0xa443a286c30106 0xc6c1c2803b0f32) (w 0x9840d282848077 0x90c1c681af0526 0x189c37082e1056e 0xa442aa86a10c2e))) (q (q (w 0xec3a286c90106 0x2104486403b8636 0x62e000818a855b 0x1a8431381250dc6) (w 0x155c34e868706c2 0x62a1c6c03b0637 0x189c1c7c6e90f7e 0xe341cbc5550d42)) (q (w 0x894373403b8076 0x23e40de811e844b 0xdfc070858e823f 0x1a842db8b5d0b2a) (w 0x1ed40fb40e18a9e 0x38601d806d01c2 0x1144383823b1665 0x47a070c03b01c2))))) (q (q (q (q (w 0x37c10a40cd819a 0x1b5443b86c10e42 0x29d4228810f0e12 0x16dc5ae82630c2e) (w 0x2d7449685570d42 0x155c35085b70076 0x4fc28b40e181c2 0x163c1db81d5034a)) (q (w 0x12142ca837f08fa 0x141c11f8040823f 0xdfc27d847d0736 0x121424885a10b2a) (w 0x20c41c080fa8083 0x19c432f804081f7 0x16dc34b88350d2a 0x10608f85570d42))) (q (q (w 0x275447e834f01c9 0x1a842ea80410dda 0x1a7434386950ce2 0x1ea020c11f0aae) (w 0x1bac17f89ad00b6 0x20d402087c708a2 0x10608f85570d2e 0x3ea037c29100dd)) (q (w 0x1b9c06981370f56 0x189c2ea827100de 0x1ddc2aa86a108a2 0xec03680410f6a) (w 0xf640e3404181c2 0x197c371407b87be 0x1043cd8795023e 0x10601d806d01c2)))) (q (q (q (w 0x1c6a070c7450d89 0x20c207dc6e1057e 0x624296864d0496 0x141c38f84fd1372) (w 0x16542b4847d0afe 0x19c434387730f52 0x1a7431386170baa 0x1b942ab86a10d2a)) (q (w 0x3ec37082b7023e 0x1043d387930076 0x1a543f788248077 0x1e4c2a886a10c2e) (w 0x10401d87a30f4e 0x1063e3818a8077 0x21da07dc18b0dcd 0x943c3801f003a))) (q (q (w 0x22fc0a986a4803b 0x5ac56d814e804b 0x122c1f9411f804a 0x39c079884f0852) (w 0xdf2073c0090282 0x1d144d782dd0d9a 0x21044e886a10c4e 0x5dc3d585530d3e)) (q (w 0x22408f80e7061e 0xb7208fc0010076 0x1c244d789d106fa 0x45ae870714ea) (w 0x16dc30b862704c6 0x154c34f88410d42 0x39c327411f823e 0x1c140c0830f0672)))))) (q (q (q (q (q (w 0x98c01d811f16ba 0x47e2a986a10b6e 0x189c4e882cb0511 0x21044d780010d42) (w 0x4fe2ab81378d3e 0x22342dd82491271 0x4010810b0222 0x42e06c88110e42)) (q (w 0x4fa088c26317bd 0x16dc088413f8dda 0x5942ef85530d42 0x4fc06c835d0fbe) (w 0x154c35085d50002 0x42c687de8223 0x4fe2a986a10baa 0x185c0888b010dd1))) (q (q (w 0x44608f85530d42 0x44403fc59500fd 0x43c5d3411f8076 0x20d41bf845112da) (w 0x44408f85570d2e 0x39c2a1410f8076 0x382073c54d02a2 0x2cf438080e702ee)) (q (w 0x1a8430b80890f82 0x31c09f40e18aa2 0xaf415c8a771272 0x98c3d5835d0dc2) (w 0x185c2ea80e10dca 0x1ea401d85510d42 0x38608787a70ee6 0x1ec4073c7b5026d)))) (q (q (q (w 0x384087c55300da 0x189c06686c08223 0x154435085b70c2e 0x47e22886be819b) (w 0x44437b80cd057e 0x141404b40cd81c2 0x33459a87a2812f 0x8cc18140cd81c2)) (q (w 0x6940d981f303e2 0x15bc1488089056a 0x12240e340e18522 0x8f413f85908223) (w 0x116404b820b0472 0x15a415a81a5007a 0x240704097810e 0x25a09fc0cd0076))) (q (q (w 0x1dc443586d50556 0x84412589d1056e 0x26bc16586b50486 0x40c582e10dc2) (w 0x230400486a10c4e 0xec2a7869f1082 0x2b1204bc0cd027e 0xca40de86331236)) (q (w 0x13bc27886ed097e 0x19c4000806d06e2 0xd2404b854f0d2a 0x4fc1cb813f0076) (w 0x25c02086ea812f 0x153c3508627027e 0x25e036806e8083 0x1b9c03687b50cbd))))) (q (q (q (q (w 0x1b40668097812e 0x1fc04540418082 0x10fc288407f8076 0x241f0808706ca) (w 0xbdc2a380a08117 0x28627e84b70962 0xcca020c07f0081 0x10404b413f835e)) (q (w 0x72a020c0cd00da 0xa4416681f10382 0x197c37240978112 0xec15a81a5012e) (w 0x1043d48727019a 0x14ac25188b2812f 0x53e1e2850b0742 0x5840b3824f0125))) (q (q (w 0x274435085d90d22 0x24e2ab869f1082 0x26b4123801b02c5 0x5462ab86a10bb2) (w 0x33c146826114ed 0xaec0a880c3018a 0x16fc04982b70582 0x185c31387ab1062)) (q (w 0x125421785570d42 0x2744460814f0ee2 0x189c33888410d0e 0x1a8434a869f0d3a) (w 0x69407086e50aae 0x1ea43938349056a 0x1e9c066803b0ee6 0x1043d280970e02)))) (q (q (q (w 0x144c1af407f80fe 0x1a4415b8343050a 0x7c40e582430382 0x1c9c15a81a50366) (w 0x334148803b0112 0x7d401f403b8082 0x19c408d875311da 0x1a5431385d50fde)) (q (w 0xec37285570d42 0x1dcc3d480970e02 0x10403f87a30f4e 0x7c402981ca8077) (w 0x1a1c1b08136807f 0x27a020c5530d3a 0x13426784d10682 0x404260844e809b))) (q (q (w 0x23e417086e10452 0x154c35086170c4e 0x14b40f188b280a7 0x21cc19c824b0292) (w 0x20c28383410bb6 0x133c2688109023a 0x6bc40481010d92 0x12e402688f90e8a)) (q (w 0x1efc2db861704c6 0x12944e284a50302 0x1ba42db8b5d0e0a 0x1a8434e86870082) (w 0x401d82a30aa6 0x98c089813880ff 0x154c35085b70baa 0x1fe000807f02fe)))))))) (q (q (q (q (q (q (q (w 0x1fc2a980cb01cd 0x25e1b386e88127 0x1ec2049c07f0126 0x24c3f087b50206) (w 0xc4c259407f80fe 0x165414040938d12 0x69c3e08092813f 0x2d741a6409380f2)) (q (w 0x24c35085b700fe 0x12142ab86a10c2e 0x129415189c500fe 0x47a049c6410076) (w 0x154c35085b716ba 0x173a03fc09300fe 0x71c177842b04c2 0xc34107409391e6))) (q (q (w 0x71419a82c30446 0x185c04940c58bca 0xfea049c5530d42 0xfd447b8017034e) (w 0x23cc0d081c70416 0x70c0e284a50586 0x6bc04940cd8bca 0xb0c25285e50662)) (q (w 0x21f40e34093866a 0xb0c0448a7d0392 0x24c03f40cf866a 0xbca049c10f0076) (w 0x55c1fc83f7009e 0x13e5b483350356 0xcc421e88f30db9 0xb0c049804f094a)))) (q (q (q (w 0x13e004803b00fe 0x400e83cd1545 0x1a7c48a86a10b6e 0x1fe2a9869d0d0e) (w 0xd4049c579051d 0x38625281a50962 0x5c1058519173d 0x68c0ec826d033e)) (q (w 0x3d428680ed09ea 0x332073c291054a 0x2416184a50662 0x22d408884ea819b) (w 0x69407089c5006a 0xa12070c4a50546 0x33c07040ed84da 0x3d6027803b0522))) (q (q (w 0x122453f8719113d 0x271445a81c7062e 0xa8c25281a50966 0x3d601d804f01ea) (w 0x424a86b10ee1 0x33407a410393a2 0x1bc11240cd8076 0x40a07ac0cb0f6a)) (q (w 0x1ed40738703135e 0x1a7c42086a10c4e 0x3d407d82c30aa6 0x1a7c31385d51082) (w 0x32c3da85530d42 0x334027803b0012 0x2fa027c0cd0e22 0x13c036803b06ae))))) (q (q (q (q (w 0x12e4029404f819a 0x2fe02787a90076 0x3363d286cf0f45 0x33c05f829101c1) (w 0x1ea432f40bf8076 0x13c05f86e5019f 0x2fc02780cc817f 0xec1ab800e809f)) (q (w 0xc64162404f809e 0xdfa05fc1090852 0x21ca066c5950b1e 0x1efc32f404d809a) (w 0x202411a81ce81c3 0x185c0da88f90362 0x1f5402740e784c6 0xb2c4d7879c809f))) (q (q (w 0xd207ac84113a2 0x9b42b840fb8686 0x11f40ea800e821f 0x11dc28c88de801f) (w 0x235c2f284d9094a 0x12c1c34111860a 0x1092025c0fd0af6 0xfbc229827f0f82)) (q (w 0xa44025411f809e 0x155c3508617023e 0x185c08f4139809e 0x3a208fc5530d42) (w 0x208458d83b71402 0xe441a2827f038e 0x47c16880fd0522 0x13c1f782410272)))) (q (q (q (w 0xc6c074c04f000a 0x155c3508627071e 0x86421140e981d2 0x241f7845304fe) (w 0x228a074c04f01d2 0x3a40ef8821076e 0x3a208fc04f07de 0x5608f804f002a)) (q (w 0x13c1f78b0d09b9 0x13a00ac7d5002a 0x122c24481c708a6 0x2ec0ac4015802a) (w 0x26e04d817502e6 0x2de48e80b717bd 0x3a627984ef0b09 0x1fa08fc2e9037d))) (q (q (w 0xae413487fb0176 0x1a5440786970ace 0x185c14a88f90086 0x10e131854f0d42) (w 0x123a03fc40301cd 0x169426340bb84ca 0x1dfa073c6210c4a 0x8409e413985da)) (q (w 0x223443f88350b4a 0x834442861f0c42 0x2ec2d7864306ea 0x177404d402181b2) (w 0x20c33785d710e6 0xa2c2fd839b08da 0x95c12583750da2 0x1f3c0ad84910486)))))) (q (q (q (q (q (w 0xb2c33e409b857a 0x189434388410a62 0xaf404d82e10c46 0xf341a480bb1212) (w 0x21c35a409b84c6 0x124c52681c68177 0x74c37241498012 0x5460ee8798829f)) (q (w 0x19ba0a9c2a30961 0xf3443d415784ee 0x56e3e6815984a6 0x820b0c253178d) (w 0x7342af4021878a 0x59622e822082c7 0x12aa0b3c2010305 0x2a1a0b5c7f30f82))) (q (q (w 0x2240124173839a 0x1ef42f587c4804b 0x5fe29a87fa82eb 0x60638684210de1) (w 0x1eb20bec17d05e1 0x37608a80dd0892 0x67208ac46f0cb1 0x44c239419d8a12)) (q (w 0x1cc0e28054833f 0x1560798b7103f2 0x8c2079c46f17f5 0xdda0d3c22d16c2) (w 0x45c08686270baa 0x43403087848357 0xf3410e813d0d16 0x243433785d50c4e)))) (q (q (q (w 0x1e2c3e1879f00c3 0xdc3c2410d8f9e 0x175408680d5018e 0x1e7c486866f0c4e) (w 0xde3e7878b0f86 0x274424d89af0041 0x245c085813c821b 0x189c2ea85b7106a)) (q (w 0x364086866f0cca 0xdc1a4802b0f5a 0x1f0c378878b0f9e 0xac060879e806f) (w 0x1f0c378870d01a2 0x432085c457006e 0x1f3c08587ad0ce6 0xdc3e186f10f16))) (q (q (w 0x42e004820a806f 0xdea086c0090605 0x2424941c58012 0x74e0048674839f) (w 0xda004c00905a5 0x5fc200403788a2 0x17342e58835101e 0xde01b818082ff)) (q (w 0xda0c0c3051151 0x44435141d5830a 0x7560ea81c914fa 0xfbc26e84431491) (w 0x76613182bf0f5a 0xafc0ec85010935 0x1c343cf87c3079a 0xac0e887ac83b3))))) (q (q (q (q (w 0xad40c041d1857e 0x77624582a88303 0x3740ec81d10e19 0xdbc04d40dd8e1a) (w 0x24e4056820506d2 0xb7453a81bd0572 0x1e2c13188f905d2 0x19bc30b86270f9e)) (q (w 0xf3424d8665106a 0x37422b87ac8137 0x1f2c06e80370136 0xf3410b87c30f3e) (w 0xe204dc79f0f86 0x1eb414d8a690a52 0x142406e803708ae 0x16aa01cc7c30fae))) (q (q (w 0x29405183730036 0x6f408e816f08c6 0x23e414a82cb092e 0x18943f985c31082) (w 0x2f741e9861d0c46 0x2ca00dc26304ae 0x264012832103d2 0x1b440bb81d307ba)) (q (w 0x1a2435183830036 0xd243e7878b03ba 0x6e01b80dd0112 0x5dc04a80ab1441) (w 0xb845ee82430da2 0x7e414a87f30c3a 0x224131801b0212 0xe4167803701ba)))) (q (q (q (w 0x6e04d87c30f96 0x96091811d1239 0x6e06e84510035 0x1b4201ccbdd0da1) (w 0x3aa04cc17715f2 0x52a04dc0370106 0x1f5c04c809b00aa 0x1f0c00d80dd006e)) (q (w 0xa8c4e2804c80ab 0x10cc12186d1094a 0x126c337862705c2 0x15401b80dd0036) (w 0x1363cf87c3079a 0x189c02680830071 0xdc1e6849b0cde 0xf8a01cc79f0f86))) (q (q (w 0x90c05980ab08b2 0x189c0bb809505c2 0x126c219866f0da2 0xe409581f90436) (w 0x1e7c06e8037079a 0x9743cf40398f86 0xe601c87c3009b 0xe601c845101b9)) (q (w 0x6c01c80c5006d 0xe419a81d4806f 0x2aba00dc0370036 0xde20082eb0e56) (w 0x1bac284831d16c5 0x3a429c83eb006e 0x19c440786870802 0x19a431385d5106a))))))) (q (q (q (q (q (q (w 0xbe433786650cc6 0xf3409c86510936 0x234126403781b2 0x198c191880f123a) (w 0x1ac4868aa1119e 0x45406a80c7079a 0x265c3d487730f4e 0xe63728793000e)) (q (w 0x1563d4877300c1 0x14f42f1819b0ae5 0x1a1c20080450712 0x16c2db88350b8e) (w 0xbf433786650cd2 0x1944486894105ce 0x19043d24045879a 0x6e4129815680b7))) (q (q (w 0x18603587a7121a 0x1ac03080d91191 0xfac5304061800e 0x229c1e5802108c6) (w 0x3643cd876f04a6 0x98c0db819e8043 0x20e26b80070f7a 0x189c3ba84570e0d)) (q (w 0x266003890d0cde 0x1e9a04dc2010ab5 0x1c3e680370132 0x42457e84dc806f) (w 0x1541f783cd043a 0x417d870e80ab 0x115c17d87ae8133 0x1f4a04cc0010132)))) (q (q (q (w 0x28e27684f3033a 0x28c02a80d10131 0xde00d8037079a 0xde01b80d90089) (w 0x1c37582b30de5 0x26a01bc0370036 0xdc00d80458b26 0x1561f78286806f)) (q (w 0x30201cc0390f5d 0xe602a803901b2 0x18402ac59301dd 0x3cc37540398072) (w 0x26601c800700c3 0x26437981cd14f1 0xde00d80370072 0x1b8c00d800702a1))) (q (q (w 0xdc3d08039806e 0x1e4a04cc01b008a 0xe43d080550042 0x26401b86e30036) (w 0xc6458a81188043 0x1ef43e2850909a6 0xfbc00382010306 0xde02a81670dd2)) (q (w 0x101c20083ed0a3d 0x5ac34586010c96 0x1e9413184d702fe 0x8040c187bd0f8a) (w 0x1ba201bc037000e 0x6c010803702ce 0x1e5a01bc01b008a 0x8400d803702ce))))) (q (q (q (q (w 0x18640b280b0806f 0x1c3de87c504a6 0x1ac00d80210892 0x11243744039806e) (w 0xe60108039008b 0x6dc32986790b45 0x1e9428484d71746 0x5cc00387bd0f8a)) (q (w 0x6c01080370072 0x1e642f587a08073 0xe400d8037000e 0x15404187a48073) (w 0xdc01c86e900d6 0x58a041c01b0042 0x20c3cb40998b2e 0x8401b80390132))) (q (q (w 0x35c00d40218036 0x4b457e40378042 0x1c0ad4039838a 0x20e0038175059e) (w 0x11243d384511101 0x2fda04cc253000e 0x23e4307887f16ba 0x11243d78037036e)) (q (w 0x6c01b80990bd6 0x2961a982e08147 0x6c01b80a30105 0xb3c12e87bc8107) (w 0x50c00740a3800e 0x28c2cb855f019a 0x6c0108083000e 0xb3c3cc4021806e)))) (q (q (q (w 0x6c01b8021000e 0x73c1d788208043 0x114c22084dd054e 0xdc32087a6806f) (w 0x96c00386eb000e 0x1aca041c01b0042 0x2bc02b80e90696 0x406c817f027a)) (q (w 0xf4c05d827c8147 0x1bb454f829b0d66 0x412d814f0146 0x6c12d80370a12) (w 0x19043d740a38042 0x20c05186f3006e 0x20e00d802104b6 0x20c374803700b5))) (q (q (w 0xde00d802104b6 0xda02dc0871019 0x8400d825b0306 0xdc12d882c806f) (w 0x84188801b0042 0x74c21340378036 0x5b421b81488107 0x50400b8095060e)) (q (w 0x5dc041812b025a 0xc1418381ac8107 0x20c2a283f50292 0x20e04284e31532) (w 0xe0c214889f039d 0x125c084886b08ba 0x16e44048895134a 0x18943f9880f1082)))))) (q (q (q (q (q (w 0x1b2c58783d30c3a 0xae415f87070106 0x1ef45bb82b7057a 0x1c3e387cd0132) (w 0x35c16780d70002 0x8401b8ad30b26 0x12940a9401b8036 0xde40a87ac8043)) (q (w 0x1ee4041c3c70f3d 0x1eb2015c02b0036 0x1ee401580858196 0x29c386402b8036) (w 0x1f0c225801b0f72 0x6c3dc80850056 0x1c3c41486fe8057 0x1f2403340878e0e))) (q (q (w 0x34432b40679052 0x2662e58ac8812b 0x28e3cb81fd0f89 0x51441480950a45) (w 0x514043802b0036 0x25601580070036 0x1b8c03385cb1135 0x21c04a80070f32)) (q (w 0xac003801b028a 0x1e842d882d680cf 0x1c03386f30f9a 0x28c015801b028a) (w 0xac003801b028a 0x1c053808680cf 0x79c00d805d0056 0x19e00d806700ba)))) (q (q (q (w 0xac00d83c70289 0x21c05386fe810f 0x21e015801b028a 0x164c08d841d0131) (w 0x1c3de831f0ad2 0x21c04b87970e0a 0x19c015801b028a 0xac00d814480cf)) (q (w 0x73412d4087814e 0x2f4c3878a79105a 0x25609980070e0e 0x1c0c06580050e01) (w 0xac04a86d50036 0x21c00d870300ce 0x34415f866a80cf 0x19c04b87b10e0a))) (q (q (w 0x17437340678036 0x1c0c065871e812b 0x19e04380670036 0xf5c0e3408788ae) (w 0x28e0ac87988133 0x6c015863d0289 0x51406580870f4a 0x19c228801b0056)) (q (w 0x1ec243838a8037 0x2bcc00d402b82f6 0x98c0c381a680cf 0x1a5440786a10c2e) (w 0x6c2a9869d0d0e 0x21e08081be80f7 0x23e403d8101023d 0x1ba437983cd0086))))) (q (q (q (q (w 0x185c31380670dda 0x10e00d85530d42 0x185c0c3822b1705 0x1a1c34a86710d42) (w 0x1ee00d85530d3a 0x24e42f080b70529 0x1ec10981891416 0x1bcc1e6801d0a12)) (q (w 0x10c03386ed0dd2 0x19c440789150d0e 0x1a7c34e86170b6e 0x154c00086a10d2a) (w 0x6a021c01b04c6 0x9422a407b824a 0x2344018895134a 0x185c000801d08de))) (q (q (w 0x1a5440786a10b6e 0x1a74343869f122a 0x1bcc00d86ed0aaa 0x10e03380430dd2) (w 0x6a046c2c90e05 0x6c00a87b10fc2 0x6a03dc07b0086 0x5437380a7966a)) (q (w 0x10e03d801b0086 0x1bb403dc0530035 0x4c37940ab80ce 0x19c00d86e7002a) (w 0x1b92055c0a70156 0x1bb4000844900fe 0x6c03fc5550d42 0x10e03380ab0086)))) (q (q (q (w 0x1eca056c06d05c5 0x1f12057c7cd002a 0x1f4a059c7b1002a 0x16ba05bc7b5002a) (w 0x20cc4dd8a2d0782 0xaf407b82da8177 0x184415787a6818f 0x21c47c40d18f32)) (q (w 0x35605b865e810f 0x6a04cc3dd0131 0x2cf400d40d98406 0x1e5400a87a081bb) (w 0x1c3c00a870281d7 0x3ce02787ae81df 0x6bc2e488d511f1 0x1b8c46b85e50a0e))) (q (q (w 0xfdc4b640438086 0x2aa07bc4a7031a 0x19c374801b00fe 0x54379804300ff) (w 0x184033801b0dce 0x19c37380150de6 0x2cd4055801b00fe 0x141c50540438036)) (q (w 0x4040d78031099e 0x2612030c0c711f2 0x1ed403d406781ba 0x203c074806080f7) (w 0x1a5431386170b6e 0x6c00a85510d42 0x19c03d84a50546 0xc408e847880c3))))))))) (q (q (q (q (q (q (q (q (w 0x23e417481011012 0x6c00a80b70002 0x1a8431386170b6e 0x2bc15184a50aaa) (w 0xc600d807b00c2 0x12e43678061814e 0x2dc02940678036 0x14e00d84b900ce)) (q (w 0x4cc13c802304f5 0x2c42d840238086 0x21c117858908ba 0x40407480230572) (w 0x203c3ba80c70526 0x42431386170b6e 0x154c56086a10d2a 0x98c1fe84b900c2))) (q (q (w 0x8e02985810036 0x18402782030329 0x8e00d80230972 0x10c01180c50081) (w 0x8e00d84b900c2 0x24e400e80251581 0x16dc3da80010572 0x98c53a869f122a)) (q (w 0x6c2a886a10c2e 0x1544350862705ba 0x6c01180af01d6 0xaf4370401d814e) (w 0x6a00ec01b003a 0x10c002801d0016 0x1ec200ec6a90017 0x37404680d90896)))) (q (q (q (w 0x2e00d801d0016 0x8c005803b0d75 0x24e200ec6a90036 0x1fec50585351122) (w 0x20d43da80010a12 0x145431380c70d2e 0x1ecc1318695101e 0x1eec30b81010d3a)) (q (w 0x1a842db80230076 0x743d1801b0aa6 0xc2c50b400b8016 0x2c00a85510d42) (w 0x143d0401d8036 0xee06c801c8047 0xec01880130035 0x7600e800b0822))) (q (q (w 0x542a887d3026d 0xee06c801b0016 0x2c20880130061 0x1d2009c03b0036) (w 0x940a689390186 0x1d1417480df0da6 0x42a682950212 0x98c53a87d30c4e)) (q (w 0x3bc0bc86170062 0x16dc00e87af16ba 0x10c00a85510d42 0x1044009803b0166) (w 0x189c488801b0016 0x2e00d85510d42 0x4e0db833f0aad 0x11bc5e1401b8e0e))))) (q (q (q (q (w 0x3f41fe80d1036e 0x2ec418401d8016 0x203c420824501d2 0x1a8434a869f0c4e) (w 0x400d801d0aae 0xd1401c401b88ae 0x2c18a83ef01fa 0xcec2468016803b)) (q (w 0x494011403186d6 0x1ef200dc0150036 0x112400d87c504ce 0xc5426e8031003a) (w 0x6e005801507de 0x2c31782830095 0xc540fc8afc803b 0x2c00e83ef09ba))) (q (q (w 0x1f54037401b8036 0x76005801b0592 0x1602e80050105 0x29e4001857b051d) (w 0x1aa400282830c5e 0x2c02e80fd07fa 0xc22483668007 0x43a001c01b003a)) (q (w 0xd8a002c10b0016 0x1c415a833700ee 0x12aa00dc00b0612 0x142434a82730212) (w 0x1b544198770803b 0x1ba44d2889508ae 0x5437986ed0002 0x189c22482c90dce)))) (q (q (q (w 0x210434a880f0d42 0x6c371854f0d3e 0x5600182c90dce 0x62a00ec01d0aad) (w 0x1a54313880f01d2 0x62a011c5570d42 0xb240118031816e 0x542ab86a10c4e)) (q (w 0x1240f040158faa 0x11c1b140238016 0xc24038833709c6 0x8c37840398016) (w 0x185201dc0150006 0xa3413089d9055a 0x8c00d879f034a 0x44c10e40418016))) (q (q (w 0xec02080c3079a 0x5400d80230f3e 0xec15b88588077 0x8c00a801b0f3e) (w 0x6e00a802300b2 0x182a01dc50905c9 0x154379804504a6 0x6c00a80030de2)) (q (w 0x17c439e86028083 0x94c03581b71476 0x1e7c1f787cb079a 0x76a021c00b001a) (w 0x15ac0c98341013a 0x38a022c00b051e 0x30c02282b70226 0x7bc51d845d0182)))))) (q (q (q (q (q (w 0xc12983cd0086 0x54006879f00d6 0x16400580410036 0x5843cc4043802a) (w 0x15401c80070f42 0x1ef2022c3ef050e 0x1142248797064a 0x10402180070072)) (q (w 0x34041401b8036 0x2c00a801b0f72 0x7c2006c01500b2 0x169c1ac81af00ae) (w 0x1bcc41481348073 0x8045438883012e 0x2c00386eb0092 0x1bac23382208083))) (q (q (w 0xc0a28041000e 0x6c0068449012e 0xf1c41c882c8083 0xc04b80410de6) (w 0x112400d8145002a 0x1240fd4003801a 0x2f4c3cb40158016 0x198a020c0070f32)) (q (w 0x119c1e684990022 0x4409887bc8023 0xc00380150082 0x34224801b028a) (w 0x46c03486ca8023 0x138c00484410132 0x119c0c887990612 0x180a020c00b000e)))) (q (q (q (w 0x6dc364825500ca 0x2422080990236 0x1e5c3de830909c6 0x2c22480070082) (w 0x242ac81fc8013 0x51400180070022 0x2600684490036 0x124100801502e1)) (q (w 0x1f32008c4a90016 0x1c008879915d6 0x8041e680388023 0x46c30681a50092) (w 0x24008800b063e 0x3400d81450006 0x1834024835a8073 0x112401c87c50b26))) (q (q (w 0x51400180090022 0xe6005800d0036 0x164c1e682b10135 0x4401c87cd0f7a) (w 0x51422480030012 0xe00d800d000e 0x26005806f0dcd 0x36093831f05e9)) (q (w 0x4600b807d0395 0x1bc402782030de5 0x2c00182910037 0x10a405483e48073) (w 0xfc0d9812d06ca 0x2242b781810022 0x6940f280c5056a 0x3b4085403f8016))))) (q (q (q (q (w 0x7c410f81c1021a 0x10600580730366 0x68c0f881c30219 0x10400b801100fa) (w 0x1bfa020c00b03ca 0xea45b140438206 0xf344d285090ff6 0x1140818706808b)) (q (w 0x1a8431388950086 0x1a544078697106a 0x1a74343869f1082 0x1a5440780e90a9e) (w 0x400183850a9e 0x10c09280ea8087 0x1160d781208087 0x126c121866303d6))) (q (q (w 0x1e7c28483cd1542 0x9c02187cb0fae 0x13d401f80410546 0x166c0048039034a) (w 0x282021c00b0922 0x90c0e0893f021a 0x4403981b303e2 0x199441a81a503ca)) (q (w 0x10d2023c00b0936 0x3e424584890746 0x70440d80170b22 0x14c4283824303d6) (w 0x15a40d281e50a56 0x122421a404b8016 0x5c2c884a30916 0x70411e881b097e)))) (q (q (q (w 0x90c29281eb035e 0xb7c0058569034a 0x79415b810d0096 0x198c338866f0c4e) (w 0x1f2c24d86690d0e 0x1eb40d28047004e 0x12a029c00b0006 0x6a425a810b09fa)) (q (w 0x9b4061840705ee 0x14c1428343051e 0x199441a8047004e 0x69424d86690d0e) (w 0x2c1e680030f5a 0xd40498040808f 0x11c25282a30042 0xfc021804f0f3e))) (q (q (w 0xe40d284910006 0xc00d800b0012 0x3c201cc7d50037 0x724088833514fa) (w 0x6dc1bc40438f96 0x1f2c023c5090772 0x288a025c581030a 0xa4c083853b003e)) (q (w 0x4743f986710bda 0x285430e86210246 0x6dc12982e114b6 0x12c3eb8043003f) (w 0x1bc400d80010692 0xe402680390f72 0x7040f8401b8036 0x10415a83848073))))))) (q (q (q (q (q (q (w 0xa440d280030196 0x12442cd87d50016 0x2b4001804f0036 0x6c00180850036) (w 0x13600180ce8037 0x412029c7d30315 0x27c424d846b0a7e 0x3a44dd84c3022e)) (q (w 0x20d435085d50c4e 0x210434a880f0d2e 0x13c02985530d3e 0x1342a986a10c4e) (w 0x13600d80010006 0xf2029c9bb05a9 0x90c12b81af0e2a 0x15608988850c72))) (q (q (w 0x15e00582b5034a 0x42c12c81c10079 0x68404086d1002e 0x151c13784330a36) (w 0xa7415a82a5051a 0x15c061800b034a 0x15202bc04d0036 0x69415a80570602)) (q (w 0xc3d6801b0266 0x1f2a02ac00b009a 0x44c00f88e3095a 0x32c12987b90692) (w 0x15400187ad0002 0x3d202ac04d0036 0x63c33340578ba6 0xb84127824b121a)))) (q (q (q (w 0x1eb4000811301ce 0x1543cf87cf0006 0xa3a00dc04d0036 0x20cc029404d81f6) (w 0x188431285a51082 0x156005812880a7 0xc13a803b01ad 0x1543c981ff0a9a)) (q (w 0xc45686e50006 0x29201dc01b0016 0x1241a382530212 0x1c0948a990dd6) (w 0xc02640598016 0x30c328404d8016 0x12c425b83a305ee 0x1b8c1e6804d0af2))) (q (q (w 0x12410080d70136 0x48202ec00b034a 0x18740518061836e 0x16402e825305c2) (w 0xec0658095000e 0x1bca02cc01b0a9a 0x2c2718129105a 0x19446e86e280cb)) (q (w 0x29e412e898080cf 0x94c0338283058e 0x6c02c806500ba 0x13201dc00b0076) (w 0x2c0d280490402 0x5c130832a80b3 0x2c084812d052e 0xc00f827480bb))))) (q (q (q (q (w 0x12420883490a9a 0x7a032c00b1532 0x2a6402484110692 0x1894488401f8016) (w 0x19400f825f00ae 0x2c2a68a990092 0x2f4c1b687ae803f 0xec00f80030f46)) (q (w 0x2c00d80490002 0x19624e814480af 0x1941b680030329 0xec00f804900ae) (w 0x15e00580010036 0x19600f80030a39 0x15c03280cb0289 0x400d803b003e))) (q (q (w 0x4001801f0542 0x7e01d801b000e 0x90c30e804503d9 0x1164cb86d905ba) (w 0x1e4c02288830f5d 0x1240d28003000e 0x7c02c82b70402 0x1bfa022c00b0036)) (q (w 0x3a44d280ff00a6 0x187425b880f05ee 0xadc16e8579054a 0xa9402c40538016) (w 0x15e00d801f0016 0x87433782270355 0x1c3c1e6890d021a 0x4cc3d087d30d1e)))) (q (q (q (w 0x14c02b88830016 0x80402c855d008a 0x6c00081a50092 0x4bc005803b003e) (w 0x14c3e640458076 0x80402c809b1106 0xc3d381a50092 0xf3410b800b000e)) (q (w 0x400f80450f32 0x6e01d801b000e 0x3e200fc00b0519 0x2c136403b8016) (w 0x14e00582a4808b 0xeca02bc00b0219 0x2c26f40658016 0x1a600584ea80cf))) (q (q (w 0x142037c00b0bd1 0x2c14140518016 0x1d6005841880e3 0x12203bc00b053d) (w 0x2c0d240498016 0x1f6005829080f7 0x9a03fc00b03c9 0x2c0d140278016)) (q (w 0x2e005832a8103 0x1fc15a88530021 0xe2041c07b00fa 0x134008805700e6) (w 0x4603d807d00fe 0xe60d7820703d5 0x2a1a009c0130f85 0x4c059407380e2)))))) (q (q (q (q (q (w 0x132009c0550f86 0x8415180410af2 0x2e2010c07b00fa 0x13603c8019004a) (w 0x63a02ac8150f61 0x21608989510376 0x482043c1990f59 0x1a8434a86270072)) (q (w 0x1042a787bd004e 0xfc3e1859b0042 0x160403d807d01ae 0x4c19e40398036) (w 0x4e208801b0f2e 0x159405a8209064d 0x18743408b490a5a 0x18428482210772))) (q (q (w 0x1f543e1403f84a6 0x4c01f87bd000e 0x1ba401c80010b02 0x6c07080138036) (w 0xe400a87c28073 0xd4200ac01b0f2e 0x17d416e82f70a6a 0x15e42848783096e)) (q (w 0x15743de82b700a6 0x1c02c82010092 0x541a480390f86 0x4cc00d80030f4a) (w 0x1ef2009c07b0026 0xe43e18007008e 0x1e9402a80130036 0x1e9a009c01b0006)))) (q (q (q (w 0xc06b87ad003a 0x8607b8020802b 0x160400186e5002a 0x7437540158026) (w 0x5f201cc0130106 0x7ac36581af00ba 0x1f403f824304ae 0x4401382e100f6)) (q (w 0x185c00e86eb00fa 0xe42a886a10c4e 0x98400f40118026 0x6bc0e1829300ae) (w 0x57c30b8507099e 0xd417b85510d42 0x129407b82a300ee 0x1ec2c080030022))) (q (q (w 0x5a008c0150026 0x10a44f6812d0016 0x117429984bd0632 0x562848a9d0b0a) (w 0x5200bc0830179 0x5f200ac671101e 0xf44368807503f2 0x1fc3cf80150d02)) (q (w 0x142403d807d01ae 0x59c37880170f96 0x440b386f10042 0x1e9a008c0130b02) (w 0xc00e898512b2 0x101200ac0110036 0x16c04582f70602 0x20d430e8bdd0da2))))) (q (q (q (q (w 0x14dc4ec860f0fe6 0x44c0b481330ff6 0x1c5409f40178a12 0x185c5ee82e112a2) (w 0x1f2c00b86b30c4e 0xc15a80150f5a 0x44009802300f6 0x1144476870c802f)) (q (w 0x18543f985d30c3a 0x44c4ec815d03ae 0x1fec29985370f9e 0x5c3cf87cb0002) (w 0x4400a80130046 0x1a1c05a8084803b 0x1ab435786270c2e 0x1f3c000801d0d66))) (q (q (w 0x1e7c3e585090022 0x560118017002a 0x5e0858045003d 0x1a8430b82d90b69) (w 0x129415180110a9e 0x140784011802a 0x1334267833b0386 0x70c00b40058972)) (q (w 0x8dc01e401780ca 0x6840028017011e 0xc5c01780350022 0xc03d84b10726) (w 0x1dc009858101ee 0x1600a84a50546 0x12c37840118faa 0x1bc3cf401590de)))) (q (q (q (w 0x1cc3e540178dc6 0x5400b401d8dd6 0x140098001007e 0x560088013003a) (w 0x34c0358a1d05c1 0x1e9c4c2886f0f32 0xc12980470f96 0x4400980050036)) (q (w 0x5541344015802a 0xbe40318354803b 0xdcc012832d0792 0x14dc2b28295036a) (w 0x161c22e804c803f 0x17f449c85f9003e 0x7e25c84110bf6 0x65c03180910051))) (q (q (w 0x474012860701b6 0x159414a81b508aa 0x18743f9861f0a6e 0x94c17086230d0e) (w 0xa6413588488043 0x115400c8025052a 0x161c22e847500f2 0x203c3f9801f0042)) (q (w 0x1a1c31088cd0c3a 0x6612982e10c46 0x7e1e1850f1691 0x1fcc0d889cb125d) (w 0xaec00e4021901e 0x1a1c00f80210032 0xb8430e861f0c46 0x1e7c37884510e1a)))))))) (q (q (q (q (q (w 0xc00887ad0f9e 0x5407b80070002 0x1412980130b02 0x1ac0898a528033) (w 0x94c2c080f70f3e 0x440098007000a 0x152a002c0150032 0x135400440118006)) (q (w 0x4008806d0f6a 0x140434001800a 0x1ee2000c0010006 0x16f44dc400984a2) (w 0x8c00040118192 0x143dc87d50003 0x4c5a280368027 0x11c00440138006))) (q (q (w 0x400986a90a9a 0x3cc3d64001800a 0x2605987c2800b 0x1eea009c6270061) (w 0x10b200ac7b9009e 0x66379807d02fa 0x644e4802d0101 0x13c379807d0f76)) (q (w 0x1a8400980010006 0x400d80090aa6 0x1a401d81f88027 0x1f42428595001e) (w 0x6c004807b0de2 0x400987d70f72 0x422880088033 0xc044e1401d8036)))) (q (q (q (w 0x4cc0018001000a 0x32c0098019003a 0x4e0008003000a 0x4a00cc0cb0009) (w 0x79c00440138046 0x1f5400940098dd2 0x7e40a1800a803b 0x165400780cd00ce)) (q (w 0x6c00484b9090a 0x1f2a005c0010fae 0x743eb800b013e 0x2600d80010012) (w 0x2e378804f0de5 0x52007c04f0d75 0xc000800b0012 0x2600180010032))) (q (q (w 0x2e208800101aa 0x1f5c3cf812f0085 0x400980090016 0x24442fb80e48017) (w 0x2c00cc06b002b 0x1f2a005c0090026 0x3c0048013025e 0x7600180010016)) (q (w 0x1ac02f87ef0065 0x18740a38011072a 0xfa408d8911002a 0x3c3dc801d0972) (w 0x1400480130016 0x29e2002c0030002 0x6c00087c500e2 0x4bc3de4009800a))))) (q (q (q (w 0x1ba40098005000e 0x1bca004c01b0012 0x14004800100e6 0xcbc05f861c8017) (w 0x1bac007c25305c2 0x1440098485000e 0x4600280090016 0x1c00ec12f0f99)) (q (w 0x400980050022 0xac4b58014803f 0x9d200ac13b0b2e 0x1e62010c793175e) (w 0x18d42428007001e 0x4c0028009003e 0x8e0358902801f 0x8c0db82ff1385))) (q (q (w 0x15340038021001e 0x18d400a82530266 0x140048011003e 0x5a001c0030026) (w 0x14456986eb001a 0x25c04a800b0b2e 0x153400380130036 0x72001c003000a)) (q (w 0xc00280070002 0x643cc40018026 0x165c5698003025e 0x1c00980090002) (w 0xa 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h16 h27 h28 h32 h44 h52 h56 h58 h59 h64 h91 h108 h110 h114 h120 h122 h123 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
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
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u32 (R u27 (R u15 Z1559 15) 27) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2596662 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u85 Z1065 85),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3563⟩,⟨Z183,Z1316,Z2411,Z3826⟩,⟨Z503,(R Z1735 u50 50),(R (R Z2778 u50 50) u62 62),Z3950⟩,⟨Z830,(R u101 (R Z1904 u69 69) 101),Z3211,Z4090⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1107 85),Z2214,Z3616⟩,⟨Z372,Z1436,(R Z2486 u108 108),Z3864⟩,⟨(R u27 Z528 27),Z1774,(R Z2855 u120 120),Z3993⟩,⟨(R u114 Z922 114),(R u37 Z1961 37),Z3319,Z4113⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1171 85),(R u126 (R u110 Z2361 110) 126),Z3661⟩,⟨(R u65 Z447 65),(R u32 Z1514 32),(R (R Z2618 u52 52) u59 59),Z3905⟩,⟨Z594,Z1811,(R u121 Z2940 121),Z4017⟩,⟨Z968,Z2016,Z3388,Z4136⟩⟩,⟨⟨Z156,Z1235,Z2385,Z3756⟩,⟨Z480,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),Z2683,Z3927⟩,⟨(R Z692 u16 16),(R Z1866 u108 108),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4040⟩,⟨Z1023,Z2055,Z3491,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1073 85),(R u110 Z2148 110),Z3569⟩,⟨Z187,(R Z1336 u122 122),Z2420,Z3830⟩,⟨Z512,(R u114 Z1752 114),(R u56 Z2811 56),Z3955⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1911 37),(R (R (R Z3236 u31 31) u59 59) u64 64),Z4094⟩⟩,⟨⟨Z61,(R u21 Z1130 21),(R (R Z2221 u108 108) u123 123),Z3620⟩,⟨Z399,(R (R Z1445 u91 91) u96 96),(R u114 Z2579 114),Z3881⟩,⟨(R u27 Z532 27),Z1787,(R u56 Z2875 56),Z3997⟩,⟨(R u114 Z927 114),(R u37 Z1974 37),Z3325,Z4118⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1190 32),(R u126 (R u110 Z2367 110) 126),Z3680⟩,⟨Z463,(R u126 Z1533 126),Z2630,Z3909⟩,⟨Z612,Z1818,(R u121 Z2944 121),Z4023⟩,⟨(R Z983 u91 91),(R u56 Z2023 56),Z3417,Z4149⟩⟩,⟨⟨Z160,(R u57 (R u27 Z1248 27) 57),(R u15 Z2389 15),Z3761⟩,⟨Z488,(R u37 (R u1 Z1672 1) 37),Z2693,Z3931⟩,⟨(R (R Z697 u16 16) u46 46),(R u37 Z1873 37),(R u126 (R u121 Z3132 121) 126),Z4045⟩,⟨Z1033,(R u57 Z2067 57),Z3505,Z1033⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1078 21),Z2170,Z3575⟩,⟨Z264,(R Z1340 u122 122),Z2435,Z3835⟩,⟨(R u15 Z517 15),Z1756,(R u56 Z2815 56),Z3981⟩,⟨(R u85 (R u65 Z875 65) 85),(R u110 (R u101 Z1936 101) 110),(R Z3263 u123 123),Z4102⟩⟩,⟨⟨(R u65 Z68 65),(R Z1154 u31 31),(R u110 (R u101 Z2304 101) 110),Z3649⟩,⟨Z404,(R Z1470 u31 31),(R (R u114 Z2589 114) u122 122),Z3885⟩,⟨(R (R Z564 u79 79) u91 91),Z1797,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4003⟩,⟨(R u27 Z941 27),(R u101 Z1987 101),Z3331,Z4124⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1199 32),(R u126 (R u110 Z2371 110) 126),Z3713⟩,⟨Z471,(R u126 Z1545 126),(R Z2644 u123 123),Z3915⟩,⟨(R Z616 u108 108),Z1831,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4028⟩,⟨Z992,(R u56 Z2030 56),Z3436,Z4157⟩⟩,⟨⟨Z174,(R u121 Z1280 121),Z2394,Z3784⟩,⟨Z495,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2719 21) 37),Z3937⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R u37 Z1880 37),(R u121 Z3150 121),Z4080⟩,⟨Z1039,(R u121 Z2096 121),Z3514,Z1039⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1085 21),(R (R Z2193 u44 44) u59 59),Z3591⟩,⟨Z288,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3860⟩,⟨Z521,Z1765,Z2850,Z3989⟩,⟨Z897,(R u110 (R u101 Z1940 101) 110),(R u126 Z3302 126),Z4107⟩⟩,⟨⟨Z87,(R u85 Z1166 85),(R u101 Z2313 101),Z3654⟩,⟨(R u1 Z411 1),(R u32 Z1501 32),Z2594,Z3898⟩,⟨(R (R Z589 u28 28) u44 44),Z1801,(R u57 Z2926 57),Z4011⟩,⟨Z946,(R u101 Z1997 101),Z3341,Z4130⟩⟩,⟨⟨Z149,Z1214,(R u126 (R u110 Z2375 110) 126),Z3719⟩,⟨Z475,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R u114 Z2676 114),Z3921⟩,⟨(R Z643 u5 5),(R (R Z1843 u44 44) u52 52),Z3096,Z4036⟩,⟨(R (R Z1014 u28 28) u52 52),Z2046,Z3458,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨Z178,(R (R Z1310 u28 28) u58 58),(R u15 Z2400 15),Z3792⟩,⟨Z499,Z1723,(R u101 (R u85 Z2745 85) 101),Z3943⟩,⟨Z816,(R u101 Z1892 101),(R u126 Z3199 126),Z4084⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2109 121),Z3522,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1066 85),(R (R Z2141 u44 44) u58 58),Z3564⟩,⟨Z184,Z1325,Z2413,Z3827⟩,⟨Z505,Z1749,(R u126 (R u114 Z2796 114) 126),Z3951⟩,⟨(R u21 (R u1 Z836 1) 21),Z1905,(R (R Z3232 u59 59) u64 64),Z4091⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1109 85),(R (R Z2217 u108 108) u123 123),Z3617⟩,⟨(R Z377 u16 16),Z1440,Z2488,Z3868⟩,⟨(R u27 (R u15 Z529 15) 27),Z1775,(R Z2856 u120 120),Z3994⟩,⟨Z923,(R u37 Z1969 37),Z3321,Z4114⟩⟩,⟨⟨(R u1 Z102 1),Z1182,(R u110 Z2362 110),Z3665⟩,⟨Z459,Z1517,(R (R Z2619 u52 52) u59 59),Z3906⟩,⟨Z597,Z1813,(R u121 Z2941 121),Z4020⟩,⟨Z969,(R u56 Z2017 56),Z3395,Z4138⟩⟩,⟨⟨Z157,(R u57 (R u27 Z1239 27) 57),(R u15 Z2386 15),Z3758⟩,⟨Z481,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u114 Z2687 114),Z3928⟩,⟨(R (R Z693 u16 16) u46 46),(R Z1868 u108 108),(R (R Z3104 u108 108) u122 122),Z4041⟩,⟨Z1026,(R Z2058 u120 120),Z3495,Z1026⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 (R Z1075 u69 69) 85),Z2152,Z3570⟩,⟨Z191,(R Z1337 u122 122),Z2425,Z3831⟩,⟨(R u15 Z513 15),Z1753,(R u56 Z2812 56),Z3956⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1932 101),(R Z3258 u123 123),Z4097⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1133 21),(R Z2222 u123 123),Z3632⟩,⟨Z400,Z1447,(R u114 Z2580 114),Z3882⟩,⟨Z542,Z1788,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3998⟩,⟨(R u114 Z929 114),Z1983,Z3327,Z4119⟩⟩,⟨⟨(R u65 Z118 65),(R u56 (R u32 Z1191 32) 56),(R u110 Z2368 110),Z3707⟩,⟨Z466,(R u126 Z1536 126),Z2636,Z3911⟩,⟨(R Z613 u108 108),Z1819,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4024⟩,⟨(R Z988 u91 91),(R u56 Z2025 56),Z3432,Z4151⟩⟩,⟨⟨Z161,(R u57 (R u27 Z1251 27) 57),Z2390,Z3762⟩,⟨Z489,(R u37 (R u1 Z1677 1) 37),Z2700,Z3933⟩,⟨(R u110 Z710 110),(R u37 Z1875 37),(R u126 (R u121 Z3137 121) 126),Z4047⟩,⟨Z1036,(R u57 Z2070 57),Z3508,Z1036⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1080 21),Z2181,Z3577⟩,⟨(R Z270 u5 5),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3854⟩,⟨(R u27 (R u15 Z518 15) 27),(R u114 Z1757 114),Z2823,Z3982⟩,⟨Z883,(R u101 Z1937 101),(R u126 Z3291 126),Z4103⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1156 85),(R u110 (R u101 Z2307 101) 110),Z3651⟩,⟨Z405,(R u85 Z1475 85),(R (R u114 Z2591 114) u122 122),Z3886⟩,⟨Z565,Z1798,(R u57 Z2923 57),Z4004⟩,⟨Z943,(R u101 Z1988 101),Z3333,Z4126⟩⟩,⟨⟨(R u65 Z130 65),(R u56 (R u32 Z1200 32) 56),(R u126 (R u110 Z2372 110) 126),Z3715⟩,⟨Z472,(R u126 Z1546 126),(R Z2645 u123 123),Z3917⟩,⟨(R Z617 u108 108),(R (R Z1839 u44 44) u52 52),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4029⟩,⟨Z1001,(R u56 Z2031 56),Z3437,Z4160⟩⟩,⟨⟨Z175,(R Z1282 u91 91),(R u15 Z2395 15),Z3787⟩,⟨Z496,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2720 21) 37),Z3939⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R u37 (R Z1888 u5 5) 37),(R u126 Z3186 126),Z4081⟩,⟨Z1041,(R u121 Z2100 121),Z3515,Z1041⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1103 85),(R (R Z2194 u44 44) u59 59),Z3602⟩,⟨Z300,(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3861⟩,⟨(R u27 Z522 27),Z1770,Z2851,Z3990⟩,⟨(R Z906 u50 50),Z1958,(R (R Z3315 u96 96) u120 120),Z4108⟩⟩,⟨⟨Z88,(R u85 Z1167 85),(R u110 Z2356 110),Z3656⟩,⟨(R u1 Z417 1),(R u32 Z1503 32),Z2613,Z3899⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1808,(R u57 Z2927 57),Z4012⟩,⟨(R u27 Z954 27),(R u101 Z1998 101),Z3351,Z4132⟩⟩,⟨⟨Z150,Z1220,(R u110 Z2377 110),Z3721⟩,⟨Z477,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u114 Z2677 114),Z3922⟩,⟨Z671,(R (R Z1844 u44 44) u52 52),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4037⟩,⟨(R (R Z1015 u28 28) u52 52),Z2048,Z3465,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨Z180,(R (R Z1311 u28 28) u58 58),(R u15 Z2401 15),Z3813⟩,⟨Z500,Z1725,(R u101 (R u85 Z2746 85) 101),Z3944⟩,⟨Z818,(R u101 Z1894 101),(R u126 (R u110 Z3200 110) 126),Z4085⟩,⟨(R u85 Z1060 85),Z2112,Z3524,(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1068 85),(R (R Z2142 u46 46) u58 58),Z3566⟩,⟨Z185,Z1328,Z2414,Z3828⟩,⟨Z506,(R u114 Z1750 114),(R u126 (R u114 Z2797 114) 126),Z3952⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1906 37),(R (R (R Z3233 u31 31) u59 59) u64 64),Z4092⟩⟩,⟨⟨(R u1 Z44 1),Z1128,(R (R Z2219 u108 108) u123 123),Z3618⟩,⟨(R Z378 u16 16),(R (R Z1441 u91 91) u96 96),(R u121 (R u114 Z2516 114) 121),Z3875⟩,⟨(R u15 Z530 15),Z1782,(R u56 Z2863 56),Z3995⟩,⟨(R u114 Z924 114),(R u37 Z1971 37),Z3322,Z4115⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1187 32),(R u126 (R u110 Z2365 110) 126),Z3668⟩,⟨Z460,(R Z1525 u62 62),(R Z2620 u59 59),Z3907⟩,⟨Z599,Z1814,(R u121 Z2942 121),Z4021⟩,⟨Z972,(R u56 Z2019 56),Z3399,Z4140⟩⟩,⟨⟨Z158,(R u57 Z1242 57),Z2387,Z3759⟩,⟨Z484,Z1659,(R u114 Z2688 114),Z3929⟩,⟨(R (R Z694 u16 16) u46 46),(R Z1869 u108 108),(R u57 Z3117 57),Z4043⟩,⟨Z1029,(R Z2061 u120 120),Z3500,Z1029⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1076,(R u110 Z2161 110),Z3572⟩,⟨Z261,(R Z1338 u122 122),(R Z2430 u79 79),Z3832⟩,⟨(R u27 Z515 27),(R u114 Z1754 114),(R u56 Z2813 56),Z3958⟩,⟨(R u85 (R u65 Z868 65) 85),(R u110 (R u101 Z1933 101) 110),(R Z3259 u123 123),Z4098⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1141 21),Z2276,Z3644⟩,⟨Z401,(R u21 Z1452 21),(R u114 Z2583 114),Z3883⟩,⟨Z547,Z1791,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3999⟩,⟨Z930,(R u101 Z1985 101),Z3328,Z4121⟩⟩,⟨⟨(R u65 Z126 65),(R u56 Z1195 56),(R u126 (R u110 Z2369 110) 126),Z3708⟩,⟨Z469,Z1543,(R Z2641 u123 123),Z3912⟩,⟨(R Z614 u108 108),Z1822,Z3052,Z4025⟩,⟨Z989,(R u56 Z2028 56),Z3433,Z4153⟩⟩,⟨⟨Z164,(R u121 Z1268 121),(R u15 Z2391 15),Z3763⟩,⟨Z491,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2710 21) 37),Z3934⟩,⟨Z718,(R u37 Z1876 37),(R u126 (R u121 Z3138 121) 126),Z4049⟩,⟨Z1037,(R u57 Z2074 57),Z3510,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1081 21),Z2188,Z3578⟩,⟨Z284,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3858⟩,⟨(R u15 Z519 15),(R u114 Z1758 114),Z2824,Z3983⟩,⟨Z894,(R u101 Z1938 101),(R u126 Z3293 126),Z4104⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1158 85),(R u110 (R u101 Z2310 101) 110),Z3652⟩,⟨Z406,(R u85 Z1484 85),(R (R u114 Z2592 114) u122 122),Z3895⟩,⟨(R (R Z586 u16 16) u28 28),Z1799,(R u57 Z2924 57),Z4007⟩,⟨(R u27 Z944 27),(R u101 Z1995 101),Z3337,Z4127⟩⟩,⟨⟨Z139,(R u56 Z1201 56),(R u110 Z2373 110),Z3716⟩,⟨Z473,(R Z1547 u96 96),(R Z2646 u123 123),Z3918⟩,⟨(R u15 Z621 15),(R Z1841 u52 52),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4031⟩,⟨(R (R Z1011 u28 28) u52 52),Z2042,Z3439,Z4161⟩⟩,⟨⟨Z176,Z1288,(R u15 Z2398 15),Z3789⟩,⟨Z497,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2736 85) 101),Z3941⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R u101 Z1889 101),(R u126 (R u110 Z3187 110) 126),Z4082⟩,⟨(R u21 Z1044 21),(R u121 Z2102 121),Z3519,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1104 85),(R (R Z2195 u44 44) u59 59),Z3614⟩,⟨(R Z323 u5 5),Z1434,(R u110 Z2465 110),Z3862⟩,⟨(R u27 (R u15 Z524 15) 27),Z1771,Z2852,Z3991⟩,⟨(R Z908 u50 50),(R u37 Z1959 37),Z3317,Z4109⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1168 85),(R u126 (R u110 Z2358 110) 126),Z3658⟩,⟨(R u65 Z434 65),(R u32 Z1511 32),(R (R Z2615 u52 52) u59 59),Z3900⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1809,(R u57 Z2928 57),Z4015⟩,⟨(R u27 Z956 27),(R u101 Z2000 101),Z3352,Z4134⟩⟩,⟨⟨Z151,(R (R Z1230 u96 96) u120 120),Z2382,Z3722⟩,⟨Z478,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),Z2681,Z3923⟩,⟨Z677,Z1848,(R (R Z3100 u122 122) u123 123),Z4038⟩,⟨Z1017,Z2050,Z3467,Z1017⟩⟩,⟨⟨Z181,(R (R Z1312 u28 28) u58 58),(R u15 Z2402 15),Z3816⟩,⟨Z501,Z1727,Z2753,Z3948⟩,⟨Z821,(R u101 Z1895 101),(R u126 (R u110 Z3204 110) 126),Z4086⟩,⟨(R u85 Z1061 85),Z2117,Z3525,(R u85 Z1061 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1069 85),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3568⟩,⟨Z186,Z1331,Z2416,Z3829⟩,⟨Z507,Z1751,Z2806,Z3954⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1908 37),(R (R (R Z3234 u31 31) u59 59) u64 64),Z4093⟩⟩,⟨⟨(R u1 Z45 1),Z1129,(R (R Z2220 u108 108) u123 123),Z3619⟩,⟨(R Z379 u16 16),(R (R Z1442 u91 91) u96 96),(R u114 Z2577 114),Z3880⟩,⟨(R u27 (R u15 Z531 15) 27),Z1785,(R u56 Z2869 56),Z3996⟩,⟨(R u114 Z925 114),(R u37 Z1972 37),Z3323,Z4117⟩⟩,⟨⟨(R u65 Z116 65),(R u56 Z1189 56),(R u110 Z2366 110),Z3670⟩,⟨Z462,Z1532,Z2626,Z3908⟩,⟨Z603,Z1817,(R u121 Z2943 121),Z4022⟩,⟨Z981,Z2022,Z3412,Z4148⟩⟩,⟨⟨Z159,(R u57 Z1245 57),Z2388,Z3760⟩,⟨Z486,(R u37 (R u1 Z1666 1) 37),(R u114 Z2689 114),Z3930⟩,⟨(R (R Z695 u16 16) u46 46),(R Z1870 u108 108),(R u57 Z3118 57),Z4044⟩,⟨Z1031,Z2064,Z3501,Z1031⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1077 21),(R (R Z2167 u108 108) u122 122),Z3574⟩,⟨Z262,(R Z1339 u122 122),(R Z2432 u79 79),Z3833⟩,⟨Z516,(R u114 Z1755 114),(R u56 Z2814 56),Z3960⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1934 101),(R Z3260 u123 123),Z4101⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1142 21),(R u37 Z2291 37),Z3645⟩,⟨Z402,(R u21 Z1456 21),(R (R u114 Z2588 114) u122 122),Z3884⟩,⟨(R (R Z559 u79 79) u91 91),Z1796,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4000⟩,⟨Z936,(R u101 Z1986 101),Z3330,Z4123⟩⟩,⟨⟨(R u65 Z128 65),(R u56 (R u32 Z1197 32) 56),(R u110 Z2370 110),Z3712⟩,⟨Z470,(R u126 Z1544 126),(R Z2642 u123 123),Z3913⟩,⟨(R Z615 u108 108),Z1825,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4027⟩,⟨Z990,Z2029,Z3434,Z4156⟩⟩,⟨⟨Z172,(R u121 Z1271 121),(R u15 Z2392 15),Z3764⟩,⟨Z492,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2716 21) 37),Z3935⟩,⟨(R u15 Z742 15),(R u37 Z1879 37),(R u121 Z3143 121),Z4079⟩,⟨Z1038,(R u121 Z2093 121),Z3512,Z1038⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1083 21),(R (R Z2191 u44 44) u59 59),Z3579⟩,⟨Z287,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3859⟩,⟨(R u27 Z520 27),Z1760,Z2849,Z3984⟩,⟨Z895,(R u110 (R u101 Z1939 101) 110),Z3296,Z4105⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1159 85),(R u110 (R u101 Z2311 101) 110),Z3653⟩,⟨(R u1 Z408 1),Z1500,(R (R u114 Z2593 114) u122 122),Z3896⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1800,(R u57 Z2925 57),Z4008⟩,⟨(R u27 Z945 27),(R u101 Z1996 101),Z3339,Z4128⟩⟩,⟨⟨Z141,(R u56 (R u32 Z1202 32) 56),(R u126 (R u110 Z2374 110) 126),Z3718⟩,⟨Z474,(R (R (R Z1600 u79 79) u91 91) u96 96),(R u114 Z2675 114),Z3920⟩,⟨(R u15 Z622 15),(R (R Z1842 u44 44) u52 52),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4033⟩,⟨(R (R Z1013 u28 28) u52 52),Z2044,Z3447,Z4166⟩⟩,⟨⟨Z177,Z1305,Z2399,Z3791⟩,⟨Z498,Z1712,(R u101 (R u85 Z2742 85) 101),Z3942⟩,⟨Z814,(R u101 Z1890 101),(R u126 (R u110 Z3198 110) 126),Z4083⟩,⟨(R u21 Z1046 21),(R u121 Z2106 121),Z3521,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1106 85),(R Z2196 u59 59),Z3615⟩,⟨(R (R Z352 u69 69) u79 79),Z1435,(R u110 Z2477 110),Z3863⟩,⟨(R u15 Z525 15),Z1773,(R Z2853 u120 120),Z3992⟩,⟨Z920,(R u37 Z1960 37),Z3318,Z4111⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1170 85),(R u110 Z2359 110),Z3660⟩,⟨(R u65 Z446 65),(R u32 Z1512 32),(R (R Z2616 u52 52) u59 59),Z3901⟩,⟨Z592,Z1810,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4016⟩,⟨Z959,Z2011,Z3378,Z4135⟩⟩,⟨⟨Z155,(R (R Z1232 u96 96) u120 120),Z2383,Z3724⟩,⟨Z479,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2682,Z3926⟩,⟨Z688,(R Z1865 u108 108),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4039⟩,⟨Z1020,Z2052,Z3488,Z1020⟩⟩,⟨⟨Z182,(R (R Z1314 u28 28) u58 58),Z2409,Z3823⟩,⟨Z502,Z1730,(R u56 Z2769 56),Z3949⟩,⟨(R (R Z826 u79 79) u96 96),(R u101 Z1898 101),(R u126 (R Z3206 u122 122) 126),Z4089⟩,⟨(R u85 Z1064 85),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3540,(R u85 Z1064 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
