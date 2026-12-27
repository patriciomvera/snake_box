import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2715667 : Store4 := (node (node (node (node (node (lf 57349) (lf 1433647) (lf 139103322218701) (lf 3440961)) (node (lf 44533509398537) (lf 1126004372998078618) (lf 125909249589412) (lf 3375485)) (node (lf 14429659287) (lf 127008023044231) (lf 140753461969072) (lf 2031651)) (node (lf 303139) (lf 5704933395) (lf 17249050849) (lf 14227955796))) (node (node (lf 4630814725) (lf 1369121227842879504) (lf 69825364451415) (lf 3375445)) (node (lf 1220629) (lf 4228309039) (lf 127008761233574) (lf 9664225296)) (node (lf 153933305774088) (lf 12175328519692063703106) (lf 17181909208) (lf 17047027838)) (node (lf 125906229436549) (lf 121510330671253) (lf 3482023) (lf 15772418144))) (node (node (lf 11208302727) (lf 12550824083) (lf 14967038159) (lf 3375457)) (node (lf 83418980840616371454885892) (lf 581699) (lf 13429788191944845393964) (lf 117657945423896)) (node (lf 120409073885339) (lf 15906480325) (lf 9372081034554964132026) (lf 116560447045686)) (node (lf 127005875298439) (lf 999917878962176150) (lf 3473689) (lf 2031851))) (node (node (lf 84122371432581) (lf 11437260579116744491030) (lf 9445746397716005126304) (lf 3424615)) (node (lf 7822122132367603810436) (lf 117111747289221) (lf 17114718439) (lf 123155772080156)) (node (lf 12819062935) (lf 16040845519) (lf 141304358985919) (lf 15301640259)) (node (lf 1532077) (lf 1117012018962530456) (lf 3178801) (lf 1532077)))) (node (node (node (lf 1597573) (lf 4228243495) (lf 121510330736797) (lf 3375433)) (node (lf 7674638256168252850316) (lf 8389091381) (lf 61029942616103) (lf 3506557)) (node (lf 12282159251) (lf 7047012421) (lf 1007667) (lf 12215189558)) (node (lf 1351717) (lf 14698586323) (lf 3187075) (lf 139652204838996))) (node (node (lf 10000375941) (lf 11879686289) (lf 140202833862875) (lf 3490133)) (node (lf 46731190509587) (lf 69823216672815) (lf 893035) (lf 15771762704)) (node (lf 119307280490633) (lf 1925325) (lf 17181909208) (lf 116560312827956)) (node (lf 30239724199943) (lf 990909030104334484) (lf 3211535) (lf 126459138850916))) (node (node (lf 11208417415) (lf 1387137825643986964) (lf 1843297) (lf 3514795)) (node (lf 117108525670547) (lf 1630403) (lf 16980484301) (lf 10201423896)) (node (lf 1946378261) (lf 8707854109071898083468) (lf 1153060609606910172) (lf 126456051843126)) (node (lf 97318121824421) (lf 123709622509781) (lf 3178789) (lf 17047576702))) (node (node (lf 86321394720901) (lf 100617260679318) (lf 6913040483) (lf 3309933)) (node (lf 30238247673863) (lf 1026932878448541828) (lf 17114718383) (lf 15771861020)) (node (lf 999903581619568782) (lf 6510223439) (lf 1153061709118554302) (lf 1597547)) (node (lf 1925307) (lf 12765696389844703002650) (lf 3391797) (lf 1925307)))) (node (node (node (lf 106662426886276) (lf 12819243183) (lf 8265136760400524181660) (lf 3490121)) (node (lf 1812111379) (lf 368669) (lf 13208364209916567371814) (lf 3408255)) (node (lf 14429642887) (lf 7047094341) (lf 1666398938913718322) (lf 14362673238)) (node (lf 99517413531813) (lf 14698569875) (lf 3252619) (lf 14362173526))) (node (node (lf 13221798021) (lf 3959873587) (lf 15101321431) (lf 3424599)) (node (lf 46731190542357) (lf 12819292335) (lf 1941739) (lf 85772107743256)) (node (lf 972861642219094152) (lf 1794243) (lf 8523833435) (lf 126455917625396)) (node (lf 10847144907794593103878) (lf 1540282755446358086) (lf 3277077) (lf 138553766936676))) (node (node (lf 1122313) (lf 99517749035156) (lf 193520556818512) (lf 3375461)) (node (lf 117108525703317) (lf 5704884293) (lf 139104127393965) (lf 139648178307096)) (node (lf 8117288054694580748428) (lf 7449731143) (lf 140754468831452) (lf 138550679928886)) (node (lf 96768366002340) (lf 123709622509721) (lf 3227943) (lf 96768366002340))) (node (node (lf 918828891648401540) (lf 516155) (lf 1876069) (lf 3482023)) (node (lf 47832446984199) (lf 6912925767) (lf 17248936173) (lf 1376291)) (node (lf 10805813393) (lf 15101206735) (lf 141304359002361) (lf 16912449603)) (node (lf 7315234853) (lf 139103322218715) (lf 3408183) (lf 7315234853)))) (node (node (node (lf 4630585349) (lf 16040583343) (lf 69825498701915) (lf 3244363)) (node (lf 14161191059) (lf 11658900732827557789724) (lf 127008828350631) (lf 83572547584016)) (node (lf 1261021641035644936) (lf 1477237857080344584) (lf 1859795) (lf 1376363)) (node (lf 125906229469349) (lf 186922681647124) (lf 3326211) (lf 139652339056726))) (node (node (lf 2617319431) (lf 12550840499) (lf 140202699612375) (lf 3391835)) (node (lf 46731190509573) (lf 1144019321196298414) (lf 1941613) (lf 100065759117336)) (node (lf 10537361555) (lf 7315529805) (lf 16980598971) (lf 138550545711156)) (node (lf 100616656707719) (lf 119311441748167) (lf 3293463) (lf 16644882534))) (node (node (lf 1677860873) (lf 1396149973036711974) (lf 141302345474265) (lf 3506533)) (node (lf 99516339626117) (lf 6778560517) (lf 69826438291503) (lf 10469531676)) (node (lf 990879889489035404) (lf 16040730831) (lf 1720444884831944766) (lf 14362001475)) (node (lf 96768365985928) (lf 136903762026649) (lf 3244331) (lf 96768365985928))) (node (node (lf 13892722831) (lf 12819325083) (lf 13134568226422339960868) (lf 3252619)) (node (lf 100615582834835) (lf 56630687883271) (lf 140753462198480) (lf 14227767331)) (node (lf 15100813457) (lf 15101206673) (lf 141304358969569) (lf 117661971955796)) (node (lf 11611185293) (lf 139103053766813) (lf 3277117) (lf 11611185293))))) (node (node (node (node (lf 9518817198302440767492) (lf 3288719399) (lf 123709890863261) (lf 3506497)) (node (lf 10035389073414974177288) (lf 483381) (lf 129757741613220) (lf 3391869)) (node (lf 100615582834823) (lf 963883583311200390) (lf 140753327751344) (lf 16912449571)) (node (lf 319523) (lf 6107619411) (lf 17249018081) (lf 15772319828))) (node (node (lf 10000343173) (lf 11879702697) (lf 69825364418639) (lf 3391829)) (node (lf 15944596496403) (lf 8523341879) (lf 130857387475110) (lf 116557896908816)) (node (lf 119307280507029) (lf 1695949) (lf 2097401) (lf 100067638165556)) (node (lf 1026919682631073957) (lf 990910679573217476) (lf 3514795) (lf 16644833376))) (node (node (lf 13355786375) (lf 837769598330101906) (lf 17114587351) (lf 3408225)) (node (lf 86321931657363) (lf 680003) (lf 16980484325) (lf 123155503644696)) (node (lf 14698111123) (lf 13758931085) (lf 2072701) (lf 117659958689846)) (node (lf 819750800968704134) (lf 972895731106496662) (lf 3490073) (lf 16912449643))) (node (node (lf 92918464454789) (lf 105015642841255) (lf 9445746397715736690848) (lf 3457383)) (node (lf 1237015) (lf 125907840311429) (lf 16040911055) (lf 125354795368476)) (node (lf 855771900466610318) (lf 16040714383) (lf 141304358887647) (lf 15302418532)) (node (lf 1925293) (lf 1117015867454570648) (lf 3211569) (lf 1925293)))) (node (node (node (lf 1204359) (lf 7449468967) (lf 139103053717661) (lf 3408201)) (node (lf 7674638256168252850312) (lf 434221) (lf 61029808365639) (lf 3539325)) (node (lf 14429642899) (lf 4765294601) (lf 811091) (lf 1376323)) (node (lf 55528894341157) (lf 14295916691) (lf 3195139) (lf 123159664394326))) (node (node (lf 13221601413) (lf 11879653521) (lf 15101321435) (lf 3539285)) (node (lf 46732801122323) (lf 12819325111) (lf 909419) (lf 16644177936)) (node (lf 720660063086346376) (lf 1695939) (lf 2056315) (lf 117659824472116)) (node (lf 56628540203047) (lf 990910679573102740) (lf 3522833) (lf 15301697636))) (node (node (lf 13355901063) (lf 12148162724) (lf 193520556818512) (lf 3539297)) (node (lf 117110136283283) (lf 1728707) (lf 16980484269) (lf 15771828248)) (node (lf 86322065875085) (lf 5436465223) (lf 140754468946156) (lf 12214689846)) (node (lf 92919941079177) (lf 136903762043093) (lf 3309861) (lf 16913465468))) (node (node (lf 95118293082253) (lf 104465886920854) (lf 106993846205060452603936802) (lf 3211631)) (node (lf 47830433718279) (lf 1630279) (lf 140203773452495) (lf 16644276252)) (node (lf 999903581619536014) (lf 6510223437) (lf 1153061709118423230) (lf 1925315)) (node (lf 128655344124076) (lf 14967087323) (lf 3506485) (lf 128655344124076)))) (node (node (node (lf 1089541) (lf 12819226791) (lf 9298167940976811278492) (lf 3539273)) (node (lf 5570224147) (lf 1024045) (lf 13208337187768711561254) (lf 3441023)) (node (lf 14429905047) (lf 7047094281) (lf 2056419) (lf 15033761888)) (node (lf 95119098552453) (lf 8043744303020015894674) (lf 3260675) (lf 15772336214))) (node (node (lf 7231862348606289805445) (lf 3691405331) (lf 140202833862863) (lf 3473751)) (node (lf 29138736029701) (lf 140200551833775) (lf 1958123) (lf 10200834072)) (node (lf 972865490711134344) (lf 1053962173398220994) (lf 8523833403) (lf 12080472116)) (node (lf 100617059377319) (lf 1540282755446358038) (lf 3162391) (lf 139653278580836))) (node (node (lf 1677795335) (lf 12148048020) (lf 23623114832) (lf 3391845)) (node (lf 99516071190661) (lf 6778626117) (lf 9298226494919463764140) (lf 11275567132)) (node (lf 990879889489084564) (lf 7449862223) (lf 2089087) (lf 139650191573046)) (node (lf 792726454291169416) (lf 136903762043033) (lf 3309863) (lf 792726454291169416))) (node (node (lf 1216014783430647814) (lf 483379) (lf 13134568226422340206660) (lf 3359091)) (node (lf 10256777027746147745798) (lf 5839052807) (lf 16040960177) (lf 12080021539)) (node (lf 15100813469) (lf 14027448465) (lf 17249067261) (lf 16913031292)) (node (lf 892973) (lf 123709890977949) (lf 3424567) (lf 892973)))) (node (node (node (lf 1409392645) (lf 16040452239) (lf 53332690001999) (lf 3260747)) (node (lf 12013756563) (lf 1564735) (lf 131407143297191) (lf 11275468816)) (node (lf 153933305790484) (lf 1477237857751449608) (lf 1859763) (lf 1925288)) (node (lf 125905424130181) (lf 1531270608053633044) (lf 3350935) (lf 125359358771296))) (node (node (lf 2617434119) (lf 12148170899) (lf 14967070935) (lf 3490139)) (node (lf 46732801187861) (lf 21475344432) (lf 68726792429645) (lf 10201096216)) (node (lf 12550643867) (lf 7315497029) (lf 17114816731) (lf 139650057355316)) (node (lf 127005875314855) (lf 119311441649815) (lf 3375385) (lf 138553901154406))) (node (node (lf 84122371432583) (lf 1396149973036711958) (lf 9445746397716005191888) (lf 3539301)) (node (lf 117108525670533) (lf 55531042086981) (lf 69826438094895) (lf 13087506460)) (node (lf 10805797015) (lf 14966972615) (lf 1720444884026638398) (lf 14362894422)) (node (lf 876591) (lf 136904298930329) (lf 3260715) (lf 876591))) (node (node (lf 11745222791) (lf 16845889723) (lf 130307497435301) (lf 3449251)) (node (lf 118207768879251) (lf 127008023109831) (lf 140753462198448) (lf 14362001443)) (node (lf 88521223381137) (lf 1728595) (lf 17249067233) (lf 123159530176596)) (node (lf 15906218149) (lf 123709890928845) (lf 3350935) (lf 15906218149))))) (node (node (node (node (lf 1106053) (lf 4228259887) (lf 139103322218653) (lf 3522881)) (node (lf 6493974569610265067656) (lf 483357) (lf 1892455) (lf 3416479)) (node (lf 118207768879239) (lf 1035941177349128326) (lf 1007715) (lf 17046683683)) (node (lf 417827) (lf 5839151123) (lf 1157564759124410592) (lf 16644735060))) (node (node (lf 11074084997) (lf 11879702673) (lf 12913153249393756520526) (lf 3424597)) (node (lf 29138736029715) (lf 8523341871) (lf 1071983720075411622) (lf 117657408552976)) (node (lf 119307817394327) (lf 1679555) (lf 17181909208) (lf 12080144436)) (node (lf 1026919682631049348) (lf 990910679573217428) (lf 3547567) (lf 138553498501216))) (node (node (lf 11208351879) (lf 1482805) (lf 17114587343) (lf 3440993)) (node (lf 99516071190675) (lf 811075) (lf 15906676941) (lf 125354526933016)) (node (lf 981886983818403986) (lf 15906611405) (lf 208915598884972) (lf 123157516910646)) (node (lf 1035923583082487942) (lf 999917878962077846) (lf 3522841) (lf 16913358972))) (node (node (lf 92919001325701) (lf 104465887019174) (lf 9445746396616225063072) (lf 3539303)) (node (lf 30238247673875) (lf 125908377182341) (lf 16040911023) (lf 126454307012636)) (node (lf 999887088542466190) (lf 8781650092566125265038) (lf 141304358887615) (lf 15436636262)) (node (lf 1532079) (lf 1117015867454554264) (lf 3227955) (lf 1532079)))) (node (node (node (lf 1597575) (lf 7449600047) (lf 139103053652125) (lf 3424585)) (node (lf 7674638256168252833928) (lf 434205) (lf 61029808136231) (lf 3359103)) (node (lf 118209782145171) (lf 7047094343) (lf 811059) (lf 1597608)) (node (lf 55528894275589) (lf 14698602707) (lf 3219847) (lf 125358687682646))) (node (node (lf 11074183301) (lf 1466419) (lf 123710025162959) (lf 3359063)) (node (lf 15944596496389) (lf 140200551866551) (lf 876643) (lf 138548129792016)) (node (lf 7969714099905612644488) (lf 1794255) (lf 8523849851) (lf 123157382692916)) (node (lf 56628540137479) (lf 1761367) (lf 3178773) (lf 15772450916))) (node (node (lf 13356032135) (lf 12148162708) (lf 193520556818512) (lf 3228003)) (node (lf 86321931657349) (lf 1859779) (lf 15906480301) (lf 16644243480)) (node (lf 88521223348365) (lf 6376005711) (lf 140754468946140) (lf 15772074038)) (node (lf 97318121824393) (lf 119311441764505) (lf 3326245) (lf 17047683198))) (node (node (lf 112710479126669) (lf 855784546461073558) (lf 15504023779) (lf 3285391)) (node (lf 47832447000599) (lf 5839118407) (lf 140203773452463) (lf 138548935098396)) (node (lf 999903581216882830) (lf 53331750395921) (lf 1153061708313116862) (lf 2031683)) (node (lf 1417261) (lf 14967070875) (lf 3522869) (lf 1417261)))) (node (node (node (lf 1409359877) (lf 11745419407) (lf 1826911) (lf 3162443)) (node (lf 10134659219) (lf 1024029) (lf 13208364209916567142438) (lf 3506559)) (node (lf 118209782145159) (lf 1477237857751449668) (lf 2056403) (lf 15302197348)) (node (lf 125905692598437) (lf 1744981) (lf 3293443) (lf 16644751446))) (node (node (lf 1105927) (lf 92484965266054652776169490) (lf 15101321423) (lf 3490135)) (node (lf 46730922074117) (lf 17114325175) (lf 1925347) (lf 11275534360)) (node (lf 972865490711117960) (lf 1679437) (lf 17114833147) (lf 15772057652)) (node (lf 96218610196615) (lf 1540278906820018198) (lf 3211543) (lf 15435915366))) (node (node (lf 13745036271621) (lf 1499191) (lf 123710025212121) (lf 3424613)) (node (lf 117108257235077) (lf 6778691653) (lf 1957999) (lf 98966515908636)) (node (lf 990879889489084556) (lf 14027448519) (lf 1720444884832075870) (lf 14227767363)) (node (lf 92919873962120) (lf 136904298930389) (lf 3162411) (lf 92919873962120))) (node (node (lf 9731956871) (lf 4228341811) (lf 13134568226422340206628) (lf 3391859)) (node (lf 10256777044238822162438) (lf 6912794631) (lf 17248936113) (lf 12214255651)) (node (lf 10805780625) (lf 15101206733) (lf 141304359002337) (lf 17046683715)) (node (lf 11879686309) (lf 139103053766869) (lf 3506487) (lf 11879686309)))) (node (node (node (lf 2483200005) (lf 1450033) (lf 69825498701911) (lf 3293515)) (node (lf 14161240211) (lf 4228341815) (lf 130857387704518) (lf 98965710602256)) (node (lf 1261021641035644936) (lf 1477237857751433224) (lf 1728691) (lf 2031784)) (node (lf 99517413499013) (lf 186922681532436) (lf 3416479) (lf 126458870415456))) (node (node (lf 4764917767) (lf 12550856883) (lf 17114587355) (lf 3211615)) (node (lf 46732801122309) (lf 1597507) (lf 68726792429613) (lf 13087473688)) (node (lf 14698127515) (lf 14027432133) (lf 17114816699) (lf 12214362166)) (node (lf 127004935774343) (lf 122609976533143) (lf 3408153) (lf 139653412798566))) (node (node (lf 92918464454791) (lf 1396146124410372118) (lf 8302034753247350751392) (lf 3359079)) (node (lf 117110136348821) (lf 55531042021381) (lf 13503516619794991923246) (lf 116558702215196)) (node (lf 12819112087) (lf 16040714439) (lf 14093884496544365527102) (lf 15033172035)) (node (lf 10994736881380318609442) (lf 1117015867454570708) (lf 3309867) (lf 10994736881380318609442))) (node (node (lf 13892706439) (lf 12550824091) (lf 129757741859012) (lf 3187075)) (node (lf 10268893319) (lf 118211393151111) (lf 130857723101360) (lf 15033172003)) (node (lf 123705863938201) (lf 5839167571) (lf 17249050873) (lf 125358553464916)) (node (lf 15906218125) (lf 139103322218709) (lf 3375425) (lf 15906218125))))) (node (node (node (node (lf 1204357) (lf 7449485359) (lf 139103053717709) (lf 3547567)) (node (lf 7674638247921714299016) (lf 1024059) (lf 61029942616135) (lf 3441021)) (node (lf 118209782161559) (lf 5436399685) (lf 1007699) (lf 12080971828)) (node (lf 811043) (lf 14430150867) (lf 3162371) (lf 138552693194836))) (node (node (lf 13221568645) (lf 11879686313) (lf 123710025195735) (lf 3473749)) (node (lf 46730922074131) (lf 69823216705591) (lf 7047274597) (lf 123154966773776)) (node (lf 119307280507017) (lf 1794253) (lf 2040024) (lf 13087703092)) (node (lf 1368103) (lf 972894631594852500) (lf 3383707) (lf 139653010145376))) (node (node (lf 13355835527) (lf 3557187605) (lf 9371954918371161194702) (lf 3490145)) (node (lf 99516339626131) (lf 1614019) (lf 15906676909) (lf 126454038577176)) (node (lf 1286173) (lf 15906480269) (lf 141304224768221) (lf 125356540198966)) (node (lf 1035927981531652230) (lf 999917328870719638) (lf 3293467) (lf 17046683755))) (node (node (lf 92919001391241) (lf 104465887019158) (lf 1859683) (lf 3178861)) (node (lf 47830433718291) (lf 954875284410613892) (lf 17114718415) (lf 10469859356)) (node (lf 999903581619568790) (lf 1712209) (lf 1153061709118554334) (lf 1925187)) (node (lf 1925295) (lf 6376087635) (lf 3375413) (lf 1925295)))) (node (node (node (lf 1597587) (lf 11879702695) (lf 9298167940976811344076) (lf 3457353)) (node (lf 1543675923) (lf 1024053) (lf 13208364209916567371846) (lf 3383707)) (node (lf 12282159239) (lf 5436399625) (lf 679987) (lf 14228455508)) (node (lf 10773132750418740527108) (lf 14430134419) (lf 3227907) (lf 126458199326806))) (node (node (lf 13221666949) (lf 3691421747) (lf 140202833862871) (lf 3408215)) (node (lf 29139004497941) (lf 17114325179) (lf 1007723) (lf 139647641436176)) (node (lf 972865490711134356) (lf 1925327) (lf 8389615707) (lf 125356405981236)) (node (lf 10846928735012479320070) (lf 52232641372183) (lf 3227925) (lf 16644866148))) (node (node (lf 7305658333200028598407) (lf 99517749035156) (lf 23623114846) (lf 3342691)) (node (lf 99516339658901) (lf 1613893) (lf 139104127590573) (lf 138548666662936)) (node (lf 720662262378037388) (lf 7449747535) (lf 139105000063196) (lf 16644489270)) (node (lf 792726454291169416) (lf 136904298930391) (lf 3211559) (lf 139654889193596))) (node (node (lf 95118293049477) (lf 1531963) (lf 1053968771944571074) (lf 3342703)) (node (lf 47832446984211) (lf 6912860231) (lf 9372022478413690945710) (lf 139648446742556)) (node (lf 10805813401) (lf 6510223377) (lf 1148555359906676926) (lf 2031811)) (node (lf 401453) (lf 9224371956933029675162) (lf 3359031) (lf 401453)))) (node (node (node (lf 2483101701) (lf 16040452263) (lf 53332690034775) (lf 3195211)) (node (lf 10403094675) (lf 8389042205) (lf 131407143526599) (lf 3539327)) (node (lf 1253401) (lf 1477224662940811272) (lf 2056371) (lf 15436415078)) (node (lf 99517145063557) (lf 186922681647172) (lf 3318163) (lf 138552827412566))) (node (node (lf 1543577607) (lf 12282405043) (lf 17114603743) (lf 3539287)) (node (lf 46732801155093) (lf 17114325167) (lf 2056427) (lf 98966247473176)) (node (lf 1270046982634954770) (lf 5436448837) (lf 16980599003) (lf 16644472884)) (node (lf 127005338443943) (lf 1540282755446259734) (lf 3277079) (lf 15772467302))) (node (node (lf 1677795333) (lf 34638307680279) (lf 141302345490649) (lf 3457381)) (node (lf 117110136316053) (lf 5704818693) (lf 69826438291535) (lf 100066027552796)) (node (lf 990878240020267148) (lf 14966989007) (lf 1720444884832075838) (lf 14228676692)) (node (lf 96768366002312) (lf 123709622493337) (lf 3195179) (lf 96768366002312))) (node (node (lf 11745239183) (lf 12819325107) (lf 13134550210374361710628) (lf 3506547)) (node (lf 10268893331) (lf 56630687948871) (lf 17248919729) (lf 1597475)) (node (lf 15100813465) (lf 14027432081) (lf 17249067257) (lf 17047249022)) (node (lf 15906250925) (lf 121510733455517) (lf 3522871) (lf 15906250925)))) (node (node (node (lf 4630683653) (lf 3288719377) (lf 69825498701903) (lf 3342667)) (node (lf 7748434236364146507923) (lf 8523341883) (lf 130857387704486) (lf 100065222246416)) (node (lf 153933305790472) (lf 647245) (lf 137454121795762) (lf 16912810108)) (node (lf 125906229502117) (lf 119311307415701) (lf 3449251) (lf 15033262176))) (node (node (lf 10134560903) (lf 12282388627) (lf 140202699579599) (lf 3318163)) (node (lf 83417800140907063963435012) (lf 565315) (lf 13429720636300764741676) (lf 116558433779736)) (node (lf 102814874558611) (lf 14832738501) (lf 16846119099) (lf 13087719478)) (node (lf 127005875364007) (lf 999917878962176198) (lf 3424537) (lf 2031723))) (node (node (lf 92919001325703) (lf 1396149973036613654) (lf 9445746397716005191840) (lf 3408231)) (node (lf 117110136283269) (lf 125908377247941) (lf 13503584176538449985582) (lf 117658213859356)) (node (lf 10403111055) (lf 13893165199) (lf 141304358985967) (lf 15033983072)) (node (lf 1433773) (lf 1008925627905638552) (lf 3326251) (lf 1433773))) (node (node (lf 927837190414786694) (lf 16845856923) (lf 129757741858980) (lf 3219847)) (node (lf 12282175639) (lf 127007486173319) (lf 1153052362329948336) (lf 1925155)) (node (lf 123705863938193) (lf 6107603027) (lf 141304224751841) (lf 126458065109076)) (node (lf 1062946280693858444) (lf 123709890928797) (lf 3408193) (lf 1062946280693858444))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19123e8c2f10761 0x94a3e9c5bf0cf6 0x99a3eac0d9033a 0x65c12947d7846e) (w 0x14b42ac47d981b2 0x1f761be83b28fb7 0x1f7e2a28507072d 0x194a3f0c5070ab1)) (q (w 0x18b41db47e38d0a 0x47c3f2c5bb0b4e 0x1fa6347862c8fcf 0x1a3c2f747eb8c12) (w 0x96c3f7c5bb0fdb 0x1fc605b822f0236 0x190c3f9c6850d05 0x12ec3fac44f0a8a))) (q (q (w 0xd0c19f81568fef 0x1fe10d807e82af 0x46a3fcc51b093d 0xbc17447fb81da) (w 0x15241d183a50986 0x16ea3fec3890a6e 0x142412d47ff8fd2 0x1a4c2fa88018ab2)) (q (w 0x18c431a859f0b46 0x201628783b29007 0xe62403c5350a91 0x34c008480986fa) (w 0x1a3c346480b818a 0x3dc07e8010901b 0x20460bb8132901f 0xe92409c469091d)))) (q (q (q (w 0x1a3c310481581ae 0x19cc28848178c5a 0x19fc30b46738b4e 0x206e29a854c9033) (w 0x1a3440ec68f0c81 0xe6a410c451103f 0xadc0f54823902e 0x198c3388632904b)) (q (w 0x20a615a826a904f 0x99a415c50b08ed 0x1a14311482d856a 0x18b2418c643105f) (w 0x114a40ec44d103a 0x20ce311859d0c86 0x20d62d3868d0ab5 0x1552323c6490c8d))) (q (q (w 0x19ec31248378a5a 0x168c2f582489073 0x141c2aa483b8c52 0x20fe0cc8480907b) (w 0x152a420c52d0aad 0x8dc41648438a6a 0x6643d681ea908b 0xa8c2ac48478322)) (q (w 0x206a425c52d1093 0x17f415d45758aea 0x213e3f685fc909b 0x1b72428c2bb04b2) (w 0x4aa429c6d501ae 0x5bc0b2485582de 0x2166117824890af 0x16e242dc4c30aa1))))) (q (q (q (q (w 0x18fc30e45978b2e 0x16e60ee83210bba 0x217625984e903d5 0x93242fc1b904d1) (w 0x218e06588618476 0x177a432c0cb0021 0xe922efc1dd0b36 0x1f841d84867870e)) (q (w 0x21ae0dc826a90d3 0x1ca2436c50d08ed 0x214e42980cf01a2 0x932437c40b0749) (w 0x7d40f54871846e 0x17a634285e890e7 0x15423b7c76f0021 0x21de20688758992))) (q (q (w 0x8bc41dc83b0735 0x195c338862690f3 0x21f623b839b10f7 0x8fc43fc139013d) (w 0x220e0d9826a9103 0xe72156c2ad03d5 0x192431448339066 0x221625c85508c53)) (q (w 0xf12443c17d0259 0x1a3c32e48898862 0x223629885589117 0xfba447c51d04d1) (w 0x100422d48918a6e 0x17762ee81dc9127 0x75a44ac3fd0ae9 0x10142a64897837a)))) (q (q (q (w 0x132c11385029133 0x22763f083b29137 0x203e080875b101d 0x1d4c08180f90021) (w 0x17bc12e489f8eee 0x19ec34348a18b4e 0x219606f88649147 0x13f2452c1bb0e21)) (q (w 0xa8c12c48a789a6 0x22ae06681349153 0x111a456c5770f11 0x58c1ad83ed87da) (w 0x14fc28f444782d6 0x1a4c31a8868915f 0x17cc2fa859f0b46 0x168e151841d04b2))) (q (q (w 0x1a4c434c67b0c61 0x142428788490762 0x18322d1c41d0b46 0x22c6322860d8cf6) (w 0x22d622888b38636 0x17ca45bc5350acd 0x96445cc6930cf6 0x19e42c748bb8ab2)) (q (w 0x22fe2a0851e917b 0x23060dd85a30d71 0xc8400188bd0c31 0x99c13d8540917b) (w 0x1502461c23f0a3e 0x8ec28f809f04fe 0x69c46086b4918b 0xbac29383cb0d82)))))) (q (q (q (q (q (w 0x231e11b824e9183 0x148c46085770da1 0x232620e83b09183 0x232e31186850c15) (w 0xeb4466c3df0a4d 0x23464608449119f 0xfba469c06303b1 0xaea46ac13d07f2)) (q (w 0x8bc12c48d78546 0x236e40f855891b3 0x5ac0b282790571 0x16662cd859891bb) (w 0xb3c16a883f0d89 0x11fc27b81d88b37 0xa3c35b483f8332 0x2314050883291bf))) (q (q (w 0x1b2c0c881eb0a7e 0x92a29fc23b0a3e 0x89c0f588e18472 0x14fc00848e383b2) (w 0xee41dd88e3032e 0x15dc14786b70a4e 0x1b3c365804d0592 0x94c46f453f8d7e)) (q (w 0x1674311839d0142 0x1440e583170c16 0x1afc36782eb0a7e 0x72c2cd88de8397) (w 0x9620e5c6bf0d9e 0x11ca29fc3970a1e 0x188c32983970a16 0xa5405f46538b3a)))) (q (q (q (w 0x16b42da80f30002 0x185430b85890b1a 0x143c1c0832104c2 0x1f6c1cb839d0832) (w 0x167c2f7868d0c4a 0x151434086870b4e 0xa8c296859b0972 0x8ac36886b709fa)) (q (w 0xdbc34c8577051e 0x72c1b3836b06d2 0x69c0dd81b70d72 0x1aec36484990936) (w 0x230435f86cf0d82 0x1a4c26e85568397 0x96420f85f30b3e 0xeec29342619176))) (q (q (w 0x15f40e586b48b1b 0x192431a41cb91a2 0x21822dac5f50b37 0x1f6400885f3818e) (w 0x234611e81ea9183 0x113a46fc0d910e1 0x18b42d388e58c82 0xdf4474c3b111cf)) (q (w 0x4de048813691d7 0xe62476c2a311b1 0x72c29148ef8176 0x23c6418844e8397) (w 0xcca479c2c90605 0x140427d8355099a 0x7dc27c48f58592 0x23de27c84d30a02))))) (q (q (q (q (w 0x7aa47cc35b0605 0x16d412e48fb8a7a 0x3b411783b711fb 0x192430848ff883a) (w 0x17162d285c48c23 0xe5a480c2d50739 0x2c436a490385aa 0x20e641c8686920b)) (q (w 0x12e41678545073a 0xa483c47f0902 0xc5a484c5910b1e 0x2322465c39d1196) (w 0x242e1be8399102e 0x14fa486c13b02cd 0x169c2cf85ef0c4a 0xb9a29fc6810d0e))) (q (q (w 0x11fc27e8031067a 0x24461c688ae921f 0x131c26281eb0666 0xb5439749138962) (w 0x245e1478706922b 0xa1c48cc5df0cdd 0x1c2415182610526 0x98629686f10e32)) (q (w 0x246e1b384b909f9 0x1a1c48ec4530a8a 0x18942ce859f0c86 0x143c130459f8c46) (w 0x1a0448e4261872e 0x19fc2c546258c82 0x12ac26e80030cd6 0x155c0c280e9083e)))) (q (q (q (w 0x1a1e12c825f1092 0x151248ec2d50e8d 0xc84341833b8676 0x16442ff86190b3a) (w 0x136c2c784190576 0x155c2ac81db040e 0x2d434686870006 0x167c31283990b4e)) (q (w 0x39407482bf0a5a 0x964287818504be 0x136e050824c83b7 0x120c31189150732) (w 0x70c2ff81c90b3a 0x87410784f70576 0x964116850f03b6 0x95414782cf034e))) (q (q (w 0x163e10e82ba83b7 0x1b4a2c8c5fd0c4a 0x92c0168011018e 0x6ec312c237049a) (w 0x1b5a48fc915123a 0x68431280110be6 0x6ec38346258332 0x247c24086250e46)) (q (w 0x169c2f781db052a 0xa3c16784850b22 0x234413341db8a5a 0x6643844625837e) (w 0x12c41dd86250e46 0x11f426385270902 0x1f5a48fc2cf0932 0x247c48a891d0b1a))))))) (q (q (q (q (q (q (w 0xa3c0ed829b0546 0x126424d804d0592 0x1894131891283b7 0x163625884c7037e) (w 0xe7411c80b70e45 0x131c489859f03d6 0x243a27bc74d09ee 0x13dc23e847f0392)) (q (w 0x11f227bc395036e 0x13dc384490f921e 0x14b424c849b0592 0x7240e144f785f6) (w 0x12e423f890f041e 0x13dc151853f0a8a 0x126c02681a70592 0x13de1ca852d0932))) (q (q (w 0xb9c19383291185 0x11f423f80310022 0xeec1dc84f70b1a 0x126402682c90a4e) (w 0x154c2a1839505f6 0x21c438344f783b6 0x14fe2cf839d016e 0x1f5c25b827b03d5)) (q (w 0x68e0d182370a3e 0x14fc2c6c0a10739 0x7d40d1453f8b3e 0x230e11b824a8347) (w 0xa3c487c36f0d39 0x2dc38349139066 0x244e11488c31226 0x8f448fc27b0a3d)))) (q (q (q (w 0x24860df81eb0c4a 0x14fc0d189130e36 0x126424d83bb0772 0x17da0d1c1bf0376) (w 0x17fc15d453f8b4a 0x188c2cf859d043a 0x17bc12c850f072e 0x1c8c15185910b4e)) (q (w 0x126c0d389170376 0x17de296828f03b6 0x7360e481cd11c5 0x1f64471c23b0021) (w 0x28405886d7049a 0x1d340e6859f073a 0xe5c0e4859e839b 0x964116850f0496))) (q (q (w 0xa8c2c885a70bde 0x14b40d381b7039a 0x83c2cf8260839b 0x68c0e681c30402) (w 0x121416485f70a4e 0x14b424d804d034e 0x7aa0d1c4f703b6 0x68c0e541cd836e)) (q (w 0x2dc42c41a38a46 0x9862d285ec83b7 0x1204013834105cd 0x13de0cc883f08fe) (w 0x1c822d2c8b108a5 0xb2427b85ed8aee 0x21662bb873a8bef 0x12640d185f7051e))))) (q (q (q (q (w 0x7722fbc523072a 0x141423945d98bb2 0x8ac27e859f0972 0x195c09083130e42) (w 0x16742d086af0b7a 0x188c313836706de 0x1ecc16a839d1066 0xc822cfc49b0aee)) (q (w 0x68c2cf45a18c32 0x167e2fb85230396 0x94c126819711c5 0x18662bb87c88bef) (w 0x238e02682c90bed 0x244e22988b10629 0x216405088e30bd9 0x148c147859f0346))) (q (q (w 0x15dc2be87ce8347 0x17b609e83ee8b3f 0x148a471c53b087a 0x15dc29149238b3e) (w 0x249e3f1860a924b 0x148a494c02d0499 0x2dc124492b8afa 0x183e338860e925b)) (q (w 0x2dc48245c18b82 0x26e04d8242920b 0x1a3445485091091 0x180415d492f8bde) (w 0x24ce09d82809263 0x114a49ac0590d35 0x24e609089378fa6 0xe6a49dc4cf08fd)))) (q (q (q (w 0x1fbc090493d859e 0x156249fc0b711b2 0x25c46249418a12 0x4c008838f0286) (w 0x854109868702da 0x8cc28485530402 0x69c12f80e31152 0x20bc2de41438546)) (q (w 0x15c090839b02db 0x188c1cb4215816a 0xaec2ff86238b3a 0xb5410a8687040e) (w 0x50c0e184f70f62 0x143c11987390aae 0x22a446c84150a12 0x12142f7868d125e))) (q (q (w 0x1dc43e28395034e 0xa0a1c7510546 0x136a10ac5890b0e 0x8bc39c84db845a) (w 0x1c7c27b87b08b0f 0x1ce42c3839b05aa 0x161e1ca850f045e 0x24b439c84f70e3d)) (q (w 0xb543d884810312 0x1c7a27bc395059e 0x13416480a10bee 0x76438f4589873a) (w 0x24fc49680510312 0xb2427b85890e72 0x161c3a882a3034e 0x17f431082bb043a)))))) (q (q (q (q (q (w 0xb240a185a70bce 0x1d441518499009a 0x1c7a0a1c5231246 0x68c49581430376) (w 0x1ffc1da41438396 0x68e1be80ed0ff6 0x8bc27bc8fd0769 0x1074475458781da)) (q (w 0x17be07183b68b13 0x46a343c4b711f5 0x2332346c39902da 0x23161ca87ff8892) (w 0xa8c45487ed0b21 0x50c46245918f32 0x169c31683b48287 0x1c822d3c3990c42))) (q (q (w 0x19ec2df48eb8376 0x107447388c88b7f 0x23f629a856891f7 0x2462491c37d1191) (w 0x156410684dd053e 0x15c090492d8aaa 0x24fe1e58710925f 0xb2402688650bed)) (q (w 0x13443881c29287 0x239e47383b6928b 0x15bc3908947883a 0x1c24076824d0a2e) (w 0xd6c4a28213037e 0x149c1e587110606 0x21940e5849b05d6 0x21964a182c9009a)))) (q (q (q (w 0xed24a1c2e50901 0x68445349458a1e 0x934129823b0022 0x219414a8786914f) (w 0x1c3a4a4c92b0286 0xb244a486dd1182 0x21960a18865009a 0x16762ce86830a89)) (q (w 0x1ca2341c21d1235 0x24ac0a18787051e 0xf2c293414390ca 0x1d424a4c1431237) (w 0x54a47fc79711fe 0xa3c47f494b8272 0x69c0e5892b1292 0x246c18141cb85d6))) (q (q (w 0xa3c2cf48ff8592 0xeda0e5c1cb1293 0x170408f494d903a 0x253e11480888b83) (w 0x1c7a4a8c2e50755 0x72c4a9c1bb1256 0x7842b0854092ab 0x145425b892104ce)) (q (w 0x107439045618a2e 0xa3c4aa49218e22 0xe2c11f851e92ab 0x2566064887e92af) (w 0x255643289550e0d 0x21624adc2af0add 0x72c39587230b46 0xbac0d389550376))))) (q (q (q (q (w 0x23fc29182fb10ca 0x149a0a1c04d0286 0x21960a181cb87b2 0x182204ec09d0725) (w 0xf4c29348ff8d1e 0x147a4aec14312ab 0x2554181495f8726 0x258e09e815292c3)) (q (w 0x69c2d189550f2d 0x50c2cf875105d6 0x168e29189531256 0x257a4a9c16f025d) (w 0x215c223813904c6 0x1c42131c2c902de 0x50c0dd852707a6 0x150404e851e90af))) (q (q (w 0x111c0b282790136 0x8bc2c8409d8592 0x149c0d383d30e86 0x126c20e8857088f) (w 0x15062d1852d0286 0x2462223c52d088d 0x83428884dd030e 0x7cc1448247069e)) (q (w 0x112c2aa87db0952 0x190434986770a8a 0x1a3c33d86490d02 0x242c31686310c6a) (w 0xa26296837d1246 0x15041448857088d 0x50c24d82eb090a 0xa5c36e42898b46)))) (q (q (q (w 0xd6c1af856104c6 0x149c1e98303065a 0x126402682c90396 0x168c2a181430892) (w 0x5bc14686dc84c7 0xc0c196835f013a 0x72c293878307a6 0x914224804d0592)) (q (w 0x1341648960888f 0x1264131844706b6 0xa242d185430286 0x90e12188be84c7) (w 0x9fe13f827d0a3d 0x9fc0b48277123d 0x3fc07b83930486 0x494181832d06be))) (q (q (w 0xb24432852707a6 0x150c0a18499009a 0x49613182450b46 0x13416483bd11f1) (w 0xcbc08083028487 0xb241318243024a 0x272092c143009a 0xa5c07186ef02de)) (q (w 0x150c17581a709ee 0x1e641be87c9048a 0x11243a9822f0f12 0xcb41ad835f11d6) (w 0x72c29383d30606 0x126402682c9024a 0x18f204ec5a30286 0x256a092c3211032)))))))) (q (q (q (q (q (q (q (w 0x4e40b242438a7a 0x9de2da83b484c7 0x216204ec5770139 0x72c39482eb0b12) (w 0x2744ae872b0286 0x67410788a6813b 0x8ec11b80110386 0xd542fb8253049a)) (q (w 0x202c181832f0646 0x134164895d013a 0x168c2a181430936 0xdf42c3409d8a46) (w 0xf3c1ea87990f12 0x1c840dd87530a4e 0x2743d382eb034e 0xa261a0847e8287))) (q (q (w 0x1b44181c3db0a4d 0x50e04e87a70286 0x68a1adc35508b9 0x23043a986ef0162) (w 0x1e643c487210376 0x1b4429383cf07aa 0xbac0a1873b0606 0x2743d3804d0592)) (q (w 0x99a0a1c5230aee 0xbec1ef41a381fe 0x123c282855c877b 0x12660588808888f) (w 0x1a4a2a0c3d50a49 0x160c29145618cf6 0x164623684a08b0f 0x230a2d1c8a30ca9)))) (q (q (q (w 0xe622dac2371252 0x15aa2fbc7dd102e 0x134134462d886e 0x13642dc46318096) (w 0x1fac18c463589ae 0x1956236849e8c7b 0x169a347c1a70921 0x11ca2d3c37d05e2)) (q (w 0x12e42a547eb90f6 0x15862b086609017 0x1192331c6710cc5 0x205c1cb48198806) (w 0x216617584a490af 0x4ba32bc6710cad 0x14a2338c1330046 0x33c12945298b06))) (q (q (w 0x145c405847890cb 0x202e129824d0312 0x152a43dc13b02a5 0x84443948a38986) (w 0x229e050839890e7 0x15a245fc0d7074d 0x146c12548c18a26 0x23e628d824e91d7)) (q (w 0xa45fc387117d 0x70413445998b32 0x247e03a808a9233 0x93a156c2b30559) (w 0x84c13442b38342 0x7ac109c2370fae 0x11a424849298a72 0x1816303860492b7))))) (q (q (q (q (w 0x124a4aec3790119 0x147a4afc2f108d2 0x23fc18c49618132 0x19764af82d50cba) (w 0x2e005800501c1 0x198247fc04904c9 0x11b424e46618cf6 0x17de1be85f68cf7)) (q (w 0xe9a4b2c4d50949 0xa5436b4967804e 0x1a1a4b5c75112d3 0x25b62b6856b09d2) (w 0x25be3dd82950dc9 0x1384121882512d9 0x7ac157856a904b 0xb543d849718d0e))) (q (q (w 0x1fe1b1807e92e7 0xc12277c4b309dd 0xb3423743058592 0xe4e165839288df) (w 0xba2173c2c705cd 0x12c426942e9858e 0x26e13e809a89a7 0x130213ec3cd117d)) (q (w 0x12a425f44c18952 0x6be0c181ae897f 0x8d20d8c1830361 0x6040c74235830a) (w 0x63e25584de8303 0x11aa26ec4ab09b9 0x129c4af446b895a 0x15062bf854089bf)))) (q (q (q (w 0x1ff20f1c1e311e9 0x12ac31a47fd8662 0x16562ca80028c6b 0xa2c5c58b0005) (w 0x17540ee40038b26 0x17562eb81dc8b27 0x8d20eec5db03b9 0x185419042358bca)) (q (w 0x176e30b83208baf 0xc822f2c61b0641 0x187c19046158c3a 0x185e31c83e88643) (w 0x11aa1f4c63b07d1 0x193c235461b8c9a 0x187633a851088d7 0x185a288c6770a21))) (q (q (w 0x1a1430e46178d0a 0x170e32485c28c3b 0x16aa1f4c64907d1 0x19f42d945ab8c0e) (w 0x164e33e85928b67 0x162a2ebc67d0bad 0x19fc2ea458b8cfe 0x176e33f85da8bab)) (q (w 0x17422d7c6790b5d 0x19e411a45d18cf2 0x181e33c861a846b 0x772001c66d0005) (w 0x19b42f241dd8cda 0x171e31f85c68bcb 0x18522cac63f0b29 0x17ec2e646158c7e)))))) (q (q (q (q (q (w 0x17ee3b580108b9b 0x42195c32b0021 0xb1c00842cb8596 0x186e37b8010858f) (w 0x4230fc7690021 0xb2400842bd857a 0xb3616680108593 0x42192c3250021)) (q (w 0x1c3400843318662 0x18ee3b180108c73 0x4231fc7570021 0x1ddc00846498ee6) (w 0x193e3ad80108c9b 0x42336c73f0021 0x1af400846758eca 0x19e63af80108cef))) (q (q (w 0x4233ec7270021 0x3c19940118db6 0x260048332801f 0x11aa006c00d0665) (w 0x61c3034333830e 0x181e312826a88d7 0x1dba193c3270ff9 0x1f04004800d001e)) (q (w 0x40c07c876e8c4b 0x1a160dd84a08cff 0x1a5c35ec53f04b5 0x1bde0cc82528db7) (w 0x93a386c5170499 0x99a393c1990476 0xbc4398473f855a 0xe1417989088eaf)))) (q (q (q (w 0x1eca3adc3b3076e 0x65c127475f85aa 0xa3c14a86d48ec7 0x1d961b8845a8dab) (w 0x1f723b4c38b058d 0xb4125476b9006 0xe041bf88bc805b 0x1dde058839c8ee7)) (q (w 0x4843fec16d0739 0x16962d2831c917b 0x94c45fc18908ed 0xe741cb80a10a16) (w 0xf1a47ac82f0fc6 0x14d42b5495f882a 0x25de08987d692eb 0x22324bcc0e51211))) (q (q (w 0x31c31f488d8832 0x25f628b854e92f7 0x23524bfc2391265 0x235629b843b071a) (w 0x8ec1c7810b013d 0x16da4c0c0c70272 0x113a07ac0f50006 0x10644468983903e)) (q (w 0x261e119825a930b 0x1064227498981ca 0x20343f083989317 0x113c3218641105e) (w 0x263e21c8624931b 0x17e24c8c50f04b5 0x16c20eec29903ba 0xd142a642998006))))) (q (q (q (q (w 0x17e60518594868b 0x1932284c50904b1 0x264e3e48009001a 0x16ea4bcc0e912f1) (w 0x20344004995901a 0xd0c01582e89003 0x265e06e81590752 0x155a4ccc4af0a89)) (q (w 0xe5a4cdc205040e 0x156a4cec2c3057e 0x13024cfc205040e 0x268625485d70cce) (w 0x81410185091335 0x268e2b988b68a13 0x17624d2c2b512e9 0x97a11ac275046a))) (q (q (w 0x2662102c2050406 0xa6406042758952 0x266601e84928533 0x269e103820312b5) (w 0xe641ce82db0ee5 0xec4cc49a9933a 0x26ae22187ce9333 0x15324d6c46908e5)) (q (w 0x15524d7c2510a2e 0x15624d8c4af0956 0x26624d9c29f0a66 0xe1c1d4499988d2) (w 0x11441a78554936b 0x23c14c49b7883e 0x26ee01882c69373 0xe624dec36f0639)))) (q (q (q (w 0x1512049c0a70126 0x13842b749bf897e 0x270e16789b49383 0x27161c380dd0751) (w 0x11ca4e3c41f0ab1 0x155a254c4a9095a 0xcfc20944ad8a66 0x132c42149c9874e)) (q (w 0x1e41b980889397 0x138c17d8364939b 0xd96220807906e6 0x12fa40dc5731035) (w 0x13724e7c6150cd2 0x6fc24f44dd8cde 0x15cc4e549d189ca 0x24006864e93a7))) (q (q (w 0xc724eac793001e 0x1baa18ec4511162 0x22cc22948b1852a 0x275e4d985b89167) (w 0x18924ecc37f072d 0x153a4edc40d07f2 0x1fb440049dd8a72 0x277e16c83189003)) (q (w 0x17724f0c5370c49 0x21dc31249e38552 0xe9c19f82e893cb 0x1c06589e7874a) (w 0x27a629c854a800f 0x113a4f5c9830fb5 0x8644b849ed869a 0x22de4e58975116e))))))) (q (q (q (q (q (q (w 0x152a4e5c4e50945 0xba24f7c1eb0996 0x144c24f49f18012 0x27ce2bb84e10ace) (w 0x27d62b385130939 0x15dc4f984e1013a 0x199629f866493e7 0x18524b6c2b712d9)) (q (w 0x97a4fbc41f0832 0x16823f7c11f0fde 0x26324fcc41f0832 0x3c4c949fb8162) (w 0x15f443b49938f92 0x27fe089882c93fb 0x114a500c5711085 0xdbc18e436d86da))) (q (q (w 0x4843e984509407 0xf1c28c84a0940b 0x37406f8010940f 0xa8c4004a098196) (w 0x127410b81c29003 0x16fc49841c38942 0x11be25a846e842f 0x200615188011099)) (q (w 0x113c426c8310731 0xb6016824c9263 0xb2a1a2c3451401 0x207c2aa4a01871e) (w 0x8dc4ff4a0b889e 0x23de27388f693ff 0x201a506c06d02b1 0x15a2403c4c9080e)))) (q (q (q (w 0x932507c4e9056e 0x1d40424a1181ba 0x14862bb8520810b 0x47a4dec0591379) (w 0x269c15d4a13861e 0xb4c25d8472934f 0x285e1a082e8942b 0x20bc25d82db0fbd)) (q (w 0x27b422947df8fe6 0xa840d5825893db 0x25e40d6825c9433 0x286e2ee85d90b2a) (w 0xd3e1a7834b091d 0xefa335c66b031d 0x7c40c04a1d8872 0xb7405a839c943f))) (q (q (w 0x12740a1849e9443 0xdbc22841438aa6 0x2896067824c9447 0x1492513c61d0d21) (w 0x15e42924a298afe 0x3dc07e86389457 0x28be1ed8a28945b 0x28aa518c4c30a91)) (q (w 0xbc445a43db87b6 0x25964b2855a9457 0x28ce32087e90765 0x113a51ac5070765) (w 0x18409a4a339466 0x28de2be852480c3 0xf0a51cc09d04d1 0x4d2447c107111e))))) (q (q (q (q (w 0x15ba51dc12f007e 0x20bc477407f80fe 0x1fe28b807e91df 0x215e16a88570fa1) (w 0x28f6263819f08fd 0x27624e809d093d 0x162251fc46d08fd 0x290e3908a4185e2)) (q (w 0x18e2522c46d08f9 0x7042c84a47818e 0x8dc47f87d68b23 0x292616a877691ff) (w 0x272525c8db089d 0x7c44d04a4d88da 0x29464138492949f 0x219a529c2d510f9))) (q (q (w 0xff42a84a558792 0x29662b0855694af 0x291a3f5c7eb0735 0xe0c5194a4781b2) (w 0x61412c4a5b882e 0x3b41da4a5d8306 0x2986236851e94bf 0x298e1d1802f0749)) (q (w 0x2c4532c7fd0235 0x22ae03288aa94cf 0x94c126823b1375 0xa8c4014a698752) (w 0x15dc3ba4a6b883a 0x29be20e844e94db 0x5aa538c4e90ad9 0x205210dc56d0436)))) (q (q (q (w 0xde4230481587ae 0x13842b34a738b02 0xd6e216835a94eb 0xea253bc36f0b49) (w 0x11142b64a7988f6 0x102c2a74a7b89ce 0x1af635e863694fb 0x1d6431087e91245)) (q (w 0xb0c16083d3072e 0x14d45074a7f857e 0x2a0e130865a9503 0x2a160ba80670255) (w 0xe92543c57112e9 0x15e429149c99392 0xefc02583c08af3 0x44417e83c49513))) (q (q (w 0x2a3608883c69517 0x11fa294c3cf0a51 0x212c3b84a8f8986 0x23242cd86950afa) (w 0x29b416182c1083a 0x116e21a845a94db 0x2a4626184c905d1 0x212a549c059023d)) (q (w 0x3f40954a95883a 0x2a661c583a4952f 0x12024f4c4c313d1 0x109c4484a9b88da) (w 0x8bc151825a9123 0x2a2254fc0ed153b 0x161c3b64aa1871a 0x2a96410855a9547)))))) (q (q (q (q (q (w 0x1d64536ca6d0a45 0x149c551875d07a6 0x29b43ae4aa78e7a 0x232536c73d1546) (w 0x228a554c37700da 0x246c3ac4aab8a6a 0x2dc0904a6d94da 0x1d544ce862b0b8a)) (q (w 0x2ab655386bb14da 0x14b409084db0ce5 0x15f42bb87710eea 0xb0c55687250a46) (w 0x18ac2e28621058a 0x1aec5368755133a 0xc4c23b44db954e 0x6240cc876108a6))) (q (q (w 0x195c16282bf03b2 0x267441786430c4e 0x164350822b00a2 0x76c0c481d88ec3) (w 0x1a8411587610e4a 0x98426d805100b2 0x29b43aa899d0c56 0x1cf455386bb0e16)) (q (w 0x13ea130caa30eba 0x2a021acc50306b2 0x15cc45b44db8ae6 0x1cf618283be8d43) (w 0x1d8606b83cd10cd 0xf02130c2610ed9 0xf02433c38d0876 0x5f409748b7871a)))) (q (q (q (w 0x130c2b98548933b 0x24943ba45498a6a 0x72c3aa852714fe 0xc0c3ae47558eda) (w 0xe8a3aac76d0eaa 0x6ec1344a6d87fa 0x9c017813094ff 0x104021888e9503)) (q (w 0x664062824e911f 0x2a9e0be812a9547 0x23da1cfc39f0901 0x23de2bd832306e2) (w 0x18fa556c80504b9 0x1e0c0068009001e 0x1a1c157897e955f 0x8a411281eb0d0f))) (q (q (w 0xf041808a0092ff 0x6644704a01878a 0x6dc11181d691c3 0x1fd629687f49563) (w 0x123c249820b035d 0x2ace2368684835f 0x7aa505c52d1415 0x2f42cc49dd93ba)) (q (w 0xe344484ab58156 0x9e40a2489187e2 0x2ade15688fc828b 0x1fb4076880504b5) (w 0x3fc1354ab98fd2 0x28761c68a1c9577 0x4ba0a2c14502c9 0x107444e4abd87ba))))) (q (q (q (q (w 0x209c1db4abf8546 0x29ba413c2f109be 0x25430d4ac18c82 0x1f5c47f85b5049a) (w 0x43c30d4ac3846e 0x16d411b824d012a 0x258613d8960958b 0x6ec0f5861b08de)) (q (w 0x8dc37f81910372 0x16d456282690de2 0x8dc158824b049a 0x186c0cc86f08c37) (w 0x186e56182370496 0x21e045814d010d 0x11da0a6c2f10925 0x37c3b146f185aa))) (q (q (w 0x1d8e08a885e8dff 0x8e0cb802303a9 0x2b0e0d982b104d5 0xeca32ac1bf0ca9) (w 0x1474127483d907a 0x2b1e076825c958b 0xf1a564c4e111f9 0x1c0224bc51f092e)) (q (w 0x213c52e4acb9256 0x22e42ab484f8576 0x60c29688a90546 0x1c0c30d86f5030a) (w 0xd041734a5d9596 0x1512567c027159b 0x14b442784530d06 0x1c0c52e84d50546)))) (q (q (q (w 0x191c2f887f31596 0x249438288a90bea 0x60c0c2861b0dea 0x1a0c29486fc8d07) (w 0x213e175895e8d07 0x61c0c2837d0c39 0x6140c18ac6830f 0x14b420e85548307)) (q (w 0x61c3488848830b 0x15dc382852d083a 0x1bec30d86f50a46 0x1c0c2c386fd0d06) (w 0x72c37c41879596 0x24943824187830e 0x14fc2cd8697157e 0x1acc07681830bea))) (q (q (w 0x1bec2c386fd030e 0x60e30d86f50d06 0x272a0c3c36f08a5 0x38c1e3461b836e) (w 0x60e0c187008d07 0x1ace24f835d11e5 0x1bd6081805f0255 0x1be6032819303b1)) (q (w 0xe620a1c4e10285 0x17ae1be85eb0c52 0x153237dc395119d 0xd5c23246fd8816) (w 0x233e11e89328e0b 0x1c0a4afc36708a1 0x60c379857d051e 0x4044a941838a46))))))))) (q (q (q (q (q (q (q (q (w 0x60e0c187008de7 0x1542380c03105cd 0xdd428147038996 0x1d5435d49538992) (w 0x11ae162846a8d77 0x2b22162c2c50665 0x15cc55543338ae6 0xc9e1fa83268eab)) (q (w 0x23da1a2c5350689 0x8ec55148f7865e 0x1e1c580069397 0x5521a2c5710689) (w 0x17e252ec33f0686 0x29e22fcc183015a 0x15342a889af0a2a 0x285a53cc0dd0816))) (q (q (w 0x154428a83a90062 0x102c06e854d135e 0x176431a846a8063 0x15540f9820d04e2) (w 0x1a5413a85450fb6 0x166c3f9861d0c2e 0x3bc04887dd0c5e 0xdf412a82610466)) (q (w 0x9c42ec40918306 0x1f6c2aa81f3041a 0x1fcc34a82750a8a 0x3c41da862f0b36) (w 0x16b42d7821505e6 0x8ce0c1825504c2 0x1f6c0f9827113c5 0x1fcc34a82750a8a)))) (q (q (q (w 0x11ae0c1862f0b36 0x26c42a281f30bb1 0x187433986910d02 0x60c12b82710552) (w 0x2fc0a483e88b5f 0x187413a82470642 0x156434886950fe6 0xbb417882c50b5e)) (q (w 0x16542cc846b0762 0x98407880ed1212 0x5260c1823304aa 0xaa42c98667097d) (w 0x15143ed81f304e2 0x166c3f9869504ea 0x2440a487dd0c5e 0xb4416b82d506fa))) (q (q (w 0xb1433940918306 0xbc407782570b32 0xec41d987db05e6 0x95413087e9101a) (w 0x2441cc41498306 0xb5416b81490c42 0x177c26e409186fa 0xbc413882a903e6)) (q (w 0x15544d8854505da 0x203434483b10fb6 0xe5c31086290fd2 0x2460c1837d0122) (w 0x52629b83f90a99 0x2ab20f9c3410aa1 0x1c02119c7ed0fd2 0x39c1da4247867e))))) (q (q (q (q (w 0x11da12bc2f1070a 0x117a13ac2491506 0x9cc12c42c587c2 0xbc424743e984e2) (w 0xeca25fc46908d7 0x6e40ea45af81ce 0xbc41da466780be 0x20bc19d83968ce7)) (q (w 0x16b405f433b8fe6 0x18205fc183042a 0x314097406181a6 0x38c41345ad81f6) (w 0x111421e8624904f 0x2a0e276856e93c7 0x2fa382c70508bd 0x2a8e07680ef01e2))) (q (q (w 0x2aae1ba840308c1 0x3ca556c3c914d9 0x3ce12d82590076 0x1c9e0658727000d) (w 0x2b1e01f80430789 0x60c21084230b71 0x24b60c1892c9593 0x85231ac1830c69)) (q (w 0x60c00142158306 0x162e0c1858a8007 0x16623b9c1830ee5 0x60c48445998306) (w 0x16560c185949213 0x177a2eec1830bb9 0x60c2ec45df8306 0x164e0c185928bb3)))) (q (q (q (w 0x1d6a2eac1830ba9 0x60c4d4475b8306 0x3d60c180f49353 0x16e24ebc18313ad) (w 0x60c11a45b98306 0x7760c181dc846b 0x26e214cc1830531 0x60c4bc49b98306)) (q (w 0x286e0c18a1a92f3 0x1e520c1c1831569 0x1b0255ac6cd079a 0x2ad655a83cb07b2) (w 0x75a565c0c30edd 0x1afa568c05f0372 0x1e1a569c77907a6 0x3343b74ad58afa))) (q (q (w 0x174c0d84ad78186 0x24ac3674ad98b2a 0x2ad655a8ad295b7 0x13f2569c36f0d59) (w 0x6cc0f54add89de 0x2b7e28b853904d2 0x1aac0bd80670265 0x28a20bdc6eb0d9a)) (q (w 0x10744c64a29879e 0x1dbc02f8132931b 0x294a570c8ab0cfe 0x3433c4a5388d2) (w 0x2b8e3d0800f0012 0xd2c572c5990641 0x7c16d808f007a 0xe5c1d887dd0896)))))) (q (q (q (q (q (w 0x20bc43486470732 0xdf434886930d2a 0xbb418a434b883a 0xcfc0f94ae786d2) (w 0x75c01281d083e7 0x2bae0fe815895d3 0xf12576c1cd0945 0x1282577ca01060a)) (q (w 0x2fa578c1bd0602 0x105c2d040bf811e 0x6cc4684af38836 0x2bd6135826711a3) (w 0x234613588d10e7d 0xea257bc2d115c9 0x3b412d4af981be 0x1c0423f4afb845e))) (q (q (w 0x12d4258832908fa 0x2bf602188f28653 0x12cc24f804d0939 0x2642fd4aff896a) (w 0x12dc016824d0a3e 0xc0454645fb896a 0x2c0610581b0951b 0x242581c10704d1)) (q (w 0x240a582c52d083a 0x18d42ab4b07905e 0x2c2e48d83289613 0x17ba586c0ed076d) (w 0x1ba22f7c26d05d6 0x4aa374c7c514fa 0x3bc1d94a7d819a 0xe5c00f8aa2961f)))) (q (q (q (w 0x107407688009623 0x107453583b69003 0x12cc04e87c09627 0x11fa58ac7a1096a) (w 0x7a40f387ad108e 0x297a0f4c4b50962 0xf3c47948479322 0x1f0457f849d0a4e)) (q (w 0x2c5425a832f0966 0x26461c38aac865f 0x298e1fe838714c5 0x12dc146828f0dd1) (w 0x740c044b78962 0x1ba649287c08303 0x1aa2556c5870f81 0xb54354c9bd0456))) (q (q (w 0xaec300860d094e 0xa8c19787b7043a 0xf4c520879295ff 0x2c563d0832f0f6e) (w 0x1b2c57f83290f59 0xca63c187a1162a 0x129c300860d0d51 0x9aa354c32f0f6e)) (q (w 0x1aa415d829b0226 0xf7c58587ad05aa 0xca43a68783043a 0x45c3e086e90f92) (w 0x177a194caad0f42 0x1b2a354c2830516 0x1f043c18329162a 0xca655686e90f92))))) (q (q (q (q (w 0x99411b84b70e69 0x20343f087d0896f 0xaec2fe87ad8fd2 0x20043a684b70536) (w 0xf643c986cb083a 0x2ab43d083290796 0x1f0419787b7043a 0x1e82194c6e90f92)) (q (w 0xca429344b78b06 0x3fc13443298f82 0x200620e8a2a8dd3 0xa1c515c2930b71) (w 0xca6194871a955b 0x71a0f4c1e90e35 0x72419781e71186 0x87442841e78652))) (q (q (w 0x79c0dc874d034e 0xca40e4824b045a 0x72415186188393 0x79c0dc874d0a46) (w 0x1f020e4c7c10652 0x24ac3e241e78a46 0x724194c735051e 0x9320e4c71b0f82)) (q (w 0x15f40f3432f81ae 0x201436d855a8c33 0x107407682a314d6 0x1cd62bb81e68e37) (w 0x1edc0e58a410f05 0x1e4c25984b5013a 0x12dc39a87c912aa 0x16542e9485183ce)))) (q (q (q (w 0x3b40738a41835e 0x253402980571116 0xbc425388010c82 0x1edc1b3845108d2) (w 0x1e4c04e84fd083a 0x12cc1ea891b0f42 0x7243b384b50962 0x1b2e3e488510d96)) (q (w 0x17ea3c9c9851611 0xa8c3a6823711fe 0x203414987930536 0x114c32186410fbe) (w 0x1edc14384fd06ce 0x12d425884b3013a 0x1f2429681c90ece 0x1b2c3c186190f8a))) (q (q (w 0x79c25b87350a4e 0x22ea0e4c32903d2 0x29ac5898805091a 0x3b4151871b083a) (w 0x1f44285846a83cf 0x61434988690cc2 0x249c18a41e9883a 0x344209432988e6)) (q (w 0x1b6a1d3c3a3074e 0x3b44258803100a 0x240a258c2a308d7 0xc12259c5451072) (w 0xb541cd4047808e 0x12de20e8b0c896b 0x11ca2fdc0e50235 0x155230cc477143e))))))) (q (q (q (q (q (q (w 0x2762365c41f09ae 0x10841d846db85aa 0x256238dc2f10706 0x1cd61c5823f0212) (w 0x178a00ec01d08ed 0x88402b80530b16 0x24e04980f48bc7 0x16623a6c3851211)) (q (w 0x21ba073c0e701d6 0x17542e7476787c6 0xa7c2ee47838362 0xdf419d429f854a) (w 0x5360d3814c8f27 0x2af23d0c0db12a1 0x262c4d047b7819e 0x1f260328a7c8f8b))) (q (q (w 0x4ca400c0f11211 0x834248480387ba 0xc2db42098412 0x9c173400381e6) (w 0x201616a882a8b6f 0x18ea0e4c1c90f81 0x22623e0c0d9018e 0xb6c1cb482b8b02)) (q (w 0x2146063809e9073 0x47244cc2a30aad 0xdf41cd83b50616 0xc2e0d08638823b) (w 0x108c29687930641 0xbb457248bb8842 0x72449448ff85ae 0x25460e084a09253)))) (q (q (q (w 0x15641a885310641 0x1d402743518ab6 0x14c6270867a809f 0x712156c1c90559) (w 0x13a4270826d008a 0x13a62b5856d0a2e 0x15b616882f311fd 0x3fc15a84e902d5)) (q (w 0x11b4270849e89d3 0x2566077898691ff 0x181a0f5c1c903d5 0x72441246078392) (w 0x21ce0e48872904b 0x1cfa4b8c1c912e1 0x724004473f8392 0x360e4800c8013))) (q (q (w 0x1a82007c1c9001d 0x7244f746a18392 0x26860e489f0930f 0x25fa4f7c1c9156d) (w 0x7244ee497f8392 0x27c60e48af493bb 0x73250fc1c915d9 0x72446841cd8392)) (q (w 0x7260e48ade91a3 0x9aa55bc0090cf9 0x3c3244adf821e 0x2bd615a826495db) (w 0x1a3e0e884d50d1d 0x2ada40bc8170ce5 0x11fa55bc00f001a 0x120a57fc195098e))))) (q (q (q (q (w 0x2342584c195098e 0x145c2b548d1856a 0x2c2e07f82b5105a 0x20b4542807f02d5) (w 0x1fe37a80ff056a 0x1bd6004800f0c71 0x29c2507ca0f12e1 0xadc0f54a71856e)) (q (w 0x1f40a2816a961b 0x21742b7407d81fa 0xca0a2c5170472 0x5bc03f403380d2) (w 0x240068aec80ff 0x2bb614a86d290bb 0x2c5607882f30769 0x86a58bc46908ed))) (q (q (w 0x2ec35b421b856e 0x1182482c9050d62 0xadc5414b1982e6 0xeb41ca8abc9507) (w 0x2c6e22480ff0142 0x2a6a58ec16f0da5 0x2acc3ab4b1f8332 0x40c4354b2185d6)) (q (w 0x88c11381ea90d7 0x1ac09d81ea9647 0x2af209dc15902a6 0x664461415981fe) (w 0xac415581ea964b 0x29fc3ec889e964f 0x200a44fc753046e 0x145c415480380be)))) (q (q (q (w 0x1eda512ca251653 0x13242a547b782de 0x644461454b8a6a 0x3c00680109657) (w 0x14bc30b4b2d8012 0x2cbe20285748c2f 0x29fa37ac00d0de9 0x21ec0f54b31846e)) (q (w 0x29fc28d868490f7 0x2cd60dd82649667 0x29c05a8b150b31 0x2ca6594824c962b) (w 0x2b7a25ac82f0969 0xa040f54adf8372 0x2a5e02f8a968503 0x19e216bc2d715ed))) (q (q (w 0x166257bc109021e 0xb5a59bc0a7016a 0x2c9c55d42bf857e 0x2ce60de81d49577) (w 0x1182590cb211229 0x2cf62c08b3b86e2 0x18f6178863d0761 0x199c56882ab10e5)) (q (w 0x2c042ad466790d6 0x108c16b4b3f91b2 0x2364580855c9683 0x2366438872c8abb) (w 0x2c0608781090edd 0x21c45a1c5870e6d 0x1acc2504b458142 0x1bac05886cc8d67)))))) (q (q (q (q (q (w 0x2845a288d8968f 0x24ac39c48d9883a 0x2d2e05088709693 0x21c439b85790e75) (w 0x1cec03f86fa969b 0x10544388b4d0e6e 0x24142bb8b0a80ff 0x1fc5a587370e76)) (q (w 0x1fe050841511b2 0x162246cc0e31465 0xbac46c8b330eae 0xc7246cc37d0b12) (w 0x4ac02888b51642 0x191c537431d82de 0x2d1446c872c9643 0x2d3246ccb4b00fe))) (q (q (w 0x243c18e4b338142 0x1cb405080ff150a 0x1cdc59986fb1666 0xc7603f88d91696) (w 0xf6e48283db0e6d 0x13ac4798afd1671 0x1cc45268ab3032a 0x1fa41cb87d1122a)) (q (w 0x190c32088d1105e 0xf6c396844f01fe 0x1cdc39d831d120a 0xeb403f88d91696) (w 0x2cac593407f86fa 0x6e4580826b063b 0x21c406380d90ede 0xdf44268a6e87b7)))) (q (q (q (w 0x31442f876e8df7 0x213611b80ff01a6 0x8dc42fc02d1601 0x24a4441828091b3) (w 0x3840c88097164e 0xe5446c802d1186 0xa543e5884d046e 0x25e1ed88710dd6)) (q (w 0x9940dd8a530ce9 0xdf40878b270c76 0x2c940c882370312 0x21c406380d91186) (w 0xc743eb428180fe 0x15fc42e42818502 0x149437d829515c6 0x4419883250656))) (q (q (w 0x25408180d30246 0xc762c387a48247 0x16d407043db8df6 0xe5443880950246) (w 0x48e140809700fe 0xa545718a2f10b9 0xcc4192832b0df6 0x4606980c50022)) (q (w 0xa544c685870dc1 0x24a428f43db87b6 0x3840c8846f0132 0xf6c2da88c3164a) (w 0xa6c0dc88710022 0x48c59887d704d2 0x25c11b807f072a 0xb2c28f40118502))))) (q (q (q (q (w 0x6441564123859a 0x9942da88c30c9a 0x19d21edc095046e 0x169c3de45258b4e) (w 0x149c2bc83de8b4f 0x34c2d38395075a 0x6ec04a80e30a4a 0x4403f887107b6)) (q (w 0x40c0704097812e 0x21c404b8095000a 0x193204bc281072a 0x11bc46881eb12c2) (w 0x16d44618b250322 0x84c13481b9049a 0x4404b8b310fae 0x1bc0a74011846e))) (q (q (w 0x3861118ae8812f 0xf7a140c5870e59 0x2bf40eb43db8b0e 0x8641ae81eb044e) (w 0x146c13587f90d0a 0x241a1aec269047a 0x124c292c50508ce 0xa0637d82808af3)) (q (w 0xa042d3c9250e75 0x46008873700fe 0x1dba03fc1951275 0xa0607b80fd0fb2) (w 0xe6a426c0590d55 0x20bc45d859b162a 0x22ee1be85f10bea 0x234607b80fd0edd)))) (q (q (q (w 0x1f742cd86951095 0x28443e48d9883a 0x1434125824d0312 0x12c445d825b045a) (w 0x1bac14086cd10fb 0x38c1be82d5052a 0x443a782610546 0x2416272849e9177)) (q (w 0x4ac03288610edd 0x1892430c0cf152e 0x2aac1b8890787e6 0x21f2231c46308be) (w 0xb5443086cd01da 0x9840b982a306fa 0x1edc366487d8e9e 0x21f43d188d901da))) (q (q (w 0x443a783ad072a 0x118a43ec8b11176 0xa041f088bb8af6 0xeb41ca8173086e) (w 0x1a1c0f548d98f9a 0x236643e88d88d0f 0x22ea430c17d10c1 0xeb41f08173086e)) (q (w 0x21863e68861072a 0xe6c0b6c16d0ff5 0x236443048bb86fa 0x284c229486190fa) (w 0x38c14086cd10fb 0x16f41be80e3076a 0xb5447a86430c5e 0x3b443e8a5e91b3)))))))) (q (q (q (q (q (q (q (w 0x21f40c3817a90fb 0x16f4317864311b2 0xe541ee82d511ea 0x51c1d6874f06fa) (w 0x294452f417b8f46 0x44430817a90fb 0x5b60b6839882f7 0x21861be8b470d9a)) (q (w 0x27920bdc17b1161 0x189246cc537086a 0x189243ac42b10ea 0x2364162490f886a) (w 0x5cc3e5882b0b02 0x20ae21a8b3c858b 0x154429b84c90c4a 0x5dc3e585810a9a))) (q (q (w 0x34c03e876e91b3 0x10d4405807d818a 0x23641f884010c4a 0x1f2c0bb8a250b02) (w 0xb5448186270cae 0x1a32405c7a306fa 0xb12494c6cd168e 0x1b340768929080a)) (q (w 0xdf41ca87a31016 0xb163e583ad0e9e 0x1a82140c2810f6d 0x28cc20e87cd082a) (w 0x20e41a8480b86fa 0x2e43218599105e 0x261420e834b11f6 0xdf415186fb14de)))) (q (q (q (w 0x104421e8a0e8173 0x15cc4e9854b1036 0x3c405c87cd0a6a 0xa04375880b01de) (w 0x2e61ca83ad0892 0xd2e20e8a6b0fb9 0x28cc343841514e1 0xdf42b989d31252)) (q (w 0x1b34076834b0f9a 0x1d3c13082c50172 0x205c48140b98f96 0x5ec05c42c586fa) (w 0x1043b740b98022 0x2c8c06381d903a2 0x66447082530fb2 0x170c2cd811c82f7))) (q (q (w 0x4762f885f5105e 0x2ce41da82f10f71 0x1dbc310805f0fd2 0x1bdc1a8c0d3114e) (w 0x1ebc4e5819906fa 0x10440bd88608823 0x1dba0bdc7af0e9e 0x104654b812b00ca)) (q (w 0x272c20880cf1161 0x38c07686cd02ee 0x1ebc3a787a302f6 0xe5414088b082f7) (w 0x94a140c449075a 0xa04366868d0142 0x22c2140c19906fa 0x38c07686cd0f6e))))) (q (q (q (q (w 0xe540bd84490502 0x1ebc00883ad0e9e 0x47412d417b8172 0x8b43e686cd0546) (w 0x92c2ba80a1019e 0x28c208ec40504a6 0x23e454742818b02 0xd443d787b78332)) (q (w 0x272c3e5819906fa 0xdf449443518f5e 0x6643a7811d06a2 0x1f3208ec7cb0f5e) (w 0x1f2c3d7834b0eaa 0x4763a7811d0f46 0x73c108c21102d5 0x115c0f581b500f6))) (q (q (w 0x1ee2a7854d099e 0x100422a807d0c49 0x92c28b807b07e2 0x1dbc02f881111c2) (w 0x272c0bb841101a6 0x7aa03dc19910ca 0x119c47083519276 0x7540d381b50926)) (q (w 0x2ce422787b9075e 0x20bc02f888b0c86 0x34c1cc876f0c42 0x272c1be87b70142) (w 0x664071807b0f46 0x1f2c08e80ed0d9a 0x1d3c05c87af02f6 0x23ac1a8407b8022)))) (q (q (q (w 0x7540ec820f11c2 0x476181807a8173 0x249444f841d1259 0x141423484bd0e92) (w 0x21940c4847708f2 0x182c573869100f6 0x240c313865711ea 0x1d4a0bdc01106fa)) (q (w 0x5ec4b44351924a 0x443a8891d0e8a 0x19e20bdc11d08e2 0x33c0b78a970be6) (w 0x4744328b05032e 0x24943d3445582f6 0x1ef4272809c88af 0x93411c81eb124a))) (q (q (w 0x195c23b846708d2 0xb5422b89030c4e 0x6240c880cf06fa 0x47403d845510ca) (w 0x115e14a86e088ab 0xa543774479960a 0x11e403d89250f6f 0x5ee0bd811d08aa)) (q (w 0x1156032805f0c91 0x29bc405c9250f9d 0x1e94481882f0c86 0x1ec1be811d02f6) (w 0x33c37b8746823b 0x19441f852282f7 0x272c54b88f90cf2 0x33c3cd816f0332)))))) (q (q (q (q (q (w 0x24943d94811960a 0x20444328199102f 0x1ec008817b0606 0xbc42bc417b823a) (w 0x2ce40ea8749034e 0x19b4310805f1116 0x1bdc05080d30732 0xdf43a381991396)) (q (w 0x1e6c58288168af3 0x218637b83031023 0x1ef244fc2950dc5 0x17c59c81d5029a) (w 0x222c29289250c9a 0x204423c83990c42 0x28406280d30606 0x5ec2bc837d10c2))) (q (q (w 0x536008807b023a 0x5ec0a68199113d 0x119c41f414d823a 0x188444585230926) (w 0x2ce43dd82f10732 0x1bdc05080d30c92 0x272c22a81d5034e 0x4740a687b10332)) (q (w 0x1ec495807b06fa 0x5364188902823b 0x66405c417b94de 0x23342c3807a8173) (w 0x47403d83ad072a 0x47659b832080f7 0x148c41f8acf08fd 0x11e60cc846d163e)))) (q (q (q (w 0x120423f802f1599 0x8c451384ac805f 0x6440f544ad8a66 0x149612682530472) (w 0x1cb22bcc0ed0695 0x169a408c7370606 0x204635b8811160a 0x1c8a418c07b1685)) (q (w 0x1cdc39c80111022 0x20c4466401180f6 0xeb41ca8011022e 0x1cdc495807b0e6e) (w 0x14d4316401180f6 0x18b64b6897080f7 0x166c3318695088d 0x108c26b83b10c66))) (q (q (w 0x17c166442385ee 0x272c05c8a8f00ca 0x29d43dc40b98332 0x100c4834447882a) (w 0x10a421986248807 0x204620a8a748e73 0x1fa416284470fb9 0x111e1be89030c42)) (q (w 0x2412418c2230a01 0x144c29c81eb039a 0x2b44574876e90c3 0x2aec53f8227047e) (w 0xd72453c1bb01fe 0x63443c435d8376 0x23ee147801091c3 0x1f2a483c8d10265))))) (q (q (q (q (w 0x25cc1cd492991f6 0x258626a84a29277 0x10424b6c5831251 0x6ec35944119296) (w 0x263659389f08d67 0x284e07e80f70c99 0x69c0dd84df0f71 0x289e14787ca944b)) (q (w 0x1bea517ca5912b5 0xdf442b4a518176 0x3fc1ae87bb10af 0x1e941d687cf083a) (w 0x15dc47d87b112da 0xdac4eb4a539252 0x2234573844b0416 0x190c454828b0ab6))) (q (q (w 0x20bc29f880d0c1e 0x240c31586210c4e 0x8bc3b8837d05aa 0x1f3c151841d0022) (w 0x1d443d8896d0f4a 0x24a42bb88fb14a6 0x16f4417893a93af 0xdf405b80e30236)) (q (w 0x23ec4eb86cf0022 0xb5441187d09277 0x10743dd882386fa 0x1ec41d687cf06ba) (w 0x275c3678011016e 0x24ec4b688fb0f4a 0x1d4249dc9290aee 0xdf405b893b02da)))) (q (q (q (w 0x23ec4eb86cf0022 0x83e10781c69277 0x4f409c839314c1 0x15940b781670136) (w 0x18f204dc5630abe 0x65416781d900a2 0x10744c682271612 0xe4e2bb87a50f9e)) (q (w 0x3fc1c9835d0f75 0x25b449d837d075a 0x19221c9c92911f6 0xf7a2afc109021e) (w 0xeb41ca85270726 0x1f3a1c9c96d1252 0x158e071834b0aee 0x1a5444682d7072d))) (q (q (w 0x3c4317859b105e 0x2c4c491842301de 0xb5e178837d0546 0x156c16786230d21) (w 0x13c420e82a3148a 0x293426a809b0f9e 0x1bb412283ad072a 0x24ec2b1837d051a)) (q (w 0x1e941c987511252 0x26e47d801112da 0x26c3dd82d70b3d 0x1e941c987510ee2) (w 0x26e49488fb12da 0x26c36780b702d9 0xdf447d83930ea2 0xbc4485409b8022))))))) (q (q (q (q (q (q (w 0xe4e157890c85af 0x4f4211c3710c49 0x5f4555815308c2 0x100c1ba84648ac7) (w 0x118c21584350c4a 0x118e08786b2886b 0x26e04d85231251 0x2b920a8c13d02a1)) (q (w 0x258217bc2f905ee 0x16043d1456585d6 0x1f3231ec09b0c47 0x229c3dc46b38ae6) (w 0x18bc47786ea914f 0x38c46887dd1156 0x17c56548ef86fa 0x22ac4688133157a))) (q (q (w 0xf7414686eb02de 0xeb41ca863d0892 0xc62455c6cd0022 0x199c3b74017802e) (w 0x5bc55e87c90186 0x280c355466781fe 0xe6247dc05100ce 0x242e12d85f1105e)) (q (w 0x60c2cc82dd11c1 0x1af635e87dc8307 0x248c2ad848d167d 0x23b42e787e9101a) (w 0x18840c6853f0b16 0xdf41cd88790c56 0xd2c07780f10546 0x18f420e86b291c3)))) (q (q (q (w 0x12d431746b38136 0x202225ac37d0fba 0x18f435980b711e2 0x1142317c0111156) (w 0x190c0908923061e 0x188441785c50fd2 0x15cc3e683990c56 0x104231ec0b706fa)) (q (w 0x10460be840501fe 0x1e8c04d8b2f0f99 0x2c1c2f846b38dd6 0x8bc35982a304b6) (w 0x2ec37584110e9e 0x26c008837d0142 0x229a208c7a30d9a 0xe6c31087e90ce6))) (q (q (w 0x1044366837d05aa 0xdf4151890a8d67 0xa6c4ba48ab845e 0xe6c315853f04b6) (w 0x23c6117837d05aa 0x1f32485c28d0dd5 0x1acc3a788ab11e2 0x18bc04d80110822)) (q (w 0x10142b146b3882a 0x105405080bb0dd6 0x23c6202890a9157 0x183c18a836708c2) (w 0xb543d1839b0c4e 0x1acc1d788ab02ee 0x26c008837d0f46 0x1ace20a86cd0c5e))))) (q (q (q (q (w 0x10743e68535088d 0x13da455c62f0136 0x63a486c1ad05f2 0x29d43dc88131432) (w 0x188429f888b0f9a 0xc8416d83970c56 0x60c117876d0cde 0x22ac1d780f101de)) (q (w 0x1f3429a89a50e9e 0x1acc20e841b082e 0x26c008837d082a 0x12d20c1c62f0eda) (w 0x158a1d7c1830822 0x284317882b10ea 0x1bac0be809b080a 0x4436687a30176))) (q (q (w 0x29fc28d89648823 0xbc413587b90536 0x20341d88a2505d6 0xe6c31087e91116) (w 0x38c3e6837d05aa 0x1fac282855c8d67 0x17742e784b91432 0x20342c585950aa2)) (q (w 0x62c0c682830a7e 0xe6c43c862b0c42 0x101416a82a3045e 0x3bc48587a30eda) (w 0x1f34359874f01e2 0x18bc04d801106fa 0xebe20883af0306 0x441d78b2f1215)))) (q (q (q (w 0x5621d7c7a30136 0x56622483ad072a 0x2944208c16f0dd5 0xf74570455d8f9a) (w 0x1d3c2ae81590186 0x18dc375853f153a 0xe543e687dd14a2 0x5662248011075a)) (q (w 0x2c6c00880bb0821 0xccc3dc4411896a 0x2ac05e8595121a 0x17dc117876d06fa) (w 0xa74150828b0bba 0x1d3c11786bd0536 0x26c00881590822 0x5661d781830d9a))) (q (q (w 0x1f2406188030edd 0x11241d68395157a 0x443e68a510dd6 0x12d616a88e08823) (w 0x2944375816f0821 0x104607180110f9a 0xf7416a88fb0259 0x23f22c5c449072a)) (q (w 0x162a2e7c4ed056e 0x5bc1d680a101c6 0x162e00880bb0dd6 0x1ee453a887713c5) (w 0x18de29a88230bef 0xa34375862f0136 0x5642c584110022 0x5663668183075e)))))) (q (q (q (q (q (w 0x20ac140837513c1 0x2c9c1b1816a8307 0x130c1b8889b09f2 0x14e459143638c4a) (w 0x130c0c182810a06 0x18bc42d809a8307 0xd621d7c1590f5e 0x189426189e91646)) (q (w 0xebc1acc40d07f2 0x5643d7862f0136 0x566008828d0dd6 0xebe0b983e10869) (w 0x45c31783ad072a 0x421f0c7a302b2 0xf861f086eb051a 0x105420e89a50f99))) (q (q (w 0x2dc1be893107f3 0x26c3a783e10823 0x5b400881590c5e 0x440ac80b706fa) (w 0x5662a1859e8023 0x26e008892b0135 0x1a320b6c41d0969 0xf8607680b706fa)) (q (w 0x1c820a6c14d0895 0xd844ba4435924a 0x9a21b0c5350ad2 0xfac55b44b5812a) (w 0x15a61f5862489f3 0x127a2c5c0490941 0x7360f581cd09da 0x722276c4c90a05)))) (q (q (q (w 0x7aa0e4c51300fe 0x27442a885038996 0x18be2a685130a72 0x15aa359c2af03d5) (w 0x27bc15684e70ad2 0x210c2a684cb0992 0x15922b4c5730a6a 0xabc5864565834e)) (q (w 0x13540d384a28ad7 0x25042ad82eb1152 0x14fc3f4880d1192 0xa8c20e862b0c42) (w 0xec40758b408d7b 0xed62b6837d076a 0x11f423f81f30e01 0x130c2be88a30a26))) (q (q (w 0x15b6593816a83e7 0x1c72380c5870e25 0x2c9c30347c99256 0x1fae10085b88c0f) (w 0x1532401c43d0de9 0x2a1c1b0834509f2 0x13e629a82bb0536 0x13460f584d10aa1)) (q (w 0x2c9c0f5823d0345 0x208e1e48a628347 0x1dca421c58112a5 0x110c35047738586) (w 0x2fe35d80be8d43 0xbda43ac5730a95 0x14b404842f78582 0xa9e15384ac8123))))) (q (q (q (q (w 0x24b203ec32d00f9 0x1450b44ad9362 0x14741d4847b14d2 0x102c12685170a9e) (w 0xc223dc0dd04a6 0x129c25f403194f2 0x21e6061894a897f 0x164203ec0cf00f9)) (q (w 0xabc4c345918c62 0x154429c8502855f 0x16409045038a9a 0x1af449e8a9a9137) (w 0x10ac48746bd86fa 0x22ae2b487cc9147 0x22ac20e863d0821 0x24ac36687370f46))) (q (q (w 0x16041d7890a8823 0x104449583ad072a 0xf843a7892b0e6e 0xebe49587370d9a) (w 0xeb41ca86671215 0xebc3e4892b0e6e 0x104625388a687c3 0xfc420088a306c5)) (q (w 0x1ebc0e482810b02 0x3fc1f081770822 0x1efc3e48011075e 0x204431b41c99256) (w 0x5b43e685350ae6 0x1e8c14686eb0eda 0x24ac39b81c90e9e 0x5b425387b882db)))) (q (q (q (w 0x24ac3df87c90022 0x1af416b87b882db 0x8bc2f582490312 0xd62124c92b0f5e) (w 0x1f34140c5490ae6 0x1bac0b687af0492 0x1f2439b87a3051a 0x5b649581c90e9e)) (q (w 0x4f4066807102a9 0x1894265856314e6 0x1bac43b85511146 0x5dc14685811056) (w 0x1cdc0b688f1075e 0x217c59840719256 0x1efc00884a70f72 0x1c7403882371256))) (q (q (w 0x1f22066c92b0e9e 0x1c406687af164a 0x1daa066c92b0e9e 0x1b343e680ed0546) (w 0x1e8a0aac92b019a 0x5b649587cd0df6 0x7263d780b90e39 0x1fa44c483b51175)) (q (w 0x10843fd85bb0fda 0x1db43df86cd02aa 0x24ac3e680cd0546 0x1f44188524819b) (w 0x228c312837109c6 0x5dc46c840107e2 0x4403ec4a70f72 0x1c43df85430e3a)))))))))) (q (q (q (w 0x24ac066816d0b02 0x24ac06680710392 0x336332849280e3 0x160405c807d0f5d) (w 0x1f63df80110a86 0x14d42e782af0665 0x129c3d741558ae6 0x1b340aa80b90f72)) (q (w 0x5562b4874f01da 0x15cc29a89e3141d 0x24ac038887513a6 0x5b645085ba80e3) (w 0x13da0b3c13d02cd 0x726076887d0a1a 0x1182108c21111b9 0x17f2124c1731146))) (w 0x157c2bb1572 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,51509329287318229683920247373133037572),(3,1026939476591943827),(4,119860593524869),(5,954848893111279751),(6,119860593524871),(7,119860593524883),(8,9150346227178059522133),(11,12101532525202183069701),(14,107598235323386771133341701),(17,815244452427899013),(22,12148162693),(23,1031448573710205077),(24,1153060607123431581),(25,59243416400319521383055493),(35,126457663250575),(39,7305658333200229924999),(48,7969808679346279424133),(56,139094060081172),(61,1153061709319774398),(62,626472621581068603728641843285),(63,1139536614974136489),(66,6493974569610130817159),(67,62870636581021727692275848),(72,4686035996358533095479),(73,6896232216620433909786073026838532),(75,6383294111765882896517),(77,761166618121920597),(78,1121527164602957921),(92,1139536611954204825),(95,15717068780757343856017412),(102,11474343244840013709350),(112,96218610188421),(115,15089828501747556081668),(121,767606847874518221259964350482),(122,25994340335139282386731012),(142,2150158272886700134584116373004294),(145,1125997773176488068),(146,12950091770787864870978),(155,1270046982634954773),(157,8117351106738832703633),(161,140204444541154),(162,9408839381174900383916),(164,140754468692125),(166,3726679203735935795280),(168,8117553768722064375948),(170,631425893744034870502124871703),(171,923346236043640980),(172,141304224751742),(179,8191340761509778399382),(182,1265541735216627734),(189,4685927911616743645266),(192,1315079681447600149),(193,633901773822821834628080672928),(194,14093884498193632993367),(195,23623114769),(199,1648386740299874350),(209,100616992293017),(215,886453928013460644046087569414),(216,1324114368627269638),(225,8523413684433464918150),(228,257522661221316976361771155481),(229,16711852185),(230,9408879933363091505321),(237,11363577185613537116185),(238,37480611379034499618013212),(241,9445804942310728138925),(243,38387896242242555199545369),(244,38388006954236044213231703),(245,12483674284),(249,139104932896980),(258,1396146124343336982),(260,13208337187768711503919),(263,1035927981732978822),(264,76774980719650129333895310),(265,100617462079638),(266,1751936540138848260),(267,18858098736),(269,9445881505701805949078),(281,15237433991081509568534),(282,262462330902642123870004674578),(289,140203706269883),(291,121510263562405),(292,77380403053827703516528797),(299,1540287703248216083),(304,1491011),(305,8191075030989150511246),(314,257522057164172478927826354196),(315,1400667318371532822),(318,968391031027835033),(319,124258908332187),(320,9408979024652407218333),(324,1031448573240713380),(332,207993875794555023565875363844),(335,1819524075560099884),(339,4685968444562810036279),(342,140200551833772),(343,3468379733113528778777),(345,1031423832416747653),(350,80273342496835),(351,32039855016569794759639046),(354,463926292795531286),(355,108311694327940),(356,109411205955716),(357,116008275722372),(358,124804368744580),(371,116561924366468),(372,125358017388676),(379,262474421489161483201370275844),(385,16711950489),(386,126457663250566),(389,8449424029661579591814),(398,138555176222816),(400,15053020595190753755202),(402,112709740839044),(403,1153060607526371541),(404,32644834507279763107266628),(405,113809252466820),(407,117110136520857),(408,120406322233476),(409,140204712976574),(413,15385147574503101579341),(418,140204713124045),(421,4685909891720541560854),(423,13208337187768711651407),(424,136901412503606),(429,68010194893611054185111712),(430,1040449173949063318),(432,1153061709319626942),(434,127008023109777),(438,193520556679185),(457,9408839379524223475862),(463,8449626718586067517589),(467,5111721883152247919017177722159257),(478,69823731201487537983512728),(493,1121515618589900952),(500,170428262178854),(502,9371954918370892693659),(508,77380587624830883626475607),(513,1117016417478754461),(529,1117016417277452492),(538,16711483518),(547,633902378359604118451779182614),(554,9297920205609078169724),(555,123155772317792),(557,9445746396616225063119),(561,8523413693229625057431),(565,38388006882169101574660121),(567,15436906723),(572,9187519006129589231785),(573,139102516584605),(587,619042261483807790925434208406),(588,1531271707766267929),(596,1603340298196131908),(598,115457101795687044351639596),(600,4686035996358532849689),(601,4612235516962333696082),(602,824256599484965011),(603,103367843486942513972305945),(607,1612349146651205719),(608,1639378441399271468),(616,9445872497405053059246),(617,1135037413527748780),(621,17114833071),(622,1837529677708247086),(623,1612345298226176038),(628,77380661294713592918311065),(630,1153060606788083888),(631,1144045712428351662),(635,26297162157928486757777430),(636,792359005804077737401494437936),(641,140754468700334),(644,14094708658021262041135),(648,1927607717301207090),(656,17114800344),(658,99517480640660),(660,16711950551),(664,140203236565190),(671,3547447),(672,139104932864213),(677,140754603188429),(686,628948499298329982467203309621),(687,1135007721545826428),(688,3137895),(690,127001042673703),(693,17114325164),(694,8191178622027588354190),(698,140204712927452),(700,4685909891720541560857),(707,2040033),(708,572010484829167686),(709,1040455772025315463),(710,186926976639044),(711,21476286526),(712,1040457420286345351),(713,1751958533056086060),(714,1823994134176776196),(715,3318039),(716,1842008532686258180),(717,3514711),(718,229256563998828),(719,141303955308668),(720,14610298737421724516418),(721,3121509),(722,468427692929744904),(723,136901278285876),(725,3547409),(726,7969961813278951940243),(727,12617996332616565071891),(729,3186967),(730,12282404997),(731,116561924366473),(732,262470492037476332793191841836),(735,3449113),(736,180871340670984),(737,3514649),(738,3547417),(739,3318043),(742,3350821),(744,3252519),(746,1769972931565568044),(747,14352044320389790793794),(748,1783483730447679532),(749,14499618272979467206722),(750,1819512527466643500),(751,1842030525603495980),(753,163422896224259102404061036553),(754,14794766178158820032578),(756,3416373),(758,9224371956933029675165),(759,846811137941312940441556729943),(761,12147990675),(763,77380661434362020375011430),(764,14942159953224739758086),(765,1261038133911388179),(770,3547457),(771,127005875339414),(774,3449161),(775,3481929),(776,3514697),(778,14942340130748496445506),(779,15385147559110341443610),(780,881501563393400308432514744324),(781,127006881996969),(782,1878068121400131634),(783,80273342496875),(785,141304224743520),(786,136354073264332),(788,3514709),(790,140754602934444),(791,1153060608331710647),(792,109413689344135),(794,314470321470415540720478142508),(796,92368775725188),(797,1026900988382969956),(799,954843394345042004),(803,3514721),(804,1134987379439861884),(806,1143994578694602878),(807,963850593599782998),(809,15385071003414905397316),(810,1071983720276615343),(811,3481957),(814,257522661737848336671119294472),(816,3449191),(817,3481959),(821,1765480330611507246),(822,819735405523927094),(824,972865490711134341),(825,1540287703248683030),(826,1035908187637710950),(827,684627416702812184),(828,1008886589873487968),(829,130857387729094),(830,810728206269186100),(831,1116993323170717828),(833,999917328870719511),(834,1040455772025577641),(835,1148517422460141725),(838,382851049981132820),(839,886437307940069363370683064418),(848,17114833111),(852,224857241853998),(857,140200551760044),(861,548888),(869,14093884496543895789647),(874,12080873597),(877,186923755462741),(884,100617260679321),(888,13134550210374361849892),(889,972895727549358228),(890,119860593524904),(891,125906229469332),(892,792728653515661445),(893,572010484829167636),(894,1153060609606721693),(895,959366238378991749),(896,16711483488),(897,140754468700333),(898,9445746396616225054880),(902,16845807764),(909,1540300898462031959),(915,972894629648474259),(922,117110270566547),(924,1148554259522642124),(926,69521425955105635693084806),(927,1148518522240204950),(934,14647106653327127003140),(938,17114833125),(939,1035926876180766772),(941,119998505593084561080893444),(943,1144039658134085701),(944,990910129817165977),(945,968374537145360519),(946,9445746397716005191887),(947,5132063715691100230139965900783764),(948,959382732328190084),(951,136349240836228),(953,32039670540121858879045636),(955,1531270607113789465),(961,32040297616812779986280454),(969,15385147574503235821645),(976,8449599696438547423365),(982,15237582618667923464254),(987,139648446742653),(992,8412530535465772695652),(994,7139722654736088710972879837610028),(996,2072744),(1000,1540287703718486098),(1001,2892057),(1002,99517413433477),(1003,104465887043734),(1004,99517144998021),(1005,1720444885033271358),(1006,1540282755446382614),(1007,1878069770868924493),(1008,1720444882952806462),(1009,3416421),(1010,1265563178176659478),(1011,3468379737509561810952),(1012,3383639),(1013,433311053604868139712348897324),(1014,3383607),(1015,2287643984011888607240),(1016,3136225745947647483926),(1017,3416445),(1018,572025879401341022),(1019,4612235513113774637133),(1020,130857387319462),(1021,1261055728110739476),(1022,154487088513044),(1023,1121513969187749985),(1024,119989097627488584571437060),(1025,1148540514352070824),(1026,13134550210373489418276),(1027,1153061709319676109),(1028,186922815889428),(1029,138555176239228),(1030,3383679),(1031,84122774044758),(1033,13208364209916567396422),(1034,8302025742199402438809),(1035,136904499511396),(1036,77379554463061318959366301),(1037,17114833116),(1038,188572754493520),(1039,3137889),(1040,210562987049040),(1041,1139534415213011077),(1042,1153061707843354796),(1043,5571380636553549897766),(1044,140200014823574),(1045,1139534415548506272),(1046,140200014921878),(1047,3416405),(1049,436895898468384788),(1050,1860056472475123774),(1051,1720444885033402462),(1052,1531279404348096589),(1053,25692699239112873404039188),(1054,115465033918161135642271766),(1055,9482657902458339401864),(1056,1720444885033402430),(1057,139103322087600),(1058,140200014946454),(1059,846844681832268996679970267158),(1060,1720444884831944759),(1061,1720444885033271351),(1062,136349105725449),(1063,968389378672681031),(1064,63475284052849770200481939),(1065,689132662241525788),(1066,707149264204234888),(1067,463926293265309781),(1068,1071983720075149383),(1069,140754468774108),(1070,1135026966690889852),(1072,1139548709937578153),(1073,14295670931),(1074,99516809453721),(1075,120411020517526),(1076,3449175),(1077,855784545856987271),(1078,13134550210372348305444),(1079,9335025395928627650708),(1080,12282405012),(1081,105015844151461),(1083,140754468577437),(1084,990879889489076371),(1085,8117351113336103870612),(1087,7748434238013413949587),(1088,7748456756011550802067),(1089,855784546259771542),(1090,140754468700269),(1091,68010047053911997807755400),(1092,1013428677844189334),(1093,3383655),(1094,1720444883154198590),(1095,7969961814377993674887),(1096,1139534415481462938),(1097,77380587521269540660576461),(1098,140204712927445),(1099,1040428282288341127),(1100,1720444884832075831),(1101,153933305774097),(1102,115465033918152339079282710),(1103,125354795573348),(1105,136354543165644),(1106,1040449173949046870),(1108,1396185707164614694),(1110,1157562007659987028),(1111,1017933926403367090),(1112,16644276349),(1113,468427692929761288),(1114,3837359668177857462280),(1115,999919528296767638),(1116,3137847),(1118,382843353399721992),(1119,13134824931601100324932),(1120,1153061708313157822),(1121,12282405028),(1122,1121513965160767573),(1123,100617461989524),(1124,12618144956902162448454),(1125,3136306818988283953160),(1126,1121519466880598168),(1127,1126004372998119581),(1128,136349710737540),(1129,792726454156796037),(1130,139102919516317),(1131,175930383720496),(1133,1589840495638200382),(1135,100617461932165),(1137,1148538865957093533),(1138,27649646686),(1139,436900846740488214),(1140,436900846740586566),(1141,15235195044),(1142,1396185707164639270),(1143,41210449288278876777456491339602108469),(1145,117661570228358),(1146,15385399766187703443524),(1147,1148556458747240655),(1148,124806717800596),(1151,140203236565158),(1152,186923755413524),(1153,186923755413586),(1154,127008761045158),(1155,9150557926050648621188),(1156,1787965337157812228),(1157,16644276277),(1160,1017933926738911410),(1161,468427692929761348),(1162,1026919676791791668),(1163,12080971901),(1164,1040432131183132807),(1165,16711868629),(1166,1026920776303419446),(1167,7674638256168252801159),(1168,1144031964371361887),(1169,12618144956902162473030),(1170,2089209),(1171,2924873),(1173,2072825),(1175,153933305774085),(1176,436900846606368788),(1177,1126004372998078621),(1178,92368640614409),(1179,18858385488),(1180,436893145997934600),(1183,1121515618522431574),(1185,1031448573777313925),(1186,1540278906014556182),(1187,572010484829044758),(1188,141303955308597),(1189,990879889489035411),(1190,3579091736498750930966),(1191,7674624745369370738828),(1192,1040455772025577607),(1194,16711868569),(1195,1126024165952250003),(1196,1396163717401862163),(1197,13208364209916567396390),(1198,8301827554674377588872),(1199,193528073035870),(1201,990912325283455124),(1203,7969952822021810364549),(1204,100066028134454),(1205,138550680191030),(1207,138553901416550),(1208,1153061707238981804),(1209,1135032458745126981),(1211,118210252169397),(1212,14647012062339038109700),(1213,64079746868077093224218708),(1214,139104060407987),(1215,1148517422661345425),(1216,118209647976595),(1217,25703489630),(1218,69825498669118),(1220,1396149973036507155),(1221,193522570109019),(1222,100616858050710),(1223,9408956492909435797708),(1224,1139534415213011140),(1225,1144034165945630846),(1226,3137817),(1227,68916889244808476659810461),(1228,13208337187768912502791),(1229,1720444884831576111),(1230,8302007697010741919892),(1231,1720444882952527919),(1232,1026940575633998021),(1233,140204713033950),(1235,108210667240147478123102255),(1236,841831266974903526344485814276),(1237,1135029716073300092),(1238,13134568226422474448964),(1239,9445872497403442266260),(1240,210015244607582),(1241,210015244501051),(1242,990910129817288852),(1243,14094897809210108289103),(1244,207993875794555024665588318212),(1245,108312969494662),(1246,12101532540045589946385),(1247,114861382656092462492778540),(1248,1148555359436914878),(1249,990910129816895557),(1250,8117535783463230546077),(1251,14093884496543492988990),(1252,623989487689483388551901184148),(1253,1031423831812808851),(1254,932341890627543180),(1255,269902968788186869195566759980),(1256,127008761110703),(1257,17114833069),(1258,981902380337037398),(1260,186923084324932),(1261,1139547059999326365),(1262,1139540462862188716),(1263,12101532542244747280389),(1266,9445872512799088427165),(1267,8412688192243149996164),(1269,572025878663118910),(1270,23623114831),(1272,855784546058444950),(1273,1148554809681100897),(1274,9445881514501657575622),(1275,122408425186410819356295234),(1276,119688342092277903713206338),(1277,38386973864499874327928857),(1278,139104932700317),(1279,140202162446517),(1280,8523395679932774531204),(1282,3579091732646768836616),(1283,8523395679381877997718),(1284,959366236432547868),(1285,572025879535558750),(1286,8117490718327281189009),(1288,117110136520861),(1289,1143998428126150782),(1290,13134644787616005505101),(1292,1396172513025081391),(1293,3456759802610970293228846808983953707041439748),(1294,1148538315999994054),(1295,8781690619463803961513),(1296,1531279404347629573),(1297,193520556818449),(1299,16913465397),(1300,139104932864215),(1301,309517049676330112222436474926),(1302,92369245626500),(1303,314473646274736963223181312038),(1304,1153060609606852828),(1305,436900846740586518),(1306,1540298698834763798),(1307,16980582616),(1308,75264155563089663045582945),(1309,972865490711117959),(1310,125909249466541),(1311,129757876101284),(1312,59485062437019034444379789088444694532),(1313,9371702650813209567317),(1314,129757876101316),(1315,815243902068105350),(1316,1531279404347662361),(1317,572024229395677246),(1318,1121527164602982497),(1319,37480722203628425615786021),(1322,1013430876867567764),(1323,1153060608667295957),(1325,53332421566486),(1326,923346236244992154),(1327,12617964804669589348377),(1328,1126026915805282482),(1330,382843353399738388),(1331,382843353668198422),(1333,12655038445049581330454),(1334,9335065929974743187652),(1336,140754602934447),(1337,9335065933273747423377),(1338,1153061709118496990),(1339,468427692124020744),(1341,140754602811582),(1342,5903665252851260653701),(1343,1040432131183288470),(1344,972885831676248197),(1345,1148555359436914863),(1346,761192459732680849),(1347,1148557009912316094),(1348,999917878962176135),(1349,999917878962151559),(1350,1040453574143393927),(1351,139103590695076),(1352,139104127328388),(1353,153933305790481),(1354,14093884498192760496183),(1355,761196308224704647),(1356,990910679572709523),(1357,127008962543780),(1358,1396185707164639254),(1359,11437553330685045284889),(1360,999919528296767623),(1361,215421516141055859897210675204),(1362,4685968444013859700798),(1363,8301741982433502462088),(1364,7563957791726800871560),(1365,9445746397714998100125),(1366,37782842978067640652152878),(1367,981901280825409620),(1368,127005338443912),(1369,1040457421293019305),(1370,1121515609998917656),(1371,981897982156111924),(1372,15237433991081979469849),(1374,614085967227608350223638904980),(1375,115465033918153988346667030),(1376,226507918942295),(1377,100617059377302),(1378,116010624778388),(1379,999917878961578119),(1380,2576128491667288936085707345477676),(1385,1134986279256858705),(1386,1157562007659970644),(1387,1116979029519540358),(1388,30830043577577798159613956),(1389,136899399221272),(1390,76775497444674020832575662),(1391,104465886945415),(1393,1008926177124515936),(1394,262470492037476332790507159556),(1396,96768366002309),(1397,8744747577974843482260),(1398,11275567229),(1399,67103352950438941372235908),(1400,1040455773166313607),(1401,119687567288493311217205314),(1402,140200014921894),(1403,1008906931979452512),(1404,8117526774614708363397),(1405,11437373172956055117849),(1406,117661570228361),(1407,125909249401001),(1408,136351724003460),(1409,968374537145335961),(1410,4686035998007800537143),(1411,229254953082962),(1412,125907236135081),(1413,1153061707239055513),(1415,12617996332616565317651),(1416,56493954600969034386773374402056871957),(1419,13134550211474074664996),(1420,9445746397716005126301),(1422,92369782513692),(1423,1040457421158785193),(1424,235853767778391),(1425,12483698857),(1426,125906363785385),(1427,12819292332),(1428,1139534412930850964),(1430,981897982155915292),(1432,1040432131384615062),(1434,1040435979809603753),(1435,15089819494548301324294),(1437,9445746397716005118112),(1438,9335065933273747808416),(1443,1116978479696093205),(1444,136901278269492),(1445,12282404885)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715667,get4 s2715667 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715667 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b342bc88710e9d 0xb5e49580710142 0x10742ae88ef1579 0xf743d180a10f9a) (w 0x2dc3668395075a 0x1ebc25385f686b3 0xd6429a85730502 0x4403880bb0dd6)) (q (w 0xd6649587bf0f92 0xb5c05c817b0f5d 0x1cdc3d187c906fa 0x2d1a0bdc92b06b2) (w 0x111c3d780b90502 0x1f3429a857302aa 0x1c41ac873702f6 0x24ac3df87c90022))) (q (q (w 0x7942728a1e8173 0x1ee42a884cb10f6 0x2a5c3d788f3094e 0x5f420281831056) (w 0x1efc00883ad0b02 0x1f2405c80bb0dd6 0x1c405b86cd0142 0x4649587371256)) (q (w 0x2e403880a11651 0x1f405c40bb8022 0x1c405d8b470f92 0x99a008c92b0022) (w 0xa8c38440718a36 0x2c8c0f181cc80fb 0x9b414d855a8173 0x1284251851b09aa)))) (q (q (q (w 0x23241d982eb01c6 0x2ee20e87e9101a 0x160426184050aa1 0x5ee087864c82ab) (w 0x287a0c1c0cf0a49 0x7942728ab115fa 0x7964db84ac839b 0x46a140c38b10fd)) (q (w 0xe2c43742d78fca 0x1f4c08d43598192 0xebe275856e86c7 0xed615a828d0e75) (w 0x22a1f0c6fd0d61 0xd5e03c816b06ae 0x441d688cd0f09 0xeb4071835c8823))) (q (q (w 0xfe629183f88843 0x18943e683b5075d 0xfe42a381590dd6 0x192c2278415083a) (w 0x101c210811b0b8a 0x6920acc40b07ea 0x6960e88ae903f6 0x9940d281f7164d)) (q (w 0x144c28d846d0a9e 0x6ec1d6835d08c6 0x5663e4841102b2 0x5640fbc92b0f45) (w 0x203426a883c82b3 0xbac32084a30fd2 0x7ee20e894d08a2 0x5660ac892b0e9d))))) (q (q (q (q (w 0x18ba1d7c57f0a45 0x441d7878507fa 0x15043a043af8b02 0x440ac83af0e9e) (w 0x128c3fc85ee82b3 0x1f842aa829b09aa 0x1fa420e80bb0a0e 0x101436e40bb901a)) (q (w 0xb2434243af87fa 0xa442ee43b5859a 0xb6443643f9850a 0x108610f82ba8823) (w 0xa6c252851b04c9 0x20f43f082eb09aa 0x1fa440683b3076e 0x135442c83b0888f))) (q (q (w 0x1b32249c55b0fc2 0x20f20acc1591256 0x8ce25b82330aca 0x562252c0c91295) (w 0x1fb454e44b78ff6 0x56407684b70b76 0x15042ba87cc896f 0x15fc03d454787fa)) (q (w 0xa6c2a387850f12 0x46c2dd87ed15f6 0x1f322a3c01101da 0x1fb457d829b0666) (w 0x56425b87fb0b76 0x10f41a28ae28a93 0x1e9c2b88a8706c2 0xd861b58452868b)))) (q (q (q (w 0x105c20d855b8b72 0x17440d880010eb6 0x3b412a82610bb2 0x6c419987c68363) (w 0x3b412e84850516 0xa8414e829b045e 0x2bec14d834515f6 0x1fb43f4864b0a92)) (q (w 0x151c3fd85bb0b8a 0xcca14ec159096e 0x203411943338536 0x8ce20e80ed0fd2) (w 0x97c11881ef0361 0x171432587e904b6 0x46c2dd87ed040a 0x15c427c833301da))) (q (q (w 0x170c11986030e76 0x1504396811b0b76 0xa7439b87290e66 0x440ac80ed090a) (w 0x1b4420e88488363 0x1b32118c52b0a6a 0x150435f429d8362 0xa341f043338022)) (q (w 0x4435f8231068b 0xccc361841d1306 0x5640d886b7053a 0x1ada0acc29d0afa) (w 0x1afc2b88535068a 0xa740ac86d10022 0x6dc28141598362 0x8c6205862e8363)))))) (q (q (q (q (q (w 0x29ca14ec17914e5 0x3c163433382fe 0xd1617282df001a 0x268400782cb0751) (w 0x2ea1d4c00d0012 0x88c0d240bb8376 0x140c0d884c3034b 0x6c636b840b0aa2)) (q (w 0x2bc0d882310dd5 0x443c2871d02b2 0xb0416183b08363 0x14c17987e68463) (w 0xb0e31181b08583 0x146424f84f10a9d 0x1bac20587670a2a 0x1d3c22483ad0376))) (q (q (w 0x443c280af0142 0x5640d882c30e3a 0x3ac16041b18e6e 0x14dc1c485ec81d7) (w 0x6dc0d242c18816 0x16040aa85030aa2 0xb0e0768abe834b 0xb0c3d181a50e39)) (q (w 0x17d429f859b0d2e 0x1e14375840b153a 0x1cdc0768011015e 0x22720d2c1b102b2) (w 0xa8c54e8a6b1172 0x24ac0d241b1883a 0x15cc29a86fc834b 0x6943e686eb0587)))) (q (q (q (w 0x443c28159015e 0x101c55b40af9256 0x29d42a6843d088a 0x1ca439d85350ae6) (w 0x1b3400881a5015e 0x5661c28b0e815f 0x2ba09dc1710275 0xb1c53640af9256)) (q (w 0x34004800f0596 0x1194382832706ea 0x5dc2c083d707fa 0xec62ef84dc834b) (w 0xe8e1fa83890745 0xd5c0b183ed02d5 0x69c413416380ee 0x1a7a0b5c26504ce))) (q (q (w 0x170418d435786de 0x97428580cc87c3 0x3360e4850f09ee 0x29c20e4c42914e9) (w 0x3b4066425d888a 0xfb61b8845a819b 0x1fb43f482eb108d 0x47c0d385bb0946)) (q (w 0x75a214c0ed0fde 0x974359443d8456 0x1114401425d94f6 0x113c14d88da88b7) (w 0x12de11281ea88cb 0xba202dc05b0255 0x8940b142e980d2 0x8961b5832082c7))))) (q (q (q (q (w 0x2422077c0ef1001 0x12fc3da44dd8072 0x82c33544f78956 0x13dc25f84df0bb6) (w 0x5ee084817a89f3 0x155a280c95f0a01 0x16541fc453589b2 0x11860bc84608a6f)) (q (w 0x238a2a3c5f907f1 0x37c33b45498712 0x157602b89de8aa3 0x29022b1c3850b5d) (w 0x16522b4c2f104ae 0x153a2b8c5f9125e 0x222c2b445758682 0x15c32085798fd2))) (q (q (w 0x22d422885af80a6 0x164c2f045c185e2 0x29ac51a45cf8442 0x174620e80ed03ce) (w 0x1f1a03ec07d0e41 0x1f0a2edc7bf124a 0x25543df45eb9256 0x12a616a84a88bdb)) (q (w 0x1c622f7c4e30cf5 0x45430f45f7964a 0x44c13345f9821a 0x12ac25785570536) (w 0x1b9c16a8a668c47 0x17e437f88df0f02 0x188a2fcc23701c6 0x69c253895b0ac2)))) (q (q (q (w 0x17e453f82690f6a 0x12ac2fb87ab0e32 0x15863648791046e 0x17aa2fbc38101e9) (w 0x15843df8733051e 0x1d2c3c885db0bda 0xd743d6877e8ac3 0x1e1455a83d3083a)) (q (w 0x24943c445db822e 0xeec31888f28bd7 0x127c250826909c6 0xaa40d58a2e8bdb) (w 0x17e619387848553 0x1e54448815b116d 0xfc422f85f90022 0x86415c415b946e))) (q (q (w 0x117e16a89ac8573 0x17e638780110e21 0x56a311c0110f29 0x641ce415b884e) (w 0x192c2e280b50242 0x1522213c643105e 0xbec24e454987ee 0x5408d44eb89d6)) (q (w 0xbe40664015823e 0xa1c564462f835a 0x20422846378526 0x2ae42dd8641023e) (w 0x137408f408181da 0x17144c4825f002a 0xc841b6864b0a7e 0x17642ef80810836))))))) (q (q (q (q (q (q (w 0xaec1498287043e 0x2b92040c0ed14b6 0x5408f836d0072 0x191c4c4825f0836) (w 0x180c3f68ab90b7e 0x296c04085fd0c02 0xdc4d4403981da 0x206510811b0242)) (q (w 0x66c240802703a5 0x14c402688fe83a7 0xdc00c8772809b 0x46c090839d0732) (w 0xde06e8a548033 0xefe16482cb077d 0x1e2226ec36f1169 0x22b420a841d1616))) (q (q (w 0x1be431f45df883a 0x99c4f8823f044e 0x17aa31ec0ff10d6 0x3fc22886410bb6) (w 0x176e293863d0536 0x7640fc81750119 0xd9c1b786a300ce 0x17ac2ef85da8bd7)) (q (w 0x3fc4c682270e1e 0x176e181877b0e1e 0x45c2ed8ab50a4d 0x19cc1f384f88bb7) (w 0x1f8c3f4888b142a 0xf842de85bb069a 0x11a424287e7023e 0x2c9a1a6c2f1094e)))) (q (q (q (w 0x2b721f3cae9044e 0x13f219ec323067a 0x130c51f45df89a6 0x49609284248bd7) (w 0xc561a782ef0629 0x8bc05580bd0005 0x6b417a84948007 0x2f61ff83aa8157)) (q (w 0x11ca01bc3ff006d 0x404444434f910a 0x2d42ca442587a2 0x1ac0a74495814e) (w 0xe9e1ec83a68c7b 0x127205ec3d70179 0x144c29d853d0172 0x2e62bd8a7509c2))) (q (q (w 0xcfe289833f0ae9 0x15d606280d30c9d 0x193a332c0cf154d 0xa62333c05f00ca) (w 0x954130895915f6 0x11a410489a68cd7 0x1f8c40283968413 0x72c3c4467b905e)) (q (w 0x297c2ae85688d67 0x19643f4888b0c22 0x15a617884690ca2 0x13e2308c17b04d1) (w 0xdac2dd84171116 0xf8408f87e706d2 0xf8617884a7090a 0x14402c843d0d5d))))) (q (q (q (q (w 0x3b406681a707c2 0xf543d386d10eea 0x1e6417887b3094e 0x15e21f0c7890796) (w 0x26322bcc05700a6 0xf840bdc75302f6 0x1af649b811e87c3 0x10f2364c05d112d)) (q (w 0x218c326805d037a 0x1af237cc1970d5e 0x3b437c836f00b2 0x1e641f087bd02f6) (w 0x149c1ea83cb0f4e 0x1e240cc81970322 0x1f3435986d10e76 0xf8617d85ee82f7))) (q (q (w 0x11f20bdc17b0e41 0xda44a6447d898a 0x5b408f46b38836 0x1af62c187a682db) (w 0x1f340bd89490a45 0x1be614787ce82f7 0x1bf6029803b023d 0x222c5c58b0385)) (q (w 0x21e237fc40907ee 0x142c1a7470582de 0xd3e41787e30736 0x2f21cdc3f70749) (w 0x10c457740bd81a2 0xe9401387688ecf 0xffc05e8a3b026a 0xcb420943a582fa)))) (q (q (q (w 0x191c32c44138646 0x13be4e684ee8ed3 0x226a276c37709d9 0x29fa3b5c36f126e) (w 0x42c1df47e18226 0xfa2085ca010222 0x2bca1dfc0e915b2 0x230404e40ef81de)) (q (w 0x11ae20e846a8fcb 0x27a3f3c4d5106d 0xd8c229409f8482 0x287455083048483) (w 0xd8e08983c6860b 0x1fe602b80531211 0x154041801b0241 0x18d4287833a8037))) (q (q (w 0x14b4151889904b6 0x139c21f89a280ab 0x200616883968107 0x200e20f83690895) (w 0x1dce05a8773072d 0x201611f810d04d1 0x135c3e8874d0b41 0x3544b3474d883a)) (q (w 0x209e06888869023 0x28aa418c1710da9 0x156441b820d1366 0xfdc0a845598a5a) (w 0x20f64fc844e82a3 0x201a423c2e51369 0x11b403f48078ae6 0xac1a182e680ff)))))) (q (q (q (q (q (w 0x6ec01188c68687 0x121427c4023832e 0xc8c1aa85de89f3 0x736111861b039a) (w 0xd5604e851b1421 0xb641c189990e99 0x285423b87d1076e 0x1a4c3f188690cc2)) (q (w 0xbc4234841d0d22 0x5a2efc4a703d2 0xec1c1874d05b2 0x1f4425f83b7142a) (w 0xbc42ef84a709be 0x21a434887e3083a 0x11a434986610c1a 0x1aec24284f7002f))) (q (q (w 0x10f225fc6930cc2 0x142c13a44df80ce 0xe461c888ae89ef 0x6fc32a821904d9) (w 0x26604c88708433 0x9ec43880950fad 0x8dc23680990a3e 0x26614a86dc812b)) (q (w 0x67c12880cb005d 0x8dc23681bf03d6 0x8dc25a45df812a 0x67c12844b58bbe) (w 0x7ac08482188bbf 0x8dc04a84b50bbe 0x68401782b2812b 0x67c01785de8433)))) (q (q (q (w 0x1642159c23708da 0xed431c44b5846e 0x11b410c8095096a 0x11f40064219846e) (w 0x9ec28f8389068a 0x126c479804b04da 0x274451e81eb046e 0x12e271821908da)) (q (w 0x9b62408943058d 0x9b40d08ab30c71 0x25402584a10382 0x9b2025c21908da) (w 0x12740e082c90342 0x86404a846d093e 0x664185404b8096 0x706236809504da))) (q (q (w 0x2210cc30112a1 0x9b616382e309c6 0x2444136830b0901 0x12740df82b303d6) (w 0x25411b84a11566 0x11b402582190382 0x24444e881ea837f 0x68424082e30012)) (q (w 0x25411b82b30592 0xbec23682190382 0x2462025c04b037e 0x45448c40958206) (w 0x1afc00886c08207 0x7063118784837f 0x21ca136c37f0c2d 0x32c2a842b3847a))))) (q (q (q (q (w 0x291412385ea8617 0xbc37b42478986 0x16a24fc46d0332 0x1dcc1ce405b81fa) (w 0x1f6c1068836896b 0x3b413b825e841b 0x35c185427786fa 0xcce20283328617)) (q (w 0x13422a8c3d7104d 0x12ac1d8440d881a 0xcf61a0833c8763 0x19ea1a0c2ed0d65) (w 0x8c43ad44d185aa 0xe35d80028463 0x15621a7c0b7069d 0x14ec0e445599362))) (q (q (w 0x10ac58c41c98af6 0x9c0ec459187e6 0x443be402785ce 0xa4c4df45df8f1a) (w 0x1a443f9852d0c2f 0x47c0748b368c47 0xc843fc86398242 0x17ea32ac41f13f2)) (q (w 0x15c0298599166e 0x3b451945998c72 0x7c1478aa28bf7 0x28cc321882f072e) (w 0x18e61be844f1262 0x9ce139827104b5 0x11f400682ff0bdd 0x10bc54442ff88da)))) (q (q (q (w 0x19ee2c08a568bdf 0x1d9a064c0c91531 0x5dc33881330086 0x1ace080842507a2) (w 0x7aa199c4310665 0x1c444186bb95fe 0x146c11e86ba8e9b 0x99c11e874c8d77)) (q (w 0x9c613883b08e9b 0xc720b3c16f02cd 0x2b1c577475b8892 0x4f41f983ee8ecf) (w 0xfce031855e87df 0x1f2a2afc1bb0bd9 0x13843f245ed8eb6 0x1f0c04d475b8aee))) (q (q (w 0xc3422647738e3e 0x20bc3f486431246 0x248a226c41d0c42 0xe5c1848311103a) (w 0xc2620e837d089a 0x1e92188c9250f95 0x1f3c3b985ed0612 0x45c1ef43098622)) (q (w 0xc240e587868623 0x17b43d2444d8f96 0x4d439384548bdb 0x1e5a22ac71f01ae) (w 0x2b12393c101089a 0x9606b8811004a 0x1c9c0988a810ecd 0x27241f5841304fa)))))))) (q (q (q (q (q (q (q (w 0x35c2f68449070e 0x1e5c3b0845502de 0xf643e5427d889a 0x5d402d427d84fa) (w 0x1e5c4aa87ca80b7 0x9f613e87870612 0xe641bf8381057d 0x8dc13442bf873a)) (q (w 0x104e20589c487d7 0x11a417a8a150239 0x7f41a384d2823b 0xd1e25d84b283fb) (w 0x96a226c41d0961 0x11563f687e9128a 0x12da1d5c2e10755 0x5cc40c44b78452))) (q (q (w 0x1c9e24a85dc89a7 0x1523b0c4151495 0x190c320853f101a 0x17142cc40558c96) (w 0x4dc49847678c56 0x18d42e3837f04da 0x190c1438293053e 0x113c14a8a4b1416)) (q (w 0xcb420741378a5a 0x7c05f426d8646 0x21a440483970766 0x12b43488693105e) (w 0xbc407f860703da 0x1c8c17982ed0eae 0x10745828589052a 0x1cb45a481170a5a)))) (q (q (q (w 0xf64394837d0b0e 0x169c29383d30e56 0xbb6231835c817f 0x1cec22687230e0e) (w 0x1adc5a4872b0286 0x272179c5870e5a 0x113c320880d0fce 0x103e5a485870e5a)) (q (w 0x19f2231c64306c1 0x2634402822715d2 0xc822e3c1130376 0x17143ef86078b32) (w 0x1c8c44c86970d22 0x2d2429687250e66 0x8642e387068ee7 0x27426a87730b8f))) (q (q (w 0x103c20c841f0e52 0x1cb435b85270796 0x19a431147d18b0e 0x26241b086548c47) (w 0x1a5429f85c50c8e 0x1c8c15188990d2e 0x2d2429687250e66 0x1f962c3872d0832)) (q (w 0x1cb452684d50b8e 0xf2c394840f0b0e 0x1f4439786b70a4e 0xbce0a182f30e76) (w 0xb640e8830d117d 0x21a4118822b076e 0xdbc34985a10d3a 0x1f6c52d87f70ca2))))) (q (q (q (q (w 0x14b420e80bb03f6 0x38c39d829b0682 0x6ec1ae8577166a 0x1cb439287330a46) (w 0x1c1c3958b490b0e 0x190428041fb8e5e 0xa6c1578ab9043a 0x27cc270875b082a)) (q (w 0x1c8c226873b0aee 0x1adc5a4872b03f6 0x1cb20fdc5870e5a 0x2d2429685871496) (w 0x20344cd82ba855f 0x190430287df155a 0x1c94399864b0c86 0x14b429383cb0e52))) (q (q (w 0x44c038440f9692 0x13f2280c2a30e46 0x57c55b8497099a 0x22f4050814f027a) (w 0x1ac046808900a2 0xd9441884b703d6 0xdbc2dc869d0402 0x24cc229836106ce)) (q (w 0x105420f8419081e 0xabc36a82870526 0x1cb439287330a02 0x1ca428c851b0b0e) (w 0x249439d85270796 0x144c5a4846d0e5e 0x170c30188d68113 0x1c8c3b98599040e)))) (q (q (q (w 0x28e41b1414f8e4a 0xc842dc814f0226 0x107c20c840f06c2 0xabc1438293082a) (w 0x1c9439980890536 0x146428d85870e5a 0x1cec29383cb0e52 0x2d24236872f124a)) (q (w 0x7ec1e58729122a 0xbcc28d846708da 0x22605f86b70a4e 0x244a0a7c7df08c5) (w 0x13e20afc36905de 0x15a20fdc6091116 0x14c3fc8619070a 0x16840fd83190aba))) (q (q (w 0x57c23487250e66 0x7ee2c3872d094e 0xabe1b584bb0651 0xbce20b838311d1) (w 0xabc19085cd03f5 0x11a4392873302be 0x1cb45a482f3094e 0x16bc45941fb8b0e)) (q (w 0xd041b4844f01da 0xca625384690836 0xe0e319866309f1 0xe0c12b87f90699) (w 0xca419085a101ce 0xbcc0fd82d305b2 0x1cb45a487250e66 0x20bc25a40e78b0e)))))) (q (q (q (q (q (w 0x114c2d2864300a6 0xc64493861884af 0xc8402982f50b9a 0x1ccc51086db096a) (w 0x57c0a784690e4a 0x161c3968b49094e 0x62434784fc8707 0x195c4d684770972)) (q (w 0xe0c31086271116 0xdbc34e87070456 0x53c0af825706ce 0x1ccc1e58729122a) (w 0x1cb405f86b70a4e 0x129c2348b490b0e 0x95e04487310e5e 0x5e20e80170ab1))) (q (q (w 0x1ccc19482f303f6 0x11a425382af0e4a 0x1adc5a485870e5a 0x1cac3ab872f017e) (w 0x7ee044873104ae 0xca4179801701cd 0x1adc5a487250e66 0x1d5c2c3872d017e)) (q (w 0x22439882570e56 0x5e39781fb05a6 0x161c39684650e99 0x234a073cb490a5a) (w 0xdbc0cd869d0456 0x43c084894d0cfa 0x1cb420e80e701c6 0x79c39187070b0e)))) (q (q (q (w 0x1d5c492873b0a5a 0x1cb405f86b71692 0x5c04487310b0e 0x89c19e802681cf) (w 0x2b0c4c681951612 0xd8431a40278226 0xa8c4c2828700aa 0xb4424a88ca80ab)) (q (w 0x177407487f906d6 0x39414386350bb2 0xa4c3f284d900aa 0x1c8c15189851496) (w 0x1ccc39d852d004e 0x1cb405f86b70e4a 0x5c04487310b0e 0x39c39583cb0e52))) (q (q (w 0x7fa013cb490a4e 0x65458482270686 0x110c5388971098e 0x1cac1e58577002e) (w 0x9e013852701ce 0x15614382930c69 0x273a013c0270e0d 0x18a434485450526)) (q (w 0xc1c09b84b50832 0x14b417782f506d6 0xa7c29a85dc83cf 0x20bc40682bf092a) (w 0x190c32082870526 0x79c0fdc52d08a6 0x169c0f3c2ef05ea 0x149c23883cb0e52))))) (q (q (q (q (w 0x1c945a485870e5a 0x39c39580270e66 0x1adc0448731002e 0x1ac4a74017817e) (w 0xedc00a82f6804f 0x112c19c85448113 0x5e00b8736817f 0x932023c35f008d)) (q (w 0x2cea073c23b018a 0x11b451e42578866 0x23ac1cf8252855f 0xbd62c0889285df) (w 0x6c217bc3f712c5 0x13241a4430781da 0x10fc4c7432986ee 0x85e10b811a8673))) (q (q (w 0x5a1a1c3fb0755 0xc243c343498e1a 0xdde2fc835f8f2e 0x292a1c1c97913f1) (w 0xe1620e8a330a0e 0x22da1cfc42b07dd 0x27b404043ab8872 0xfbe13e86ce8103)) (q (w 0x1fc43082471461 0x91e2c3874480ff 0x6641fbc28f002d 0x24ac3a884f108fe) (w 0x148c2368247013a 0xf4c1af42478e12 0x157a1fdc5270396 0x274438f85270d76)))) (q (q (q (w 0x12c1fb440f88da 0xe461c8800e8097 0x103a219c5db0d7d 0xfec367404b8096) (w 0x91c495804a87f7 0x91e1e787128097 0x1e2a171c2e30011 0xf54389440f8022)) (q (w 0x1a141dd82ec8897 0x6ec132826b0a36 0x26c3a142658a4e 0x1d2c0e583d30e82) (w 0x1f7414a82988137 0x192c2e280150236 0x113c32087e90ac6 0xbec22083c6802b))) (q (q (w 0x24ac147831c85db 0x8c57b8b3088c7 0x1d1423180170e26 0x10740a644658b0e) (w 0xc342c4414d86fa 0x149c3a1809b029a 0xd440e5874112aa 0x12c3a384650d72)) (q (w 0xd5c419409b8e12 0x93427a80a10d92 0x2bc4180851b0946 0x1f642f9866d037a) (w 0x246c3a082d512d6 0xa3c00b85230a86 0x119402587470e12 0x1494272835486af))))))) (q (q (q (q (q (q (w 0xa5436b846781ba 0x5c293835707be 0x45c3848449051e 0x281204dc4650136) (w 0x24ac3a8435780b2 0x1a440f2409b8136 0x8dc50841e58c86 0x12563ff846488ef)) (q (w 0x86427a8ae90591 0x148c232809d0d0a 0x9c210cc09b100a 0x20343ed8185041a) (w 0x12cc48184bd0c42 0x10740a6837d06d2 0x8dc1fb414d8a5a 0x229404d41858136))) (q (q (w 0x61404d86e912aa 0x8361ca8494830b 0xa541268a470da5 0x26c48b82370206) (w 0x1f8428d82188207 0x26c138c1bb0433 0x40e0c2820d0206 0x1c44081891b0e1d)) (q (w 0x9941f383b48207 0x6ec1ae8109021e 0x26c0dd82190136 0x9c438f41038206) (w 0x15f404d81030f2e 0xfcc21e41038a46 0xd743208a230d5a 0xeb420e81bb0176)))) (q (q (q (w 0x148c2be809b0206 0x148c2be871f08ca 0xf7a0c2c28f0177 0x149c232844908ee) (w 0x1f04438420d8136 0x10cc0a682950dc6 0x121408b81cb012a 0x2ec23281030096)) (q (w 0x61400b809b046e 0x21c448c8a08812b 0x7408c414d846e 0x1fe428582d9061a) (w 0xecc1db823108a2 0x171443486470ac6 0x12b434b86930d2a 0x38c1a08a5b0b42))) (q (q (w 0xa4c0f287e3029a 0x1b6437186e70fee 0x14b420e84850d62 0x2541ef820d052a) (w 0x2ec0c280170a4e 0x11240258103075a 0x25ea00ec09b08ca 0x1842025c6dd01b2)) (q (w 0xa3c00b82370046 0x742cf87210376 0x7604d85230aee 0x284c32680c51509) (w 0x19c36481d9032e 0x190c0c386af0456 0x127c3d98903105e 0xdf41ca844907be))))) (q (q (q (q (w 0x8e29186bd0f32 0x256008828f0611 0x149c3cc8023002e 0xd944c940238e42) (w 0x22f402c86af11aa 0x2ee0db89048137 0xa3437788770135 0x167c03f875f016e)) (q (w 0x8c1ca828f0f9e 0x2554368407f8e42 0x8a03fc02300fe 0x14445e409b92aa) (w 0x93427a80a103ae 0x2bc4180851b0946 0x1f642f9864d037a 0x148c04d86d10046))) (q (q (w 0x8e390807f002e 0x8c1678b1f0ebd 0x8e03f80170e42 0x1bbc29182950b3d) (w 0x32c12840238046 0x69c0b6407f8476 0x26e0ec81d100a2 0x40e12280af0df1)) (q (w 0x1e2208cc4f108fd 0x26a0a6c0231236 0x92c11682391646 0x3b40bd8103002e) (w 0x1e2429383d90da2 0x740a687990046 0x26e49280238e42 0x11b452681990231)))) (q (q (q (w 0x42e221810a8207 0x14940ef84e50399 0xeb42a1829510a6 0x5c35f8527156a) (w 0xa3c00b849f051e 0x6dc28d89048233 0x1ac406e8525049a 0x5c08c81cb052a)) (q (w 0x72c56d4119851e 0x1e1a0b6c119029b 0x46608c816d1256 0x18dc37082010305) (w 0x1e6c1a38091052a 0x14b41478017093e 0x1e2c1be89250046 0x9842c3879f0d86))) (q (q (w 0x4641ca801d04aa 0x6fc181878a8123 0xe54048831d0022 0x2c1404d40918232) (w 0x5b60488119003a 0x15d40cb880f1509 0x137c11581bd03b2 0x1fac292418380ce)) (q (w 0xa4c14380a1083e 0x53c41989851496 0xb540c186a506de 0x8c3c6852d0546) (w 0x1e441fb8925093e 0x7412a826102da 0x5b60488119072a 0xd7a001c03b0005)))))) (q (q (q (q (q (w 0xe540b681839256 0x2c44404416d8232 0x1a44147882f0696 0xdf412a8261152a) (w 0x2444628118830b 0x1d84503409182da 0x19dc1808111037a 0xa5435889810fb2)) (q (w 0x7404d852d0546 0x255429383cf0d86 0x2444aa8adb0122 0x96c00182588137) (w 0x26c1fb4003845e 0x246048895515b6 0x103c3bd409b8e26 0x5b604886b48233))) (q (q (w 0x26e0b683030135 0xe6a0b6c0910e21 0xa2454d41cd8712 0x836126801683cb) (w 0xa8c10cc75b0045 0x8b604d801d0536 0x8c296841d1495 0x8b40b6809b124a)) (q (w 0x2444aa86b48137 0xf641bb409b8136 0x26c048871e82db 0x8c616a870e845b) (w 0x5b2116ca370459 0x26c048822d07a6 0x5a2048c0910d6a 0x1a1a03bc077056e)))) (q (q (q (w 0xb2a03bc0770c7a 0xa8c1c2409b8012 0x5b6576871e82d3 0x159a116c2331581) (w 0xc042514233888a 0x99614a86de84b3 0x1ca0b4c0ed02d1 0xb8c54d40738b52)) (q (w 0xda455241a18342 0x9842cc86550642 0xf6a138c98504aa 0xa262938091022e) (w 0x1c4a0f2c46d03c9 0x5c14483cf08f2 0x91c29342898a4e 0x146434187ee848f))) (q (q (w 0xb66251849d034e 0x235c2ff87df0249 0xd4c14383b1040e 0x1b6c149884b1132) (w 0x954130862b0d2e 0x28444d42e38a5a 0x1b2428d86a7049a 0x17cc3ec867915e2)) (q (w 0xaec10e82950dc2 0x121417186050b8a 0x8c151879f075a 0x24400e8247124a) (w 0x149c1e7879b002e 0xf3c3bd892b063a 0x24210ec2890a4e 0x161c10e85270622))))) (q (q (q (q (w 0x91e293844b043b 0x1494144c0dd08ad 0x149c10e83d50176 0xa2412642e3802e) (w 0x5c12382e30a36 0x876293821d07aa 0x87610e892b0639 0x11ec38f844d0431)) (q (w 0xeb41ef801d002e 0x11242938091022e 0x119c1ef4247843a 0x11240488117075a) (w 0x91c00b8527043a 0x93649f8526848f 0x24d409089950aa9 0x55c20a80a102e2))) (q (q (w 0x9fc1e3852b14ba 0x3417f84d50a3e 0x7ac11c891107c2 0x29342728017055e) (w 0x45c1ef83010b16 0x87422485270122 0xa26236801d04aa 0x8e414485151265)) (q (w 0xabc0f58247049a 0x87452684e5002e 0xb2413f88508513 0xa240e183b90776) (w 0x7ac11c89110342 0xabc236801d04aa 0x9341ef83e1002e 0x149c0488117048e)))) (q (q (q (w 0x87452684e50892 0x180c4cd88d68343 0x16642dd85c3101a 0xa1c20f85b90642) (w 0x53c4c28a4b0526 0x1c7c38782a30a5a 0x9840d087150e32 0x7412a8091043a)) (q (w 0x22a20d0c247049a 0x20bc3f683970a1e 0x6820e1c5bd0b76 0x68610e82191256) (w 0x10c1ef89810599 0x139455880e106aa 0x45c0db861b0176 0x24400b84490a4e))) (q (q (w 0x96205dc21d0342 0x38604e82cd037a 0x281c2dd84151069 0x75c028803f0242) (w 0x27e210cc1bd0602 0x282c45e80e50ff2 0x187c16a814f14ca 0x86431d86490096)) (q (w 0xf7c07084d509ea 0x28406e80d9018e 0x95413080bb0a4a 0x51c2248527022e) (w 0x24400b892b0a46 0x1d6c011801d0546 0x872025c21d0342 0x2ee00b85230206))))))))) (q (q (q (q (q (q (q (q (w 0xf7a025c1a10096 0x37406c80c701c2 0x149c00b8091022e 0x382081c21d0892) (w 0xd540cb83df1302 0x45c04e810311f2 0x87422485270122 0x86409140e1802e)) (q (w 0x37406c80c707be 0x149411c827b0142 0x135427284f50572 0x9542bb802301c2) (w 0xa6c2248527022e 0x7400b85230096 0x562070c091043a 0x19ac14c85f50b36))) (q (q (w 0x16ec02b83950236 0x2ae421480eb07be 0x95413083ad01da 0x110c3884103822e) (w 0x51c22485270206 0x244070804b0536 0x27cc20a84e1003a 0x55c23e4103843a)) (q (w 0xe241c683de8247 0x26e006809a82af 0x24d409041598722 0x48c52e80a102e2) (w 0x29840ab815908fa 0x1124293811708da 0x8e40708091043a 0x12c13c827b002e)))) (q (q (q (w 0x1c3c0a782708247 0x1c4438a87190796 0x14fc2e289890246 0x138c15c88990d2e) (w 0x24414d852709aa 0x12c070801d04aa 0x40c011852d043a 0x20bc0d484b48247)) (q (w 0xc842cc85bd0386 0xa1c149841f0b72 0x1c3c4c2814f1496 0x1c5438c83cb0462) (w 0x14b40918a4d0e22 0x24414d852704c2 0x12c070801d04aa 0x48e10e81030046))) (q (q (w 0x48e09180e10e3d 0xd94220893505b1 0xf7c37a83bd09c6 0x15f44fe847b0292) (w 0x149c00b81170246 0x24414d821d0892 0x48e02580e1003a 0x11ac1ef847b0e3d)) (q (w 0x40c0118123075a 0x74025829b01c2 0x149c00b8091022e 0x5b2025c21d0892) (w 0x20f2070c04b1256 0x195c32187f90952 0x20bc072836b0626 0x299445e88330c4e))))) (q (q (q (q (w 0xb5412a82611202 0x149410085dc8207 0xa1c1498a4b13ee 0x1b9c151852d029e) (w 0x40c05080b10dda 0x1ec2091c25504c2 0x48e09186e3052a 0x1e5a0a4c09915a9)) (q (w 0x5241e5822d04ca 0x249449580230246 0x12c293801d0176 0x5c291821d0122) (w 0x87c2ec404b81c2 0xa2c28487828177 0x8bc454828311ae 0x48e41782be81c3))) (q (q (w 0x3820a4c4f71075 0x40a070c80d0bfe 0x167c2b34103816e 0x8c04e85131356) (w 0x12c49587b10206 0x8c270801d0122 0x12c048801d0206 0x24ac3c3892b0f62)) (q (w 0x1fb4070409d9236 0xf1a070c5e70bd2 0x55c21d81d30936 0x11fc173885d09e6) (w 0x76c0c48a9b03ca 0x38c074871f01c2 0x138c01182a30fe2 0x7408b84850286)))) (q (q (q (w 0x24ac3c387c30892 0x293423685270096 0x27648d809d0122 0x274070c28f0095) (w 0x24ac070831c813b 0x3843cb409d813a 0x8a04ec09d1256 0x12c18e89250362)) (q (w 0x24404e80ed1256 0x32200ec0e1003a 0xdf41cb402387fe 0xb740c682748097) (w 0x10e421f86f48123 0xb60168016813b 0x1c9a064c1ab04bd 0xea2070c1ab035a))) (q (q (w 0x26d442382e102a2 0x40e0b886ff00d2 0x5a01bc037002d 0x5b414780dd81ba) (w 0x273437a41438a86 0x5661ba82f482af 0x1c7a0c6c4430c59 0x47404041a1851e)) (q (w 0x198432384a71026 0x188c2e2882f0fc6 0x1a5c34886930d2a 0xa4c14386350aae) (w 0x25dc03e411d8a5a 0x107c4fb811d0536 0xf2c38781370832 0x5c4aa86b50a4e)))))) (q (q (q (q (q (w 0x1c2c49287210342 0x7438b871f0e32 0x211449041a9866a 0x46c227870901c6) (w 0x21c438441c38ff6 0x158c04441d381da 0x192c32085c50fd2 0x74c52d8719089e)) (q (w 0x1c5c00b83350286 0x2482044c711003a 0x6a438f8089124a 0x76e0e586b48113) (w 0x22638f828f0112 0x1c5c17885890869 0x1c3c0d48711003a 0x70c48b40898112))) (q (q (w 0x20bc321862b0b8a 0x5a0d4c7111012 0x33c0b641c3819e 0x33e38f828f002e) (w 0x2bb20a1c1430e1d 0x5b20f2c111148e 0x11041e282fd148e 0x5c0f288670dea)) (q (w 0x796044871f051e 0x50a100c7d7002d 0x17da0a1c0a10352 0x8662278931084e) (w 0xdcc302858f010d 0xe341cc86f50c56 0x86420a83c706f6 0x2c3188041008a)))) (q (q (q (w 0xfac10981c5006a 0x9543eb82370536 0xeb4050801d0e16 0x1ad438789170286) (w 0x52c0ab400b81c6 0x5c403a8165027a 0x25fc1084041948e 0x291c0b8804100ea)) (q (w 0x2c071891702da 0xf2c050876b0d36 0x33c35a814303ca 0x1c82005c71f0112) (w 0x2c20a8443026e 0x7438b87190e16 0x50c0f283cb0e1e 0x2e38f80cf0d6a))) (q (q (w 0x16f414989cf0b39 0x141c1bf823106d2 0x1a3453282410236 0x28438c870b0016) (w 0x50c0f283cb0e1e 0x2e38f80cf0d6a 0x2c168836b1065 0x50c0f283cb0e1e)) (q (w 0x1c7c05080cf0d6a 0x14c0fd84348017 0x7438b87190e16 0xf1c04e87208083) (w 0xc5c07182eb03ce 0x20041bd8041023e 0x19142e2882f0c1a 0xd841b5864b0c86))))) (q (q (q (q (w 0xf4c35a814f05a2 0x7438b87190e16 0x1c7c0448527063e 0x4bc0b7816c8083) (w 0x1161e9800b0202 0x4dc20f89f70239 0x1c2c390807d130a 0x249438c801d0e2e)) (q (w 0x11435a891710e2 0x1c3c00580410e3e 0xcb421c83048083 0x10648d8040808b) (w 0x76a03ec23b002d 0x1c5c17888e703a6 0x21e1478017003a 0x104388800b0e3e))) (q (q (w 0x116c521409d882a 0x274387801d0e2e 0x27602087110112 0x5647382f90029) (w 0x1c82067c3d90399 0x47638781850a42 0x2004339801f01dd 0x20bc3f4804b1012)) (q (w 0x12e1be86430c82 0x1a6c1478077002d 0x1c840a38b1d030e 0x7438b82f10b12) (w 0xad407f816680ef 0x1c8403b804b0e12 0x1c2c178858911d2 0x4f400e87170e32)))) (q (q (q (w 0x1c44067870f06fa 0x1c842a4811c80ef 0x51c00e87170ba2 0x33e38880770d6a) (w 0x1ad40d48b4b122d 0x3bc0e6870e81df 0x33e03b80cf0e12 0x1c442a48921010d)) (q (w 0x1bd403b80cf07be 0xf7c29040778892 0x245c0e98a331242 0xdf41ca84490d6a) (w 0x25fc27f40878e22 0xa3c1b3869b002e 0x18e40258453030e 0x13a42b5870915d6))) (q (q (w 0x1c2c273857714f6 0x2c7400e87170e32 0x1e4c321404b828e 0x24842968137089e) (w 0x9b4043804b0e42 0x1c5c38c870b072a 0x1dc3888449003a 0x2240058041013a)) (q (w 0x94516404b8e3e 0xa3c00b8135025e 0x963878b1d07b2 0x92043c57714f5) (w 0x5c44e64025828e 0x94434d81f503f2 0x15ac38485170072 0x21c43885670536))))))) (q (q (q (q (q (q (w 0x1c6438584e70aee 0xe449080148073 0x1ad40d0801703a6 0x1c2c03b804b004a) (w 0x27400e87170112 0x1c7c00580410e22 0x16d400b400b82da 0xf5c06a8342802b)) (q (w 0x164443b8aae804b 0x5e41bc85811056 0x217201cc147075e 0x5a020cb2d052a) (w 0x64400b404b833a 0x21e125801680ef 0x5a044c24f002d 0x35c00b409d8faa))) (q (q (w 0x3561298016819f 0x5a06bc0d9002d 0x31400b40c7818e 0x32e0658016818b) (w 0x5a069c0d3002d 0x65c00b40d981be 0x3be11b801681bf 0x5a08ec239002d)) (q (w 0x67c00b41378332 0x52e46180168287 0x5a0abc871002d 0x231c00b4167907e) (w 0x616475801682db 0x5a0c8c8f9002d 0x23d400b41979302 0x6764cb80168333)))) (q (q (q (w 0x5a003c007002d 0x284400b419f935e 0x6a64ff80168343 0x5a0e2c6f7002d) (w 0x272c00b41d3902a 0x7962d6801683b7 0x5a030c061002d 0x2be400b40318062)) (q (w 0x5160a2801683cf 0x5a0fac687002d 0x2c9400b41f98be6 0x846432801683f7) (w 0x5a057c245015d 0xcbc00b42138cca 0x87643180168433 0x5a116c30b002d))) (q (q (w 0x104c00b423184fa 0x8e61f78016846f 0x5a11dc2ef002d 0x39c00b407f80fe) (w 0x5e157801681cf 0x9163c2801d0efd 0x492123c42b13a9 0x14b42ab87db06a6)) (q (w 0x43c084864e824b 0x914008878e8497 0x14f408e851e849b 0x94608e8088849f) (w 0x2aaa129c3d70749 0x10e42b3425982e6 0x2a444c8426d8a76 0xc22138c67b1046))))) (q (q (q (q (w 0x8f413342758022 0x9cc0ee427983d6 0x113a139c53f153a 0xc0c3ca427b93ee) (w 0x76c333816684fb 0x4dc0434167851e 0x21e0b3851b051e 0x196409586290b19)) (q (w 0x62406f86f1101e 0x19c115817503b2 0x66432181870d4a 0x1de414784a705aa) (w 0x11a413e878b0396 0x1e343ca801d0f1e 0x21e3ca8523010e 0x1e520b3c38b13cd))) (q (q (w 0x21c3cb81db9256 0x9f64958796810f 0x1c4213fc657162d 0x1f41404087810e) (w 0x131c0a184828503 0x12e02580888287 0x2832144ca1b0f05 0x2c38042998812)) (q (w 0xde4230400b8e3a 0x2e3e4800a855f 0xe7a15ac0b71135 0xa15cc53b071a) (w 0xa5c13a4003816e 0xe3c08683c6852f 0xe7419b8018821b 0xb4606f80d48033)))) (q (q (q (w 0xe436e85470ff5 0x11542dd8a930d46 0x1e04076825504c2 0x1ec3c440398022) (w 0x6ac01c829b0546 0x4417880cd0c5e 0xa8c03d87988023 0x24ac0e040398536)) (q (w 0x14540e986cc80f7 0x24ac03d83fd0a9a 0xd4102853680f7 0x79c050876f042e) (w 0x84167819f00fe 0x143423a84730312 0x954130898904b6 0x1bac3df854d0a2a))) (q (q (w 0x14c2a340218062 0x1fec08f88d71336 0x14fc2e185fd0d2e 0x95413085f50fda) (w 0x14242a3419f81da 0x203446b87fb0dfa 0x196c32886050b8a 0xa8c12f825504c2)) (q (w 0x1c0c43041ab81da 0x6ac01084a70f72 0x1f3437582a3033e 0xc407687bf0f5e) (w 0x12e43ca854d0a56 0x24ac1fe8a57112a 0x160449581c100f6 0x19643148a488043)))))) (q (q (q (q (q (w 0xdd4269890a8063 0x160419383ed0c4a 0x1ce4538407b87fa 0xaba0cfc581100e) (w 0x2a4c1db86ab082a 0x11542fa85bb0b36 0x67c3e682a3153e 0x3b417885810a06)) (q (w 0xf5c05786cd0f72 0x1ee1fe854100f6 0x8403d85410f29 0x462bf801080f7) (w 0xabc276882b048d 0x9bc3528b2302f2 0x28644c48a1b056a 0x9841a785f10b7a))) (q (q (w 0x11a4048879104aa 0x8bc16a81490316 0x1b7a048c0b7094e 0xe40488405051a) (w 0xc0c0df80110ef2 0x742bf824d094e 0x8403d85df0382 0x9fc31340118016)) (q (w 0x8648082d5094e 0x9d201ccaf10015 0x1743b7407b960a 0x40a048c00b00c6) (w 0x65400540db81b6 0x5260fd800a8207 0x2a0cac1bb0015 0x117a05cc42f0172)))) (q (q (q (w 0x3a410a419f894e 0x19c00540e581ca 0xf601e80f480cf 0xd8402b89791079) (w 0x170c32381210236 0x37e06f800a81eb 0x2a08dc1d90015 0x1dc00541ab85a2)) (q (w 0x17e02f800a80ef 0x2a0ddc1bd0015 0x146c1064137826e 0x6fe28e820c837b) (w 0x74e062807d0111 0x76616a836f1065 0x3ee07d81050edd 0x2a0e7c1cf0015))) (q (q (w 0xe43dc41b7836e 0x6aa0f3c4d1094e 0x6fc1e141ab81a6 0x21c08281310086) (w 0x1ebc0c481e68087 0x2c0e280d5037a 0x16c35581870c86 0xf443d183cd0f0a)) (q (w 0x94a021c0870086 0x754005410581a2 0x6fe00e878e8263 0x8c20e2cb270401) (w 0x2a08cc119052a 0x2a0eac0ef0ec6 0x6e400541e79106 0x2a0fdc2690373))))) (q (q (q (q (w 0x1dc0a5421595be 0xcc44958624842f 0x91e19583250c92 0x2a2a04dc00f0135) (w 0x44c125424d8882 0x94e2bd82568497 0xaa212bc1091101 0x89c005425b89b2)) (q (w 0x64e0c9800a844f 0x2a115c22b0015 0x19400542238446 0x18e031800a80cb) (w 0x2a02ec05d0015 0x6d400541b38366 0x66e0cd800a836b 0x2a0e8c1d10015))) (q (q (w 0x2c4040400b83ae 0x75e09b84808103 0x102137c5230edd 0x91c2a180ef0342) (w 0xa3c1958331064a 0x19e4326844d0cda 0x193c13785830aee 0x1063b782471236)) (q (w 0x1dba137c0ef0431 0x2494326427f8a4e 0xf4c32782f10b12 0x19e41d3863f04fe) (w 0x91c2a182c70606 0xcc419282cb0cea 0x91a13fc76f003a 0x3b416242a9851e)))) (q (q (q (w 0xeb413f88cc855f 0x18fa168c587072a 0x9fc33b82d10082 0xb241b140418ede) (w 0x664321844f082a 0x7433a84a705aa 0xb1c16681d70c76 0x14a433c891b0c7e)) (q (w 0x104327876f0552 0xc842cc866d0596 0x6642de86431316 0x53c16a84a702be) (w 0x18ec33c864d0c7e 0x75c29489251236 0xb1c123861f057a 0xaa413f8677059a))) (q (q (w 0x104327801d0cea 0x266c2e740418ede 0x8ac0bf895c848f 0x10215ec06904ff) (w 0x35c02542c78372 0x58404b404b8a2e 0x25e06b815d0ad6 0x576113822303d5)) (q (w 0x58626282df0905 0x124a165c05f0081 0x9ac134829b0a36 0x1fa40ca844701c6) (w 0x30c02042cd901a 0x6e408a826a8187 0x4bc44780c2822b 0x30e33881070266)))))))) (q (q (q (q (q (q (q (w 0x3de07e80f70081 0x46a04fc13f013d 0x66c4a140fd8456 0x8f40ae413f88da) (w 0x1dea0cdcb030016 0x9a40e581a70cba 0x19433c80f9047e 0x129c178805100be)) (q (w 0x1b8207cc01d0f3a 0x4c208cc1c30232 0x2a107c11b041e 0xace13582690566) (w 0x9ac168c1b303d5 0xab639f82ad047a 0xb1a16cc2270235 0xb764168829047e))) (q (q (w 0x740e3805f05b1 0x89c0e841c783be 0x95a0e3c1c705bf 0x131c370847f0a32) (w 0x3e40b6879b052e 0x6e433c82d90252 0xf643bd81c705be 0x6d402040f98a4e)) (q (w 0x22408e807d03d6 0x6cc0d1407d8232 0xeb404a807c8233 0x3e429383d90ef6) (w 0x10402f813080fb 0x1dea03ec07d03a6 0x1f429383d9012a 0x1964314890280fb)))) (q (q (q (w 0x1e6c23484a70de2 0x743ce8095026e 0x149c1ec877b06fa 0x1f603e80f98312) (w 0x19416c81190261 0x3e410780f900fa 0x7403e800500ca 0x654005407d8f46)) (q (w 0x1dc57b81c481f3 0x174042411981be 0x4a61598130810b 0x210207ec06301f9) (w 0x293a0b6c2a509b2 0x11a40cf8b17062a 0x68e0db89048313 0x24006800f0081))) (q (q (w 0x3620083f10013 0x13fa007c42d0ec9 0x6b415f41c582ba 0x71e09b8482835b) (w 0x74e21785ef0e79 0x11fa107c3710011 0xaa212bc4cf0206 0xb1a14bc05f00ca)) (q (w 0xa5a159c2b30326 0x1f43c542bf847e 0xb1e354832080fb 0x15ba108c0770421) (w 0x144c0c6856b09e2 0x110c0eb81c70286 0x63603c80088287 0x29f2108c21103e9))))) (q (q (q (q (w 0xaa608382a9052e 0x1b0a16fc07705b1 0x9b4004407d80fa 0x9b604185730a96) (w 0xb860d185131505 0xb8e11181b70015 0x13a177c19515e9 0xc040dd805d0222)) (q (w 0x27d40ae81e2809f 0x138421b8243104a 0x7aa0e4c57b0392 0x61401741e3849e) (w 0x61608e8910805f 0x178a091c3690245 0xfd4004424f80b2 0x104036808485eb))) (q (q (w 0x50a042c0db0012 0x4dc0e740db85ca 0xf1c024803f0287 0x5c4042403f85fa) (w 0x5c0db81e28093 0x432042c8ff08da 0x14414b831b05d6 0x66c4028296821b)) (q (w 0x41c095419b832a 0x2aa40c6808a836f 0x19c115818d82e2 0x6341b98008839f) (w 0xaa20f1c22b1552 0x45608a8267047e 0x12bc25588990ac1 0x54c09c8296847f)))) (q (q (q (w 0xaa614b812a8273 0x15b207cc22b01f1 0xdcc03c80270882 0xb42013c1710226) (w 0x99c13581ed047a 0x8f60b881e283db 0x226c09086ab00a2 0xda426b8aa485a3)) (q (w 0x4e40db42f9883e 0x25f458181b915ae 0x5bc08a8b270996 0x73c3554115820e) (w 0x95a09cc36706de 0x130c2a789dd0a26 0x9c02441cf8f5e 0xec2024c7350456))) (q (q (w 0x7b414f4207840e 0x2c9c13c41ed8536 0x9ac12b81b304f3 0x2cf4004407180e2) (w 0x1604218817304b2 0xad419986aa8367 0x17402042578d9a 0x15ec12c8008853f)) (q (w 0x1aca129c17304a6 0x5f41e8842506b6 0x30e08380c2856b 0x5640ad800f0011) (w 0xdbc1ab400f8b02 0x5660f38278820f 0x2084365415b964e 0x25e408f42fd86d2)))))) (q (q (q (q (q (w 0x213426e42ff8ff2 0xdbc49c43018d56 0x24a181c6ab109a 0x24e3218427105e) (w 0x200c101836b058d 0x23b444688d708a6 0x1fb440686030c96 0xa8c2dd85c30b8a)) (q (w 0xdac3f5813a8407 0x114c40186ab0832 0x1db43df8187089e 0x142407482888277) (w 0x203446b8a9d11da 0x192c32086050a7e 0x29414582830276 0x235416880a10166))) (q (q (w 0x80c14787cb0816 0x4ee117876d0f7e 0x4ec3e682c3144d 0x2354168413b8f46) (w 0x2dc3b687bf0406 0x2792144c28f0f96 0x1f342b9808311aa 0x1e1414787cb0512)) (q (w 0x12209dc7a30276 0xc0c513804991aa 0x2a4c01e83168513 0x192c32285c50c1a) (w 0x1aac426818706de 0x1d3c3b683ad0092 0x294513840b1386 0x1e8c14480a10166)))) (q (q (q (w 0xca201ec13b0e9e 0x14403688bd059e 0x9c0f189db0c4a 0x1f2c089886702e2) (w 0xf9405b828f0606 0x1d3c3d1803d0f0a 0x9e366890b0276 0x289a01ec58110b5)) (q (w 0x126485802702aa 0x2dc16a87fd04ad 0x9c36682710f0a 0x242c02487af144e) (w 0xdac3e289ac804f 0x20cc0af86570c86 0x129c0c58627105e 0x86010890105aa))) (q (q (w 0x120c032833d05cd 0x2c9c11381030236 0x12626180710562 0x150c02480210f5d) (w 0x1f343c287b90eda 0x1c614a87ca80db 0x4ee365881f1005 0x23b417c80030359)) (q (w 0x129c08640038546 0x2843d78441036e 0x454036804913b6 0x20bc30680030e9e) (w 0x192c32186450a7e 0xeb446a813908a6 0x1e143e687b90f7e 0x404485816f079a))))) (q (q (q (q (w 0x1bca024ca27004e 0x1b6485802701a2 0x190c29f882f0005 0x235409c84530c96) (w 0x30c3a7828f0f96 0xeb4036878502de 0x12448580270f7e 0x1892024c7b90f9a)) (q (w 0x15cc46a84db081a 0x110c1c98a270106 0x124485816f0202 0x2b5a024c7a3004e) (w 0x404201812d049a 0x242c0be83d1056a 0x98c14b406d804e 0x10c4212806d008e))) (q (q (w 0x124485817d0202 0xec3c14047804e 0xaec54e88a90a12 0x1904302853f101a) (w 0xa0c09c84530c96 0xa3c3e588d50516 0x242c3df87cd0546 0x66c3a7822f090a)) (q (w 0x289a01dc027008e 0xec27084431346 0x100a01dc0470f46 0x9c15a842505f6) (w 0x9e01d80471216 0xc09080530125 0x190c29f85c5105e 0xe12084530c96)))) (q (q (q (w 0x16da01dc5db0e81 0x40c08d8483067a 0x11e0ef8227098e 0x1eea024c92b0f75) (w 0x14e00e828f03e6 0x261417c85990449 0x2dc15182030006 0x9843c387cf0f86)) (q (w 0x14c0f9828f04aa 0x7414780488007 0x2c9c08981588093 0xa3c00e8751008e) (w 0x246c1d680031256 0x7cc367400388c6 0xe001891b051e 0x82023c28f0f0d))) (q (q (w 0xa3c05b87b10ee2 0x24ac37c8049008e 0xe23180031236 0xc495828f0d9d) (w 0x25540138925004e 0xdc41244003804e 0x1f4c51140218646 0xac40f340279526)) (q (w 0x11c43d081cf1602 0xe8a023c1c10816 0x6340468aa905d2 0x17040b883670122) (w 0x1ebc25384690602 0x1e54178876d008e 0x11e3a781c106b2 0x57429c82ab119d))))))) (q (q (w 0x174420e874f008e 0x206c3e640478f2a 0x1f2c0e0840b008e 0x14411e884c808f) (w 0xf8c14780468093 0x1e8c14686eb0006 0x24411e40478d9a 0x11e02387b880a7)) (q (w 0xc3ca80af144d 0xb043124047808e 0x8411188431146 0x7041fe890b0a06) (w 0xc3e580470b02 0x21851e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1761333),(3,1026939476591665204),(4,14631420108),(5,11812520072),(6,139103322218702),(7,9335065933273747882199),(8,1139536065151549495),(10,12282011700),(11,127008962355252),(12,841883855432524205103840960532),(13,84634842762101855451463685),(14,2040039),(16,16644243509),(17,1013428677709635731),(18,1013427027905290373),(19,436900842579345425),(22,11946467380),(23,1031440873907462196),(24,1607840598012960793),(25,59243416400319521383055493),(27,1013428127953821748),(28,127008761372807),(29,1121512865716142134),(30,139103590686940),(31,567043641308738599251115827252),(32,9798992004),(33,9150274192675846144052),(34,1148544363515281623),(36,1117012564891607049),(37,1130498624762978356),(38,140203236565127),(39,127008022601863),(41,1117012564892598417),(42,38388006958739093212201026),(45,84122572824711),(46,9731907719),(47,10268778631),(48,7969714099905276977204),(49,9731907717),(50,10268778629),(51,10268844169),(56,16913465373),(57,1765453937969848326),(59,11611185204),(61,572010484829167671),(62,123159664394264),(63,117108995416116),(64,7140250064340820585500926894383129),(66,1148544913942134836),(67,14362550358),(68,97867541938228),(72,136349240926345),(74,5839167541),(75,9408699751442496397364),(76,116558702551124),(77,119860929085644),(78,95118292983860),(79,7748474770410060284051),(85,13208364209916567019527),(92,140203236532439),(93,14610298719827592052753),(94,1013427027301343385),(95,114860939934234693262360653),(98,84122639949876),(99,86321663205428),(100,11437445230550092996630),(101,117107988783156),(102,31435871731111196889497625),(103,117108257234996),(105,84122639835188),(106,11007066164),(107,86321663090740),(108,117107988668468),(109,9408870920118334431284),(110,117108525670452),(111,11074052148),(112,17614360242809067532637432951517421589),(114,14351864157159685283844),(115,10268860468),(117,51682885181447),(119,12282388532),(121,767606847874518221259964350482),(122,1062190941012775669417600294932),(123,10268893316),(124,127005875118216),(125,1117010915356762244),(126,11007041669),(130,123709353599129),(131,436900842579329041),(133,1148544913069760644),(140,1008906932918681652),(141,11812503688),(142,12550823988),(145,126034427841464616423161862),(146,63473212974266446591045718230008610878),(148,100616455241864),(152,11141415048),(155,15369281588),(156,9150566931600635600977),(157,572024229798355023),(159,127008962683013),(161,1031421082832273460),(162,9408839381174766108724),(164,15369429044),(165,12282265652),(166,136903492861976),(167,563005485268770893),(168,8080633258976881049740),(171,12282134580),(173,12282331286),(174,1523889),(175,468430992605569092),(176,125908377247908),(177,5152286701149666038394332898271368),(179,8412688192238989238404),(180,572010484828921881),(181,57430728741723228793978967),(182,1720444885033345071),(189,139649050722388),(192,1315079681447600149),(193,136903560691836),(194,1017933926738911284),(195,23623114769),(196,3992318007128340062201930750295545948561506370),(199,1648386740299874350),(200,124805576818740),(201,11611185285),(202,15503646887),(203,118208037281844),(204,15385052987366054592564),(206,68916889244808475250499636),(207,1603340847884836949),(208,117109935022132),(209,15503999151),(210,139103322153113),(212,140202162446388),(213,10268745780),(215,886453928013460644046087569414),(216,4685909891718528278550),(217,9335065932174102028445),(218,11745419399),(220,12282290311),(221,15503515783),(222,15234924596),(223,136903559790678),(224,139104865665236),(225,86321931657268),(226,1153052362329948346),(227,129757741613108),(228,17114652897),(229,16711852185),(230,986407079945412756),(232,11812520100),(233,77077507516135194125549774),(234,118209782014004),(235,125909249589300),(236,454916894382784529),(237,16980295766),(238,37480611379034499618013212),(242,7969961801733610037300),(244,38388006954236044213231703),(245,12483674284),(246,14905793452761022283839),(250,1148513574035103796),(251,16980377696),(252,10537295924),(253,100617260548231),(254,138554371768461),(256,104465886789684),(258,1396146124343336982),(259,4095636594410358448172),(260,13209309965838315200559),(262,11946590260),(263,123709689569484),(264,1148513573028438068),(265,8301741982433502363700),(266,12752183431),(267,12282339380),(268,117109934989364),(269,9445881505701805949078),(270,14295392308),(273,1450159),(277,1450129),(278,959348643239198744),(280,138548733771828),(281,1153061709118554319),(282,262462330902642123870004674578),(283,9335020892328060756020),(284,138546787024920),(285,1031443625974988852),(286,119857304707208),(287,210015244607574),(289,140203706269883),(290,14227914836),(291,945824577910286261933985595408),(293,100615448461398),(295,19949084011750378711433225),(296,102815344263220),(297,9408852909568586104989),(300,1153045214564819101),(301,38387896246749454301323311),(302,140754602811564),(304,1491011),(306,117658214178902),(310,140204713033943),(311,117110270533684),(313,8782597832631763145679386251067414),(314,8322211925),(315,26297272838396777641328665),(316,100616992293014),(317,122416726315824528765845570),(318,136903559970902),(319,1013396237553074312),(320,7859020123015071555636),(331,84122438541365),(332,7859236301295347466385),(334,1139534415682830481),(335,80274080735364),(339,4685968444562810036279),(340,5903647236803349594165),(342,140200014872726),(343,3800484190580992565273),(345,6752287544433007804552),(348,1148541614736203933),(350,1013396237553041541),(351,824257148368265269),(353,140204712829085),(354,463926292795531286),(356,109411205955716),(357,84122438541444),(358,15238051037011849756759),(363,3468379737509561810964),(364,11611177096),(366,140200014692484),(367,11610947636),(368,140203236507823),(369,15503581320),(374,1040449725517127830),(375,140203236188338),(377,53332421566534),(378,1139532216055480524),(379,986405427121201300),(380,572013784035090494),(382,4686022490508124471375),(383,119996218070701036592578564),(387,4685909891718528278553),(398,138555176222816),(400,15053020595190753755202),(412,1148554259388358860),(413,15385147574503101579341),(415,139103456305349),(416,53332153065494),(418,1031444175731146949),(420,16845537332),(422,2555893126203498307715122164056072),(424,136901412503606),(431,138552828133500),(432,23623114829),(438,193520556679185),(449,21103644608692608973194863281422131204),(469,1148538315999994006),(479,51509653805870981416264305708854558724),(496,127008962699471),(500,170428262178854),(508,222108462727197),(509,138555176222744),(520,13134550210371207331845),(528,175926021578769),(529,1117016417277452492),(531,194069506760709),(532,71939609054679745840750600),(550,4686035998007800291353),(554,15237402456538739040278),(555,123155772317792),(567,15436906723),(588,1531271707766267929),(594,990909026748571795),(600,4686035996358532849689),(607,948300458099523999769880616984),(608,1639378441399271468),(616,1878058225996832804),(629,1148544913740849359),(631,628945781760990156851004973196),(636,7261414630130764430353781572075586),(644,14094708658021262041135),(648,1927607717301207090),(660,16711950551),(664,140203236565190),(671,3547447),(676,140202431127709),(680,8301994186211859808392),(685,7139670653093488380752794984235052),(688,7181353014),(690,127001042673703),(696,122414069709916001290829830),(700,8376892688969767052951997208797193),(707,2040033),(708,572010484829167686),(713,1751958533056086060),(714,1823994134176776196),(715,3318039),(716,15090697706923750776857),(720,14610298737421724516418),(721,3121509),(722,468427692929744904),(725,3547409),(729,3186967),(732,262470492037476332793191841836),(735,3449113),(736,17282053276058650089243089998113587225),(737,3514649),(738,3547417),(744,4685936918815998140441),(746,1769972931565568044),(747,14352044320389790793794),(748,1783483730447679532),(750,1819512527466643500),(754,14794766178158820032578),(757,139103724937380),(758,16912449632),(765,3579091736498885025817),(770,3547457),(771,5679337159514763458467752835473433),(774,3449161),(775,3481929),(778,14942340130748496445506),(779,14021164875011286925388),(780,881501563393400308432514744324),(782,1878068121400131634),(786,136354073264332),(795,314474552821487180410968883246),(803,3514721),(809,15385071003414905397316),(811,3481957),(816,3449191),(824,972865490711134341),(831,1116993323170717828),(848,17114833111),(877,186923755462741),(893,572010484829167636),(898,120956816400531),(909,1540300898462031959),(922,117110270566547),(938,17114833125),(943,1144039658134085701),(947,15090972426501020377113),(948,2924897),(949,53327991832593),(951,136349240836228),(955,1531270607113789465),(961,32040297616812779986280454),(982,15237582618667923464254),(987,139648446742653),(1005,1720444885033271358),(1007,1878069770868924493),(1009,3416421),(1014,3383607),(1017,3416445),(1018,572025879401341022),(1019,4612235513113774637133),(1020,1787965337627672585),(1025,193522570109007),(1029,138555176239228),(1030,3383679),(1035,136904499511396),(1037,17114833116),(1047,3416405),(1049,436895898468384788),(1052,1531279404348096589),(1054,119696643221691613122756674),(1056,1720444885033402430),(1061,1720444885033271351),(1062,136349105725449),(1063,968389378672681031),(1066,707149264204234888),(1067,463926293265309781),(1076,3449175),(1093,3383655),(1094,1720444883154198590),(1100,1720444884832075831),(1101,153933305774097),(1103,125354795573348),(1105,136354543165644),(1108,1396185707164614694),(1112,16644276349),(1116,3137847),(1118,382843353399721992),(1126,1121519466880598168),(1128,136349710737540),(1130,139102919516317),(1131,175930383720496),(1138,27649646686),(1142,1396185707164639270),(1147,1148556458747240655),(1153,186923755413586),(1155,9150557926050648621188),(1165,16711868629),(1166,1026920776303419446),(1167,7674638256168252801159),(1170,2089209),(1173,2072825),(1180,436893145997934600),(1187,572010484829044758),(1188,141303955308597),(1190,3579091736498750930966),(1194,16711868569),(1195,1126024165952250003),(1204,100066028134454),(1207,138553901416550),(1209,1135032458745126981),(1212,14647012062339038109700),(1218,69825498669118),(1220,1396149973036507155),(1221,193522570109019),(1226,3137817),(1229,1720444884831576111),(1230,8302007697010741919892),(1231,1720444882952527919),(1244,207993875794555024665588318212),(1245,108312969494662),(1246,12101532540045589946385),(1248,1148555359436914878),(1251,14093884496543492988990),(1257,17114833069),(1260,186923084324932),(1267,8412688192243149996164),(1269,572025878663118910),(1275,122408425186410819356295234),(1276,119688342092277903713206338),(1277,38386973864499874327928857),(1285,572025879535558750),(1289,1143998428126150782),(1290,13134644787616005505101),(1293,3456759802610970293228846808983953707041439748),(1297,193520556818449),(1299,16913465397),(1300,139104932864215),(1305,436900846740586518),(1317,572024229395677246),(1325,53332421566486),(1330,382843353399738388),(1331,382843353668198422),(1336,140754602934447),(1339,468427692124020744),(1350,1040453574143393927),(1351,139103590695076),(1353,153933305790481),(1354,14093884498192760496183),(1364,7563957791726800871560),(1366,37782842978067640652152878),(1370,1121515609998917656),(1380,2576128491667288936085707345477676),(1385,1134986279256858705),(1386,1157562007659970644),(1388,30830043577577798159613956),(1402,140200014921894),(1403,1008906931979452512),(1408,136351724003460),(1411,229254953082962),(1424,235853767778391),(1427,12819292332),(1443,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715667 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x11e1ff854904a5 0xaec476821f0f05 0x1904302853f0f5a 0x8f43558a230c96) (w 0xa0c25282f7052e 0x3c4151841d0516 0x704068840b0362 0xa34375816f0f96)) (q (w 0x1f3400187950f7e 0x4a2036c28f0042 0x20e0ca8269057e 0x3fc0b787350551) (w 0xbc42c4878501a2 0x1d3c00187950f9a 0xa34375802100da 0x19407c86aa8127))) (q (q (w 0x20c320867f1446 0x8404987b9059a 0x1b43a787cd083a 0x58a036c0030f2a) (w 0xb6415640838562 0xab4032819301fe 0x702049c0ff05ba 0x1bac0368a270586)) (q (w 0x2342036c003051a 0x1c2057c12f00ca 0x8403687a3034a 0x544211845c816f) (w 0xf5c012802b1146 0x34405e83ff02fa 0x15440118296804b 0x1e8c1eb802511a2)))) (q (q (q (w 0x2dc375802100da 0x8404a87848043 0x1b02010c0030f2a 0x4240204023810e) (w 0x9616e810f05ba 0x1afa015c0e30589 0x15e418c403b8076 0x1a40a8823c80db)) (q (w 0xa3c13e406980c6 0x82043c0210006 0xacc13c40958a46 0x20e115811b0106) (w 0x20c05bc063053d 0x1a603480408107 0xa3c3a883070639 0x8404380950afa))) (q (q (w 0x2f601080951292 0x1ab40b887350105 0xd7c16b810701c6 0x251a041c6ed083a) (w 0x1eb447240c385e2 0x2cc2ca80e303da 0x30c20e80eb014a 0x1dc4178828d0106)) (q (w 0xc18e87bb0f86 0x160c2be8577003a 0x8405e8087012a 0x8404a8949051e) (w 0x1ac27784fa8007 0x20e0ef8229098e 0x842be800307f5 0x102001c095051e))))) (q (q (q (q (w 0x106c27c402182ce 0x98407a4087882e 0x8ac0e8409584aa 0x2ce46a81b2814b) (w 0x2960d380a50d5d 0x3e1e483fd001d 0x9ea05ec375041d 0x101c17a40c386c2)) (q (w 0x11e21b804681a3 0x32075c48d1131 0xbec04d400d80f2 0xbdc14c800880f3) (w 0x4dc0c88a8e8137 0x8c400180cf0006 0xc0c240f18006 0x68c0eb834503d6))) (q (q (w 0xc236801707c2 0x2141c582c8802f 0xc0268531027e 0x153c1d08088809b) (w 0x1740a140858006 0x3d60018223036a 0x21207cc91b0f95 0x71c54785130a36)) (q (w 0x3e400181370986 0x3e60a4874e810b 0x1ee207fc0030ba2 0xc09b80ff0bd6) (w 0x1e8c1fe803c81ff 0x1e5407886cd01fe 0x1f2a01ec7cb010a 0xf601e87cd0eaa)))) (q (q (q (w 0x202a07fc0030291 0xc7400e87bb0ba2 0x21413e80ff0ea2 0x21601e80f10d9e) (w 0xf6042892b0079 0x352042c0030501 0x1b3400180cf026e 0xb94031803281e3)) (q (w 0x20c0f580f50082 0x3740cb825102e2 0x1692019c003026e 0xdbc44d89b9003e) (w 0x3a401986ab109a 0x154c12a8261072a 0xc37580f1002e 0x3d6019884c8107))) (q (q (w 0x154c00b8083023e 0x156a041c6eb01e2 0x223414380ff8526 0x1714406864b02da) (w 0x98404181038b76 0x4ec15187bf04aa 0xf400b87b90a5a 0x87c2ea80728107)) (q (w 0x235c14382930036 0x226200dc6050b56 0x184c34b8317090e 0x226c4dc801f0036) (w 0xcc355884d06de 0x954130839501d2 0x14b409d85530f7e 0x3c401e80170f72)))))) (q (q (q (q (q (w 0x6e00180830dd6 0x154c00b80f501e1 0x3c400d811e8067 0x40a00dc6eb0066) (w 0x6a019c52d0276 0xa8c2c28033052a 0x1efc12a82610a86 0xf42a980170f72)) (q (w 0xfc31240178f46 0x65c06d85490ede 0x1bac06e825102ba 0x4dc0b08339070e) (w 0x1f3401e82950006 0xa5401e4017802e 0x1e5400b80370dd6 0xa8407f40178006))) (q (q (w 0x16ec2e284550c96 0x3740e68049023e 0x1efc12a82610dd6 0xa1c08b83ad07c6) (w 0x1e8c076834114b6 0xbc414a801b8006 0x11343e6804d0f72 0x1e8c0788017007a)) (q (w 0x47c17b8048807f 0xa8c22a81730b76 0x13600180dd01da 0x22c402680470f99) (w 0x5c01e82f1009b 0x1282039c03f01e2 0xbac03f876f0376 0x11b409f8003009a)))) (q (q (q (w 0x4dc01e80730f72 0xc01f80f1002e 0x5e293800301f2 0xc00b81370475) (w 0xf64c58606802f 0x185a017c02f01a9 0xf433485bd0fe6 0x14b4227836113ee)) (q (w 0x24ac11c403f9006 0x4dc017404d8006 0x8ca00bc003002e 0x8d4288402f89ce) (w 0x2c84149848b054a 0x16244f58a0b014e 0xdf4296841d0df6 0xd8401e40738006))) (q (q (w 0x180c2df8647007b 0x48c2de407f8c02 0x9f2041c1211272 0xc04440db84ea) (w 0x276001809c8113 0x832078c0030401 0xc06a40f58006 0x37600180dc81ab)) (q (w 0x32a062c0030189 0xc06940cb8006 0x36600180d881a7 0x3ba060c0030181) (w 0xc08e40ef8006 0x3fe001814a81f3 0x52081c00302ad 0xc0cb40158006))))) (q (q (q (q (w 0x4260018198820f 0x672086c0030691 0xc003410f8006 0x4560018234800f) (w 0x68208ec00303b9 0xc01641238006 0x4a600181a8805b 0x182096c00303c9)) (q (w 0xc0a240618006 0x4ee00181f4826f 0xda09fc00303f1 0xc10940378006) (w 0x51600182188287 0x18620a4c0030439 0xc116414b8006 0x556001823682a3))) (q (q (w 0x31a0abc0030471 0xc0e140c78006 0x33e00180ce82b3 0x39a06bc00301ad) (w 0xc0de40e78006 0x37e00180de82c3 0x1da021c0030085 0xc13740778006)) (q (w 0x59e00181aa82c7 0x85a0c2c0030421 0xc16f418b8006 0x4660018118831b) (w 0x7520c0c0030301 0xc04b41918006 0xe001804a812f 0x4ea025c0d70081)))) (q (q (q (w 0x18c15e40d794e2 0x64e14385b880c7 0x7020cbc0f903d5 0x1e520ccc35f01b6) (w 0x314020419b837e 0x190400c8452833b 0x279a00cc5bb0c42 0xf34067838702ce)) (q (w 0x4f411e41a1802e 0x44403a805d02ca 0x684366411182e2 0x22209ec0230f0a) (w 0x1274546851b1376 0x2264175841509aa 0x192c34b83171446 0xdbc16783870c26))) (q (q (w 0x6964e3820682cb 0xdbc02c82d30b49 0x1784525822113ee 0x14b412d85930bba) (w 0x14b40d28840834f 0xd8413d85dc834b 0xbb40b8809a8353 0x81410f80e30d56)) (q (w 0x1a5429f86470352 0x1ee404dc1a50d2e 0x235c14381ef034e 0x1bac06e87bf070e) (w 0x5c15187af052a 0x60420880c0834b 0x1fe410581211152 0x16840c985b10b92))))))) (q (q (q (q (q (q (w 0xa4c1b085e50bae 0x26244468841138e 0x20343f185bf0c8e 0x17fc30086030fda) (w 0xa543df81a50bfa 0x5c29682a30f5e 0xa1c0f7809a8327 0x3743df838711ae)) (q (w 0x1ee415182950dd6 0x10400980c08137 0x16c43fc8a8d0242 0xd842f285a1082a) (w 0x2624446884b138e 0x1fb440685bf0c8e 0x26c2fe86010c06 0x41c0c984a70f72))) (q (q (w 0xe1c29682950dd6 0x5c15187af0f7e 0x5c453b86aa8137 0x5540878049059e) (w 0x1f2c1c3840b11aa 0x44bc40c1802e 0x93c2ec8571023e 0x17144c4850907f2)) (q (w 0xa1446b81ef0a7e 0x60423a40018546 0x142428285f5012a 0x19a41fc84c11336) (w 0x196c06183610b96 0x235c0f780010c96 0x113c1c182048243 0x30c1b080ad07f2)))) (q (q (q (w 0x14fc0c9c647012a 0x1bac09086970d2a 0x26c3d787bf0182 0xe2060c01711ae) (w 0x4c0048041067e 0x38c0748ad905da 0x14fc139898907d2 0x87c08e853302ca)) (q (w 0x43c02481710d56 0x41c20588d502aa 0x1efc1c3814701ba 0x129c3dc81ef0f96) (w 0x4e00b82a30f5e 0x14fc00081930d29 0x28c17f400191ae 0x27e42e18095015a))) (q (q (w 0xfe4284899f0bea 0x192c34b80c306c2 0x30400986eb0002 0x604d87bf11ae) (w 0xd8405682ff1079 0xc5a009c647012a 0x38c1b78a23109e 0xb3c0b8811f0d56)) (q (w 0x23540aa810f0092 0x262400986eb0816 0x1fb430685bf0c8e 0x42fe86010c06) (w 0x1efc151809b0f96 0x4f413083870e9e 0x63ca8785002e 0x41c06e811100d1))))) (q (q (q (q (w 0x600087a28027 0xb60a4802d0081 0x1a606580d90081 0x25606c80df0111) (w 0x25402080cb0205 0x407787850322 0x9ac0dc802c8003 0xb6077818b164e)) (q (w 0x8f2000c0010f29 0x16cc2e4409b816e 0xe040f8818101e6 0xe7432984d10a1e) (w 0x28e16a882f072e 0x20bc36d87df0249 0x190c29f80a2815b 0xa40ce40a38c96))) (q (q (w 0x22c046812b00ea 0x1aac115817500ce 0x28c229818706ce 0x5c36681010f5e) (w 0x2c1a014c74f0546 0x292c22786430a0e 0x58401c804080eb 0x1b340ac813f02ce)) (q (w 0x5c3d784a70f72 0x143c2cb80f28073 0xaec1cb821f07f2 0x2a4302853f105e) (w 0x61c0ec864b0c86 0x37c0ce408d85aa 0x13c0ba811b0256 0x234355822b00ce)))) (q (q (q (w 0x1ee401c86eb0202 0xa8c3df8029094e 0x5c36687af0e9e 0xb2a014c7a30002) (w 0x247a01cc12b00ca 0x34c419804106ce 0x5d409580a1018a 0x1aaa027c22b00ce)) (q (w 0x26544cd405380a6 0xa1c19085b90b32 0xaec0f7852d029e 0x9ca046c2a300fe) (w 0x474253853f077e 0x61c10f85a50c96 0x29c02981ef06de 0x235402488bd016a))) (q (q (w 0x1fc15d808d0f96 0x98403a841f020e 0x1d3c15189850f7e 0x5c3d782d5028e) (w 0x109c1b640a18f46 0xa141fc85b90b2a 0x3a416d8a668147 0xa4414280a30b72)) (q (w 0x16fc32380808147 0x17fc3008603105e 0x28c2f082208103 0x20415d85090b26) (w 0x20344c482850522 0x27ec20f80190fda 0x261405086eb168e 0x1e8c1518029022e)))))) (q (q (q (q (q (w 0x43a787bf0f5e 0x2c9a000c01704c2 0x41c1338041013a 0x660c880ef0226) (w 0x44c133818b164d 0x63ca800101de 0x54402080df01a9 0x31c02540298292)) (q (w 0x28543b483608097 0x28625381888103 0x44402080df01f9 0x212c34c84150147) (w 0x190c34886b9030e 0xb540848019020e 0x1b143638157094e 0x149c4aa801d156a))) (q (q (w 0xa8c4f540a7802e 0x2de00b87b10153 0x2da060c0a90f0d 0x424321407580ea) (w 0x1d205bc4a7089e 0x448d80c10546 0x5c00c874680eb 0x1d2448e80b68183)) (q (w 0x7403a80c10e82 0x5c00080191236 0x20412d8aac80eb 0x11a4253852d0103) (w 0x9143c3877d0f02 0x2de00b801904c2 0x26240b6850f1435 0x7bc29f880d0676)))) (q (q (q (w 0x190c32084270642 0x166446b82870c96 0x1fc2968033007e 0x1eac3d887a90546) (w 0x190c01e4033802e 0xb543e181090b7a 0x1a4411f808c807b 0xcc16a803d0212)) (q (w 0x2dc00e801904c2 0x1eea01fc91b014e 0xfc25387b5011a 0x107c48d80b70066) (w 0x6413080750832 0xce000801d014e 0x182c4de80a30d3d 0x247425381070212))) (q (q (w 0xcc06087410e92 0x29c00c8075082a 0x5c000801d1236 0xfe054827c8067) (w 0x106420f84a70101 0x14b43c88759007e 0x1e340cd846904fa 0x3d201fc001002e)) (q (w 0x292c14d82150096 0x56a03ac0ef0a5a 0x3fc00a80770496 0x56019803f0e86) (w 0xa8c25382f90079 0x55c56a87b10f76 0x5c12a8261003a 0xf614a86b08067))))) (q (q (q (q (w 0x1b74373808d0dc5 0x106420f803d052a 0x95413082a313d6 0x246c4aa8033002e) (w 0xce0008523002a 0x195c321898b0141 0x20bc1b5888b0c1e 0x1ddc41986210c4e)) (q (w 0x1dc43dd86ed0162 0x55c56a89730f62 0x227a01ec017003a 0x129c084403f802e) (w 0x1b74372864305aa 0x2ab203fc295089e 0x1b62040c41f0832 0x1a440b6408d852a))) (q (q (w 0xb5425381090102 0x2640a7808d12de 0x158400e803f00fe 0x246c2918033007a) (w 0x9f2019c0150002 0x400a803304ca 0xbfc05a889a802b 0x1a4446b8989048e)) (q (w 0x17642ff85f10b7a 0x14b414382930212 0x1d1412d82a305aa 0x14b43cf875d0032) (w 0x246c3bd89550d86 0x1e743cd878b094e 0x115c00b8001003a 0x24ac0008015063a)))) (q (q (q (w 0x5c3d740018002 0x1aac02d8028802b 0xa8c3d686411446 0x1b34000841d019e) (w 0xce00082750f0a 0xcc00084bf1529 0xce00085d1002a 0x6340f580f90289)) (q (w 0x17c014403d85c6 0x1b3401987b9007a 0xa600082750f0a 0xb8c0c681970245) (w 0x1040938084807b 0xf4032805f0042 0x288c3554021819e 0x191c458803d00ce))) (q (q (w 0x10743dc884b0d2a 0x1ec122403d8002 0xa43668001007a 0xa600081690066) (w 0x1b343c281630e9d 0xce014800104ea 0x136425e81150c39 0x27ac519808f0c86)) (q (w 0x1bec2278a0b0fea 0x11a40b1878506fa 0x1b343df852d083a 0xf600b874f0f5e) (w 0x19fc06f80650261 0xf43dc819504d2 0xcc366874f01de 0x702019c0290002)))))))) (q (q (q (q (q (q (q (w 0x2c0400083ad005a 0xeb40e080ef012a 0xa43e5874f0002 0x16e0778122807b) (w 0x1cc32082cd0f71 0x1bac02d8785089e 0xf43df874f052a 0x420e80290066)) (q (w 0x1eea019c04d0053 0x4019892b0ba2 0xea019c029003a 0x174005403d829a) (w 0x8ac07a80690372 0x11a425385c115a6 0x1d443b887bb01de 0x5c00e841d0f62))) (q (q (w 0xcc01e80011256 0x401483ad01b6 0xa400083ad0306 0x1b1425f86c68017) (w 0x1074425852707b2 0xa400b801d0002 0x2c000844d0016 0x7a438d80548067)) (q (w 0x1ec122877d094e 0x1fcc4348647017e 0x212c34886930d2a 0x954130852d083a) (w 0x2c0198001002e 0x37408187468067 0xbcc02a403d802e 0x1d2425382f103d2)))) (q (q (q (w 0x1fdc09180ef04c2 0x1074296801d007a 0xd433081ae807b 0x1f6c03485d30d26) (w 0xbcc14d80f50c2a 0xbc40b582fd08d2 0x1b6437286e7094e 0x3bc01f87f7052a)) (q (w 0x7420e803d12d2 0x2c01480010a5a 0x215c3a440358066 0xfa01ec0170e8e) (w 0x107401e807500fe 0x233201dc03b003a 0x41d6803b022e 0xa40058033006a))) (q (q (w 0x2c0fb87a48017 0x1154075825e8053 0x1f407687ed101a 0xa8c00083ad0016) (w 0x285412d86368067 0x11a43cf875d094e 0xeb403e84b10f36 0x1e7401986510002)) (q (w 0xa4296800b003a 0x2bdc0164029802e 0x1d14077800b012a 0xa600587a30052) (w 0x1e8c00e82c50f39 0x1e6c1d6807d01da 0x400580290ef6 0x46407f4001802e))))) (q (q (q (q (w 0x600580010e8a 0x4bc09a806501ed 0x33c00083d702ee 0xa62c380008017) (w 0xb2a019c0170f5e 0x40409681330ce2 0x401ac3d102ee 0xf620280b28077)) (q (w 0xfe2a285a3033d 0x1b32026c1591339 0x4011803b0a52 0x18c08880408047) (w 0xa74006808a8077 0x21341bc822b02f2 0x22f42188a2900a2 0x1bac3c280b105aa))) (q (q (w 0x28a4218803d001e 0x8c01984490bda 0xb5445e400d8002 0x340ed400f968e) (w 0x3600084490bda 0x7ac004814102a5 0x1ac27e84e509c6 0xde413f8aa903fa)) (q (w 0xf600b817f0456 0xee08384310075 0x17c429f86970159 0x95413080010892) (w 0x45c007878480a3 0xa4c17f80ba801f 0x18142e2828711ae 0x16e25d854480ab)))) (q (q (q (w 0x1a2c34b89d9024a 0x262405a80550c56 0x21341518051117a 0x6401d874f0d56) (w 0x112401b878505aa 0x3429680230002 0x22c43b687bf0066 0x360008529001a)) (q (w 0x3600680290f29 0xb2a005c00b0d99 0x59c4688143027e 0x9d445886cd0002) (w 0x2e006800b0f0a 0x11543288a150c6d 0x11a412d84b105e2 0x34076876d0f7e))) (q (q (w 0x8e019852d0546 0x1aac25280910079 0xffc0b985bb1526 0x210201bc00101ba) (w 0x203422a825f0aca 0xdc458403b8fda 0x210201bc7b90076 0x203422a825f091a)) (q (w 0x20e431b403d8fda 0xcc12d803d0c42 0xdf429682a301da 0xca028c00d0962) (w 0x121c13b4055894e 0x14fc064405d8912 0x226415386971592 0x1a04149805b00ba)))))) (q (q (q (q (q (w 0xa8c0768469007a 0x12c41be80330a5a 0x2c04016403d801a 0x443a780ef012a) (w 0x422485ed0382 0x8a000c017075a 0x3b4151803700aa 0x3400580010a86)) (q (w 0x3d406e86ea8023 0x443a780ef052a 0x142008c00d0002 0x22e41024023807a) (w 0x16c31b88d71336 0x1ee401d85fd0d02 0x3b415184b10046 0x14b43b687bf0066))) (q (q (w 0x3400887850002 0x37c580400b8016 0x85402580d501e2 0x2c040fd804a8023) (w 0x2c9c03b809d01aa 0x2c3a780ef0022 0xa400680011162 0x2e05781348003)) (q (w 0x274c12e80d11035 0x1a843ca400d8ae6 0x4600087cb0f9a 0x441d6800d0381) (w 0x4600087cd0f96 0x61c3558101009d 0x1e1416a81090c86 0x1b3400a84a70342)))) (q (q (q (w 0xd43d140238f2a 0x8e36687950046 0x2a4a014c2a10841 0x192c00f85c512f2) (w 0x17640c3876b0b4a 0x1efc1b782930052 0x5c4009401f850e 0x12400f80138d56)) (q (w 0x4413085490886 0x129c3ca874f0f9a 0x7e0008023002a 0x191c0c384430025) (w 0x1e543e6801f0c06 0xdbc02940138002 0x11408380490b4a 0x4c3c283e505aa))) (q (q (w 0x1e543e68117090a 0x8c2248015094e 0x4e00888b10002 0xf240e9801711ed) (w 0x442a18485070e 0x1f343ca80130f46 0x12e401f401f8002 0x139c01781c50a56)) (q (w 0x35c05e800903c2 0x10bc00a82b904b2 0x1e143ca80110af6 0x4c3d187cd003e) (w 0x3942e440138002 0xc402b8a650296 0x4c375800f168e 0x129c00f878505aa))))) (q (q (q (q (w 0x98401181170e9e 0x1e12007c01508d2 0x1b34082804d0056 0x56404280388027) (w 0x105409b401f82de 0xadc0ef8139129a 0x43e68549030a 0x7c07188d1012a)) (q (w 0x5bc00583dd0d9a 0x3c17883ad0892 0x1c12005c6cd02b2 0x614020821b08b2) (w 0x50c032805f086e 0x4c3c282c501c6 0x2c3d1810502fa 0x1b343e6800f002a))) (q (q (w 0x2e00888b10002 0x4e00080590699 0x4417884490035 0x541628785028e) (w 0x3c3a7800b01da 0x7c02387a2803f 0x3b416287850f9a 0x54007800b0e9e)) (q (w 0x2e00888b10002 0x1a4020810d12ad 0x3c0dc8af4801f 0x352007c0ef012a) (w 0x4a43ca40118096 0x56000800b0f9a 0x1b3400080930f99 0x943e6401f8016)))) (q (q (q (w 0x1b2011c0010016 0x183c25382f105aa 0x1bac24c86210c4e 0x8c00280df0022) (w 0x3c3c28015003e 0x1db43d787cd08d2 0x1214237800b04aa 0x7aa002c0170002)) (q (w 0x1dc0d1838f013e 0x3540b080fb0082 0x5643ca804302ce 0x22c400287b90d9a) (w 0x1ee4270826d0f96 0x43ca87cd000a 0x133427580088017 0x1bc04481ff0a36))) (q (q (w 0x10409d815d01be 0x41c54682e10486 0x138406e84430a92 0xe1c3e680050f72) (w 0x1f2c45880010f2a 0x1f343ca84e104da 0x2600080050f72 0xf141e083ab00f1)) (q (w 0x27040ff8097099a 0x4ec0ae800300de 0x42c170824301be 0x2c08b83e50886) (w 0x1ee427080b90012 0x43e68795000a 0x138413687cb1162 0x1e543e680050f72))))))) (q (q (q (q (q (w 0x8436640038002 0x2600b80050f72 0x1bac3e6800d00e1 0x241a004c0010012) (w 0x1aac033817500c2 0x240c4178643030e 0xeb436687af07ba 0x24122837d0892)) (q (w 0x2600b8003000a 0xa6c01384151381 0x127421486ab0a26 0x152417580490136) (w 0x1f2c07686eb0036 0x143dc84e1001a 0xf8c00387cd0e9e 0x45c2248003075a))) (q (q (w 0xa5400080170012 0x43e6800d0f96 0x240c3b38320800f 0x296c2fd841b029e) (w 0xeb40cc837d01da 0xc0048007048a 0x9843df87af0e9e 0x1ee2001c017000a)) (q (w 0x1e8c3e680050392 0x1ee2001c0010006 0xc07787cd05de 0x2152001c001000a) (w 0x10402f87b702b2 0x6640b380e71426 0xc4aa81cb0f12 0x249400086d10002)))) (q (q (q (w 0x24ac3e740058006 0x292003c0010006 0x129c17880cd0026 0x98448d879901da) (w 0x1ecc001801d0f7a 0x5ec00380050ea6 0x249400b80010f12 0x249400340098006)) (q (w 0x38404140078006 0x124401f830f097a 0x63c29780ab091e 0x114c104866f0642) (w 0x190c32f82870b32 0x53c08485ff0b7a 0x11a43af84a702be 0x1d4c3e387bd0f66))) (q (q (w 0x141308003003a 0x5c00080070012 0x205a003c003124a 0x1e62005c001002e) (w 0x1ef43d38529055e 0x2c4928001003a 0x24003800106a2 0x3fa002c003000a)) (q (w 0x2494000800502f6 0x643db40078006 0x197c22780870f32 0x1f3c0a781090c86) (w 0x1d7c3ba80051256 0x743de84a7000e 0x5c00087b30006 0xa002c003124a))))) (w 0x400287a70b0e 0x3124a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  intro h16 h20 h28 h30 h32 h36 h44 h46 h58 h59 h64 h79 h81 h92 h100 h116 h120 h122 h123 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2715667 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1129,Z2369,Z3616⟩,⟨Z372,(R Z1496 u94 94),(R (R Z2591 u116 116) u122 122),Z3873⟩,⟨(R u79 Z545 79),Z1811,(R u120 (R Z2910 u116 116) 120),(R Z4011 u60 60)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u57 Z2074 57),(R u120 Z3304 120),Z4118⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1205 u20 20) u56 56),Z2394,Z3707⟩,⟨Z459,(R u32 Z1558 32),(R (R Z2644 u116 116) u123 123),Z3904⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3099 u116 116) u122 122) u123 123),(R Z4033 u20 20)⟩,⟨Z929,Z2161,Z3335,Z4136⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1280 121),(R u79 Z2426 79),Z3758⟩,⟨Z484,(R u37 (R u1 Z1672 1) 37),(R Z2777 u56 56),Z3930⟩,⟨Z654,(R u101 Z1937 101),Z3155,Z4054⟩,⟨Z982,(R Z2219 u123 123),Z3436,(R Z4157 u60 60)⟩⟩,⟨⟨Z178,(R Z1367 u59 59),Z2485,Z3787⟩,⟨Z507,Z1756,(R u120 Z2837 120),Z3952⟩,⟨(R u79 Z762 79),(R u101 Z1998 101),Z3241,Z4087⟩,⟨(R u85 Z1062 85),(R Z2273 u100 100),Z3545,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1140 21),Z2373,Z3652⟩,⟨Z403,(R u30 Z1507 30),Z2601,Z3878⟩,⟨(R u79 Z550 79),(R u36 Z1821 36),(R u57 Z2925 57),(R Z4018 u20 20)⟩,⟨Z883,(R u121 Z2096 121),Z3318,Z4123⟩⟩,⟨⟨(R u65 Z66 65),(R u120 Z1224 120),Z2411,Z3713⟩,⟨Z466,Z1571,(R u37 (R u21 Z2710 21) 37),Z3913⟩,⟨Z606,(R u101 Z1892 101),(R (R (R Z3104 u92 92) u116 116) u122 122),Z4039⟩,⟨Z953,(R Z2168 u122 122),Z3384,Z4141⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1312 u28 28) u58 58),Z2435,Z3763⟩,⟨Z492,(R u101 (R u65 Z1698 65) 101),(R u120 Z2793 120),Z3934⟩,⟨(R u30 Z677 30),Z1957,(R Z3205 u122 122),Z4058⟩,⟨Z1016,Z2250,Z3488,Z4161⟩⟩,⟨⟨Z284,(R (R Z1391 u92 92) u123 123),(R u57 Z2490 57),Z3816⟩,⟨Z520,(R Z1761 u100 100),(R u120 Z2841 120),Z3956⟩,⟨(R u79 Z774 79),(R u36 Z2016 36),(R Z3259 u123 123),Z4093⟩,⟨(R u85 Z1073 85),(R Z2299 u46 46),Z3564,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1157 85),Z2377,Z3658⟩,⟨(R u1 Z411 1),(R u32 (R u30 Z1514 30) 32),(R Z2616 u59 59),Z3882⟩,⟨(R u79 Z556 79),(R u36 Z1830 36),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4024 u20 20)⟩,⟨Z920,(R u121 Z2109 121),Z3322,Z4127⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1248 57),(R u79 Z2415 79),Z3719⟩,⟨Z472,(R u79 Z1596 79),(R u101 (R u85 Z2736 85) 101),Z3918⟩,⟨(R Z615 u92 92),(R u101 Z1898 101),(R u57 Z3117 57),Z4043⟩,⟨(R Z959 u20 20),(R (R Z2191 u44 44) u59 59),Z3417,Z4146⟩⟩,⟨⟨Z141,(R (R Z1339 u94 94) u122 122),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3775⟩,⟨Z498,(R u36 Z1723 36),Z2799,Z3939⟩,⟨Z719,(R u37 Z1970 37),(R (R Z3210 u94 94) u122 122),Z4063⟩,⟨(R (R Z1037 u92 92) u116 116),Z2256,Z3501,(R (R Z1037 u92 92) u116 116)⟩⟩,⟨⟨(R Z296 u69 69),(R u30 (R u21 Z1449 21) 30),Z2541,Z3830⟩,⟨Z532,(R u36 Z1773 36),(R u120 Z2887 120),(R Z3981 u20 20)⟩,⟨(R u79 Z805 79),(R u120 Z2045 120),Z3291,Z4099⟩,⟨(R u21 Z1083 21),Z2358,Z3574,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1170 85),Z2385,Z3665⟩,⟨(R u65 Z441 65),(R u30 Z1525 30),Z2636,Z3895⟩,⟨(R (R Z587 u16 16) u44 44),(R (R u36 Z1842 36) u44 44),(R u121 Z2942 121),(R Z4028 u20 20)⟩,⟨Z924,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3327,Z4132⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1268 121),Z2420,Z3735⟩,⟨Z477,(R Z1601 u96 96),Z2753,Z3924⟩,⟨(R u79 Z645 79),(R u37 Z1908 37),(R u121 Z3138 121),Z4048⟩,⟨Z970,Z2198,Z3428,(R Z4151 u60 60)⟩⟩,⟨⟨(R u36 Z159 36),(R (R Z1363 u28 28) u59 59),Z2473,Z3782⟩,⟨Z502,(R u36 Z1728 36),Z2824,Z3947⟩,⟨(R Z723 u94 94),(R u101 Z1987 101),(R (R Z3234 u59 59) u64 64),Z4083⟩,⟨(R (R Z1041 u92 92) u116 116),Z2265,Z3521,(R (R Z1041 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z335 79),(R u85 Z1487 85),(R Z2567 u58 58),Z3854⟩,⟨Z541,Z1785,(R u120 (R Z2906 u116 116) 120),Z3995⟩,⟨(R u79 Z812 79),(R u120 Z2057 120),Z3296,Z4114⟩,⟨(R u85 Z1108 85),Z2365,Z3602,(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1130 21),Z2370,Z3618⟩,⟨(R Z375 u16 16),(R u32 (R u30 Z1501 30) 32),(R (R Z2593 u116 116) u122 122),Z3874⟩,⟨Z546,(R Z1813 u100 100),(R u120 (R Z2911 u116 116) 120),Z4013⟩,⟨(R u21 (R u1 Z842 1) 21),(R u57 Z2076 57),(R u120 Z3307 120),Z4119⟩⟩,⟨⟨(R u65 Z63 65),(R u120 Z1215 120),Z2399,Z3708⟩,⟨Z460,(R u32 Z1560 32),(R (R Z2645 u116 116) u123 123),Z3907⟩,⟨Z595,(R u101 Z1889 101),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123),Z4034⟩,⟨(R Z931 u81 81),(R Z2164 u122 122),Z3337,(R Z4138 u60 60)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1282 u81 81),(R u79 Z2427 79),Z3759⟩,⟨Z486,(R u37 (R u1 Z1677 1) 37),(R u120 Z2790 120),Z3931⟩,⟨(R u79 Z657 79),(R u101 Z1938 101),Z3158,Z4055⟩,⟨(R Z983 u81 81),(R Z2220 u123 123),Z3437,Z4158⟩⟩,⟨⟨Z179,Z1378,Z2486,Z3789⟩,⟨Z512,Z1757,(R u120 Z2838 120),Z3953⟩,⟨(R u79 Z771 79),(R u101 Z2000 101),Z3245,Z4088⟩,⟨(R u85 Z1064 85),(R Z2274 u100 100),Z3546,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1142 21),Z2374,Z3653⟩,⟨Z404,(R u32 (R u30 Z1511 30) 32),Z2606,Z3879⟩,⟨(R u79 Z551 79),(R u36 Z1822 36),(R u57 Z2926 57),(R Z4020 u20 20)⟩,⟨Z901,(R u121 Z2100 121),Z3319,Z4124⟩⟩,⟨⟨(R u65 Z68 65),(R u120 Z1227 120),(R u79 Z2412 79),Z3715⟩,⟨Z469,(R u79 Z1591 79),(R u37 (R u21 Z2716 21) 37),(R Z3915 u60 60)⟩,⟨(R Z612 u92 92),(R u101 Z1894 101),Z3105,Z4040⟩,⟨Z954,(R Z2169 u122 122),Z3399,Z4142⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3764⟩,⟨Z495,(R u101 (R u65 Z1703 65) 101),(R u120 Z2794 120),Z3935⟩,⟨Z702,(R u37 Z1959 37),(R (R Z3206 u94 94) u122 122),Z4059⟩,⟨Z1018,Z2252,Z3495,(R Z4165 u60 60)⟩⟩,⟨⟨Z287,(R (R Z1392 u92 92) u123 123),Z2511,Z3820⟩,⟨Z521,Z1765,Z2849,(R Z3958 u60 60)⟩,⟨(R u79 Z775 79),(R u36 Z2022 36),(R Z3260 u123 123),Z4094⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z2304 101),Z3569,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1166 85),Z2379,Z3660⟩,⟨(R u1 Z421 1),(R u32 (R u30 Z1515 30) 32),(R Z2618 u59 59),Z3883⟩,⟨(R u79 Z557 79),(R u36 Z1837 36),(R u121 Z2939 121),(R Z4025 u20 20)⟩,⟨Z921,Z2112,Z3323,Z4128⟩⟩,⟨⟨Z87,(R u57 Z1251 57),Z2416,Z3721⟩,⟨Z473,Z1597,(R u101 (R u85 Z2742 85) 101),Z3920⟩,⟨(R Z616 u92 92),(R u101 (R Z1904 u69 69) 101),(R u57 Z3118 57),Z4044⟩,⟨Z967,(R (R Z2193 u44 44) u59 59),Z3422,Z4147⟩⟩,⟨⟨(R u36 Z150 36),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3776⟩,⟨Z499,(R u36 Z1724 36),Z2804,(R Z3943 u20 20)⟩,⟨(R Z720 u94 94),(R u37 Z1972 37),Z3211,Z4064⟩,⟨(R Z1038 u116 116),Z2259,Z3505,(R Z1038 u116 116)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u30 (R u21 Z1452 21) 30),(R Z2562 u58 58),Z3833⟩,⟨(R Z534 u15 15),(R u36 Z1774 36),(R u120 Z2889 120),Z3983⟩,⟨(R u79 Z807 79),(R u120 Z2047 120),(R u120 Z3292 120),Z4100⟩,⟨(R u30 (R u21 Z1085 21) 30),Z2359,Z3575,(R u30 (R u21 Z1085 21) 30)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u85 Z1171 85),Z2387,Z3666⟩,⟨(R u65 Z449 65),Z1553,Z2639,(R Z3900 u20 20)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R u36 Z1843 36) u44 44),(R u121 Z2943 121),(R Z4029 u20 20)⟩,⟨Z925,(R (R Z2141 u44 44) u58 58),Z3328,Z4133⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1271 121),(R u79 Z2421 79),Z3739⟩,⟨Z478,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2770,Z3926⟩,⟨(R u79 Z647 79),(R u37 Z1911 37),(R u121 Z3143 121),Z4049⟩,⟨Z971,Z2205,Z3432,Z4152⟩⟩,⟨⟨Z172,(R (R Z1364 u28 28) u59 59),Z2482,Z3783⟩,⟨Z503,Z1729,Z2826,Z3948⟩,⟨(R u79 Z751 79),(R u101 Z1995 101),(R (R Z3236 u59 59) u64 64),Z4084⟩,⟨(R u21 Z1052 21),Z2268,Z3522,(R u21 Z1052 21)⟩⟩,⟨⟨(R u79 Z343 79),(R u85 Z1488 85),Z2586,Z3861⟩,⟨Z542,Z1808,(R u120 (R Z2907 u116 116) 120),Z3997⟩,⟨Z814,Z2064,(R u120 Z3298 120),Z4115⟩,⟨(R u85 Z1109 85),Z2366,Z3613,(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1131 21),Z2371,Z3619⟩,⟨Z400,(R u32 (R u30 Z1503 30) 32),Z2594,Z3875⟩,⟨Z547,(R Z1814 u100 100),(R u57 Z2923 57),Z4015⟩,⟨(R u21 (R u1 Z847 1) 21),(R u57 Z2080 57),(R Z3313 u96 96),(R Z4121 u60 60)⟩⟩,⟨⟨(R u65 Z64 65),(R u120 Z1218 120),(R Z2404 u15 15),Z3710⟩,⟨Z462,(R u32 Z1562 32),(R Z2646 u123 123),Z3908⟩,⟨Z598,(R u101 Z1890 101),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4036⟩,⟨(R Z934 u81 81),(R Z2166 u122 122),Z3339,Z4139⟩⟩,⟨⟨(R u65 Z126 65),Z1288,(R u79 Z2428 79),Z3760⟩,⟨Z488,(R u37 (R u1 Z1678 1) 37),(R u120 Z2791 120),Z3932⟩,⟨(R Z669 u69 69),(R u101 Z1939 101),(R (R (R Z3179 u46 46) u58 58) u64 64),Z4056⟩,⟨(R Z985 u81 81),(R Z2221 u123 123),Z3439,Z4159⟩⟩,⟨⟨Z181,(R (R Z1389 u92 92) u123 123),Z2487,Z3792⟩,⟨Z515,Z1758,(R u120 Z2839 120),Z3954⟩,⟨(R u79 Z772 79),Z2009,Z3246,Z4090⟩,⟨(R u85 Z1066 85),(R Z2275 u100 100),Z3557,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1144 21),Z2375,Z3654⟩,⟨Z405,(R u32 (R u30 Z1512 30) 32),Z2613,Z3880⟩,⟨Z554,(R u36 Z1824 36),(R u57 Z2927 57),(R Z4021 u20 20)⟩,⟨Z903,(R u121 Z2102 121),Z3320,Z4125⟩⟩,⟨⟨(R u65 Z69 65),Z1235,Z2413,Z3716⟩,⟨Z470,Z1592,(R u37 (R u21 Z2719 21) 37),Z3916⟩,⟨Z613,(R u101 Z1895 101),(R u57 Z3106 57),Z4041⟩,⟨Z956,Z2170,Z3412,Z4143⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z2457 u16 16) u44 44) u46 46),Z3769⟩,⟨Z496,(R u101 (R u65 Z1704 65) 101),(R u120 Z2795 120),(R Z3937 u60 60)⟩,⟨Z708,(R u37 Z1960 37),(R (R Z3207 u94 94) u122 122),Z4060⟩,⟨Z1021,Z2253,Z3496,(R Z4166 u60 60)⟩⟩,⟨⟨Z288,(R Z1393 u123 123),(R u121 Z2516 121),Z3823⟩,⟨Z522,(R u36 Z1770 36),Z2850,Z3959⟩,⟨(R u79 Z776 79),Z2026,(R Z3262 u123 123),(R Z4097 u60 60)⟩,⟨Z1076,(R u101 Z2317 101),Z3570,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1167 85),Z2382,Z3661⟩,⟨(R u65 Z434 65),(R u32 (R u30 Z1516 30) 32),(R Z2619 u59 59),Z3885⟩,⟨Z558,(R (R u36 Z1839 36) u44 44),(R u121 Z2940 121),(R Z4026 u20 20)⟩,⟨Z922,Z2117,Z3325,(R Z4130 u60 60)⟩⟩,⟨⟨Z88,Z1256,(R u79 Z2417 79),Z3722⟩,⟨Z474,(R u79 Z1598 79),(R u101 (R u85 Z2745 85) 101),(R Z3922 u20 20)⟩,⟨(R Z617 u92 92),Z1905,(R u121 Z3132 121),Z4045⟩,⟨Z968,(R (R Z2194 u44 44) u59 59),Z3424,Z4148⟩⟩,⟨⟨Z152,Z1341,Z2462,Z3778⟩,⟨Z500,(R u36 Z1726 36),Z2806,Z3944⟩,⟨(R Z721 u94 94),(R u101 Z1985 101),(R (R Z3232 u59 59) u64 64),Z4081⟩,⟨(R (R Z1039 u92 92) u116 116),Z2261,Z3517,(R (R Z1039 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z331 79),(R u21 Z1458 21),(R Z2563 u58 58),Z3835⟩,⟨(R Z538 u15 15),(R u36 Z1775 36),(R u120 Z2894 120),Z3985⟩,⟨(R u79 Z808 79),(R u120 Z2051 120),Z3293,Z4101⟩,⟨(R u85 Z1103 85),Z2361,Z3578,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1182,Z2388,Z3668⟩,⟨(R u65 Z450 65),(R u32 Z1554 32),(R (R Z2641 u116 116) u123 123),Z3901⟩,⟨(R (R Z589 u28 28) u44 44),(R (R u36 Z1844 36) u44 44),(R u121 Z2944 121),(R (R Z4031 u20 20) u60 60)⟩,⟨Z926,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3331,Z4134⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1274 121),(R u79 Z2424 79),Z3752⟩,⟨Z479,Z1659,Z2771,Z3927⟩,⟨(R u79 Z648 79),(R u101 Z1932 101),(R u121 Z3144 121),Z4051⟩,⟨Z972,Z2214,Z3433,Z4153⟩⟩,⟨⟨Z173,(R (R Z1365 u28 28) u59 59),Z2483,Z3784⟩,⟨Z504,Z1732,(R Z2829 u56 56),Z3950⟩,⟨(R u79 Z756 79),(R u101 Z1996 101),(R Z3237 u59 59),Z4085⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2270 u100 100),Z3524,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u79 Z344 79),(R u85 Z1490 85),(R (R Z2588 u116 116) u122 122),Z3866⟩,⟨(R u79 Z543 79),Z1809,(R u120 (R Z2908 u116 116) 120),Z3999⟩,⟨Z816,(R u57 Z2067 57),(R u120 Z3301 120),Z4116⟩,⟨(R u85 Z1112 85),Z2367,Z3614,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1133 21),Z2372,Z3620⟩,⟨Z402,(R u32 (R u30 Z1504 30) 32),Z2600,Z3876⟩,⟨Z548,(R u36 Z1819 36),(R u57 Z2924 57),(R Z4017 u20 20)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u121 Z2093 121),Z3317,Z4122⟩⟩,⟨⟨(R u65 Z65 65),(R u120 Z1221 120),Z2409,Z3712⟩,⟨Z463,Z1566,(R u36 Z2650 36),Z3909⟩,⟨Z600,(R u101 Z1891 101),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123),Z4037⟩,⟨Z936,(R Z2167 u122 122),Z3341,Z4140⟩⟩,⟨⟨(R u65 Z127 65),(R u30 Z1294 30),Z2429,Z3762⟩,⟨Z491,(R u101 (R u65 Z1692 65) 101),(R u120 Z2792 120),Z3933⟩,⟨Z671,(R u101 Z1941 101),Z3187,Z4057⟩,⟨(R Z988 u81 81),(R Z2222 u123 123),Z3447,Z4160⟩⟩,⟨⟨Z184,(R (R Z1390 u92 92) u123 123),Z2488,Z3810⟩,⟨Z516,(R Z1760 u100 100),(R u120 Z2840 120),Z3955⟩,⟨(R u79 Z773 79),Z2011,(R Z3258 u123 123),Z4092⟩,⟨(R u85 Z1068 85),(R u37 Z2287 37),Z3563,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1156 85),Z2376,Z3656⟩,⟨(R u1 Z408 1),(R u32 (R u30 Z1513 30) 32),(R Z2615 u59 59),Z3881⟩,⟨(R u79 Z555 79),(R u36 Z1825 36),(R u57 Z2928 57),(R Z4023 u20 20)⟩,⟨(R Z904 u20 20),(R u121 Z2106 121),Z3321,Z4126⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1239 57),Z2414,Z3718⟩,⟨Z471,(R u79 Z1595 79),(R u37 (R u21 Z2720 21) 37),Z3917⟩,⟨(R Z614 u92 92),(R u101 Z1896 101),(R u57 Z3111 57),Z4042⟩,⟨(R Z957 u20 20),Z2188,Z3415,(R Z4145 u60 60)⟩⟩,⟨⟨Z139,(R (R Z1338 u92 92) u122 122),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3774⟩,⟨Z497,Z1712,Z2797,Z3938⟩,⟨(R Z718 u94 94),(R u37 Z1961 37),(R (R Z3209 u94 94) u122 122),(R Z4062 u60 60)⟩,⟨(R Z1036 u92 92),Z2255,Z3500,Z4167⟩⟩,⟨⟨Z290,Z1447,(R Z2537 u81 81),Z3825⟩,⟨Z528,(R u36 Z1771 36),Z2858,Z3960⟩,⟨(R u79 Z804 79),(R u36 Z2029 36),(R Z3263 u123 123),(R Z4098 u60 60)⟩,⟨(R u30 (R u21 Z1078 21) 30),Z2325,Z3572,(R u30 (R u21 Z1078 21) 30)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1168 85),Z2383,Z3663⟩,⟨(R u65 Z437 65),(R u30 Z1519 30),Z2632,Z3886⟩,⟨Z565,(R (R u36 Z1840 36) u44 44),(R u121 Z2941 121),(R Z4027 u20 20)⟩,⟨Z923,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3326,Z4131⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1265 121),(R u79 Z2418 79),Z3724⟩,⟨Z475,(R u79 Z1599 79),(R u101 (R u85 Z2746 85) 101),Z3923⟩,⟨(R (R Z639 u5 5) u15 15),(R u37 Z1906 37),(R u121 Z3137 121),(R Z4047 u60 60)⟩,⟨Z969,(R (R Z2195 u44 44) u59 59),Z3427,Z4149⟩⟩,⟨⟨(R u36 Z156 36),Z1353,Z2467,Z3780⟩,⟨Z501,(R u36 Z1727 36),Z2823,Z3945⟩,⟨(R Z722 u94 94),(R u101 Z1986 101),(R (R Z3233 u59 59) u64 64),Z4082⟩,⟨(R (R Z1040 u92 92) u116 116),Z2262,Z3519,(R (R Z1040 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z334 79),(R u85 Z1484 85),(R Z2565 u58 58),Z3840⟩,⟨(R u79 Z539 79),Z1782,(R u120 Z2900 120),Z3990⟩,⟨(R u79 Z810 79),(R u120 Z2053 120),(R u120 Z3295 120),Z4102⟩,⟨(R u85 Z1106 85),Z2362,Z3579,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1190 32),Z2390,Z3670⟩,⟨Z455,(R u32 Z1557 32),(R (R Z2642 u116 116) u123 123),Z3902⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u37 Z1873 37),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4032 u20 20)⟩,⟨Z927,Z2158,Z3333,Z4135⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1277 121),Z2425,Z3756⟩,⟨Z480,(R u37 (R u1 Z1666 1) 37),(R Z2776 u56 56),Z3929⟩,⟨Z650,(R u101 Z1936 101),(R u121 Z3150 121),Z4052⟩,⟨Z980,(R Z2217 u123 123),Z3434,(R Z4156 u60 60)⟩⟩,⟨⟨Z175,(R (R Z1366 u28 28) u59 59),Z2484,Z3786⟩,⟨Z505,Z1755,(R Z2830 u56 56),Z3951⟩,⟨(R u79 Z761 79),(R u101 Z1997 101),Z3239,Z4086⟩,⟨(R u85 Z1060 85),(R Z2271 u100 100),Z3525,(R u85 Z1060 85)⟩⟩,⟨⟨(R Z349 u69 69),(R u85 Z1493 85),(R (R Z2589 u116 116) u122 122),Z3868⟩,⟨(R u79 Z544 79),Z1810,(R u120 Z2909 120),Z4006⟩,⟨Z818,(R u57 Z2070 57),Z3302,Z4117⟩,⟨(R Z1128 u94 94),Z2368,Z3615,(R Z1128 u94 94)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
