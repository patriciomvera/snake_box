import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2720568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131955757547606) (lf 57349) (lf 57349)) (lf 12684992677) (lf 4058707078566841466894) (lf 2007267)) (node (lf 112711552966797) (lf 29140413874196) (lf 52232641470535) (lf 3195173)) (node (lf 3691175943) (lf 4362592315) (lf 1843297) (lf 10469269532)) (node (lf 10773132750418740527108) (lf 125908377247941) (lf 62129722662989) (lf 13087703092))) (node (node (node (lf 1597587) (lf 139653412798566) (lf 1597587) (lf 1597587)) (lf 12819243183) (lf 62128917192721) (lf 1007675)) (node (lf 7674638256168252850312) (lf 105015642742935) (lf 14832853203) (lf 3227955)) (node (lf 1476558856) (lf 140200686117051) (lf 15504023779) (lf 139648446742556)) (node (lf 56628540137479) (lf 127008023109831) (lf 62129856897103) (lf 125356540198966))) (node (node (lf 13221666949) (lf 106114751783081) (lf 8855446076609906966672) (lf 69826371108926)) (node (lf 1220629) (lf 12819325083) (lf 1008927827197329564) (lf 3293515)) (node (lf 88521223397517) (lf 141300197744829) (lf 1099008066820014244) (lf 14362632278)) (node (lf 97318121824393) (lf 1679555) (lf 140203773452463) (lf 139650862661696))) (node (node (lf 7305658333200028598407) (lf 3959857203) (lf 5704925204) (lf 3195139)) (node (lf 99516339626131) (lf 33538661785629) (lf 8523604059) (lf 85771570872336)) (node (lf 123708011454621) (lf 1614019) (lf 1071983720075411622) (lf 12215189558)) (node (lf 1532079) (lf 15906513101) (lf 132507057660081) (lf 16107724912)))) (node (node (node (node (lf 286727) (lf 15033262176) (lf 286727) (lf 286727)) (lf 15906218125) (lf 14966972615) (lf 2056403)) (node (lf 1140973575) (lf 1098981675319574692) (lf 47834259308566) (lf 3162407)) (node (lf 5838659591) (lf 69823350956087) (lf 794704) (lf 100066027552796)) (node (lf 125905692598437) (lf 8412670172895966150788) (lf 7315693645) (lf 125356405981236))) (node (node (node (lf 2483101701) (lf 17047576702) (lf 2483101701) (lf 2483101701)) (lf 16040452263) (lf 14027448465) (lf 17114816699)) (node (lf 3422724115) (lf 104465886920854) (lf 14967070875) (lf 3178821)) (node (lf 6107144219) (lf 140200551866551) (lf 59930430971973) (lf 12080930868)) (node (lf 96218610196615) (lf 13356277897) (lf 69826438291535) (lf 131953610063926))) (node (node (lf 1543577607) (lf 106114751766697) (lf 5704933395) (lf 1153061708313116862)) (node (lf 29139004465171) (lf 35738222026805) (lf 1826911) (lf 3318163)) (node (lf 121508719763613) (lf 141300197728433) (lf 56631493189671) (lf 15302156388)) (node (lf 792726454291169416) (lf 1794255) (lf 9372026984762365821102) (lf 14362894422))) (node (node (lf 1188959098322862084) (lf 92484965266054652776169490) (lf 121510330785941) (lf 3293443)) (node (lf 117108525670533) (lf 95507501207548606221221916) (lf 8523604047) (lf 100065222246416)) (node (lf 1335331) (lf 1613893) (lf 7584161893) (lf 14228455508)) (node (lf 1053944579064430754) (lf 15906611405) (lf 1085498367919390896) (lf 123159530176596)))) (node (node (node (node (lf 1106053) (lf 126459138850916) (lf 1106053) (lf 1106053)) (lf 4228259887) (lf 16040714383) (lf 1728691)) (node (lf 113261375774854) (lf 1098981675319459988) (lf 122060220809366) (lf 3162411)) (node (lf 118209782145159) (lf 4228341815) (lf 141302345474209) (lf 116558702215196)) (node (lf 99517413499013) (lf 12027664488512300269574) (lf 132507057823917) (lf 131953475846196))) (node (node (lf 4630814725) (lf 1450033) (lf 16174948557) (lf 999532)) (node (lf 12013707411) (lf 4094124083) (lf 123709890978005) (lf 3162439)) (node (lf 102265051635858) (lf 1144019321196298414) (lf 468429893160960036) (lf 12886237248)) (node (lf 127004935774343) (lf 114362498449544) (lf 110621361574202983892762670) (lf 116561118134336))) (node (node (lf 4764917767) (lf 106114751733905) (lf 14698586323) (lf 141304358772929)) (node (lf 5704491029) (lf 4094124085) (lf 53332690001999) (lf 3342701)) (node (lf 8117414157133615890572) (lf 9445602264933595480224) (lf 468430992672604198) (lf 1925155)) (node (lf 385069) (lf 1053962173398220994) (lf 62129856946225) (lf 15302418532))) (node (node (lf 11342520453) (lf 12550856883) (lf 134704470204565) (lf 3211529)) (node (lf 954848892909928580) (lf 106115557138605) (lf 123710025162959) (lf 116557896908816)) (node (lf 811043) (lf 11953940561512599404548) (lf 876643) (lf 15436415078)) (node (lf 7315267629) (lf 5436465223) (lf 1007715) (lf 15772319828)))) (node (node (node (node (lf 1204359) (lf 139653278580836) (lf 1204359) (lf 1204359)) (lf 3154436111) (lf 62127843434513) (lf 16443416757)) (node (lf 44533509398537) (lf 34088551858198) (lf 1794139) (lf 3326251)) (node (lf 117659959222406) (lf 69823216672815) (lf 1153045214564843680) (lf 126454307012636)) (node (lf 8412490009117514285188) (lf 13893165191) (lf 1080994218401956012) (lf 13087719478))) (node (node (lf 10000375941) (lf 62126769446957) (lf 16175079633) (lf 2089087)) (node (lf 14161207443) (lf 12819341499) (lf 123709890928797) (lf 3342663)) (node (lf 119859250946194) (lf 35738289143856) (lf 1099008066820260004) (lf 1597603)) (node (lf 8486285992611741450374) (lf 13960249480) (lf 140203907735759) (lf 126456722931776))) (node (node (lf 13355786375) (lf 8855234388183685070992) (lf 14698569875) (lf 141304291655872)) (node (lf 29139004465157) (lf 4362575925) (lf 6510338127) (lf 3342703)) (node (lf 51678791516174) (lf 565315) (lf 130857387704518) (lf 16107462768)) (node (lf 1417379) (lf 7315497029) (lf 508967238012370992) (lf 1925187))) (node (node (lf 9887797121271134789636) (lf 1482805) (lf 1098995421161226388) (lf 3227925)) (node (lf 5838659603) (lf 864795044787617948) (lf 140202699579599) (lf 9664552976)) (node (lf 1859747) (lf 13758931077) (lf 1925347) (lf 17047027838)) (node (lf 11879686309) (lf 7449731143) (lf 811059) (lf 125358687682646))))) (node (node (node (node (node (lf 155653) (lf 139652339056726) (lf 155653) (lf 155653)) (lf 11611185293) (lf 14027448519) (lf 2007251)) (node (lf 918828891648401540) (lf 32988905898004) (lf 52232641372183) (lf 3227941)) (node (lf 5838659591) (lf 69823350956091) (lf 6510329936) (lf 10940022812)) (node (lf 10773348923200854310916) (lf 117111747289221) (lf 62129722662957) (lf 116560312827956))) (node (node (node (lf 873787397950718084) (lf 16107044971) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702671) (lf 12396716465226540220432) (lf 8523833435)) (node (lf 7674638256168252833928) (lf 104465887019174) (lf 16846135515) (lf 3178813)) (node (lf 180232) (lf 106115691372719) (lf 8634112179769926238370) (lf 1376291)) (node (lf 10846928735012479320070) (lf 127008023044231) (lf 62129856897071) (lf 126456051843126))) (node (node (lf 13221798021) (lf 132503030849705) (lf 1728595) (lf 1153061709118554334)) (node (lf 1946329107) (lf 16845889723) (lf 1008927827197264028) (lf 3342667)) (node (lf 121506840682651) (lf 106115691323553) (lf 1892455) (lf 15033172003)) (node (lf 97318121808009) (lf 1794253) (lf 140203773255855) (lf 14227767363))) (node (node (lf 1122313) (lf 3557187603) (lf 46734747664404) (lf 3227907)) (node (lf 117108525670547) (lf 4094074925) (lf 69825364418639) (lf 10939924496)) (node (lf 123708011454609) (lf 1630403) (lf 62129454243941) (lf 12886278208)) (node (lf 1925295) (lf 14832738501) (lf 141303419117745) (lf 17046683715)))) (node (node (node (node (lf 548871) (lf 15772418144) (lf 548871) (lf 548871)) (lf 8707709976289488437388) (lf 16040714439) (lf 2056371)) (node (lf 9961593105863934074886) (lf 1098981675319574676) (lf 51682885550102) (lf 3211559)) (node (lf 5838921751) (lf 4362592303) (lf 123710025212065) (lf 105563585773596)) (node (lf 99517145063557) (lf 1630279) (lf 7315693613) (lf 126455917625396))) (node (node (node (lf 4630585349) (lf 139654083887216) (lf 4630585349) (lf 4630585349)) (lf 12819226767) (lf 132506252353743) (lf 16846119099)) (node (lf 5570207763) (lf 855784546461073558) (lf 14698569883) (lf 3227973)) (node (lf 10404369013426366930962) (lf 140200551833775) (lf 59930162274341) (lf 12214255651)) (node (lf 127005338443943) (lf 14027382921) (lf 69826438291503) (lf 139650191573046))) (node (node (lf 2617319431) (lf 132503030833321) (lf 6107619411) (lf 1148555359906676926)) (node (lf 46732801122323) (lf 35738222026781) (lf 53332690034775) (lf 3342687)) (node (lf 6936696433977169445004) (lf 869299194305052832) (lf 61029808136231) (lf 15435874339)) (node (lf 92919873962120) (lf 1925327) (lf 9372022478413690945710) (lf 15033172035))) (node (node (lf 11342520455) (lf 12282405043) (lf 117112149942421) (lf 3326211)) (node (lf 117110136348821) (lf 106115557187765) (lf 105785658228184424664186958) (lf 105562780467216)) (node (lf 303139) (lf 55531042086981) (lf 1925227) (lf 14362673238)) (node (lf 1417261) (lf 15906480269) (lf 9445818464107209818288) (lf 125358553464916)))) (node (node (node (node (lf 1204357) (lf 15301697636) (lf 1204357) (lf 1204357)) (lf 3288719375) (lf 1712209) (lf 1126034062429536434)) (node (lf 1187857) (lf 1499191) (lf 118211594469526) (lf 3195179)) (node (lf 100065692762246) (lf 69823216705591) (lf 1153045214564942032) (lf 117658213859356)) (node (lf 125906229502117) (lf 12027736546106338197510) (lf 132507057627309) (lf 139650057355316))) (node (node (lf 10000343173) (lf 35737416622097) (lf 14027432081) (lf 8188166204)) (node (lf 14161191059) (lf 8254890043) (lf 123709890977949) (lf 3211591)) (node (lf 119857237680274) (lf 1581121) (lf 486444291670442020) (lf 548899)) (node (lf 127005875364007) (lf 114362498449544) (lf 140203907735783) (lf 117660629778496))) (node (node (lf 4765048839) (lf 132504104607913) (lf 14295916691) (lf 141303419248833)) (node (lf 3556941829) (lf 4094124061) (lf 69825498701911) (lf 3211631)) (node (lf 4228079639) (lf 1153027620231053472) (lf 495453140528185382) (lf 1335403)) (node (lf 876591) (lf 1679437) (lf 62129722695761) (lf 15435874371))) (node (node (lf 11342585993) (lf 12282388627) (lf 1098999269653364932) (lf 3227913)) (node (lf 1237015) (lf 106115557138589) (lf 140202833862871) (lf 117657408552976)) (node (lf 1351843) (lf 11953940565910645915652) (lf 1007723) (lf 1376363)) (node (lf 4094009381) (lf 6376005711) (lf 1007699) (lf 131955623329876)))) (node (node (node (node (lf 1335431) (lf 15435915366) (lf 1335431) (lf 1335431)) (lf 7449468967) (lf 62128917192781) (lf 2056315)) (node (lf 216182128902242312) (lf 30239925518358) (lf 8255168603) (lf 3178801)) (node (lf 1476558856) (lf 8523341879) (lf 1153045214430625952) (lf 10469859356)) (node (lf 8412526040113556504708) (lf 15503909063) (lf 1067481769849749676) (lf 116560447045686))) (node (node (lf 11074117765) (lf 62126769446929) (lf 15101206673) (lf 69827176546398)) (node (lf 12013756563) (lf 12685107379) (lf 123709890863261) (lf 3162443)) (node (lf 1286173) (lf 4362584112) (lf 1062975421309026468) (lf 14227767331)) (node (lf 8486322024707295297670) (lf 647235) (lf 140203907735727) (lf 12885778496))) (node (node (lf 11208417415) (lf 8855301943827497320592) (lf 8043744303020015894674) (lf 141303352131776)) (node (lf 46732801187861) (lf 35738221912093) (lf 8523620447) (lf 3252619)) (node (lf 51681207468054) (lf 581699) (lf 130857387704486) (lf 17046683683)) (node (lf 1532077) (lf 486432745389064204) (lf 508966138500743216) (lf 1597547))) (node (node (lf 86321394720901) (lf 33538661720085) (lf 9003002017000365523092) (lf 3277077)) (node (lf 188423) (lf 851282596235411612) (lf 1008928926708973774) (lf 15771762704)) (node (lf 1351717) (lf 15369674949) (lf 2056427) (lf 100067638165556)) (node (lf 12685025453) (lf 5302181903) (lf 679987) (lf 126458199326806))))) (node (node (node (node (node (lf 286725) (lf 125359358771296) (lf 286725) (lf 286725)) (lf 15906218149) (lf 14966989007) (lf 2007219)) (node (lf 918828892453707908) (lf 134702859460757) (lf 51682885648454) (lf 3309861)) (node (lf 5838921751) (lf 35738356211759) (lf 794718) (lf 11275567132)) (node (lf 99517413531813) (lf 125907840311429) (lf 7584194637) (lf 117659824472116))) (node (node (node (lf 1089541) (lf 16108052592) (lf 1089541) (lf 1089541)) (lf 16040468655) (lf 15101206735) (lf 8523833403)) (node (lf 1204243) (lf 104465887019158) (lf 14832853147) (lf 3244349)) (node (lf 163848) (lf 140200686117047) (lf 1876069) (lf 1376419)) (node (lf 10847144907794593103878) (lf 8486466157489704943750) (lf 69826572574799) (lf 12214689846))) (node (node (lf 7231862348606289805445) (lf 106114751783057) (lf 5839167571) (lf 1153061709118554302)) (node (lf 3556941843) (lf 9224227824150620029082) (lf 995415378645057692) (lf 3178833)) (node (lf 121506572230805) (lf 141300197744817) (lf 61029942616103) (lf 15033720928)) (node (lf 792726454291169416) (lf 1925325) (lf 9372026984762366017742) (lf 14228676692))) (node (node (lf 1140924423) (lf 3959873587) (lf 5704810516) (lf 3252619)) (node (lf 117110136283283) (lf 4094074909) (lf 6376054863) (lf 11275468816)) (node (lf 105563922071696) (lf 1728707) (lf 7047274597) (lf 1376323)) (node (lf 1532067) (lf 15906480325) (lf 1153054011731837136) (lf 17047249022)))) (node (node (node (node (lf 548883) (lf 131956428636256) (lf 548883) (lf 548883)) (lf 1433647) (lf 16040845519) (lf 1859795)) (node (lf 113811198713999) (lf 1098977826827436180) (lf 122609976533143) (lf 3227943)) (node (lf 47832446984199) (lf 69823350956079) (lf 123710025113761) (lf 10469531676)) (node (lf 125906229469349) (lf 56630687948871) (lf 110016382146554406048989228) (lf 12080472116))) (node (node (lf 2483200005) (lf 16040583343) (lf 123709085573265) (lf 1144052309766652090)) (node (lf 10134659219) (lf 1531963) (lf 16846119067) (lf 3293509)) (node (lf 102814874558611) (lf 864796144299327662) (lf 486445941139456068) (lf 12215148598)) (node (lf 100616656707719) (lf 14027366537) (lf 110620845065368920025317422) (lf 12885450816))) (node (node (lf 4764803079) (lf 106114751766673) (lf 5839151123) (lf 141304358904033)) (node (lf 1946329093) (lf 4362575931) (lf 69825498701915) (lf 3178861)) (node (lf 8117414157133615939732) (lf 1153027620231151792) (lf 495453140528414790) (lf 15436374118)) (node (lf 96768366002312) (lf 1794243) (lf 1974385) (lf 15033983072))) (node (node (lf 92918464454789) (lf 12550840499) (lf 134705007206597) (lf 3350935)) (node (lf 117110136283269) (lf 106115557187741) (lf 123710025195735) (lf 9664225296)) (node (lf 319523) (lf 55531042021381) (lf 893035) (lf 15033761888)) (node (lf 3288703013) (lf 8707854109071898083468) (lf 1153054011731607728) (lf 126458065109076)))) (node (node (node (node (lf 1335429) (lf 15772450916) (lf 1335429) (lf 1335429)) (lf 7449485359) (lf 62128917192783) (lf 16443547861)) (node (lf 26939175854089) (lf 34638307680295) (lf 122060220711062) (lf 3244331)) (node (lf 117657878806662) (lf 8523341883) (lf 1013431976714698912) (lf 123155772080156)) (node (lf 125906229436549) (lf 14430101703) (lf 130307497500845) (lf 105565330604086))) (node (node (lf 11074084997) (lf 62126769446959) (lf 132506252353741) (lf 999484)) (node (lf 10403111059) (lf 4228341811) (lf 121510733455517) (lf 3227975)) (node (lf 119859250954395) (lf 35738289143856) (lf 486445941139210276) (lf 1597475)) (node (lf 127005875298439) (lf 13289160840) (lf 132507192058063) (lf 123158187999296))) (node (node (lf 10134560903) (lf 132503030800529) (lf 14698602707) (lf 141304291786976)) (node (lf 5704425477) (lf 35738221977645) (lf 6510338135) (lf 3285391)) (node (lf 6375858199) (lf 1153027620096835744) (lf 131407143526599) (lf 1925283)) (node (lf 10994736881380318609442) (lf 5436448837) (lf 508967238281003088) (lf 15436636262))) (node (node (lf 756683911430455428) (lf 12550824083) (lf 990909030104334484) (lf 3293453)) (node (lf 188435) (lf 106115557073053) (lf 140202833862863) (lf 123154966773776)) (node (lf 1368227) (lf 14295867589) (lf 1941739) (lf 1925288)) (node (lf 7315234853) (lf 7449747535) (lf 1007667) (lf 139652204838996)))) (node (node (node (node (lf 1597575) (lf 15772467302) (lf 1597575) (lf 1597575)) (lf 7449600047) (lf 53331750395921) (lf 1040507)) (node (lf 360314359609671688) (lf 34088551759894) (lf 549490837693284378) (lf 3211569)) (node (lf 1476558856) (lf 8523341871) (lf 1859683) (lf 15771861020)) (node (lf 1368103) (lf 14430036103) (lf 1957999) (lf 117659958689846))) (node (node (lf 13221601413) (lf 11216124835161333678124) (lf 16174948497) (lf 69827176546366)) (node (lf 14161240211) (lf 12685107355) (lf 121510330736797) (lf 3195211)) (node (lf 32987295203348) (lf 4362567728) (lf 1099004218327990436) (lf 14228414548)) (node (lf 97318121824421) (lf 12175328519692063703106) (lf 132507191861423) (lf 15772155968))) (node (node (lf 13355901063) (lf 1466419) (lf 1744981) (lf 3162371)) (node (lf 46732801122309) (lf 4362575917) (lf 69825364451415) (lf 3187075)) (node (lf 106113677893777) (lf 680003) (lf 127008761233574) (lf 17046986878)) (node (lf 1925293) (lf 14027432133) (lf 132507192107217) (lf 1925315))) (node (node (lf 112710479126669) (lf 32988906012708) (lf 1098999269653250196) (lf 3277083)) (node (lf 450583) (lf 1564735) (lf 1144037465621479630) (lf 131951059927056)) (node (lf 55528894341157) (lf 14295801989) (lf 1941613) (lf 105565196386356)) (node (lf 11879686285) (lf 7449862223) (lf 67076786634802) (lf 14362173526))))) (node (node (node (node (node (lf 548869) (lf 126458870415456) (lf 548869) (lf 548869)) (lf 15906349229) (lf 16040730831) (lf 2056419)) (node (lf 1171471) (lf 846776247694688404) (lf 51682885648406) (lf 3326245)) (node (lf 47832446984211) (lf 4362592311) (lf 6510329936) (lf 98966515908636)) (node (lf 95119098552453) (lf 125908377182341) (lf 7584194605) (lf 123157382692916))) (node (node (node (lf 1409359877) (lf 17046683755) (lf 1409359877) (lf 1409359877)) (lf 12819226791) (lf 16174948559) (lf 17114816731)) (node (lf 1543675923) (lf 100617260679318) (lf 16846151899) (lf 3350935)) (node (lf 1269787) (lf 140200686117039) (lf 55531981545509) (lf 12080021539)) (node (lf 100617059377319) (lf 14027382981) (lf 69826572574767) (lf 15772074038))) (node (node (lf 1105927) (lf 132504104607919) (lf 6107603027) (lf 1153061709118423230)) (node (lf 5704425491) (lf 1548349) (lf 1008927826794610844) (lf 3293521)) (node (lf 121506840682637) (lf 106115557105825) (lf 61029808365607) (lf 15301640227)) (node (lf 96768366002340) (lf 1695939) (lf 8855513644349823500462) (lf 14362001475))) (node (node (lf 1140924421) (lf 3691405331) (lf 121510330785989) (lf 3260675)) (node (lf 99516339626117) (lf 4094009373) (lf 8523604055) (lf 98965710602256)) (node (lf 123156108116112) (lf 1859779) (lf 7584161895) (lf 1597608)) (node (lf 1925307) (lf 13758931085) (lf 1153054011731837104) (lf 117661971955796)))) (node (node (node (node (lf 9518817198302440767492) (lf 139653010145376) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719399) (lf 14966972559) (lf 1859763)) (node (lf 113261375783055) (lf 9002857884217955877012) (lf 122060220809414) (lf 3309863)) (node (lf 118209782145171) (lf 8523358271) (lf 123709890896033) (lf 13087506460)) (node (lf 125905424130181) (lf 56630687883271) (lf 132507057823949) (lf 15772057652))) (node (node (lf 4630683653) (lf 16040452239) (lf 15101206733) (lf 8255283261)) (node (lf 10403094675) (lf 4228358203) (lf 9224371956933029675162) (lf 3342661)) (node (lf 120407060603027) (lf 1144019871287689390) (lf 486445941139456036) (lf 12885426211)) (node (lf 127005875314855) (lf 13960265924) (lf 110621361578709332567638062) (lf 13087801408))) (node (node (lf 2617434119) (lf 132504104607917) (lf 14430150867) (lf 141304358904001)) (node (lf 3557007381) (lf 33539064504349) (lf 6510338139) (lf 3309933)) (node (lf 8117414155484147122316) (lf 1153027620231151776) (lf 495453140528414758) (lf 876579)) (node (lf 96768365985928) (lf 1925339) (lf 62129856946257) (lf 15301640259))) (node (node (lf 9731907717) (lf 12148170899) (lf 121510330671253) (lf 3178761)) (node (lf 810733704834072708) (lf 103916399665309) (lf 140202833862875) (lf 13087408144)) (node (lf 417827) (lf 11953868503918561476612) (lf 909419) (lf 15302197348)) (node (lf 4094042157) (lf 1695823) (lf 1153054011597390000) (lf 14227955796)))) (node (node (node (node (lf 1597573) (lf 131956697071716) (lf 1597573) (lf 1597573)) (lf 4228243495) (lf 53331750412305) (lf 16443547829)) (node (lf 44531361898505) (lf 34088551858214) (lf 999917328870719638) (lf 3309867)) (node (lf 117659959222418) (lf 4228309039) (lf 1153045214564941984) (lf 125354795368476)) (node (lf 6641602578041397330052) (lf 15503843527) (lf 1080994218402152620) (lf 12214362166))) (node (node (lf 13221568645) (lf 35737416605713) (lf 123709085556881) (lf 884796)) (node (lf 12013723795) (lf 8254906427) (lf 123709890928845) (lf 3293511)) (node (lf 981886983818403986) (lf 4362584124) (lf 1099008066820260036) (lf 1335363)) (node (lf 6715398561535624495238) (lf 13960265864) (lf 132507192058031) (lf 125357211287616))) (node (node (lf 11208302727) (lf 8855301943827497320616) (lf 14430134419) (lf 141304291786944)) (node (lf 5704687637) (lf 35738221977629) (lf 69825498701903) (lf 3309935)) (node (lf 34086605471758) (lf 1597507) (lf 131407143297191) (lf 16107044899)) (node (lf 1433773) (lf 7315529805) (lf 508967238281003056) (lf 876611))) (node (node (lf 42333143965709) (lf 6863008549520194945170) (lf 1098999269653364884) (lf 3211535)) (node (lf 3691175955) (lf 103915996946589) (lf 140202699612375) (lf 125353990062096)) (node (lf 1466531) (lf 15369609413) (lf 1958123) (lf 16107503728)) (node (lf 7315365933) (lf 6375989319) (lf 811091) (lf 123159664394326)))) (node (node (node (node (lf 1335443) (lf 131956831289446) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 62127843418129) (lf 1007707)) (node (lf 7674566190327676371080) (lf 105015642841239) (lf 14967087323) (lf 3309873)) (node (lf 180244) (lf 106115691405495) (lf 6913040483) (lf 131951865233436)) (node (lf 56628540203047) (lf 15503777927) (lf 69826572574823) (lf 123157516910646))) (node (node (lf 11074183301) (lf 11216124826914795126800) (lf 132506252353681) (lf 69827176415294)) (node (lf 7748434236364146507923) (lf 16845873339) (lf 1008927827197329612) (lf 3244363)) (node (lf 88521223397525) (lf 106115691421873) (lf 9003074083391570215076) (lf 14362001443)) (node (lf 92919941079177) (lf 1695949) (lf 140203773452495) (lf 131954281152576))) (node (node (lf 13356032135) (lf 3691421747) (lf 5704925252) (lf 3187075)) (node (lf 83418980840616371454885892) (lf 4362575901) (lf 6376087639) (lf 3219847)) (node (lf 123705863938193) (lf 811075) (lf 130857387475110) (lf 12080971828)) (node (lf 1433763) (lf 14832771277) (lf 132507191877809) (lf 16107044931))) (node (node (lf 112710479093893) (lf 32988906012692) (lf 1761367) (lf 3178789)) (node (lf 712727) (lf 35738356244535) (lf 1144036915530088654) (lf 139647641436176)) (node (lf 55528894275589) (lf 15369543813) (lf 7584194661) (lf 12080144436)) (node (lf 15906250925) (lf 7449731087) (lf 2056437) (lf 15772336214))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1212416c307066d 0x1ea2417c38d09a2 0xa42418c7a30ace 0xbdc143c2870c0a) (w 0xa920c8c0e70322 0x62c143429184d6 0x187431f483381ce 0x121a41bc31b106b)) (q (w 0x80c0a54839888a 0x17cc22f483b8402 0xc9c0f4483d8c62 0x17cc31f483f8642) (w 0x210e328851a9083 0xe22041c3e70105 0x122a422c6170c32 0x35c13f484789aa))) (q (q (w 0x123a425c25f1093 0x136c41b484d89f2 0xf9c1f1814e909f 0x14ec300854087cf) (w 0x197c33f81828a77 0x156a2a0c00f0cba 0x41408f48518c1e 0x2156304864290a7)) (q (w 0x121a42bc5f50531 0x180c23a48598bf6 0x97c14c447588fa 0x118242dc10b08fb) (w 0x187431a485d888a 0x2186085848890bf 0x218e27883950929 0x3b4432c37d08f1)))) (q (q (q (w 0x21a6067827e90cf 0x1532423c0ff108d 0x1b7c35e486b8a3e 0x21be21c851290db) (w 0x1572438c5670bb1 0xe6c2ae4873835e 0x21de1cd849290eb 0x18ea43cc61d0c75)) (q (w 0x21f6242887b8be6 0x18f243fc37508e5 0x20540f448818c3a 0x220e0b98185031a) (w 0x18fa442c39d0929 0x222630e88878612 0x2012445c4f31109 0x6140f4488d8aca))) (q (q (w 0x224612481e8911f 0x11d2449c25f0501 0x94c1aa489586ea 0x226621c851a912f) (w 0x1b0244dc2fd0675 0x7541de86970d92 0x15dc2dd81e8913b 0x22860d682a6913f)) (q (w 0x394451c26f0515 0xfec1ff887c914b 0x21f6129834c87ff 0xa92453c39d0045) (w 0x19b434c48a985fa 0xc94152469983aa 0x22b62cf86409157 0xeda457c26b0515))))) (q (q (q (q (w 0x7a2458c3b507ba 0x38c23a48b383f2 0x8a45ac375097a 0x6bc2af48b784e6) (w 0x22ee0d382a89173 0x229a45ec32903d1 0x5d40e548a786c6 0x13b444248bf82e6)) (q (w 0x230630882a6910b 0x752461c5fb08c5 0x6c40e646978d2e 0x231e20585ca918b) (w 0xa2a464c6530bd9 0x22dc15348cb81d6 0x12ba45bc1af073e 0x73a466c459025e))) (q (q (w 0xd4a467c249030a 0xa9c39648d184a6 0x732469c17502ee 0x15fc31b48d584a6) (w 0x2366251861291af 0xee246dc4bd1129 0x14f246ec41300c6 0x18ac30948df86f6)) (q (w 0xef443686d28c57 0xcea436c5ad0da7 0x1b6c33148e1861e 0x2396007869511c7) (w 0x14dc29e82050b31 0x7fc10281ce91cf 0x238c35f48e98b32 0xa32471c3bd001e)))) (q (q (q (w 0x97c13e488f911e 0x23b636d86be91d7 0x73a477c5f10a5d 0xc2419d48f180da) (w 0x23d612f829691e7 0x14b2335c66d0cd5 0x184a336c45f0bee 0x38445148f784e2)) (q (w 0x23e613881e89147 0xd3a47dc61d0c61 0x15fc3d448fd863e 0x164c1e848ff8f42) (w 0xd8c2f685e70806 0x17b40ff85e49203 0x24162f2859b1207 0x141a483c62903d1))) (q (q (w 0x34438349098842 0x24362be86309217 0x198c007490f8a72 0x87c1a646638cca) (w 0x17ec2304665844e 0x166a489c2811223 0x24562f385ed07c2 0x18aa48bc2c70c69)) (q (w 0xb6431a491988aa 0x24761ec86309237 0xa2248fc0c108c9 0x6ac0f4492184d6) (w 0x249617e863c9247 0x752493c0d71125 0x64c49048e591ca 0x35c2fa827e9253)))))) (q (q (q (q (q (w 0x75248dc91b05b2 0xbf432546958d2a 0x11842f986309257 0x24be2f8852c925b) (w 0x7a235fc6bf0779 0xbbc0f4493185d6 0xafc447493385ee 0x18d2447c57b0c16)) (q (w 0x24de22f89358be6 0xa0249cc0fd023d 0x804145493b9186 0x24fe06b8280927b) (w 0x221a485c0d71215 0x3f414e48878bea 0x197c32e800e9283 0x197e060828a8cbb))) (q (q (w 0x184a4a0c31b1281 0xb1c1a549438172 0x251e1928644928b 0x24fa483c57b120d) (w 0xa6a4a4c16b02de 0x6bc3b1494b81fa 0x253e13882c4929b 0xa724a8c0c1023d)) (q (w 0x97c14d4953860e 0x255e26a880292ab 0x12244acc5fb0535 0x25761c3853c92b7) (w 0x4924afc57f0c61 0x186c495496181a6 0x259626a850692c7 0x9fc4b3c5f50c69)))) (q (q (q (w 0x25ae1c3847492d3 0x25b63b584d30ef1 0x25be22982730c25 0x12424a6c94d0f29) (w 0xb8c3194971889e 0xbc449849738b0e 0x25d610082f89263 0x116a4bbc4db0a09)) (q (w 0xf9429c445b8172 0xda423a49798a7a 0x25f616c833c92f7 0xcf24bfc44f08f1) (w 0xc3c31f498185be 0xb9431a498389ce 0x17b41f085e6930b 0x1f7422d8612930f))) (q (q (w 0x116e2bd83cf0af2 0x262600f801b0229 0x262e24485f70a99 0xd4c1a782451261) (w 0x263e0688708931b 0x20fa4c8c0d110b9 0x264e1a78355049a 0x4524cac59f0c75)) (q (w 0x7a24cbc0130022 0x7ec12c49998b82 0x266e1a9834f044a 0x123a4cec4f1091d) (w 0x124a4cfc45509da 0x268e08789a188ae 0xc944d2c4f30c8d 0xbb417a81e8934f))))) (q (q (q (q (w 0x26ae1b4853e9353 0xd524d6c51f0a9d 0x17c15349af82c2 0x5ec14349b180ba) (w 0x26d626285129367 0x22724dbc40b0b91 0x15424dcc5a90b56 0x14842ad49bb8bee)) (q (w 0xa9411381b8937b 0x26b24dfc6111182 0x139c41b49c18b3e 0x271612383529387) (w 0xd4c1aa83231351 0x7a44d488fc938f 0x23f64e3824f048e 0x146a4e4c5f10a99))) (q (q (w 0x12cc28b49cb885e 0x15fc31949cd89da 0x27461c58560939f 0x25d24e9c2fd1069) (w 0x25d6146828b0572 0x7a24eac21f06a5 0xd5418f8323049e 0x6cc15149d7869e)) (q (w 0x26ee4dd848893b3 0xec24edc31f03d1 0xc9415149dd86d2 0xcc01a828693bf) (w 0x269e32889a693c3 0x6da4f1c075076d 0x279611382a100b6 0xa1a4f3c4e71069)))) (q (q (q (w 0x88445949e98182 0x27ae02c855c9167 0xa224f6c3310695 0x14e44f7c6010c1e) (w 0x1804307828c93e3 0x27d621c85ec93e7 0x1252335c66b001d 0x91c49849f789e6)) (q (w 0xc8c4ea82a293f3 0x27ee2ff894693ab 0xd541a983231261 0x27fe15c832e93fb) (w 0xa3245ec32b1179 0xa8a500c617032a 0x89c1534a038452 0x27fc502c26b0522))) (q (q (w 0xe7c1db49ff8522 0x24f649e828c940f 0xaa2504c4f30921 0x175a505c19d05fa) (w 0xb1c4d94a0d8b3e 0x283e10f82a89367 0x1542508c8bd0521 0x18744c14a138a3e)) (q (w 0x9ac4ff828a9307 0x2856192829093ff 0x66250bc9070c89 0x2866146847906f6) (w 0x45a50dc439076d 0xbea08bc1190032 0x191208cc1d703c2 0x14842ac4a1d8c16))))))) (q (q (q (q (q (q (w 0xc8c5078352943f 0x28861cf8a1a941f 0x1c22511c38b0761 0x16ec4834a2585be) (w 0x191a513c6490c8e 0x17d430d829905fa 0xef447686aa9453 0x15fc2c286ab86e2)) (q (w 0x27f44fc89d691db 0xbc4127835493af 0xf601e808293f3 0x9da041c17513c9) (w 0x15ec316427782ee 0x172e2bb85ca8c5b 0xe922e2c5770b89 0x15dc2e343a586c6))) (q (q (w 0x148e1b385228b8f 0x21121c4c3610711 0x5d40db484586c2 0x6ee0ba81ba836f) (w 0x17220dcc1750371 0x15d42cc45c98aee 0x165e2ba85968b33 0x6622cdc5750b35)) (q (w 0x5cc0cb419982e6 0x66e0b9819a832f 0x22ca463c577118d 0x15dc4db48b382e6) (w 0x16362b6858c936f 0x6920d1c16d0345 0x5bc13441a582da 0xdce1ac837284d3)))) (q (q (q (w 0xe421b8c35906e1 0xd6c1c9439186b6 0x6060b581808727 0xdba2d7c56f0b5d) (w 0x15bc2d8436f86b2 0x16b62b785ac8b63 0x23120c1c16b0305 0x185446f48c580d6)) (q (w 0x257630a895c91bf 0x223a480c1dd1201 0x15d4474488f8bfe 0x27062b189c091d3) (w 0xffa45bc363116d 0x15b447643ff89c6 0x26e62b789b891db 0x3a2a0c16b0a81))) (q (q (w 0x198400746698cd2 0x3e333800e8cc3 0x752333c69103a9 0x1a8413441d58d26) (w 0x1a4635d83bc84d3 0xef2349c6bd0779 0x1b0c1de46a18d82 0x1a2636e8688877b)) (q (w 0x199a358c6dd0d61 0x1b7434846678dba 0x1a0636f86808d23 0x752330c6df0cc1) (w 0x1b7c34941d58dbe 0x19ce36d86728d27 0x1a0a33cc6db0cf1 0x1b6c34646838db6))))) (q (q (q (q (w 0x1ad636d86b48d1b 0x3a134c6db04d1 0x1b2433a400f8daa 0x1ab636486ac8ceb) (w 0x1b1a35bc6c90d6d 0x1b2433446bb8d92 0x1a8636486a08cd3 0x8a343c6a70d0d)) (q (w 0xf1c01146a78fba 0xd961b28022878f 0x8a1b0c3610045 0x1f6c01146bd8e6a) (w 0xd5e1ab80228d83 0x8a1b1c3630045 0xf04011436786ce 0xf361e680228783))) (q (q (w 0x8a361c7670045 0x1f1401146c78fa2 0x1b563d780228d93 0x8a36dc7e50045) (w 0x1f2401146dd8fc2 0x1cd63cc80228dbf 0x8a3b3c7d50045 0x1e0401147998f9a)) (q (w 0x1bbe37780228f03 0xf42011c70f0045 0x1ce41e840218042 0x5e00b83d08e1f) (w 0x1c3a00ec01d07a1 0x1d5435343d18eaa 0x148e0bc85228d4f 0x1b0235ec1690d79)))) (q (q (q (w 0x1cdc1ab46c18ea6 0xd9e0bc836686af 0x1b1a361c7250d85 0x1cf436446c78e92) (w 0x1b5639886d48d93 0x1b7236dc75d0db5 0x1d0436f46dd8eb2 0x1c3e39687348dbf)) (q (w 0x1e6239ac74d0ecd 0x1ca43c047398e8a 0x1b8e37186ee8ecf 0x23b2011c7030045) (w 0x17e414046ef86b2 0x98c13088e48f03 0x10e41bd83b88f33 0x10e41bf83b88f5f))) (q (q (w 0x1f2608582988f8b 0x13d400e47cd860e 0x7e40cd47d189de 0x1f560d888c50396) (w 0x18a449e82f90515 0x97c13f47db8c16 0x1f8645e82a48fbb 0xb5c3f2c30f066d)) (q (w 0x7c41ec889c918b 0x23b629785310ada 0x1e2a4f2c5b30bcd 0x1eaa4fec7910b3e) (w 0x1f32515c30f060e 0x8ec19d4a2d84be 0x28c60c5828c945f 0x28ce3c885690f11)))))) (q (q (q (q (q (w 0x28d640c85691055 0x28de3d085690f51 0x207a3edc5ff0fb5 0x1c1a51cc5650ad2) (w 0xd9251dc2d905be 0x144a51ec8c1035a 0x20b251fc4f50856 0x6bc2ad4a4185be)) (q (w 0x91412689da9487 0xa224edc355069e 0x1aa41b74a45807e 0x14bc2f88630948f) (w 0x112422388e29493 0x292e068846491c7 0x17dc143817b0a61 0x2936232845f0182))) (q (q (w 0x9fa527c4c9092d 0x3dc3314a519186 0x105420d83bc94a7 0x295e07086c894ab) (w 0x239252cc4cf0a09 0x15bc2eb48e584ca 0x34408f4a5b8ada 0x119252fc0fd14bb)) (q (w 0x99c14c4a6187b2 0x1412532c0f714c7 0x3d408f44cd899a 0x17ec14c4a67818e) (w 0x19ee007867a94d3 0x29ae07280ed06ad 0x2132536c0eb08ed 0x3b423b4a6f872a)))) (q (q (q (w 0x29ce061866894e3 0x1b5253ac59f0a99 0x29de00b801d0042 0x1b6a53cc5f5052d) (w 0x29ee4148017003a 0x29f603d806f0145 0x18fa53fc41b0a11 0x14bc40c4a81862a)) (q (w 0x5c429787469507 0x4045294a8582d6 0x2a1e1cd871894a7 0xa62544c1110db5) (w 0x15fc2964a8b81fa 0xd641af87cf151b 0x1a8e35182e8951f 0x1952548c2b30cce))) (q (q (w 0x2a4e1aa834b064a 0x1a8a54ac57f1491 0xc943254a978d22 0x18c42b98a909533) (w 0x15cc3184a918c6e 0x2a7613285fc9537 0xb4c54fc6210c69 0x219e30c88669543)) (q (w 0x2a8e10882150c79 0x2a961ae835908bd 0x2a8a553c0d10e15 0x29e6108820f14f2) (w 0x1b1621186910d89 0x123a554c8230fbe 0x19ac3574aab8736 0x2ab61ac802f06de))))) (q (q (q (q (w 0xad615a82690d29 0xc941a682f1144d 0x17e42a84aaf8c9e 0x844107829c9563) (w 0x2a6e2b68a9a9567 0x19b255ac1ef0c6d 0x2a7a55bc58906d6 0x19ec06f4ab9859a)) (q (w 0x14602885508cf7 0x2aee10a820f1359 0x238a55ec51f0a5d 0x2a94230846506d6) (w 0xfdc1fe854c957f 0x14602780509583 0x17b2561c0fd0245 0x147c2964ac58b66))) (q (q (w 0x2b26192834c958f 0x2b2e2b9856f0c75 0x16cc566c39b0ab1 0x2b4628f8050959f) (w 0xeca569c44f08f5 0x7bc3194ad5887a 0xc0c19b4ad78b16 0x18642278a6c95b3)) (q (w 0x2b6e497863294db 0x55a56ec04306c1 0x2b5a109c2110426 0x1b1a56bc58b11de) (w 0x2b7e00b8021003a 0x196a55ac1f11569 0x2b86323864b0b66 0x20d2571c44f10ed)))) (q (q (q (w 0x16cc2af4ae589b6 0x2ba6264883495cf 0x125256ec17315b9 0x29da575c0f30992) (w 0xf5c3364a778f7a 0xc2c19d4aed87aa 0x11e41f184c295df 0x24962ce892495e3)) (q (w 0x20f2579c02106c5 0x163257ac3d507ae 0x16b257bc6a10d9e 0x104c1db45ad8db2) (w 0x2bee2d9855a95f3 0xcea56cc2cd15b1 0x6cc2ad4afd861a 0x93c5134aff8b6e))) (q (q (w 0x2abe3278325155e 0x8400b801d0dbd 0x18342ac4b018ffe 0x2c0e1cd85b3092e) (w 0x192a582c2c710bd 0x15640418b078c0e 0xe6c2d98ae71606 0x39449e8a189607)) (q (w 0x2866433861904de 0x2c261ce81110925 0x117a585c3750761 0x19dc0454b0d888e) (w 0x19de44382988117 0x221e327883f144d 0x93c123883f142d 0x3ac4574a178c9e)))))))) (q (q (q (q (q (q (q (w 0x2c4630c82f3161f 0x261a589c5890c61 0x193c2d98a170b66 0x2c5e2278aaa962b) (w 0xd3258cc6b90721 0xe6c1db4b1b85fa 0x2c7e2948630963b 0x2b72590c3f30a09)) (q (w 0x8453d4b23803a 0x15fc2ed4a7b9052 0x2c9e20e8508964b 0x2ca6127824703d1) (w 0x2cae2bd86431051 0x2cb60bb81730511 0xa32595c5771655 0x15fc3364b2f8c16))) (q (q (w 0x3ac07680228cdb 0x1c0c1798b2c9663 0xe541ce8af29667 0x8400e86dc95e7) (w 0x29542844b35904a 0x2ce60728362966f 0xee259dc44f10cd 0x187c3184b3d86f2)) (q (w 0x2d0616e833c967f 0x2d0e079839b0929 0x19da598c0e51661 0x8a40db46778612) (w 0x148a0dbc55d0ab2 0xdc1d745238af2 0xe241d74b45876e 0x2d260728478968f)))) (q (q (q (w 0x171a522ca450515 0x1541d84b4b845a 0xe740888494969b 0x2d4622b8364969f) (w 0x24125a9c3890761 0x24cc1454b558b72 0x1a1c0c04b5781d6 0x2d6e163828696b3)) (q (w 0x1182577c23315dd 0x104c2844b5d81a2 0x2d8655d833a96bf 0xa625b1caa50f85) (w 0x141a5b2c0fd060e 0x14c1c84ac19582 0xdc435686ce96cf 0xdac41e4b698b1a))) (q (q (w 0x2c842844b6b8b12 0xc140cf829696db 0x2dc60d0829a96df 0x1a5c34a866914a6) (w 0xfd41f8854c96e7 0x732560cac116eb 0xcac1514b778462 0x8dc19e4b79834e)) (q (w 0x2df626c850696f7 0x18da5bfc1a70545 0x13dc2474b818afa 0x2e160fa81809707) (w 0x254a5c3c18b039d 0x354232495381fa 0xb643194b8986da 0x2e3605a81389717))))) (q (q (q (q (w 0x130626383c30981 0x21e2263c4250a31 0x10241d24b8f8b3e 0x2e462bf8ada8813) (w 0x27aa5c9c5b3142d 0x163c2f749eb80ae 0x2e5e16c8b90972b 0x2e663b785690eed)) (q (w 0x17c11485570371 0x2e7621085da9737 0x2e7e4fc883f069d 0x142452c868714a9) (w 0x20e2343c36d0302 0x42c41c4ba189aa 0x2e9620983b29747 0xdc632e86a906e1))) (q (q (w 0x666146893d0331 0x2e9e3b885670eed 0x14e25d4c2f50695 0x280a5d5c5910326) (w 0x113c2494a03845a 0x2ebe07086c2975b 0x2ec607680e50d85 0x17aa5d9c40d0b8d)) (q (w 0x6e25dac57d0826 0x169431d4bb780b6 0xffe1ff84009773 0x241a200c44f08e5) (w 0x22f432486471406 0x2ef61bd84729777 0xaa45dfc21f0371 0x2f0e21c85ee9783)))) (q (q (q (w 0x14ba5e2c0e71401 0x2eba5e3c51f0ac6 0x132c2824baf81ce 0xb7455a833c9793) (w 0x29940cf88e49797 0x218a472c29d0532 0x12dc00e8425169a 0x2f361ce84b108de)) (q (w 0xa5a5e7c4390a31 0x21825e8c16d02de 0x2a3a5e9c35d06b6 0x118a5eac7cf0ad2) (w 0x2f5e1ac835d01ae 0xd541a782c11165 0x2f6630e87e29167 0x184a5edc5170ca2))) (q (q (w 0x10423b4bdd8a42 0x2d40894bdf88e6 0x2f8e06b893897c3 0xa1c145826f15b9) (w 0x2f9e067811e97cb 0xcea5f4c4630f85 0x193c5ec4beb860e 0xd745ea87df0bfa)) (q (w 0x15942a64bd986be 0x190c2ce85b30fa6 0x1f7c2fe861d0fc6 0xd7c1ae835b17aa) (w 0x13542824bed8f9e 0xd745ed85fc97df 0x12a428b4bdb86be 0x2f4c3e34bf1894a)))))) (q (q (q (q (q (w 0x29ac30c847697e7 0x12942558aa50f86 0x2bc02080ee97eb 0x1294255847708e6) (w 0x2fe607e8be697ef 0xdf423a4bfb8e1a 0x44c2484bfd81d2 0x2ffe25484ab025e)) (q (w 0x300630a8bd917d9 0x28a25fbcbff17ed 0x30045fb4bff81fa 0x2f5c5e987c30f8e) (w 0x12a4256827904be 0x2ffc3f144ad8f2e 0x24f44434bf78c3a 0x1f6439b884f0fc6))) (q (q (w 0x12b45fa877e97ff 0xd642b4852c895b 0x17f25fac57f06be 0x2540454c018c3a) (w 0x48c0ab82dd03aa 0xcec19b8ab91566 0x2c3eb87330776 0x1e5c045c0fd060e)) (q (w 0x12b43d68095824e 0x12b616f885e8777 0x300e3d681270115 0x30162df83970ab1) (w 0x190a603c18d050d 0x2f4c3cb4c098b66 0xd741598a9c9817 0x13cc3f14c0d86be)))) (q (q (q (w 0x29043864c0f8c3a 0x13c421285149823 0xd741ad84889827 0x305e27a8648982b) (w 0x5c1ab4c198b72 0x30762158c1b8042 0x11e260fc18b0ec9 0xbcc09b4c2186f6)) (q (w 0x8140cb4137857a 0x307621a8c1c9847 0x4d2459c8b3050d 0x1f6445982bd05e6) (w 0x301e60387649167 0x1d9260fcc1f06ad 0x2fd43ef4c25831a 0x4d2614c653184f))) (q (q (w 0x22cc1458161057a 0x2f645fb42bd9852 0x141426486350bea 0xa2c16382bd0f96) (w 0x18645b142bd8f9e 0x309460f80bb057a 0xa1a15ec7970776 0x94c0e348b3826e)) (q (w 0x1f7c3b2819d17b3 0xd6c2b28a8f1426 0x21dc3e94c1f8f9e 0x2f405a8bf3183e) (w 0x4dc60340bd9166 0x1e5c1dd82bd017a 0x4dc05d828c826f 0xeec15e80bd0c2e))))) (q (q (q (q (w 0x29ac5f440bb8f2e 0xd641ae80bb0182 0x1f4c5f088768177 0x1f7205ec44f0aca) (w 0x14143e5413785ca 0x193c5fb84c909e6 0x2a3c30e87df0fc6 0xd7c2fe8bd30f8e)) (q (w 0x1f1c3e180bd06ba 0x1e5c12f8bd317ae 0x2f63e780bb0efe 0xa6215ecb45168d) (w 0x60a1ddc0fd05fa 0x3a41ab48b38d06 0x57405040af815e 0x104c3b286ed04a6))) (q (q (w 0x141c043809700c6 0x132407e81590246 0x18743f1864f17ee 0x18542278c20810f) (w 0x2f4c3e380af012f 0x33c172827e815f 0x1f0c057870d02b3 0x1dfc12f80bd17ae)) (q (w 0x1e5c60187970176 0x2ee29088de815f 0xa2a05ec37b0a75 0x10b428c4b4794d6) (w 0x2fa612f8a8a97c3 0x300e23b83e308f1 0x1f8a578caf108ed 0xb6419b4c07909e)))) (q (q (q (w 0x1532614c307184b 0x1f6460e4c2b8b3a 0x222644487e2983b 0x1242616c31b17d1) (w 0x191a617c48f00ba 0x14da5a5c6431696 0x18546104c3186f6 0x29bc26d87e29843)) (q (w 0x11dc2528505003a 0x30ce22787d91806 0x30cc30c8c290efd 0x302c3e380af16c6) (w 0x30d63cb811f0182 0x4ca61bc31b0fc5 0x11cc61084a9028a 0x113c30a837b185e))) (q (q (w 0x645ea8aa50f86 0x1f7c3278c36828b 0x56a0a2c7ad028a 0x1f0c2278c2f0992) (w 0x49c61a8145154a 0x1e5c60587c7015e 0x4ca0a2c79701fa 0x97c2fe415b8952)) (q (w 0xee2605c35f06ba 0x129423b4c35884e 0x30cc3e344ab8956 0x3f408f8bd30182) (w 0x12a404381329867 0x2fd45f68c0b0fbe 0x18543bf87cf04be 0x30cc09385ff0c32))))))) (q (q (q (q (q (q (w 0x1eb2043cb630032 0x51405780870116 0x30ba043c797024e 0x10bc3e8408b8c12) (w 0x51632888430a2e 0x30ba5f6c0f314b9 0x1f0c08b844f02b6 0x1c34057801917da)) (q (w 0x4cc4428bf282b7 0x21c3e5801902b6 0x20da099c797015e 0x12543f1815b8992) (w 0x2f4c3e3839d1116 0x222e2178514910b 0x5143bf8c2d0fc5 0x5843ec84b914da))) (q (q (w 0x2fb62798bce828b 0x22020a2c14516c5 0x30ce18d8bf58b3e 0x4cc4428145022d) (w 0x21c3e580950f5a 0x2d8a043c0af0f2e 0xb1c19b40958972 0xf4183814f015f)) (q (w 0x1c340b0815f0f5a 0x3f408f80c101a2 0x1f0a01ec797010e 0x164429e803d11be) (w 0x185c3b2818d0a72 0x193444487ac807b 0x145428d84c90ca6 0x4ce00e8c1c822f)))) (q (q (q (w 0x11d20a2c439022d 0xf40a2488586f6 0x2ef43e1403d8f2e 0x185c01e860d154a) (w 0x5162798512807b 0x90c33382ad03d1 0x6042f4867f0496 0x15f40fa859d0436)) (q (w 0x14c4296854d0aa2 0x2c743e985650eca 0x1cdc1ad8bd30f8e 0x1c3eb87330fb2) (w 0x10e413c835f06b2 0x1f5e2298476855b 0xd5c5b1861914d6 0xab401b806b1113))) (q (q (w 0x1d943cb803d0f9e 0x1ac0388888807b 0x10e401e87650772 0xab604a8c10807b) (w 0x1eb460f8b170fa5 0x2f4c0bd87c7055a 0xd7c1ac8b630a62 0x1f0a444c5250a16)) (q (w 0x2f4c3e38aa5162e 0x15943e987970a16 0x22263cb803d1112 0x1f0c09180630f5d) (w 0x22243e780fd154a 0x7460d48898f2e 0x17b41f4840d1823 0x306e24f87d90bde))))) (q (q (q (q (w 0x90c0e3822706a5 0x1d940c688971262 0x22243ec87370ca6 0x3076163833c844f) (w 0x90c0f4826d0512 0x1f6439b82310496 0x146260fc18d0c2e 0x1f640994c1b9836)) (q (w 0x12c45b141338856 0x30de1ef813296c7 0x30dc4448c1f1835 0xf411387ad16c6) (w 0x25416f870c96c7 0x19343f1861d0c6a 0x2545b18764812b 0x25601e82270f5a))) (q (q (w 0xd4c498822d1229 0x1cdc129889713f2 0x1eb432987650fb2 0x1e5c4448095055a) (w 0x1f64608403d807a 0x8261048598812b 0x11ca113c4531841 0x1f1a156c44f179a)) (q (w 0xd6c53582ad10c2 0x239a156c35d0fb2 0x11d461084b70c1a 0x2a943e1837b055a) (w 0xf43cb87d90c2e 0xab461387ce855b 0x12ec08b403d807a 0x2f5c3bf42ad886a)))) (q (q (q (w 0xcd2444c03d0f86 0x303c3e34a6b8612 0x2f6c2648c0b090a 0x12e412f835d06b6) (w 0x2d8c61487ac96c7 0xf43bf87971112 0x2f3611d8bea96c7 0x57c0b086ed0f5a)) (q (w 0x1eb2376c79716c6 0x1f1a5b1c16116ca 0x12bc26484ed090a 0xd741ad8c0b0c36) (w 0x45c0998451010e 0x97c5b182ad0972 0x1f7c3cb803d0efe 0x12ba08bc8890dda))) (q (q (w 0x1922099c4ef0c4e 0x4ca156c405080e 0x45c5fd46ed88a2 0xf63cb803d0efe) (w 0x45e1af835d1801 0xa62444c39b0abd 0x30ba5b1c25f0612 0x13242824bdb88aa)) (q (w 0x300616c827c97f7 0x141a607c4270bd9 0x132430d8633176a 0xc9c2dd88870c8a) (w 0x1f6439b81d7048e 0x97c4344bb58fc6 0x24c44d4877f0e1a 0x1f6439b82c7176a)))))) (q (q (q (q (q (w 0x1e5c01e87cb0f5a 0x14142648bf690d3 0x1e5c01e87cb0c6a 0x20fc30282c4976b) (w 0x204569890703d2 0x12f4060814f07ce 0x13e407e8095023e 0x21c3ec873709ee)) (q (w 0x1a92043c7e30f2e 0x302c06f82e90cf2 0x7ac07e811f1452 0x1cdc3868087110e) (w 0x1f0c00680070fb2 0x1f1c3f187ad154a 0x2ed4606886917a6 0x9745ff40078f2e))) (q (q (w 0xd7407e8a290bfa 0x2a943e1861906be 0xf43e585050992 0xb943bf87ad0f2e) (w 0x1e3f18007176a 0x1c043c0c11271 0x2fec44340078f2e 0x1cdc3f1800703ae)) (q (w 0xf43e587ad0fb2 0x1e5c01e87cb109e 0x1c3278c06800f 0xf43e587970f5a) (w 0x9740578b46800f 0x1c3cb830716ca 0x25655287c30c32 0x1ac057cb5f076d)))) (q (q (q (w 0x25401e87cb073a 0x2563cb8bf30eca 0x1dfc12f8b65000d 0x1422003c797012a) (w 0x30404ac12511ba 0x37e1bd844f1842 0x2a945e987c30f8e 0xf601e87cb0f2e)) (q (w 0x2f521f3c4c90a0d 0x1e00387df007a 0xe54213837b075d 0x19e60bd853a807b) (w 0x1242200c37b0801 0x308c29b479788aa 0x21a6301860d0a7a 0x72a46ec4390771))) (q (q (w 0xbf419a4ad3835e 0x2d9610d85ae968f 0xcd25dac1af054d 0xa325eac2fd0462) (w 0x2fde1358bf38c2e 0x29d25ffc4f30c85 0x2fa1afc35f06b6 0x2fda53ac459025e)) (q (w 0x1c40e54c07831a 0x2d141f283889817 0x10ac5aa4c0d875e 0xa6a5aac64d077e) (w 0x843644c1190b2 0x306e3f8801d002e 0x125424883a316a1 0x634136828896a3))))) (q (q (q (q (w 0x22461208890983f 0x308e0d582430399 0xe92613c4450911 0xebc1dc840b00b2) (w 0x1042378388986f 0xc4c18c889c9873 0x154410d81a28627 0x14844394c3b8a9a)) (q (w 0x1094217801c987b 0x41442c8298987f 0x209400b8b349883 0x310e25e84b5166b) (w 0x10023ccc79904fd 0x11545c144018c2a 0x311617186349707 0x1114623c0ff090d))) (q (q (w 0x312e2ca853e9893 0x1a5243fc4b710fd 0x7d431b48b39166 0x8bc20885c6989b) (w 0xb8c626827c845f 0x275630589d48823 0x1c9c0b5816f1801 0x313e61e8722989b)) (q (w 0x2dfa4a1c5231285 0x136c4ca4b7f8646 0x314e2cf854e98a3 0x28c630c80ed1461) (w 0xcda62ac1111141 0x15fc5424c5785be 0x316e0d686bc98b3 0x1cba62ec2fd13cd)))) (q (q (q (w 0xca418f875b095a 0x1324248873e895b 0x28543ad883513ce 0x1c0417e8c570e5e) (w 0x3186031812498bf 0xa4405980e118bd 0x29143018c5e98c7 0x73c25681e903f6)) (q (w 0x62c07380330e02 0xa440d68c630d7a 0x1d440b482a7140a 0x3cc08f44ad84d6) (w 0x12b606084ad18bf 0x452631c3231175 0x16c0d786191286 0x34415282a30e76))) (q (q (w 0x1c0419b811f05fa 0x5a4163888f1266 0x12b4603826b0ea2 0x452447c0ff08fe) (w 0xb140d68943816a 0x284445e81e90546 0xa2c14385ff030a 0x9ac3a88169111e)) (q (w 0x260c3ad847f095a 0x9ac4c1875b16f2 0x1af40c581c6911f 0x2814151810f0442) (w 0x28161358c55034e 0x24cc08f80d10e01 0x28c40c5873b050e 0x5a4079810f0d7a))))))))) (q (q (q (q (q (q (q (q (w 0x28141358c550ea2 0x2846256888f0e7e 0xa1c62b89330e01 0x1d440b4818b16f3) (w 0xa4417e8a05095a 0x3196447873f1422 0xb040f4818516f1 0x319435e8457017e)) (q (w 0x2814508829105fa 0x5a4447873f18aa 0xb06256826b0ea2 0xa4415180b518b5) (w 0x6140f4831f058a 0xa2c14385ff0316 0x9ac3a881691262 0x2dfc160872f095a))) (q (q (w 0xb0613582c10e5e 0x192c256c4c9090d 0x281621c85e8911f 0x1c8a4dec1b31379) (w 0x21ec24342c18582 0x284600b86bc90f7 0xa6a5bcc6110519 0x1af262dc16f02da)) (q (w 0x319600b801d0042 0x27c2633c0fd18b5 0x41462d49f1831a 0x31a62908acc98b7) (w 0x71a5e8c31b17a1 0xe2c5274c6b830a 0x284600e8a10949f 0x314a636c4c91329)))) (q (q (q (w 0x18ea629c17102da 0x3162637c61d09a6 0x2862638c7470ad2 0x31643a34a1988a6) (w 0x185c1758c1e98b3 0xb04633872a983f 0x24c441f89c48583 0xdba4e2cb9f13f2)) (q (w 0x14298852f0b12 0x2342002c17102d6 0xb0462648d1864a 0x2e7e2218c2093f3) (w 0x3192626c01d0d79 0x31963a884bd096a 0x1aa434883ef08ea 0x14c42c4800506d2))) (q (q (w 0x1ccc5cf8747150a 0x5c42fe844b0e9e 0xa0406787010182 0xb04393816b02de) (w 0x180423b47338e76 0x6bc46a83a910e6 0x1d1c2b2874b0e46 0x1d6a3a7c47506f6)) (q (w 0x17a4327859d18de 0x15f439182530bde 0x31943a184270c62 0x110c399874f0972) (w 0x27e439781710bfa 0xa0406787010182 0xb04393816b02de 0x120428147338e76))))) (q (q (q (q (w 0x159c2a785510b9e 0xdec29b85210e96 0x15f42bf87470c2a 0x5b425c86310e86) (w 0xdec23d448182e2 0x1204638874f8c2a 0x17f422187330eae 0x33c38080c102e2)) (q (w 0x5ac0b7873b0502 0xa6a240c2c10e4e 0x5b4240872b020a 0x31944bd448182de) (w 0x17b42be84270a66 0x15943a585b313ca 0x5c40b58c210e8e 0x18743ad82530c9e))) (q (q (w 0x148425e88e68e67 0x1d1c30a837b0e9e 0x1d5c2b385690e96 0x1c043998b9f8ea2) (w 0x5ac0b7827d05ca 0x27e439782c10e4e 0x303e2dc8c0e8e67 0x237c2c7818f1899)) (q (w 0x16cc3a585650e8e 0x18343a885ed0bde 0x3136607845308a2 0x303c62684311421) (w 0x11443a882530c9e 0xe7c2ae4a1188a6 0x237c0c786bd0362 0x159c2b4874b0e8e)))) (q (q (q (w 0x18342298a110eae 0x1ccc06082809423 0x5bc4fc872f1422 0x1d6c160872702d6) (w 0x1d2a399c7230c3a 0xe2c2ce854f189e 0x5c40b68489111e 0x316c39580ff064a)) (q (w 0x5bc13e862f150a 0x186c160872702d6 0x1ccc30e875b0be6 0x1cec24089f90e5e) (w 0x1cce0c381ce8903 0xa8a508c3e10a6d 0x18a44484a8584e2 0x1c9c4a48480989b))) (q (q (w 0x5bc14044818582 0x313e160872702d6 0x141a62dc2c70699 0x319e2648c658826) (w 0x191a629c56718a5 0x12e444c4c6f8c36 0x1cbc0b089490e76 0x9f4172870113f2)) (q (w 0xb04393816f02d6 0x136c58d88349133 0x27e4397872304a6 0x1d0c0b5827d058e) (w 0x5bc16087271132 0x159461087468e87 0x35c39d854f089e 0x16cc3a58c4f0182)))))) (q (q (q (q (q (w 0x5c40b686450b3a 0x120439f87430eb6 0x1caa44cc2c10e4e 0x5b41928b1b9296) (w 0x316c13e4c7382de 0xb04393816b02de 0x31cc44c86291652 0x1d440b487430eb6)) (q (w 0x17923a1c9f90e5e 0x252439348998afa 0xe6c61e49498582 0x31d6240873f18e7) (w 0xc941a68c4d0c89 0x153c629859d0eb6 0x5b463a874b0ace 0x1c8c0b8875102d2))) (q (q (w 0xb1c4fc872f18e2 0x5ac3a1875704fa 0x2c6c0b782c10e4e 0x1aa20b4c16f02da) (w 0x141fc83910d62 0x5b42b289ad1426 0x1af2002c4810012 0x6bc08788d500e2)) (q (w 0x1d1c002874b15c6 0x1cec2278c211612 0x30406b84810e7e 0x161608727189e) (w 0x195463884b90e9d 0x113c31c80050eae 0x120439f89490e76 0x313c06080cf0e02)))) (q (q (q (w 0x16160872702d2 0x160028bd10e55 0x1600289f90e5d 0x113c6108b9f18b1) (w 0x120439f89490e76 0xb9438082810182 0x1c9c0b7816b04fa 0x1cbc32787570582)) (q (w 0x143ad816913f2 0xfac10440058e46 0x5a61f18c388013 0x284a0b5c64d147d) (w 0x15944d6416d8aca 0x5c62b28ad082df 0x29c2104c6151779 0x159455e42c18c32))) (q (q (w 0x120600f8a1887d7 0x27c2358c3cb16a9 0x443ea46bd8c2e 0x1c8e30c8b568e03) (w 0x2a32393c64f1389 0x7b456b472b8ad2 0x1cee11c8b408e5f 0x2c52380c06b0e01)) (q (w 0x2b44d0473f878a 0x124c4698a3c8e87 0x33453947479346 0x84591474b800a) (w 0x1d5e0bf82808ea3 0x1b3a1b8c00506e1 0x3e424446bb8d76 0xabc5b9475b889a))))) (q (q (q (q (w 0x1414d8299033e 0x252608281208fab 0x68a4d0c81515bd 0x29c55649c58096) (w 0x29e00281250246 0x146a4f8c0f9090d 0x194c21c84b902c2 0x16062c0852c93f3)) (q (w 0x11dc50cc0ed1671 0x29c622a8496947f 0xa6a539c37108bd 0x117a546c10704ce) (w 0x136c4ab4abd923a 0x2b462bf8bc692af 0x23be2bf88ef139d 0x26662b085771331))) (q (q (w 0x7400b80210dc5 0x86c2ec46fb8df6 0x17cc5dc4ad7841e 0x2c560d789de95bf) (w 0x2c6e02a80590929 0x18ea591c39b133d 0x21ea59cc62309ba 0x121a5a0c0ff09ce)) (q (w 0x18f25aac0ff09be 0x1ae41c94b5790ae 0x1374271889c973f 0x9844244bb9800a) (w 0x1804306847a9093 0x2f4607f8122977b 0x23b24dcc0051371 0x1432e48ed800a)))) (q (q (q (w 0x3e002800e8cbb 0x238a330c0050cc1 0x1433548e3800a 0x198e00286628cd7) (w 0x1a5a334c0050cd1 0x1434c4697800a 0x1a5600286948d33 0x752333c0050ccd)) (q (w 0x1455f41d5800a 0x2a460028a90957f 0xad244ec0051139 0x1433d42b5800a) (w 0x2ab60028aac8cf7 0x2dca529c00514a5 0x144724b73800a 0xc4e002831291cb))) (q (q (w 0x22ca3ccc0050f31 0x38c3614005800a 0x19a434781a49167 0x1e842b287a29873) (w 0x313e1878ae4989b 0x60a629c6690d2d 0x8dc44e4c598cfe 0xc3c41a4c718d8a)) (q (w 0x31de2908a4298eb 0x31e610281f90bd1 0x31ee034865d0cdd 0x68e34a868d0345) (w 0x8400b801d0e71 0x19ac1de4c7d9016 0x26be4d489ae98ff 0x320614d85f90a9d))))))) (q (q (q (q (q (q (w 0x320e22b810f0921 0x32160e68035038d 0x321e06b80cf0e21 0x1502491c1751245) (w 0x150613e827f005a 0x169431d83f30ba9 0x322e13d85349913 0xaa43f081a711f1)) (q (w 0x36e06d896891f3 0xec2646c8bd0c95 0x323e1be84750066 0x1ffa623c4e7188d) (w 0x15e42bb8acd10ba 0x209412987749923 0x324606b8c909927 0x15d42bb84390bc9))) (q (q (w 0x15d430a8c30992b 0x255c41a4c318af2 0x11fc17e83251052 0x326642d87a6992f) (w 0x2b8a64bc2fd192e 0x326e12f829901e6 0xbf41928ae51051 0xf3c1e283cb18fa)) (q (w 0x327464d87a6993b 0x1fc417e8c971602 0xf141e58c7d1922 0x28241984c97879e) (w 0x97c14c80f31937 0xbf40f381e30f4e 0x2f9c38e4c9d8c06 0x145c24884b901e6)))) (q (q (q (w 0xc944148ae90c06 0x20a264ec2fd193a 0xbf41928c9f93ce 0x1ffc64ccc990ffe) (w 0x326264ec2fd193a 0x326a64cc2fd08fe 0x79c0f18277016e 0x326e574849084ef)) (q (w 0x9dc192829f1052 0x3264580844f0c26 0xf2c1e2857b193a 0x9e417e8579079e) (w 0x32443f88343192e 0x30c440a4277868a 0x32461c5855e853f 0x325e2ad805f0ab1))) (q (q (w 0x1844137847915ba 0x15e42bb82870516 0x15dc64b4c998c32 0x3b43538c978af2) (w 0x1e3c19f8c9901ca 0x2cc3534c9984ee 0x15ec522828b0c26 0x11144304c9d8af2)) (q (w 0x15641c58acd0ffe 0x32643f885790aee 0x139c2488b009933 0xf3c1e583c50992) (w 0x3284150855a9943 0x1e9c1928829106a 0x325c64e86031932 0xcfc17e85790aee))))) (q (q (q (q (w 0x2b3264bc2770f1e 0x1ffa64cc5790aee 0x9ac3d38c990f92 0x9dc3c78c9704ba) (w 0x159c649427785fa 0x325e21085088f93 0x14ba649cbf51925 0x23940bd88830b0e)) (q (w 0x48c03180670396 0x94412986fb104a 0x17e43ba819d0342 0x2fa4545829d0f1e) (w 0x78c19287a701fa 0xbf43ec856b03ce 0x20741e283cb079e 0x324c41448e584ee))) (q (q (w 0x9dc40e82fd11ca 0x9de13b881d0f92 0x482472c4e11371 0x161c44e4c9381ae) (w 0xa8c5db82a49933 0x20e461887f0976f 0x15ec2bb86449073 0x141c264864a9943)) (q (w 0x32843288c7d0842 0xf3c1e582510df6 0x1dd41298825078a 0x9de2bd857704ee) (w 0x144c28c81610989 0x108440a880b1862 0x21c4264857f0826 0xf3c1e28995141a)))) (q (q (q (w 0x184a650c61d0b3e 0x9ac2bc857b089e 0x1f246504ca38c32 0x94c41282771052) (w 0xf3c1e582510df6 0xf161188775078a 0x35c37dc155023d 0x30c435e87f10f1e)) (q (w 0x18f4506857f102a 0x167c2ba8567132a 0xd2441488250c3a 0x1dd41298277078a) (w 0x58c28d42778462 0xf163358b9e8693 0xe2c3d3810512b5 0x156c2ac819d035e))) (q (q (w 0x15dc2bc8acd0ffe 0x20743e4c7750d7b 0x41c243427784ee 0xedc21d825a941b) (w 0x184c30c87f0959b 0x15e42bd8443088a 0x134c0828676973f 0x30c61f98c7e8cef)) (q (w 0x78c40a88830a71 0x32862bc857503ce 0x290e2bc85771485 0x29a60828a6910c1) (w 0x2b32652c64b1051 0x8c44794acd9436 0x32a6118833a994f 0xb1c082865f023d)))))) (q (q (q (q (q (w 0x1ef4118833c8cbf 0x9dc3de82d904ee 0x178c2ed88249957 0xee2656c2310826) (w 0x2d7c2f24caf80e6 0x192a658c5750aee 0x32ce2bb857b09e6 0x209265ac18b0d4d)) (q (w 0x192c27d864d11ae 0xf2c2bb857b0c8a 0x1ef41188b47079e 0x2f543de43cf84ee) (w 0x9ac15144fb84ee 0x13ec53587a7168f 0x1ef411883cf1052 0xf3e655878f04ee))) (q (q (w 0x13ee40a86171941 0x29ae13b89830f79 0x1e9c196810b111d 0x79c0f185770af6) (w 0xa8a447c82904ee 0x2e7c535888f1136 0x9dc3de82310c0a 0x11ac1da488f8f1e)) (q (w 0x184c0e1845b1362 0x22bc49082a7193a 0x116e2bc857b04d6 0x602235c3690e55) (w 0x9743e64a6b805a 0x223c22d87a70cbe 0x1ef43ff83cf058e 0x32ac3c784fb04ee)))) (q (q (q (w 0x7cc0fb852e879f 0x1ef41188bea88b7 0x32d40e5465f84ee 0xa9c087826b18aa) (w 0x1e3c32f87a704d6 0x48a1e7c3cf1956 0x9ac153865f81e6 0x223c5f587a6911f)) (q (w 0x32ac3c783cf00c6 0xf3e13b87bd0462 0x2ffa14fc565053d 0x1a62447c5770af6) (w 0xa8a5cfc2c905aa 0x185429c4bd58c0a 0xe4433586b897ff 0x32d616e889c9943))) (q (q (w 0x32de17e80f30555 0x26ee1c7810d1375 0x1a521e7c3cf0ee9 0x6e265cc1810d06) (w 0x14e20e0c0570382 0xf3c2bc8575037a 0x32f62648c749977 0x2b3265fc6151975)) (q (w 0x9dc0ee816d0716 0xf3c0f181c1033a 0x1b62566c7c9103a 0x8742d78cc18d32) (w 0xcf419d82af08b6 0x78c0ee825b0b9a 0xfe428f82310ad6 0x9dc3de816d135a))))) (q (q (q (q (w 0x1dd465f8815053e 0xf3c0ce87c9103a 0x70423583b484b7 0x6740b6838b03c6) (w 0x96c12a8825079e 0x1dd465f88150a3e 0x2ba12dc7c9103a 0x5b41c581e30382)) (q (w 0x32fc40a83cf033a 0x2be3ba87c9103a 0x20940578a1b1015 0x26b40b6859f0716) (w 0x32fc14f881504b6 0xf3c0e0819d0eea 0x2be3e4881d03c6 0x20740b6838b1435))) (q (q (w 0x1f241e781c1033a 0x35c3c7425b83c6 0x6e42fb84fb08c6 0xda41c5805f0aa2) (w 0x10e412d88dd076e 0x78c1e781c1033a 0x2bc3f887c9103a 0xa7e0de853a84b7)) (q (w 0x17dc14f836908bd 0x167c4d6854f102a 0x77412d882504ae 0xf3c0ce857503c6) (w 0x2bc3f887c9103a 0x22a419a425b84ee 0xe9435382d9021e 0x1f14302805f0376)))) (q (q (q (w 0x13ec65d878f1436 0x15944128775102a 0x8c41e5825b0ace 0x20740f183cf0382) (w 0x96e13b87bd0f92 0x202a1e5c64d1929 0xb64528446b959a 0xa7c3c7836901ae)) (q (w 0xf2c12b829f89f6 0x1ef42ba81e303ba 0x2bc3f883cf04ee 0x2054405825b1052) (w 0x5ec13e425788d6 0x149414f877484b7 0x2bc3f883cf0aea 0x209214fc2770f7a))) (q (q (w 0x8c42ed8cad1962 0x207414f88150aca 0xf2e20982570f92 0xeca235c5a31139) (w 0x704298836916be 0x5b41c5851f03c6 0xa7c40a82570aca 0xf3c0ce87c9103a)) (q (w 0x14ac1e583b284af 0xe2c0f181c106d2 0x207414f881502da 0x29341e7819d0f92) (w 0x20542b280af0fe2 0x95c3e4881d053e 0x8c460e8cab0f1e 0x18ca057c2770f7a)))))))) (q (q (q (q (q (q (q (w 0x15ec4a341c18c3a 0x3145b942578aee 0x14b214fc0d304ef 0x9f21e5c531170a) (w 0x5c433443cf84c2 0x14b616c87e489f7 0x1b322d7c6850301 0x1af440e46cd8cce)) (q (w 0x10e4284880a8d7b 0x15d42bb85e90826 0x1a623e4c825015e 0x10ec28a48258436) (w 0x3e4081866a928f 0x1e3c30c861281f3 0x188416886329437 0x2946521881c949b))) (q (q (w 0x19ea566c1ef1139 0xb7c026844d004e 0x122c243811f05b2 0x1f645e880ff067a) (w 0x9c3314b859892 0x121c08f804d089a 0x2ae407f86950916 0x8e43ec856b17a2)) (q (w 0x2e165c287c9046a 0x20a412bc65104ad 0x1dd4521881d171e 0x2e143de87c91016) (w 0x26542af881c9487 0x17cc0ce87c90aee 0x7bc01887d4970b 0x273c395852f0bae)))) (q (q (q (w 0x20e42a588150afe 0x20a44cc881d0ace 0x17cc2fb844d170a 0x121c42c819d0716) (w 0x1e9c0828c110916 0x79c3aa81dd1486 0x1f243ec85790ad6 0x1dd44ca8a5083bb)) (q (w 0x32cc414861d0f92 0x7743ff880b05fa 0x315464186a68eab 0x1e3c38e826b1066) (w 0xcdc16382d905be 0x20a427989a70f7a 0x202c3ba857b106a 0x1d563aa81dd0ffe))) (q (q (w 0xbf4057894510bd 0x1d5441b87a68fab 0x202c17e8cb31052 0x286a41cc1dd0ffe) (w 0x3cc14c825d04be 0x15e42bd844f12e2 0x220c30b853e928b 0x8e419a4999902a)) (q (w 0x19441964a1b85ba 0x20d4414888f1966 0x1ffc40581e703c6 0x141441c875503ba) (w 0x1d564af881483bb 0x20a241cc4e703b9 0x8d444e4a4389ce 0x134025895a94a3))))) (q (q (q (q (w 0xbf464f4b85820a 0x30761aa834b0ca2 0x2c342bf83691331 0x15d40f381e3167e) (w 0x15d63e487750af2 0x1f242bcc57f11f5 0xcec50d8a509333 0x192c17e84e51572)) (q (w 0x15dc2bd89991052 0x77426487d90ad6 0x301c40a8ab70aea 0x1f243c787750182) (w 0xbcc0b08c1c9333 0x1e3c05789990f7a 0x1a5a4ccc0d10e3a 0x188442b821d156a))) (q (q (w 0x161455e85d50bb6 0x19a433186bf15ea 0x218409183f7170a 0x3544cc87a7020a) (w 0x7743ec856b018e 0x1f243c78575088a 0x2ad607f811e9333 0x26663ff880b1332)) (q (w 0xb1c40a817b11dd 0x9ac4578c07051a 0x1a2a586c7c90eea 0xbf419b4c1d83aa) (w 0xb7c0d682a91893 0x47c38e86a701e6 0x28c406080eb01ca 0x18643ba826b161a)))) (q (q (q (w 0x299416f867a8d4f 0x9c5c28307066e 0x1e9c082811f0246 0x1e3c3f887d90d4e) (w 0x2c360608ab48d4f 0x20e441486511655 0x13244cc86a70f7a 0x1a9e3ff880b03ba)) (q (w 0x18c212bc2571485 0x25cc18948398b0a 0x187427184dd1072 0x1f240ee87d90ad6) (w 0x217c652431390b6 0x15ec16c833705fa 0x1a9c0ee84c90aee 0x266412b87bc9333))) (q (q (w 0x95e3ff880b03ba 0x1ef416c825b0389 0x67403186490ca2 0xa6c09182fd1052) (w 0x97c082885b0626 0x1ffc35382570f4e 0x13243ba80af0aee 0x27b212bc80b03ba)) (q (w 0x2bc0f381e3160a 0x6bc40e425b8c72 0xcbc18782a317ea 0x1dd40f381e304d6) (w 0xc4e19986390f92 0x1f2419d85d10c61 0xc4c3d383070c7a 0x185c3aa43138c3a)))))) (q (q (q (q (q (w 0x9ac62a8b05193a 0x17463ba861d0f92 0x96c0b08a5f0e39 0x251212dc7a71016) (w 0x1e9c12d87f10636 0x132418987bd0ba2 0x175212dc25703ba 0x20541f983fd0afe)) (q (w 0x3274365861709d6 0x15d416382350d32 0xcdc19d8a1b1572 0x9ac6518c550fe2) (w 0x1f240ee87750ad6 0x1ef465982fd08fe 0x20a412b888f0ca2 0x1944196880b04b6))) (q (q (w 0x96c414888f1966 0x95c40581e703c6 0x169c60e81a484b7 0x18f45fa8299009e) (w 0xb8c16887d511ea 0x1f2430e856b1096 0x14b43c7404f84be 0x97413f431384b6)) (q (w 0x2bc1a582a5058e 0xbf45fa86bc815f 0x47c0798775015e 0xc4c3de816101ae) (w 0x1e3c3e489850e3a 0x2be405861d04b6 0x584057804f0f4d 0x261438e83130f7a)))) (q (q (q (w 0x187412d878f1016 0xc5441c889c809f 0x1f243ec856b063a 0x77427084e90c3a) (w 0x2fd458b881c815f 0x1f240ee84c9015e 0x187402789730fe2 0x96c3c782570f92)) (q (w 0xbf461287bc809f 0x20a44478cb30ca2 0x95c12d878f009e 0x136c0ee404f9016) (w 0x220a12bc04f015f 0x304143817b152a 0xc943d380fd023e 0x190c325865b0682))) (q (q (w 0x15dc2bd82571052 0x1dd42e681e703c6 0x13c28081dd0992 0xc0c34b41e38f92) (w 0x2bc65241e7861a 0x13242bb857b05fa 0x2a62027c04f03ba 0x1e9a057c5770af6)) (q (w 0x95c41480af17d2 0x1e3c0278c250f7a 0x13e0ee84c903c6 0x1dd402785670d79) (w 0x3a44b5404f8f92 0x7761d4853a815f 0x153a0f1c19d0539 0x167c4ca82578be2))))) (q (q (q (q (w 0x42c42c87cc84b7 0x42c5d0430389aa 0xc4e0d089ba861b 0xcb610b821d0a9d) (w 0xd0607380e10d8d 0x3e4335838f0911 0x12141fc887881f3 0x187c31a44eb89c6)) (q (w 0x15d62c586328ad7 0x15de25984bb14ed 0x18ca2bdc2fd1101 0xac1b845d18c42) (w 0x2f4403183b48d4f 0x3fc244838b06d2 0x1af6222845f088a 0xa0a365c1950d85))) (q (q (w 0x2ad238ec2d502fa 0xb742ba475581ae 0x1dd621c83ae8aeb 0x17423c7c42f1669) (w 0x282c45645d1859a 0x6d42ae47a784b6 0xc8c0ba81e88f7b 0x13c15282a7063e)) (q (w 0x15cc2b885fc8f93 0xfc41fc85d48ae3 0x1f562b688fa8f9b 0x22f2312c6251501) (w 0x1f6602783250e62 0x1a521e7c2d1079d 0x18c23f8c3010616 0x5d415147ff8bea)))) (q (q (q (w 0x16cc322480b82ee 0x20762908afa902b 0x298a414c3250c8d 0x148429b4107820e) (w 0x20fe027883e9107 0x24520f4c04f03d1 0x13c499488f809e 0x239e02788e6915b)) (q (w 0x26a247ac04f1261 0x13c4824915809e 0x24c602789c6920b 0x22f2499c04f13ad) (w 0x13c4c648bd809e 0x1f8602787e0928b 0x276a00bc04f002d 0x13c4c9496b809e))) (q (q (w 0x76027801c930b 0x1f42010c04f0041 0x13c50b47d1809e 0x221e0278886931b) (w 0x2ca2391c04f0e45 0x13c3934993809e 0x26660278b928e4f 0x2bca47ec04f11f9)) (q (w 0x13c5dd49a9809e 0x224602788909377 0x1d424e3c04f187d 0x13c4d74751809e) (w 0x275e0278c8c935f 0x23e2491c04f1245 0x20743a6404f809e 0x5d43a4875d0eb2))))))) (q (q (q (q (q (q (w 0x276e3108a9c91f3 0x1d9a499c6531265 0xc1434b49ed802e 0x285e4ef870e9417) (w 0x26ce52489b30c6d 0x2032351c6670d45 0x225a521c6510c9e 0x18da44bc2f302c2)) (q (w 0x35c2304a6384f6 0x26ce2bf89b29503 0xd5454cc2f1107d 0x20fc1a74a9d86a6) (w 0x2a74120824911ea 0x298e5318a48953b 0x2bce010801d13d9 0xd3c1aa8249107d))) (q (q (w 0x6242c885389653 0x5cc5f987489657 0x5d450b4b9382ee 0x7c0bb80150036) (w 0x2e863ec8a26942f 0x2eee00b80210d85 0x2fce41f889106a5 0xd541a7831f1121)) (q (w 0x30fe03d8044983b 0x9f2646c2d90c6d 0xb5434b4c958bea 0xb7c3824c9d8592) (w 0x328e06b8786993f 0xa32652cc950c69 0x14c2655c17702e6 0x35c3c84cad8a3e)))) (q (q (q (w 0x32ce2bf85349963 0x2a7265dc51d0e55 0x26241534a9d8ca2 0xbd45f9498982ea) (w 0xbb63288b2905da 0x19ac594c0650245 0x7a25f9c0d5018e 0x2f9a65fc2430496)) (q (w 0x202c1764cc381fe 0x5841764cc5864a 0x185c0c6892085db 0x332628f8c3a998f) (w 0x2ea602782491751 0x49428380631749 0x13e45e804e974b 0x127219ccabb0671))) (q (q (w 0x183c29c4ccb8c3e 0x226e118889a999b 0x7a25ddc01d1775 0x8d419d4ccf863e) (w 0x183c4394cd1860a 0xb6413f4bb5976a 0x85c0d24cd384be 0x134e269850499ab)) (q (w 0x27d266bc1af0545 0x96a66cc253186e 0x194c44b425b833a 0x307c44881ce912f) (w 0xc8c6674cdb831a 0x31c06a866a999f 0x337e0fa827c99bb 0x175a47ec65311f9))))) (q (q (q (q (w 0x22dc5da4ce18b4e 0x338e0f98182916f 0x139c31d4ce584fe 0x245231dc56f0ae6) (w 0x339e60e89310482 0x15724dbc9b70ab5 0x255c4074ce99362 0x14ec004804499d7)) (q (w 0x33b606887208013 0xec2677c0d10e29 0x1a8a678c42f06f2 0x2dfc47a4cf383ee) (w 0x317662e82a299eb 0x22ea599cb330e61 0x9ac67a4cf7999e 0xd3449285e699eb))) (q (q (w 0x33e61d283b2924b 0x272267dc5b70ab5 0x5741a549c98b3e 0x24be497895e99fb) (w 0x338267fc3690771 0x7b42eb4ce19546 0x340e10681e89a03 0xa1c136818503d1)) (q (w 0x67c2a74d058516 0x161464c4d078b46 0x1c3c07087089933 0x12cc25d80209a13) (w 0x176c1fa85d69a17 0x48401584629a1b 0x34460258c389a1f 0x14ea689c16119cd)))) (q (q (q (w 0x302268ac58f06ee 0x16ec4474d178992 0x14ea68cc91505ea 0xd8a68dc18f06fe) (w 0x87c0dd49b19362 0x347e0ce829a9a3b 0x118a690c2310bb1 0x1b342c64d238a4e)) (q (w 0x22441a28a848d9b 0x349633187f0868b 0x2f0a693c4310bdd 0x69c5d94c0d981a) (w 0x17fc4ef882913f6 0x5d40e34bb38c0a 0xe3463f4d2982e6 0x684629438f871e))) (q (q (w 0x2e7611d8b9c9a57 0x1e9a505c2ff1415 0xa9a3d3c48701e6 0x19945db4d2d815a) (w 0x16d42af4d2f8546 0x34ce48584609a63 0x14f269ac5b50bd9 0x157269bc37f032a)) (q (w 0x22440e64d3980b6 0x15a440248bf917e 0x17042ad4d3b901a 0x89611285c69a7b) (w 0x34a24dbc9b70ab9 0x15943b84d2984a6 0x249c671884a9a7f 0x205c2b388109097)))))) (q (q (q (q (q (w 0x34c61cb8d3099c7 0x248e0f489231a79 0x327269ac4271a69 0x17044de4c9d846a) (w 0x11ae2d0846a937b 0x3312538c4f714e1 0x185c69b4cc582c2 0x238e1ae88e29a6f)) (q (w 0xdc25aac44b16a9 0xd6c1e2437186b2 0x1a9e1ad86a6878b 0x23f24c4c1771311) (w 0x193c46848fd82c2 0x34165968d0491a3 0x1d1a51fc619147d 0xd6435547478526))) (q (q (w 0x32662b68c988d57 0x11aa1adc35b071d 0x193c68c438f8ade 0x29ce4718a7288d7) (w 0x36a353c04d0d4d 0x15a44d940db85ca 0x109c2de85ec9a33 0x34f630582aa8b7b)) (q (w 0x35062178425002d 0x1c122d8ccc10b61 0x3443814d4381a2 0x1f4401089ec9a8b) (w 0x27b627a87d189de 0x1a626a3c0d10e31 0x1dba6a4c239046a 0x183c1524d3f9a7e)))) (q (q (q (w 0x32fc48089229a97 0x20642b28820997f 0x1e242b2878a9a9b 0x223644688069a9f) (w 0x35463a485650e99 0x5d40bc8afb0eb9 0x28e651c8ce29aa7 0x338e38b85690e3d)) (q (w 0xa8c30782711245 0x1e2a491c1af117a 0x2cd26aac7910ace 0x5fc3cc4d5789de) (w 0x17b238ec71d0506 0xfc23a45b78b6e 0x356e1c3895d1ab3 0x35760bb8175054d))) (q (q (w 0x327619b8c9d0675 0x11da1e2c3f70789 0x7b42ed4d5f81de 0x8140cd4d6183ea) (w 0x7a26b1c1c7190a 0xd8c43942218442 0xb6c34b487386ce 0xb8434b42cb8596)) (q (w 0x98413f42cf859e 0x158430782a285b7 0x21041c5859d05fa 0xb86243848b10f6) (w 0x21042ce89d10909 0x324453444858c82 0x78c0828b570b3a 0x10ec1dc41e3820a))))) (q (q (q (q (w 0x21ee2268c389083 0x1a2c226857103a9 0x7cc15781a51872 0x1f7410b8029170a) (w 0x224c42d829b1292 0x414149800704be 0x25260718766834b 0x3044243831910f5)) (q (w 0x41414980071882 0xa0c0f6833c90f7 0x14c24549d185aa 0x436086829b1923) (w 0xd826b2c0cf0e09 0xe041e8801d0042 0x324443d4381870e 0x30e21c3c1051822))) (q (q (w 0x97c68f487b842e 0x347e08a82aa9923 0x359e26e844b090d 0x1b92506c44d1419) (w 0x101c00e4d698476 0x1a642d64d6b87ba 0x26ae2be89aa8b5b 0x7326b6c6110545)) (q (w 0x35be0d3816700e6 0xcc26b8c1850511 0x3022198c1d703b6 0xc9c60b4d7389de) (w 0x109428945c38b86 0x35de2e386489aeb 0x144a6bcc0ad01dd 0xf441b24d7b885e)))) (q (q (q (w 0x35fe08281229afb 0xf2a6c0c4c90915 0x147c5604d8386d2 0x361e1ba8c7c9b0b) (w 0x1e9e4ca85f30f4d 0x282a596cb2d0e51 0x362619e83370472 0x362e12e80f30549)) (q (w 0x36362d0838d10d5 0x2eea6c7c59d0bd1 0x712214c4330852 0x1902219c6e304a2) (w 0xb2c6c44641863a 0x34c062866a9b13 0x364e35b868e9b23 0x1b726cac37b0765))) (q (q (w 0x14d26cbc06b00e2 0x14da29ac0290056 0x1eda1eec3e107ba 0x1c7a6ccc7b90aca) (w 0x1ee26cdc7190ace 0x2a126cec7bf0ace 0x1eda6cfc8bf063e 0xb2a6d0c7bf0ad2)) (q (w 0x1641d742cb8e96 0x10c400b4da38772 0x11344f84da5884e 0x47c3a58d8893e3) (w 0x251e0af89469b13 0x1e9a1afc35f0fbd 0x13d46ab4da789ce 0x36a641687a29aaf)))))))))) (q (q (q (q (q (q (w 0x2d1a4a7c31f129d 0x102c2e34dab835e 0x125c11485571b5b 0x191c32486091a7a) (w 0x34f6279848e8aaf 0x2bfc2ac890103d1 0x191430386270c52 0xc9432785b31332)) (q (w 0x269c3048d3c9203 0x36be0608c5e95ff 0x28026d8cb8b0f75 0x113c2474a0181da) (w 0x36c66d8878c9b67 0x123a50fc5b5143d 0x1bec31e4db58c06 0x36e606b811e9b6f))) (q (q (w 0xef407a80fb0cd5 0x36f611d85da9b77 0x36fe0bb81790c25 0x20a26e0c05f0555) (w 0xe542474dc389de 0x371e2788d749b8b 0xd926e2c4f11b89 0x37145a78c83168a)) (q (w 0x37262788425072a 0x1dd26e5c4f1098d 0x5c59a83611352 0x15826e6c01d0042) (w 0x123a2b0c48f0c1a 0xc6c14e4dcf8c1a 0x2f862788be09ba3 0x15626e9c31b08f9)))) (q (q (q (w 0xd826eac5bf0742 0x15026ebc111021e 0x47a6ecc5870afe 0x1a526edc123004e) (w 0x23a6eecbcb1572 0x12455f408f881e 0x103e5c4811f024a 0x11d423c84a10985)) (q (w 0x12dc2394ddf8c32 0x184460143818702 0x27cc4ae4de18c0a 0xac4714de3832a) (w 0x49423284610092 0x1342a84de5823e 0x5c60b881230096 0x379e11982350d89))) (q (q (w 0x115c139810f017d 0x37ae559833a9bd3 0x48c132804b18a5 0x37ac14c829d1bb6) (w 0x18442474ded94ca 0xd8c1b2848e9bdf 0x37ce35e87b29be3 0xd4c6fac2711325)) (q (w 0x187c64c4df7976e 0x61c0e24df98c42 0x58448a834e9bf7 0x37fe05681149bfb) (w 0x1572700c8f51a09 0xe6c701c17502f2 0x2bca703c7411c0b 0xf42704c4f909ee))))) (q (q (q (q (w 0x1ad434a4e0b8966 0x5400f86c29c1b 0x12ec7054e0f8036 0x384635e873c9c17) (w 0x237a709c52b0c6d 0xf4270ac17902e6 0x222a70bc4f709f2 0xfdc44e488b8976)) (q (w 0x386e22484609c33 0x10941e840cb8196 0x145c28c84b1096e 0x272e25b89ca9c3b) (w 0x387427a84ef07a2 0x185c5964e1d8ca2 0x118416389349c3f 0x24d649a84609c43))) (q (q (w 0x2cb4711c0c11c41 0x1ca40b98177051a 0x194427985189c4b 0x5e40b989789c4f) (w 0xa324bcc5390b32 0x5cc00d81771662 0x5cc0ec89789c53 0x2cc4147497982f2)) (q (w 0x2d9c2a64e2b8e52 0x38447034b678a9e 0x235a716c1730176 0x3040b9872916b6) (w 0x2d6e2b4857f14c6 0x20bc07c8b3f0779 0xf4c1f4874f0886 0x1cd429f857d0b32)))) (q (q (q (w 0x2ec30a837b0e82 0x34c06286c9012e 0x5400f81d901ae 0x1cdc0bc81730036) (w 0x25e207cc0c10ea6 0x1d2407c87290c2e 0x14ea07cc5cd16b6 0x15f40b9846506d2)) (q (w 0x1d2470a873d125a 0x3dc469482f81f2 0x12429a8b9d18f6 0x1cdc08f812501e6) (w 0x3e441785690afe 0x5d40b984328a6b 0x383c00d801f002a 0x325c03185350e62))) (q (q (w 0x25c207cc0f9024a 0x3ac17c443389e6 0x5dc0ec8b2d051a 0xbe639481e502e6) (w 0xb1c16c82df1c55 0x14d60b9801b02ee 0x20be39e82791c49 0x185c1428d190d8d)) (q (w 0x6c00f8015105e 0x20be30d8634850b 0xa1430c844f1b7e 0x2c341464285858e) (w 0xa143a0817302ee 0x1b2430c8b2d0c32 0x7c00a82790d7a 0x186407849798036)))))) (q (q (q (w 0x5400f8b2d050e 0x1b7c142827902e6 0x6c00f801512f2 0xa162be88fa81e3) (w 0x1c3a4bcc3691721 0x20b408f8337196e 0x7c00a817502ee 0x8ec19e4b5b8036)) (q (w 0x2d6c0608b929723 0x387c3a44b9391ae 0x2e4c39882f311ae 0x387a5c9c0f104f2) (w 0x2e765c982c704f2 0xa1c707c0c11259 0x1b1c2bf82c702e6 0x387e00d801f002a))) (q (q (w 0xc6c3ae86511349 0x387a4d2ca8b05fa 0x2e4e39e8b93173a 0x2e4c5cec4b914d9) (w 0x2e4e07880f90e8a 0x38a270fc82d0e1d 0x1af436486190276 0x5400f8b930e82)) (w 0x387a078c0f10036 0x5400f801b05b2 0x1727 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,32040223829836485148057604),(3,1491011),(4,72543998668459206308331653),(7,1805979735667294212),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(30,1085493418707820751),(39,9408663730893022838934),(40,468430992672219143),(65,105014636109975),(67,1220663),(69,138003609215111),(71,122607224619151),(74,13154131988),(75,125908511531156),(83,378344154771554310),(87,1031445275242373253),(93,127008962683044),(94,129757741752484),(101,5704687635),(109,5704687645),(111,125908511531105),(120,12148039793),(124,10939670625),(131,47832917008403),(134,423386197420032007),(139,8523374642),(140,103915929854108),(153,9408852908469007302810),(155,30240126771220),(162,9445881507354093740240),(172,3557179421),(173,14966317111),(180,125359158239381),(181,1148550411231920335),(182,56631627399206),(183,60480052568102),(184,468430992874160135),(192,1315079681447600132),(193,1315106069726666756),(200,99517413433477),(203,810742502202318980),(204,73752887527039391577047172),(205,1026919682631049348),(209,32038674285319895036256262),(210,459414994439020564),(219,8523413684433464918150),(220,1035923583082487942),(221,1035927981531652230),(224,8523710524),(234,1769972931565568044),(238,1062975419496824969),(241,1040401338749927479),(243,14905541226988472623148),(244,102266259734690),(260,125908847075538),(265,26941189210134),(272,860289795288826018),(274,1080995317645164721),(275,125908376780947),(279,131957436235919),(299,554003234286264358),(301,6161784539901053427806),(308,14646976032994075500562),(315,144296838723706290810587421937615167987716),(322,1941631),(323,103366241058964),(328,104465887043734),(335,17614360195764928077464284904494039061),(342,1153061706366836926),(346,262462330902642123870004674578),(350,1026937277233332422),(352,990909030104211589),(357,262463238002875734110222065670),(359,14905446626656480772125),(365,32989308690452),(368,69822218338743175975985174),(374,9408852893622244491421),(380,1098995419952996404),(385,53332152950839),(390,53332153114679),(393,468430991934283783),(406,468430992672546863),(408,139650796011693),(412,31435871794158843363557423),(416,8412530535465772695652),(418,77680605177708426292412578),(420,9445746396615688069265),(427,80273342496835),(429,262474421489161483201370275844),(431,1080933736537448515),(432,887298196832829572),(433,896305396087570564),(434,950348591616016516),(435,124804368744580),(439,1459212463857246212),(440,3689691126247949647876),(441,1459221260487139332),(448,604183958476455246671172452557),(451,4685932413567103328260),(452,1026937276964839556),(455,279808000370424893023302664236),(456,1468220762757849094),(457,1468229558850871302),(466,1035945575865442438),(477,12818243634),(478,15053020595190753755202),(480,923326993851793540),(482,3763563672035219521540),(483,932334193106534532),(485,88255422209552704338296836),(486,986377388634980484),(487,3959857188),(488,119860593524899),(494,1099004218328096973),(499,14966071376),(501,59380540940324),(511,38387453479846891496267846),(512,125908847091925),(516,1035950524204638342),(519,477437091543367700),(520,3557179437),(532,119860794556561),(537,1148541614467752086),(557,468429893160902701),(565,631422266228760317861628756125),(570,120960574849172),(574,34088551882774),(576,117110136438931),(578,69823804758733514997424190),(597,1098998719897100436),(598,122601385639958),(608,123160135106716),(611,1153045214564835488),(614,8523620443),(617,8523620439),(629,69824827506767),(637,122407539720160235898421252),(657,15436906723),(662,8523358261),(666,1098995418006036541),(669,129757741613220),(672,247607957346947703477347958790),(683,633902377990552206066352316566),(688,8781690632659889864870),(693,745532),(696,7181320242),(698,67076987822125),(699,8302030241949530955840),(700,8523751525),(701,12818833518),(704,4169432590551519699012),(710,13429734148748914294828),(715,131957302001836),(716,131957301805228),(717,130307430383788),(726,277332120402588641210264829996),(727,1819482839713095684),(728,311994441502579288907440308268),(731,9445818460257039810735),(734,1153054009650970799),(737,9445881507353221144751),(738,1144046262788341966),(739,1080995317645164718),(740,1144046262788145326),(741,1144045712428351662),(744,7248289851),(786,8523595835),(789,9003029041896664555698),(790,139654822838458),(797,8523702359),(800,69826371108911),(814,1751936540138848260),(815,1237000),(816,1769950938648330244),(817,1787965337157812228),(818,1153027620096827559),(819,1751958533056086060),(820,1823994134176776196),(821,1842008532686258180),(822,508963939276202052),(825,3252489),(826,3318029),(827,572010484829003831),(828,129757741613093),(829,207993875794555023565875363844),(832,3219749),(833,3252517),(835,18777495625973131304860960614491979813),(836,3186983),(838,3252519),(840,14352044320389790793794),(841,14499618272979467206722),(842,1783483730447679532),(843,1819512527466643500),(844,1842030525603495980),(848,14942340130748496445506),(849,262462633392378466706752110620),(851,3689691127350883926025),(853,32040223973969267557703684),(854,3318085),(856,1148550411433287887),(858,3252551),(859,3318087),(861,2990417),(862,712789),(863,14610298737421724516418),(864,80273342496875),(865,92368775725188),(866,277330608654923736974124138512),(867,1026900988382969956),(868,954843394345042004),(869,8449424029661579591814),(870,277331515939669825596911108140),(873,13540387581146570522690),(874,864771401797632064),(877,1143994578694602878),(878,1080944183911415920),(879,963850593599782998),(881,657604719426961424),(886,9408852908469007327386),(887,4169455102501000355844),(893,6375858196),(896,1040456870329131143),(903,819735405523927094),(910,2150185501824687082370019671310342),(913,7859128224801036189853),(915,9408924951217087725728),(917,62129185767492),(919,57181383041069),(921,792728653515522181),(922,1035908187637710950),(924,1008886589873487968),(925,7583834157),(927,9408924972109419520162),(929,118210788761747),(931,7932991765037983121540),(933,1823994134915096582),(935,1031445275242807444),(936,981897982156251301),(938,5839167541),(939,454892702778163205),(941,5839044627),(947,810728206269186100),(954,132506252263620),(960,54429382639636),(967,8855450585157538005104),(971,122060489285782),(972,2150098844208105591415719610859524),(979,55313042229327946379411543),(983,1085493419378909320),(990,1040455772025577607),(994,1085493419378278533),(996,869295345343234198),(998,508966138500735047),(1000,77077323039681759478710324),(1002,1040491),(1003,1098999269652856979),(1004,1148522920622260288),(1005,9408969986663605567636),(1006,32989040254996),(1008,9408663734191759048854),(1010,8523358268),(1016,1783483730917580844),(1023,884787),(1029,12752183459),(1034,9445881521099398504638),(1038,1148550411634647206),(1042,15089936610131060293671),(1044,9445881521098123124919),(1046,4362567735),(1047,2056252),(1048,1080990366620786742),(1049,846776247090651269),(1050,8523595838),(1051,8523595831),(1052,8188207181),(1053,6383316631413488566420),(1054,7248453700),(1055,1148524020670759074),(1056,123708212650120),(1057,9408852908468268966048),(1058,1103494072113733764),(1059,6510272582),(1060,46733271195701),(1061,10773348945742050795524),(1062,1148536116574019782),(1063,8523620407),(1064,130857387319462),(1065,5838921748),(1066,1153061708313116883),(1067,67624126308374),(1068,51682885394454),(1069,47832917008437),(1070,5839167508),(1071,1040444),(1072,47834259308599),(1073,123709488226454),(1074,1098995421160833157),(1075,117112082702469),(1076,8449559153044570308740),(1077,495453140528439366),(1078,2271904730338006202848682145497134),(1079,1153054010859307228),(1080,508967237945262128),(1081,69822218352273219801628804),(1082,127008761372838),(1083,127008023134358),(1084,8523726942),(1085,30830043654138991824912388),(1086,9445818439365111021737),(1087,1099002018432434381),(1088,8523726910),(1089,1099008066954502340),(1090,125908847075476),(1091,9408924967160811716770),(1092,130857387614374),(1093,1013431975707672733),(1094,1035953273654026336),(1095,9445818464106672685228),(1096,869296994543542434),(1097,30240126828564),(1098,120960574922900),(1099,8892344059559182409885),(1100,1153054011731607661),(1101,12819243073),(1102,262470492037476332793191841836),(1103,9408924976506190790818),(1104,824256599686299783),(1105,1098981675319402643),(1106,1098995419684708499),(1107,968383332164452484),(1108,100617260548159),(1109,1148524020133937302),(1110,851279847053607069),(1111,1098981675453816980),(1112,13758939272),(1113,7859069666459330330756),(1114,117111746961555),(1115,8523220013705227059332),(1116,1071983718196240553),(1117,855784546259771542),(1118,1148522920622260386),(1119,869296994006646920),(1120,116010759012502),(1121,46733808001044),(1122,69823350874141),(1123,1144045712428294318),(1124,8892402623948336406704),(1125,9002970478057132277917),(1126,9224371956933029240979),(1127,869294245496037512),(1128,9408924951217222000800),(1129,10939973686),(1130,1085473624411127944),(1131,7584129084),(1132,9003029042996780351666),(1133,117111746961556),(1134,132506252247176),(1135,125909249728676),(1136,8523358256),(1137,32039670540121858879045636),(1138,314470321470438058718614994988),(1139,9003092097790079762628),(1140,1080994216388403336),(1141,32989040255012),(1142,17282012711237326575327518455906025508),(1143,508963939275997220),(1144,792726454156796037),(1145,69823350890544),(1146,869298644079460514),(1147,9224471039422762541239),(1148,734156016010969188),(1149,1040492),(1150,8892344059559316570269),(1151,1080989267109191734),(1152,9408924972108614131874),(1153,1153054011731607725),(1154,9445818464106672947404),(1155,1148555905367113890),(1156,62128917299217),(1157,98966516178965),(1158,1941626),(1159,1099004218327728250),(1160,5704671252),(1161,46732801245204),(1162,869298643609600157),(1163,1548410),(1164,9003029041897000100018),(1165,5704785973),(1166,8187912261),(1167,9999917124),(1168,1098981675453816996),(1169,9408879909722651959458),(1170,633898146602478983041023729786),(1171,46732935602212),(1172,9003042535651304448173),(1173,1148555359906676799),(1174,7248453652),(1175,508966138500915268),(1176,77378373722804218773110941),(1177,72846082535909922618753184),(1178,5704744980),(1179,5704810556),(1180,450580),(1181,382843355278901268),(1182,1098977826827509908),(1183,46732801359908),(1184,8523276326),(1185,117658147283078),(1186,77378373754332164943773841),(1187,1013431976714281105),(1188,64381941429492603098791988),(1189,3691397158),(1190,1040437078246555702),(1191,9224241334949502181530),(1192,1220630),(1193,4362526758),(1194,30240126844950),(1195,139652338819167),(1196,45633423851542),(1197,391851654179504150),(1198,1031448573777313925),(1199,8188207205),(1200,3556835333),(1201,1148548761762357311),(1202,6510272592),(1203,491571),(1204,4026966036),(1205,77378373745326065200660625),(1206,1144031964371361887),(1207,9224471039422963835027),(1208,122060220833942),(1209,67077793030189),(1210,73751559406503730701631636),(1211,1040481),(1212,887271255979106364),(1213,120960574455877),(1214,4362510384),(1215,1098996520874180756),(1216,4362469405),(1217,8523538497),(1218,77380661164111952100982929),(1219,1153054011731583152),(1220,14362796195),(1221,4058752127208035762198),(1222,9408924975956904779938),(1223,819740899793092629),(1224,5839167517),(1225,1085473625552068770),(1226,572024230469492830),(1227,14362534021),(1228,9408924972108614082722),(1229,633897844481704544924962390160),(1230,1013428127752904902),(1231,123709756727494),(1232,1026940575633997924),(1233,118210789040275),(1234,75566165729127526413295666),(1235,9408965501208202059959),(1236,8043748802220791185540),(1237,9003042556540749717573),(1238,495453140528439334),(1239,77379554359460933263442077),(1240,7342628397935618048132),(1241,815232903998668901),(1242,633893310382804293647429370012),(1243,9372026980363782176934),(1244,314470321470415540720478142508),(1245,77380661294713593589498018),(1246,1148544913941913775),(1247,69521019978091384634785926),(1248,572019281996062758),(1249,8523538487),(1250,1324087980348203017),(1251,123709689569415),(1252,4686026999605779816518),(1253,1153045213960839328),(1254,9445746396066401747101),(1255,67077793423420),(1256,35737685041172),(1257,12818833502),(1258,9445863475360914858144),(1259,77078245444448234050519202),(1260,1040435979809603759),(1261,53881573171255),(1262,114362497957957),(1263,1148524020133937318),(1264,103366240837765),(1265,7674737339758034337924),(1266,9445881516151260635312),(1267,8523538494),(1268,103366241058837),(1269,127008760733831),(1270,9408852910117267865652),(1271,124807187701924),(1272,6308945939),(1273,124806717800596),(1274,1153054011731746992),(1275,1148541614467629206),(1276,1085491219550183581),(1277,9445881518350417797303),(1278,8855473082259450224692),(1279,76775792421428668772040852),(1280,1031441424804364421),(1281,131403921899695),(1282,1085498367919530160),(1283,127007552766087),(1284,1148541614467727510),(1285,14905446628856175190060),(1286,51682885427219),(1287,9445602261084432236694),(1288,9003042556543770403012),(1289,468430992873930790),(1290,1148524020133961878),(1291,140200685887542),(1292,7859209291242790887558),(1293,62126769553453),(1294,1153061708312854707),(1295,1085494519158923462),(1296,1085494518889906311),(1297,114362363740231),(1298,819740898450972726),(1299,77380661380303427791585442),(1300,9445881505698315427862),(1301,139650191073343),(1302,47833118335029),(1303,62126769553425),(1304,959366238378991749),(1305,1080989266974941236),(1306,1144046262049292393),(1307,1080989267109158966),(1308,131956832239721),(1309,98966516015165),(1310,63777589254200074196631684),(1311,66498779337645340180627590),(1312,4362526749),(1313,1157565304919687264),(1314,1098981675319574661),(1315,1747442840008957956),(1316,59380608049188),(1317,5704810525),(1318,7248240693),(1319,968389378672681031),(1320,18777495598732707710884520403124232236),(1321,1787965339640979460),(1322,123314603042287727034376258),(1323,64079746868077093224218708),(1324,794715),(1325,62129588469808),(1326,5704491030),(1327,5704704029),(1328,59929088598036),(1329,486445941139087381),(1330,4161200147),(1331,696339),(1332,47833453936695),(1333,1315079681447600149),(1334,990910129817165981),(1335,140202162667727),(1336,1148538315932745878),(1337,2150183031687485842189613885603844),(1338,8080475631340185878675),(1339,981897982156210240),(1340,69822679752751),(1341,1144034165945630846),(1342,7674638256169058181253),(1343,7584096333),(1344,5704925237),(1345,76775201828339497806086180),(1346,104466155495590),(1347,968383331761438748),(1348,76774722469722402436710526),(1349,4161200178),(1350,47832447107091),(1351,125351909720131),(1352,3984784978887804551196),(1353,72543814187520866819375264),(1354,62129387118628),(1355,144294678971646624732480153884450944811036),(1356,9408708777335999340706),(1357,107),(1358,77077322904560024413290656),(1359,491579),(1360,483357),(1361,69827176046639),(1362,696387),(1363,864776896066879509),(1364,72539681652918763341316112),(1365,127008492937426),(1366,3099395315889445421062),(1367,77077913330981370322133154),(1368,468430990793400358),(1369,30239858483222),(1370,712724),(1371,57181383336013),(1372,532539),(1373,468430992873758767),(1374,67075914219597),(1375,32040260844939413081341956),(1376,468430992672825423),(1377,450568),(1378,9445881516150924902576),(1379,486445941273698372),(1380,9445881489759759950000),(1381,8523702366),(1382,2150158270771006118243477641109550),(1383,1148550411634622679),(1384,62129320009764),(1385,1040432130579267720),(1386,1085476375001964680),(1387,508963937866604583),(1388,8523358267),(1389,486445941139210300),(1390,108312969494662),(1391,572019281391935567),(1392,77078245412924138787963070),(1393,127008023158934),(1394,8523620414),(1395,1148550411634393254),(1396,14966317118),(1397,118210788319255),(1398,468429892288651341),(1399,4362461201),(1400,73752740119739232385466516),(1401,981897982156111924),(1402,5704917069),(1403,2271899778577775274351287710793772),(1404,13288669265),(1405,1148550411634622630),(1406,69823350833199),(1407,9408852905718818807991),(1408,981902380337037398),(1409,9408924972110560551080),(1410,1548415),(1411,1148548762098712766),(1412,118211594346631),(1413,959381083598143624),(1414,1220695),(1415,9002970478057266520221),(1416,959372835784401053),(1417,8188108877),(1418,9408879915220948369577),(1419,127008492937429),(1420,1837515932202229766),(1421,122060220211335),(1422,127008023117960),(1423,67077256552517),(1424,6510223439),(1425,127008694296791),(1426,508963939276161072),(1427,6510190609),(1428,1476534279),(1429,9003096601389706879145),(1430,134153036390452),(1431,1130537659036631188),(1432,959366236432547868),(1433,1098977825819983900),(1434,1080983771162443888),(1435,15053052129185513553986),(1436,69826371084375),(1437,118211795656837),(1438,114362967720069),(1439,884827),(1440,8523726935),(1441,127008492937239),(1442,13960265861),(1443,104465887043750),(1444,9002970490152766840979),(1445,77380661420845722727334094),(1446,936857587298787463),(1447,122060220588167),(1448,8523395679379461947524),(1449,68916594074382001775902852),(1450,745559),(1451,572017629976780822),(1452,1842000837849948164),(1453,89614560231444),(1454,5704925213),(1455,1712225),(1456,3837386693622905684015),(1457,571992890495377430),(1458,13503584177088541343783),(1459,98531513050719486512644174),(1460,33853944789819434383802372),(1461,6778691661),(1462,794703),(1463,463906499438460975),(1464,463901001544548359),(1465,17614360195764928077450771906454241284),(1466,468430992672694351),(1467,92919873732657),(1468,1098994319703179412),(1469,35738154803217),(1470,6510215247),(1471,869295345343258793),(1472,1941564),(1473,140202431144134),(1474,47832446869511),(1475,815248300919816325),(1476,6778691589),(1477,67077457584181),(1478,119859250946199),(1479,69826572509278),(1480,62126769537041),(1481,100066497404981),(1482,9445818459157528420528),(1483,4169432590549506334773),(1484,131956697530473),(1485,131404995559591),(1486,1013428127954018461),(1487,15089914069593136472110),(1488,633902378027445676620377243712),(1489,51682885673015),(1490,891820484869210132),(1491,131956831748201),(1492,5172492351217068816115931840487574),(1493,9003096601389706944685),(1494,118211795796118),(1495,815243902068105350),(1496,959366237707739270),(1497,633902378175100719843279036585),(1498,1040440377856041110),(1499,8486358058452854882472),(1500,2576128491667288936085707345477676),(1501,119860593524904),(1502,1022438075987951764),(1503,1035925232349929606),(1504,69520245214845237038596230),(1505,1153054011597529264),(1506,1031423832416821381),(1507,508966138433806372),(1508,6510305367),(1509,532525),(1510,62126769496081),(1511,1153054010859307168),(1512,712712),(1513,5839020087),(1514,134702926586022),(1515,5704802357),(1516,1085473624411127972),(1517,122060489285767),(1518,9224471042172816867506),(1519,1098999269653364869),(1520,9445746393866841620625),(1521,5704704053),(1522,9002898420463094104198),(1523,3557007382),(1524,4161200181),(1525,4362526768),(1526,9445881516150522306720),(1527,794711),(1528,1153045214363123867),(1529,15089819494548099997713),(1530,69826572509246),(1531,1031424932129833108),(1532,3691421725),(1533,1826913),(1534,120960574529669),(1535,1062975421309165732),(1536,35737685082148),(1537,1098995421161300116),(1538,140203236540623),(1539,1031424932129874068),(1540,9445881521099398504670),(1541,92919873962117),(1542,633898146307475206246034358448),(1543,1153061708514320560),(1544,423386197419933718),(1545,1013430876867518624),(1546,5839020054),(1547,9445881514501254799550),(1548,9445881516150522241214),(1549,981901280825409620),(1550,77378373745326065670439072),(1551,1031430430090764457),(1552,125908377288852),(1553,1085494515534733448),(1554,4362584117),(1555,47834460635158),(1556,4362526773),(1557,1076417492459208774),(1558,8523276341),(1559,122060220809351),(1560,2150170653798360943369593620054020),(1561,69826572509239),(1562,132505044287624),(1563,1076486769141743812),(1564,30830043577577798159613956),(1565,88859885128367218314625030),(1566,1040457421293019305),(1567,59243416400319521383055493),(1568,51682885484599),(1569,8855432568010047725680),(1570,8187715629),(1571,8523538514),(1572,12818325564),(1573,73752924623204367514050724),(1574,1035953270835454006),(1575,8523620417),(1576,572024230469492833),(1577,262463237744553761983627837444),(1578,968374537145360519),(1579,4362584093),(1580,1747451633954234372),(1581,1153027620231053373),(1582,824256599484784727),(1583,1237012),(1584,1122324),(1585,869295345141883030),(1586,14026547294),(1587,14966988897),(1588,130857387729111),(1589,815248301188522150),(1590,1004372544080191591),(1591,1153061707239112827),(1592,152464114477142015958780054190553332850734),(1593,1040457422433869993),(1594,8523595841),(1595,1071983720276615337),(1596,1085498366040055973),(1597,2435051291319650533380),(1598,1008926177124515936),(1599,262470492037476332790507159556),(1600,4058752127205888016406),(1601,122060220588179),(1602,96768366002309),(1603,116558701961237),(1604,4686022496006420889679),(1605,32644834507263269157642261),(1606,7248289845),(1607,990909029970133125),(1608,91812912341014),(1609,46732801130504),(1610,67623992074276),(1611,7584096273),(1612,34156176199688194714189870),(1613,968389378672943166),(1614,14905478176593689428021),(1615,92369446248509),(1616,25994783133581884581265412),(1617,1008905279020638229),(1618,4026966052),(1619,97315302416439),(1620,11878801470),(1621,134152566628500),(1622,468430992873914404),(1623,114362364010641),(1624,1080962874132307989),(1625,508963939276062756),(1626,2150158270771006118245676865765422),(1627,824256599484260375),(1628,32038674276312695781498884),(1629,124802153881668),(1630,14966317121),(1631,348491517758056674542501813002600841552034),(1632,1652879341253935148),(1633,5838905373),(1634,9408852893623184072861),(1635,1031427681043259561),(1636,88859885128368867582066694),(1637,51683154083866),(1638,1099008066819874980),(1639,869299743725289634),(1640,62126769496111),(1641,35737819324436),(1642,1324114369768120326),(1643,1040435979809603753),(1644,5192893615155299808382027172421801),(1645,8449478080004202184840),(1646,1842018981268070406),(1647,490925348289396781),(1648,4686022496006420889647),(1649,1080989265364328476),(1650,88255274419400942188396548),(1651,77378373722800370482413725),(1652,8523413676186859257991),(1653,1144037465016746079),(1654,1144000075715485717),(1655,1008892084881104917),(1656,1013422629388877957),(1657,269902967459890680502558244892),(1658,7121294493398921978018),(1659,58337423092961339508015254),(1660,69521130771166710578872454),(1661,1085494518957334694),(1662,7121298999746992775313),(1663,13959757893),(1664,4169459615997977010213),(1665,102266125434927),(1666,9002857884217687482516),(1667,4169432591651031146543),(1668,55012803184930330922893340),(1669,1013431426018943123),(1670,508966138500735024),(1671,382851049779789829),(1672,30830043577577798159638532),(1673,77379554359464781218594973),(1674,132506520756388),(1675,9445881521099398504543),(1676,99515735351397),(1677,129757741392005),(1678,1035927981732978822),(1679,64684541936387269961334918),(1680,797199263834374224),(1681,3726688205987186515988),(1682,262463238002884740209226858500),(1683,1153054011597365424),(1684,132504104542371),(1685,17614360195764928077432756408097587204),(1686,824256599484965011),(1687,633894820470041541673359917224),(1688,132506654990502),(1689,98966516179026),(1690,1153054011261837488),(1691,125909249466501),(1692,1040455772025315463),(1693,1080989269927731296),(1694,1148541614467727558),(1695,126459139391593),(1696,123709689569413),(1697,92369446412309),(1698,89620667342869),(1699,1035913683047981077),(1700,15089945617330784911409),(1701,124807321936022),(1702,1144040764491153513),(1703,1035953270701236276),(1704,126459139350633),(1705,132506654630014),(1706,1080990366486569012),(1707,9408920465212465315952),(1708,990909029164556421),(1709,1031448574247477381),(1710,12282257558),(1711,604181237950603209043914932356),(1712,508963937866588197),(1713,8744783610621226983590),(1714,92369446150165),(1715,69825095983126),(1716,756683909819277361),(1717,1076480171736342663),(1718,116011228913830),(1719,67706598199479964506792092),(1720,9002857884217955950761),(1721,77380661420846272550281435),(1722,1153045214564942031),(1723,633902377990588238712735776942),(1724,810733704968315012),(1725,1153045214564942029),(1726,65894242622850078675615876),(1727,5838921736),(1728,122601385541654),(1729,88258853317462864477716484),(1730,468430992874152015),(1731,8265123246852460290144),(1732,2292174748450641606618551853170694),(1733,104465885978647),(1734,4169432591651232735311),(1735,1085497266528452719),(1736,1842008535035191302),(1737,2679079),(1738,1031441426616467592),(1739,1080956829100482672),(1740,1035953271506542656),(1741,1080990364875956252),(1742,1080990367291875392),(1743,869295344739205256),(1744,1080989267780247616),(1745,13960249479),(1746,132505782591621),(1747,6752080350259759079511),(1748,1035927976698978364),(1749,1040435979809628329),(1750,1080995317645107374),(1751,1237141),(1752,864790092689801323),(1753,122060220833990),(1754,134705074331846),(1755,572024230268100628),(1756,5704687638),(1757,32039854985043497655132164),(1758,4169450606598088564753),(1759,137455329755299),(1760,7342659925882862485639),(1761,77380661420837475651690679),(1762,123709488251087),(1763,1153045214430683343),(1764,1013428127551381666),(1765,1153045214095073440),(1766,68010121102126211715580016),(1767,124809469681862),(1768,69822679662614),(1769,69822679785494),(1770,1148544913740849359),(1771,7932987261437885997188),(1772,279807394542320903619929587718),(1773,180229),(1774,217710416371758),(1775,67707705130236722323619988),(1776,117111747141780),(1777,1031441424804118661),(1778,477428294980567060),(1779,2150158271677774314969489882882095),(1780,968374535534575763),(1781,292768064330915862),(1782,32038969482773467121418262),(1783,122060220711091),(1784,8191322731717166416004),(1785,117660629770304),(1786,8892199938873414262946),(1787,42540184495342543738152331938033320096),(1788,4538408008819061309486),(1789,6494033129601170997381),(1790,77379554359468629844836509),(1791,117657878831238),(1792,73751596254952032952402068),(1793,15503769763),(1794,15503909027),(1795,15503482966),(1796,9408843898519966613556),(1797,1013431426018992285),(1798,1472735356159115308),(1799,10000105557),(1800,14228414551),(1801,55529968205861),(1802,15369674915),(1803,1148540514956050595),(1804,2150170653798176453410861072367660),(1805,5704417299),(1806,9408852904618971390112),(1808,12684271636),(1809,12684795989),(1811,9408852905719489896608),(1814,15504023715)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e4c0bb8c491a3d 0x3c43b386d505b2 0x11fc00f8175002a 0x15f45ff4b938036) (w 0x5cc4e786330e92 0x1b243ae861d02f2 0x6c00f80150d7a 0x5d40bb8c5c82f3)) (q (w 0x20e45dc4bff8eba 0x69418c80d3070e 0x1cdc5ff870f10b6 0xb8c3ae861d0ea6) (w 0x3c43b3817905a2 0xe1e00a801f0036 0x2a8c43884130a29 0x2e3c41c84c91772))) (q (q (w 0x58425c83870b3e 0xb8c17282d10e06 0x187435e86c902f2 0x1d143a987370eba) (w 0x54078876701f2 0x5e65c9801b003e 0x2e4c0bc81611c39 0xf420bcc0f90e8a)) (q (w 0x8a1c3c4b70962 0x3c43b381791986 0x384400d801f002a 0x5e470286de82f3) (w 0x2e4e00d801f002a 0x18243248dad092d 0x44c54589a505fa 0x7c32884f303be)))) (q (q (q (w 0x173412f82930036 0x3c43b380f90e8a 0x7c00a81790dbe 0x26965c98a170036) (w 0x1b5406b82d916b5 0x3c43b3873d134a 0x269600d801f002a 0x33c38184b9128d)) (q (w 0x13cc5c88b5b0dc6 0x1b5416c80f90e8a 0x1d9c0bc86df134a 0x7c00a801b01e2) (w 0x44c19286488e07 0x7c58b8dc50b8e 0x25c422781df0036 0x26942e6865109e6))) (q (q (w 0x7c00a81790dbe 0x3e43a287030036 0x269625882088e07 0x113c30a8dbf0c5a) (w 0x1bec5c7462d83ca 0x35c716873517ea 0x1c0c3ae862d0e7a 0x3e43a280f10ece)) (q (w 0x7c00d81790dbe 0x257c36340f1802a 0x1c0c3ae861d01e2 0x3c600f801b002a) (w 0x3e62478c670761 0x3c41b283630925 0x18b62648df082f3 0x19a2381c95108e9))))) (q (q (q (q (w 0x172250bc0c701aa 0x2d6e2ae85590452 0x17341b383630c72 0x21e25c9c0f1078e) (w 0x2e4c39a859f0c5a 0x1ad45b3462d81e2 0x18642394b938d7e 0x2ffe47389a09773)) (q (w 0x2682633c5cd0ad2 0x319e2b48c670c2e 0x257a68fccf5198d 0x18c07c4dad8be6) (w 0x5e407cc0f30246 0x31f41b2836306c2 0xf3431686db09e6 0x5e607883c1078e))) (q (q (w 0x123a07cc0f90925 0x3c41b2836302f2 0x110463083b282f3 0xecc20989648c5b) (w 0xd842e6862d00e6 0x2c0463e86c306c6 0xf341e083c702f2 0x2ad4580462d81e2)) (q (w 0xf341e083c702f2 0x2eca6dfc0c101e2 0x36fc23a4bb38ca2 0x18da6dfc0f106c2) (w 0x381625c802305ca 0x292431b827b0c59 0x1b1c2b4857f1c0a 0x1102316cdbf0c2a)))) (q (q (q (w 0x17341d783b500e6 0xf041e3836306c2 0x3ba702c6c301e2 0xd8423c8e050972) (w 0x18b46df827906ca 0x1af4580462d81e2 0xf041e383cd02f2 0x18b631686c901e2)) (q (w 0x18dc0bd82c71241 0x1c3c5ff857f1492 0x186423c80c110a6 0x173463386bd0d92) (w 0x2c041b2836106ce 0xf041e383cd02f2 0x5e6316876701e2 0x25a2316c26b0c25))) (q (q (w 0x30ba5ffc2e5019e 0x13b46174c6789e2 0x18a465f85589b7f 0x30242d986070c4e) (w 0x17cc2444cbf8c9a 0x284650888e69c0b 0xd26329843f0691 0x9ac50a805b13bd)) (q (w 0x147c1968338887f 0x41c42d867a8673 0x32e2083c293000e 0xcdc15b88ed03da) (w 0xc0068339067a 0xc65c48ed8a3e 0xcb45b040038566 0x18bc29742b38a3e)))))) (q (q (q (q (q (w 0x23b422d82b30006 0x2a42fe85710936 0xe28f811f018a 0x2a659a801702f1) (w 0x126e21789c70042 0x35622b8c3a1143d 0xdec434462f8086 0x916122891491db)) (q (w 0x3002476c8ed1841 0xb943904a1f84be 0x35662fa89ce96c3 0x7a2708c0c51871) (w 0x224a70ec7c904e2 0x28d44774e1f819e 0x29ea712c82b1032 0x113c43f84b11b8a))) (q (q (w 0x2e94575811e9c53 0x1b6c0718b6095d7 0xa0c44987ab1612 0x2baa5b0c0c1089e) (w 0x1e4c07286db073a 0x5ec714880f16c2 0x304200837b0c2a 0x2bae3fa8097007e)) (q (w 0x6da544c10f1511 0x12d400b4b619a72 0xe844ce4ba5897a 0x12dc25880168743) (w 0x127c248499d8c5e 0x20846a68cac9a73 0x113c0bd88771c53 0x1242715c3691032)))) (q (q (q (w 0x13f61df83c309fa 0x387e0a78e1f0e41 0x375c3d5817b171a 0x1b6a716c0430eba) (w 0x387c05a84a9185e 0x76c10082031c5a 0x186423687930336 0x1d746eb87ab02f6)) (q (w 0x38a270fc44f0086 0x38b640c849f162e 0x38be40c817b1c51 0x10341db81bf0abd) (w 0x1d447178b17080a 0x387c23b8e2d1352 0x5ec3ae8e2b06ea 0x10e0218369089e))) (q (q (w 0x1d463fa8aeb1c55 0x10a70fce291031 0x1fd43a880f312a2 0x2ef2021c77915d6) (w 0x1b6c43a849f015a 0xd402a81bf14f6 0xebc1da84270862 0x3534571839b162e)) (q (w 0x34e423a41bf946a 0x48c09280f30182 0xebc213843114f6 0x231c63c4751889e) (w 0x18645a44a3583ae 0xeac51a819b1693 0x1ac36d87510736 0xeae2278063006a))))) (q (q (q (q (w 0x2d240cd81f90399 0x1c820fcc19d0db6 0x12d43568ca5059e 0x62c317836f0f26) (w 0xf6410d81f9004a 0x14c4297855110d6 0x10c44108a7b0a3e 0xe2c1ca839b073a)) (q (w 0x209c1d583b50772 0x6fc40c844f02f6 0x1fd457587790086 0x20ac0bd8a9483f3) (w 0xeae568882a859f 0x6fc40c81f9059d 0x1fd457587790086 0x7dc0f8833c8087))) (q (q (w 0x22940d686da837f 0x1d7467a82a303f3 0x62c667826b0c32 0x1fd43bc875d030a) (w 0x1ab6290855c859f 0x17466b80b70db5 0x1d740c48c3d199e 0x2b405a814a816f)) (q (w 0x2de05b87788297 0x1d4606782e50505 0x339c1a581bd0689 0xd6c4234345999e) (w 0x57440786ff164e 0x2dc410834502c2 0x209c3ae819b032e 0x2d540bd87510e42)))) (q (q (q (w 0xfc435f40b78f26 0x2c9c42386630a0e 0x203c37f806512ae 0x209c0b0815d0246) (w 0x28d64018b550fc6 0x52c0a884a50271 0x76c1018a351076 0x1d4439080f3016e)) (q (w 0x314060817b1006 0x265c3c98c5f01a6 0x1e4c0bd8ca4816f 0x10c16780b7058e) (w 0x23f45f7880e816f 0x1bfa09cc8030eba 0x339c0ae89571212 0x20ac3ae85010caa))) (q (q (w 0x54410183448297 0x1b6c12e88a082a3 0x30401f80e30502 0x203c25c816102a2) (w 0x1c843ae81390296 0x4e60bd87930ea2 0x4e41008cf71229 0x1e4c3a887210eba)) (q (w 0x7e209cc77902f6 0x333c45d82a911ea 0x18643bc81850316 0x1fd43ae80b70272) (w 0x254468240b78086 0x33ac4f841398352 0x1f8c390867b02c2 0xeaa0a5c0431006))))))) (q (q (q (q (q (q (w 0x52c0618c3911aa 0xd2c0918ddb00c6 0x97410682410536 0x47c060828b1a0a) (w 0x4140bd87e30272 0x2dc3d580431006 0x11c0c6881904f2 0x1fd430c88a50db6)) (q (w 0x2c3414541398316 0x1864082829904ba 0x10c401813905fa 0x4e63fa80b70f56) (w 0xfac0a5c3d91559 0x2e1461188211c3e 0x47c09180c300c6 0x200c40c810502f6))) (q (q (w 0x1c841638e250086 0x4e43ae88f505e6 0x5ec05b87ab031a 0x5462298b488273) (w 0x30e40fccb850245 0xb8c1688b730403 0x23ac10b80c501a6 0x97c42d829b1126)) (q (w 0x1f8c41381390f26 0x10c401810502f6 0x18da05bc0b70f56 0x1de209cc2e70b0e) (w 0x63454140b7816e 0x23ac31987930be2 0x14a431b420382f6 0x18cc2f88532859f)))) (q (q (q (w 0x1a2c0fc8cd4868b 0xc1417f829b03aa 0xd121d5c1050532 0xeac16e858b059e) (w 0x232c39042cf8aca 0x18643e082c705be 0xb3c12e882d0f26 0x1e4c0c68819104e)) (q (w 0x1fd405b87c1143e 0x1de40bd80431006 0x14c42c48aac859f 0x20642fc82670ffe) (w 0x2e1408f8793031a 0x5ec50f87790246 0x10c40182cf020a 0x22721a2c0b70f82))) (q (q (w 0x162c2c483ab1b0a 0xa6417f83051492 0x1f8c4138bc9068a 0x1e4c0c68819020a) (w 0x200c05b87c1143e 0xb3c3bc817b0086 0x30dc0e185e8868b 0x150c70f836911ba)) (q (w 0x162c41583ab0872 0x2064413857d0afe 0x1f0450f8793031a 0x5ec0218803016e) (w 0x70e1a2880f0ef2 0x80c1f582dd0755 0x63440c88270386 0x2dc3e08a1f0f26))))) (q (q (q (q (w 0x1de40bd80431006 0x1dd441541c3859e 0x12242bf83690716 0x17e42fd87ff0a62) (w 0xb3c1a2880f0386 0x287c3c9818d1032 0x200c0bd81050ef2 0x70e05b87c10086)) (q (w 0x286436d845308f1 0x10e446e83af00d6 0x1c82101c6190eba 0x90c19e872305be) (w 0x141a167c75d0462 0xb3c2f7841312ae 0x1f04101880f0cb2 0x14c4101c3690f26))) (q (q (w 0x36aa167c5f904ba 0xb1c1678d4d1892 0x18640c58b0d115e 0x1f04401817b0f26) (w 0x2ca411f42cf8a4a 0x754334869d0206 0xcf419b82110d2e 0x98414180d3068b)) (q (w 0x1de416782d904c6 0x200c0bd87e3104e 0x15fc2c5882b0f82 0x1eac05b80430fea) (w 0x3292167c57d0386 0x1de40c6879305b2 0x1f040bd82cf1032 0x186458742cf816e)))) (q (q (q (w 0xb1c16f87930e42 0x17d416786331716 0x1eac05b87c10fea 0x2c3c39042cf8386) (w 0x70c3d582c705be 0xb3c60087930c32 0x1fd405b87c102f6 0xeae05b87c1067a)) (q (w 0x70c3d582c7115d 0x30043c980eb0c32 0x2dc3e0817b059e 0x80c70f45078fea) (w 0x6340c58dab1c4a 0x9ac19b82fd0ef2 0x5ec1678c010f26 0x10c05b87c10fea))) (q (q (w 0x141c2be81c30f56 0x20840318c228407 0xb1c1f58e2517a2 0x63445788190e46) (w 0x1d7407582030ef2 0x30043c9826b0c32 0x1f043fa817b059e 0x1eac0218803016e)) (q (w 0x1cbc1a242038386 0x20647128d4d0b9a 0x1f8c413818d1b56 0x1de419b82fd02f6) (w 0x2ae455a8ddb0186 0x80c39082df01fe 0xb3c60087930756 0x2dc3e081c30f56)))))) (q (q (q (q (q (w 0x10e021880302f6 0x1dd205bc4ed0f2d 0x12d423b41c38736 0xee421788e88407) (w 0x11da167c37f1a36 0xeae30c845301ca 0x2c601f80b106c5 0x1422283c64d1589)) (q (w 0x164c693452995ea 0x11d43a180ee8a63 0x14ce1ba84b7191e 0x161e1df83c90985) (w 0x19664d48395002d 0x1bfe2e68b171aa9 0x127c20283df15e5 0x1cbe2588af2880b))) (q (q (w 0x7a241dc99b0c89 0x2b045c948a1845a 0x4407748bb94fe 0x10ac21a8af29197) (w 0x24261c5886a91d3 0x17bc2f682071141 0x1e9c3bd48a18572 0x1e2c3c88d551386)) (q (w 0x167443c47a789ce 0x1e9c12989f512af 0x2e3a4cdc75f09ce 0x194c3d349a989ce) (w 0x326431847a79336 0x18744cdc31d062a 0x179412385ca946b 0x23c612888f094f7)))) (q (q (q (w 0x2a0e2bf8563158d 0x89632282250699 0x241a556c91506a1 0x17b457985bb0a62) (w 0x18a43138993181e 0x37d41a64aeb8e52 0x12dc27a8af2961f 0x29ec2f74b49893e)) (q (w 0x24c4122896a94f7 0x24c6129875e848b 0x25ae440815510f1 0x2fa5c9c4311729) (w 0xdd45794bc984ea 0xe840e18b231847 0x21fc3974c79889e 0x353c30a8401007a))) (q (q (w 0x2bca01ec44f18f2 0x220a1c0c6150702 0x18c091472f8b1e 0x21dc0798b1d1107) (w 0x2c5c2648c65089e 0xe0263cc0df1a9e 0x28cc37f83a109da 0x1e1c01e87911aaa)) (q (w 0x355201ec44f18f2 0xeb423a46ff8872 0x31e65af8786875b 0x2bcc25989910e0d) (w 0x1e0c1ef8785084a 0x2c8c579499198f2 0x1bfc4c88ca5884a 0x2bca37fc3df18f2))))) (q (q (q (q (w 0x1bfc1ef84b1084a 0x185429088e68dff 0x1bfc63c499186f6 0x25964b287868dff) (w 0xf7c2098af3084a 0x31e62028b170f0a 0x1e1463c84b112c9 0x25962028413162e)) (q (w 0xe6c25f84a1091d 0x1e0c35e8785194a 0x10161ef840512ca 0x20b2250c64f1811) (w 0xc6c44049659476 0x49263cc9fd1813 0x16141c7854d0d4e 0x17dc224863112be))) (q (q (w 0x4e423084650be6 0x1e0c383890b1542 0x2bcc24c84b10966 0x1e445af8787084a) (w 0x1e2c37f83df0efe 0x14243c34405880a 0x101620984050872 0x100c353c8551099)) (q (w 0x15fc6de46ff880e 0x82421d87890dce 0x21362b384050826 0x4ec16f890b1269) (w 0x1460288b7099d7 0x117a5b8c02f0d55 0xe2c2a649dd93ba 0x33de22185f7091e)))) (q (q (q (w 0xe6c29082290ab9 0x68a2e2c5c50b92 0xc1c3bd4d0580a6 0x146420285169a37) (w 0x9cc08782a69a4f 0x1ac1cc8d949a73 0x114c071847a9b0b 0x124a6cac61506f6)) (q (w 0x1dea6dec44f073a 0x13245848df5906e 0x382270fc44f185e 0x30bc70f87931162) (w 0x113c1ce8dbd00aa 0x13cc3288d269163 0x382622d8cb89b7b 0x2bca4a4c0e91291))) (q (q (w 0x1e1c2788e1f896e 0x308a712c49f17f6 0x389423a84ed09e2 0x389628287869847) (w 0x1e1a611c4c91846 0xcb431e4e2992ee 0x147c2c489b9113a 0x1e343bf80970f12)) (q (w 0x17aa715c03d0c3a 0x16744fe86531262 0x15f471584e110f2 0xb4c173877d11f6) (w 0xfbc383885f1476 0x2bcc22783a10f16 0x38a420284b90962 0x12bc05a83cc9263)))))))) (q (q (q (q (q (q (q (w 0x38ae227865906fa 0x17fc6da8491185e 0x1ca4498847708ea 0x2254498cc23089e) (w 0x308c25b8e289847 0x113c27e49319262 0x6740b644fd8c72 0xaac0ce8a129847)) (q (w 0x20d417e831b0ef6 0x1e2c1c584910992 0x21dc21785330c0a 0xe043c4803d10fe) (w 0xf0c22783bf09fa 0x22c44a443818276 0x36bc49883810e0e 0x6446543819262))) (q (q (w 0x47c079897089fb 0x2fec299c9310182 0x13b42788af29197 0xe0446587870a66) (w 0x7a40c380448703 0x232e3138b4a8a67 0x10bc652843915e6 0x19446d985130806)) (q (w 0x100e1c0879309e6 0x11d42ff83751c55 0x22c4247894908ee 0x24c6227872912e2) (w 0x32d2509c1ef1bd9 0x2ae419d833d0616 0x32d60af8514994b 0x275a6d7c3690e05)))) (q (q (q (w 0x2944652489f913e 0xcdc2ce896294a3 0x1e2451d886b0c6a 0xe043c984011262) (w 0x24c601e8b170f16 0x17224b1c4b11c3d 0x375c571422d845a 0x107c03c45c986fa)) (q (w 0x19d4044809d0136 0xc043f886970cc6 0x314a03cc23b0616 0x22628f8abb02e2) (w 0x18dc2f880511bb1 0x159c3ee80c90c6a 0x88204dc2e504be 0x44a110c2b903f6))) (q (q (w 0x180457d467588ae 0x34c014889295f7 0x33c3894dd992c2 0xdba714c7851c3f) (w 0x3ec692436f8056 0x3ec3314d2581ea 0xc0433340f581ea 0xe7c3de4e2b8616)) (q (w 0x236622c88d89c5b 0x22ba22cc4590c55 0x2e414842b98572 0xae630b80b30572) (w 0xb0c45780ad0521 0x148415c8613057e 0x1c4215cc61704d6 0x248215fc7b105be))))) (q (q (q (q (w 0x7a40c98539040e 0x7c30b85210366 0x9ac69642c38572 0x81c147462b8586) (w 0x34b630b81930a72 0x18ac6968a0303d1 0x7c15c82c30ab6 0x220215cc26b0a42)) (q (w 0x34dc1b142c3861e 0x156c2ac8175036a 0xd82315c2b90a42 0x34b429e80411c5a) (w 0x185c13585210326 0x6d46744d2d8572 0x1b0a674c26b0a42 0xae4674887390e6))) (q (q (w 0x309a674c5211a6e 0x380c1c58881196e 0x3c447c87410e7a 0x18ac2ce8ce902ea) (w 0x18ae13585430a4a 0xd8247cc6171755 0x1b725d5c53d12ba 0x2eac0ca86dd82f2)) (q (w 0x34dc4394bab8c2e 0x14843158e151c5a 0xe8c3de462b8572 0x5c2da85988f7b) (w 0xd8456e83850a72 0x14f22dac6170a42 0x7a448c85b50d96 0x156470181b31a5a)))) (q (q (q (w 0x185c135855d187a 0x148431587bd0572 0x1d620d9c62b0736 0xe1429f42b981e2) (w 0x312a1c2c617032a 0x24a22dac6170326 0x18ae30b8ccf11ea 0x9ac49e87e113fd)) (q (w 0x38407386dc8d97 0x246645e8a8490e7 0x1dac494c6bd0ed1 0x2a1635e878493ff) (w 0x12d427e4c278f06 0x312e228847908e6 0x32de25884b71775 0x33a61ba84310771))) (q (q (w 0x18dc10883d71139 0x2f2c55c833d066e 0x33ce1578cf29a5b 0xe4e1c98d9319a9) (w 0x364e3c4872b0f21 0xa6c24483f70725 0xe4e2fc85f70532 0x4925f0c16317c1)) (q (w 0x9bc0bc4e03819e 0xa1c30b81950516 0x5cc5ec87249c5f 0x3c43ac8e3182ea) (w 0x3c46a987589c67 0x38ce719883e9aa7 0x14d471ac6190e51 0x1cc271bc337184a)))))) (q (q (q (q (q (w 0xb6471a4e399892 0x1cc471c85358a6a 0x16e41ca86a69c6b 0x13cc2898e0b1c73) (w 0x3c43ac864d0872 0x1d246a8808881e3 0x31c06a828f0c2e 0x14a41f98de50182)) (q (w 0x1d1419d85050a12 0x8c35e86df01e2 0xb6416f82dd0e52 0x5dc00f82c7059a) (w 0x1cdc0b9801b002a 0x18e46a9874d0ea6 0x1cf439882fd1892 0x2d9443547379c6a))) (q (q (w 0x14c083474982da 0x29a4429829d1bb6 0x18545ee4107820a 0xa6466a829a8ea7) (w 0x19442798d768eb3 0x2c565bf8325162a 0x186c2f88c2b0c95 0xcd40f886328c97)) (q (w 0x87443c41f185ba 0x8ac0474335906a 0x8ae32885c2811f 0x22922e1cd290571) (w 0x5cc05848a58c32 0x252607589488163 0x35ea5b2c2f11ae1 0x3b46f14bdd896e)))) (q (q (q (w 0x31263138dc29857 0x1bfa694c4551b7d 0xc8c31546ff89f2 0x228611088a08c57) (w 0x33ca353c4f90d4d 0x15bc2d64cf38ada 0x35c61e88dcc8b5b 0x37aa365ccab0d95)) (q (w 0x74c6f34d77860a 0xb3e03882ce83a7 0x37720e9c1d318e1 0x15940b84c719536) (w 0x34b654d8d2c82e3 0x2252044c5650111 0x88c0484dbf81c6 0x31aa048c0a3013e))) (q (q (w 0x36ac18f8ccf1122 0x141a111c5c3035e 0x1340914c6b8872 0x1116222845e9b87) (w 0x335a6e6c0d71225 0xd403a4ddd999e 0x118454d8b709bc7 0x15b46d84b7188be)) (q (w 0x1cbe1bb872e9b63 0x35ce32686271ae5 0x37b253ac27314e9 0x260c3b14de785ba) (w 0x382e06084609bd7 0x2dea71ac8bd144d 0x92c5e14e3b85ba 0x1cdc45e4e3d8b22))))) (q (q (q (q (w 0x26642834e3f9c66 0x390e2ce8b409c83 0x181c483821f0ab5 0x290c41f8646843f) (w 0x391e0f781c09c8b 0x35c2724cc9911f5 0x70c2b88b2306ee 0x40466e45718b9a)) (q (w 0x14ba725c1250246 0x171c4eb4e4d83da 0xa8a727c1db03c2 0x37cc3d84e51999e) (w 0x394e1bf853c9be7 0xac615882af0531 0x30ba72ac52110e9 0x38c3eb4e5789e6))) (q (q (w 0xfd41f988788faf 0x7dc2c28a9687eb 0x2a5e31a86310562 0x396610b821d0aa5) (w 0x396e1d783e30579 0x17f272ec4b917f9 0x9940558a65056e 0xf2c33f86670cba)) (q (w 0x32b4563802d03ea 0x222c32c40ab8a3e 0x269622889a4856f 0x73a399c0710e65) (w 0x4643324e5f831e 0x20ec4ea82588ccb 0xc941a9834f03f6 0x20ee3278ac484b3)))) (q (q (q (w 0xa9a4eac5ff165d 0xe641db4ac584d6 0x39862b28ac6965f 0x367a731c31b1515) (w 0x22446fd4d9f835e 0x33026fdc31f199e 0x25c3c487490566 0x3cc1c5811f0182)) (q (w 0x2c5c248848f0f16 0x2ae428284c907e6 0xe0401e85091796 0x33063c1878d089e) (w 0x39966608bef0f09 0x399e2c5845b0381 0x22c64588949012d 0x2bda36cc8250db1))) (q (q (w 0x1b5e35086d70e92 0x14746bc803f0a7d 0x1854458809706f6 0x257c2e7878916ce) (w 0xf5c35f86b50dae 0x18d431881f70afa 0xe0423f877f0f1a 0x2a2c3bd453f807a)) (q (w 0x17d432582fd064a 0x1e2c1c584cf0a7e 0xfcc58b8971091e 0x113c5fd85050a12) (w 0xf61c08793007a 0x260229fc64d10dd 0x38144e746d78476 0x1d2c442804d0f12))))))) (q (q (q (q (q (q (w 0x2ad45e886970182 0x8d411c830101fe 0x1dfc3c6898118ae 0x22c63488a46904b) (w 0x25261ea8b3f1139 0x273e2bf8b3f14a9 0x13d4613887f15e5 0x1914324860909e6)) (q (w 0xc943288c4913f6 0x2274310895e948f 0x11d2734c57f167e 0x280c5db43838706) (w 0x39b61f0853a9cd7 0x227259ec0711679 0xf2425f4e6f89b2 0xd446f4e71877e))) (q (q (w 0x19ea739c60d10d2 0x163459f4e758eb6 0x302a368c6d1077a 0x6fc0e04c0b830e) (w 0x23ec67986349cef 0x390c4284cf38c3a 0x28ec19b4e43835e 0x390c62e4e798efa)) (q (w 0x31763c9875f035e 0x175418e83151291 0x364c6448e670c7a 0x147430e859d0afe) (w 0x21d445c87891466 0x1dfc3c6839b18e6 0x31743c881af0f0a 0xe6c45c451d8f26)))) (q (q (q (w 0x4441d18bb490eb 0x94c69c8c850ece 0x167416143a3835e 0x14741d1877d10ea) (w 0x1d7c3c98c5d0f0a 0x6bc60588b68747 0x14761d18729009e 0x71c56981ff03b9)) (q (w 0x6bc61e89230312 0xcec0318b7683bb 0x335c3be82fd0246 0x302c3b3827313be) (w 0x3cc0ee87011246 0x6bc1d187290a3a 0xe8e032866283bb 0x312228ec06317a1))) (q (q (w 0x241c47b47018ca2 0x13cc712487583d2 0x7743af48b98992 0x14a4737850483bb) (w 0x68a47bca591572 0x353c28f89ad02e2 0x17fc3038b2b0f12 0x1924323875f0b3a)) (q (w 0xa4c3c682fd0616 0x1e2c3948e3503d6 0x2e24044492383ba 0x1e242c88bc29293) (w 0x248c19d82311292 0x1dfc3c68ab914ce 0x38d40f581dd0f16 0x2812491c7290c9a))))) (q (q (q (q (w 0x16744a4c8fb0afa 0xc3c47082311102 0x1e4a491c9230f26 0x248c26484f318ea) (w 0x136457786c49247 0x296428288f70a12 0x1e34502cbcb0a52 0x248c3c385cd0efe)) (q (w 0x85412b86309247 0xacc19d858d041e 0x2ae45e5889d0616 0x1e1a12bc6a10d9e) (w 0x248c54246cf97de 0x2f2c11a88f69247 0x141453f84d9194a 0x1e443bf878d14b2))) (q (q (w 0x182449548f79246 0x8c41178a6f0676 0x1ec53e809f0122 0x1be0af843b00de) (w 0x28bc3f883a300f1 0x299c03786e71c76 0x33ac383877f0f1a 0x117461388b90f22)) (q (w 0x320c5a78767004a 0x309c45c88f70f0e 0x1be22e81dd1246 0x1bc3c989fd0585) (w 0x1e12037c1dd1246 0x1bc3c183811306 0x1ee11a8ca480f3 0x1054267841b14a1)))) (q (q (q (w 0x330428285091796 0x1e3455c8bef0f0a 0x34b4284422f8efe 0x8ba1c0c2df0587) (w 0x154a117c78700de 0x396419d820f042a 0x38140aa83368aa7 0x371451d87850c6a)) (q (w 0x1e0c11789630972 0x4240d1415580de 0x1e1441c81eb1c0a 0x17fc49888b113ae) (w 0x2cfc5e384730062 0x86c2d083690ba2 0x21ac395857f0b3a 0x353c3c8851f02da))) (q (q (w 0x554104853f0f12 0x1324149877f0f1a 0x1e0c03c8793045e 0x7743c5872900de) (w 0x147c6d7872a8213 0x82429f87890f22 0x37e4326879082ab 0xcdc17e82110c8e)) (q (w 0x22e630d877f067a 0x12e451d86350c6e 0x36cc3c2848302aa 0x1e2c084838b07ee) (w 0x1e4c11784c903ba 0x426037878300f2 0xe2c6e289631261 0x1bc3c184f3091e)))))) (q (q (q (q (q (w 0x55611780790f26 0x31821fbc0ff0915 0x10141d884838182 0x23de104837b1842) (w 0xfdc1c5851d0761 0x14760aa81090f0a 0x12e451d88b90c69 0x147c6c98e610a7e)) (q (w 0x21343c848b98f12 0x22e41b4851d0872 0xfdc1c5838d11ee 0x1e43c9806f0f06) (w 0x5543c28109045e 0xd6a28ec1dd0f16 0xf4c245884d9bb6 0x13d457980ff16aa))) (q (q (w 0x1e144f8851d09de 0x7743c5878d02aa 0x42411780790f26 0x114447483b680f3) (w 0xdec45c87928213 0x271c1d8898306d2 0x12241c6838b08a2 0x1e1407984870992)) (q (w 0x1e2c03c8443089e 0x556037878303ba 0x1c1c51d84051049 0x1d9c1be8e5d0762) (w 0x114c084879102aa 0x1e1407984890716 0x1e0c03c8443089e 0x426079888300de)))) (q (q (q (w 0x5560088071137d 0x5543b380571181 0x1e422981dd0e52 0x556084806f0f06) (w 0x184439489b1076d 0x114c3b389c702aa 0x1bc3c1807908a2 0x39744548e7882ab)) (q (w 0x1e4308833302aa 0x8bc084806f0f06 0x140c1eb863080df 0x3fc4f8884c80f3) (w 0x1e4a084c4d5108e 0x1e4426d875f11a2 0x1bc3be8c970a0a 0xbc377863682ab))) (q (q (w 0x1e441638937126a 0x140412888d11526 0xf43c181550dce 0x133c26c8bef0f0a) (w 0x1bc3be84db0f26 0x22ea0aac5050ebe 0x18c436285670b9e 0x14242f985f715ea)) (q (w 0x1e2c3bf878d1a66 0x554373815d03ba 0x2fbc3c2803d0f06 0x133c26c806f0efa) (w 0x2bac41441558a0a 0x136c3c887930c9e 0x141464b84130992 0x1bc3be81550a12))))) (q (q (q (q (w 0x8be0388e5e82ab 0x12b228ec7a70f25 0x81c31988870be6 0xb1c2f780ff0afa) (w 0x1e4c6248ac911d2 0x77439482530f4e 0x1e1c037877d0ca6 0x2492256c75f02aa)) (q (w 0x18d431882c70afa 0x1874329875f04a6 0x1bc3be81550f0e 0x2bcc2c985ee8ecf) (w 0x2e8419286490b72 0x269c314899309e6 0x23a439484ad0f0a 0x194c3b387931892))) (q (q (w 0x5543c3806f0efa 0xbb41228258895b 0x10bc42142458ca2 0x349c27a8af312c6) (w 0x391c2eb42598ca2 0xc5418e8c99113a 0x2fd441c84e109d2 0x1dfc3c6861d13fa)) (q (w 0x12b46aa87910f16 0x242c62f476783ba 0x194417687a78aae 0x13243b38793064a) (w 0x12b422e8c270e52 0x1bc3be81550f0e 0x13cc3d347678ebe 0x1e4c192865105da)))) (q (q (q (w 0x1ca43af8767171e 0x1e44037877d0f16 0x774256845d184e 0x2c52176c1550f0e) (w 0x269c57f860b072a 0x100c6e289628ecf 0x1bc3be8403889e 0xbb43c181550f0e)) (q (w 0x2ce441c88b08f4f 0xc43c9861d13fa 0x11cc5e38d8d1766 0x1dfc3c6872b06d2) (w 0x147c3d387851aaa 0x1df42bf81dd0f16 0x8243c4875f00de 0x5543c382ed0f06))) (q (q (w 0x1e4a104c4ad0f22 0x2dfc2e38a471b4e 0x1e44037877d0f16 0x1e140ee84ad1aaa) (w 0x258c10486110f4e 0xbb43c181550f0e 0x19443c948258ebe 0x121c26484e70a26)) (q (w 0x1094104844301fe 0x1e1c3d38785104a 0x826037877d02aa 0x18a431a889118b5) (w 0x18a619288290c36 0x144431489a90f25 0x1e143c887290a16 0x7743c584ad0f4e))))))))) (q (q (q (q (q (q (q (q (w 0x1bc3be81550f0e 0x96428e42098412 0x1df40aa87870412 0xbb43c181dd00de) (w 0x20941e487a70f0a 0xc14333406f8ebe 0x18c42f98b7082ab 0x25a104cb3f03bb)) (q (w 0x966037877b010e 0x227407e8ab31949 0x1e2434c89ce85db 0x2f2c732825919a2) (w 0x1e343c185091572 0x1b3c3c2877b0efe 0x9663c3877d00de 0x14241f98a5905d9))) (q (q (w 0x1e3455c85291796 0x1dec12c8e250efe 0x96603787870efa 0x1e2c2fd839b13b9) (w 0x48c0258c810536 0x173c2e98a730202 0x1cc209877f0afe 0x3543af8c970dce)) (q (w 0x14241f98de5018e 0x1dec294878d1c4a 0x96401e878300de 0xbb636787850f0e) (w 0x2a544e7845b16b1 0x18dc10485f10ad2 0x379406a82ed0c62 0x1e34294850907e6)))) (q (q (q (w 0xf43c18e250efe 0x1e1c12c86cf0f0a 0xef45f986c48413 0xfcc6f284cf01fa) (w 0x1e0c10485290a12 0x1dfc3c68259007a 0x1e143c3806f0ef6 0x20ea01ece250d9e)) (q (w 0x31043c2420984a6 0x1bc3bd84c909e6 0x1bc68d4259807a 0x20b407e8de685db) (w 0x1ca451382fd095b 0x1bc3bd877f0f1a 0x1df401e84f30c9a 0x147602b81ba8a23))) (q (q (w 0x92c0c481c7039e 0x36cc72d85128b9f 0x353c435838b0872 0x1bc28885cf0f12) (w 0x16ec2ce864d0ebe 0x14463c5803d09e6 0x30dc43783750fa1 0x1af43c189630872)) (q (w 0x19342dc85110f0a 0x32a44fa4511807a 0x144401e864d05da 0x329c3bd45118efa) (w 0xf44a4877d00de 0x22022e9c5110f26 0x1e4c18485d30b3a 0x1bc3be877b0a22))))) (q (q (q (q (w 0x86c5a1829c8a23 0x20d41fe8ab90b5a 0x1e1444081f1197a 0x1dec184861d03c6) (w 0x150c037877d0b9a 0x32a42f641e38a22 0x35cc2d988e905da 0x14440f187930c9a)) (q (w 0xf20f1c03d0efa 0x26342f641f18806 0x1ca420289630b72 0xbb601e81e30ca6) (w 0x78c32984f51ae9 0x194c4374403807a 0x3352288c03d03c6 0x112c1e9868b06b6))) (q (q (w 0x122c2438af30cc2 0x13bc12c8a0d1822 0x376c5c285110992 0xf43bf878d0246) (w 0x1e1408282ed0806 0x1dec3c981e303e2 0x93c4fa42ed80de 0x16e427a8649107e)) (q (w 0x1e244848e5a8807 0x194c4fa8e3d0b3a 0x10140f18253007a 0x1ca44438cbf0f16) (w 0x1e4c35e878509e6 0xf40f187830ebe 0x38f46a7451185da 0x32fc0f188870ca6)))) (q (q (q (w 0x1e0c35e878509e6 0x21ba2e9c03d0e52 0x1d7c27985d30a22 0xbb43c186bd0f0a) (w 0xf40f186530f26 0xbb40378df485db 0x78c329886f0992 0x226447d4511807a)) (q (w 0x194c18d88810b3a 0x1dec01e81e30ba7 0x144420282ed00de 0xbb62ce857a83c7) (w 0x121a288c9ed0079 0x15fc73085f70726 0x22141b487891b26 0x214c5c280c108ea))) (q (q (w 0x101435e87830246 0x78c3c88785020a 0x32d21c9c06f0ef6 0x2d2442144058972) (w 0xf432881631a4e 0xdd4657875e8af7 0x1af43c183930a22 0x10144b246298f0a)) (q (w 0x1dec2bd877d0c52 0x1e1435e878300de 0x1dea2bdc393007a 0x78c3c8806f179a) (w 0x30e22bdc57b0dce 0x283418b8b8506b6 0x376c608848b16aa 0x42c1e982590246)))))) (q (q (q (q (q (w 0x1e3428984c90a22 0x1dec1c987850efe 0x15ec3be865100de 0x215c3184259807a) (w 0x1a5c1de83170b0a 0x30c5c286690cd6 0x47c0918ddb16aa 0x1c1c5508139020a)) (q (w 0x9644b184b907de 0x1bc3bd877f0f1a 0xf43c286bd0f06 0x37b212cc1e30f22) (w 0x1e4a1adc3071436 0x1e341ad425984b2 0x1e44037877b0efe 0xf24465435b83c6))) (q (q (w 0x1df40b08dbc8727 0x1e4c01e825906b6 0xf4485811e807b 0xd6c3be81f10f06) (w 0x3f43bd403d84b2 0x374201ec03d00de 0x158424a819d01e6 0x167401e806f0ef6)) (q (w 0xf4037877b02b6 0x1bc4e1877a83e3 0x7c60f88785007a 0x1dec0f88c090079) (w 0x1bc3bd8c7900de 0x1e120f8c03d03c6 0x7c41cd803d13ce 0xf4037877b0636)))) (q (q (q (w 0x17c418d863c84b3 0xe2c037877b0a9a 0xf44fe878b03e2 0xf60f182591aaa) (w 0x1c7a037c3d10cb1 0x271c1db41e381a2 0x966393803c83e3 0x39021adc8f50079)) (q (w 0x307c01e45118872 0x15ee21c8cd88ac3 0x245401e8e290fb9 0x18a6163874111ea) (w 0x1b3e27784f51601 0x2dca373c0d11269 0x319c00e470781ee 0xbc45847299a52))) (q (q (w 0x1dee29088f88ebf 0x2bda3bec6270c8d 0xed23bfc89d046a 0x34423c1c39b0b92) (w 0x27244ca4785862e 0x1e2625b83828f0f 0x2cd23c5c7db0079 0x12cc263cd57098e)) (q (w 0x13b43c7478d8976 0x1e3e6e585170a36 0x2afa3c8c4f70725 0x3a443247939712) (w 0x1f464e1882a8f4f 0x223a3edc0d712d1 0x30b441548258b3a 0x215e6ec8a52908f))))) (q (q (q (q (w 0x34f43c88bdd0cb1 0xae44068a4309e6 0xe7407c4865889e 0x2ff41ba8dbf0dba) (w 0x220e2278a6f1886 0x189c27b88cd114d 0x220c59a8b83111f 0x56438f8c4317fa)) (q (w 0xae42278a6f10ca 0x14ac29d881690cb 0x5ec2be846506d2 0x1e3a44cc893125a) (w 0x22623c6c1610f1a 0x219444cc7f301ae 0x10bc6ab486584be 0x58425c851b0a2e))) (q (q (w 0x1af43f98bf90e3e 0x22e64068a431153 0x17cc22580790211 0x22e426a8105090e) (w 0x207c42388651002 0x135408640799046 0x69406280d31872 0x97c082829b042e)) (q (w 0x4262a187df10b6 0x2c5c44184f71669 0x6742af85bf1132 0x97c0ac871f0536) (w 0x42440080fd0736 0x3cc5f3410980f2 0xe6c3c689f70e3e 0x58425c85168f1b)))) (q (q (q (w 0xdd425b870290cb 0x1e3445488008e07 0x1e4084880d1486 0x14ac5b44079908e) (w 0x224c49684650062 0xa6c10b8d2a8213 0x1e5a3c6c25f08fa 0x272c263484789ee)) (q (w 0x2252263c80d1486 0xd45114895896e 0x18d4163828f10c2 0x131c212882b0c3a) (w 0x18442218451166a 0x3b4433837d0f12 0x1af43f986190a02 0x18d416388a49133))) (q (q (w 0x12c4263882b0c3a 0x1fcc44c86dd0756 0x1e4280803d0d7a 0x18fc55088e49133) (w 0x162c2c4831b0c7a 0x20ac40f861d1cc2 0x205c59a84c70742 0x21fc38f84b106d2)) (q (w 0x3941d58151044e 0x14043ef8619173a 0x317c05f48a988ae 0x9bc25984a503c6) (w 0x371459a44a588ae 0x22a43f98457094a 0x337455e83bc894b 0x684274811f0bf6))))))) (q (q (q (q (q (q (w 0xc6c4a088370532 0x20ac40f861d01fa 0x2cd432884991646 0x208c2528c130f1e) (w 0x129645487f30fbe 0x132444581e308c1 0x187414c863f0bf6 0x3f4328882b0636)) (q (w 0x222e52f871e8f1f 0x10bc3c7851b0976 0x1294439888a8f1f 0x129645487f30f1e) (w 0x22a64e68dcb1669 0x1e3c43180b7002d 0x1b7459d87f30226 0xa4c44c8801094a))) (q (q (w 0x19aa252c079007a 0x2af41de8cdd1a1e 0x20dc2fd84e909c2 0xc6c30e8a650532) (w 0x1e3c45486511056 0x1f7c4118b9d0fe6 0x67c055478f81fa 0x205c51c83691ba2)) (q (w 0x208c060809712fe 0xf430c80fd0fbe 0x2c4c4dc4899903e 0x138466d88171cce) (w 0x151c132877700c6 0x46c41b863d0a8a 0x1f7c15c89410532 0x151630e831b01fa)))) (q (q (q (w 0x1864227887f0e51 0xf43c7888b0fe6 0x12c43764547808e 0x140452184c717e2) (w 0x200435e87f30fa2 0x129603c84a50a8e 0x35d472284691279 0x290c3818d57166a)) (q (w 0x114440089c31056 0xae43048611089e 0x11a630c80fd0a02 0x186415c8e010eed) (w 0xe661cc83ae898f 0x131c072846f0dba 0x143c2588b350456 0x8ae30c887f10ce))) (q (q (w 0x30472b8ab51001 0x8ac1d584770dba 0x3742115c61910ce 0x2c5c40f88990342) (w 0x3f406084770a16 0x270c400803d0c32 0x2c5c2a2881e88df 0x200430c84770a16)) (q (w 0x11a4115882b1386 0x39439486dc898f 0x270c400846f098e 0x219c43f822b1056) (w 0x8ae01e861908d2 0x8ac3f981e3023d 0x1e4252816101fa 0x11a65f788008457))))) (q (q (q (q (w 0x30c2237c22b101a 0x111c01583d50202 0x47c28481250892 0x3442308a4b0a0a) (w 0x12965b6840e8893 0x19c1de8a670cd5 0x48c52c84d9098f 0x1f7c4118505164e)) (q (w 0x20aa2a2c0fd008e 0x29b46218a6f109e 0x15162a287f3089e 0x151e30c8be512fd) (w 0x2c9c26c8065098d 0x208c282812314b2 0x131e3f980fd0fbe 0xbcc2a288730a8e))) (q (q (w 0x198c59386be8a8b 0x1414032806709b2 0x29426184990246 0x113c36e84771806) (w 0x11243f986191676 0x1c7c07e87df1046 0x22fa24cc80d0a8a 0x380424c81e10352)) (q (w 0x1864060877700c6 0x11243f9811f0246 0x3f43ef88230572 0x78640685450e3e) (w 0xd2c4a582c712cd 0x233c0e68e33033a 0x944039884f1056 0xf40f086fd0eee)))) (q (q (q (w 0x11bc115880d00f2 0x17d45898aa883c3 0x1364267894b0a12 0x205c0e6819d0a0a) (w 0xae4049807319b6 0x1e401e822b101a 0x11be30c84c68697 0x7a471989070589)) (q (w 0x6a44a88e008933 0x228c6cb86dd039a 0x59c179883308de 0x1bf440682b901fa) (w 0x1e401e81e10456 0x4fc24c434b8696 0x11bc4278e011056 0x94413686fd02ce))) (q (q (w 0xd1c12088910492 0x1e401e82b90696 0x1ddc0f0822b101a 0xae468f8776827f) (w 0x23d41a38d6e83c3 0x1af43f9422b85e6 0x34e445288010697 0x365c4678e5088df)) (q (w 0xae4115826b08de 0x20cc478816688df 0x2b9441544998316 0x43c1488a1505fa) (w 0x22943f986bd1002 0x11bc0d684990dba 0xf440682b90456 0x8ae3bb813f0f52)))))) (q (q (q (q (q (w 0x25c2237c2730db9 0x20340678c5f17f6 0x2dfc4a785328933 0x18140a181470292) (w 0x1e9c5fe80e90bfe 0xae46cb86dd06fa 0x236c09786588287 0x50c0718de91346)) (q (w 0x113c58484990e3e 0x4be09f87a90572 0xa9419289771055 0x125a0a1c273021e) (w 0xe7403082a9011e 0xae436e8a3d035a 0x333c1a1873280c3 0x1ccc0f4408f8572))) (q (q (w 0x23c15282711122 0x365c15c8c6300c2 0x36e2030c15d0286 0x31ea030c06101e6) (w 0x299c09280fb0052 0x59c049891317ce 0x1fcc06b80610e3e 0x8ac3bb87df025e)) (q (w 0x11a4406813f0f52 0x375c4234061901a 0x310c59a8bfd08ea 0x2004441844f14de) (w 0x47c3f980c117de 0x2ffc38f82b91b72 0x23c0798ba8811f 0xae46738655064a)))) (q (q (q (w 0x1c7c030813f0f52 0x3792047c80d17fe 0x35c282852909b2 0x23e0478776825f) (w 0x283c47a8c1d0eed 0x50e50a82b90caa 0x51e5cc82231471 0x1b720a4c10f08d1)) (q (w 0x2fbc40081111676 0x1943c941498292 0x2adc28484d90d8a 0x20cc0f18505023a) (w 0x43c3bb86dd19ea 0x1af452c88010222 0x205c0a381490fe6 0x1f7c41182b903c2))) (q (q (w 0x50c079813f0f52 0x1ea4030808f007a 0xd2a030c80d027e 0xee2047c26b1462) (w 0xdf421787890066 0x44408786dc8287 0xa9426489d28293 0xe7436e82731906)) (q (w 0x1d9c0a4882b0e8e 0xc944f3882a83c3 0x9cc15241e385fa 0x78c15481ad0dba) (w 0x2f52115c1e11002 0x5343eb8915034e 0x360a0a6c1610972 0x376c3a581510d0a))))) (q (q (q (q (w 0x330c55a803d02e2 0x28e428f814d0e3e 0x335c610881f102e 0x9cc05c80ad016a) (w 0x1af43f987df0572 0x3cc0f0880103c6 0x7c205cc7770456 0x1af43f984770962)) (q (w 0x1745ea8d6d161a 0x2e436e8d97035a 0x8ac0f0880103c6 0x24fc3f940b98eee) (w 0x22440e2817b133a 0x9741358271007a 0x5b40ce8dfb0546 0x1c415c838b072a))) (q (q (w 0x38046588462829b 0xda40208b7f0fe6 0x37bc6d98db50886 0x10942788dc50762) (w 0xae44cf8cf1166a 0x205c40f814d00e2 0x330c38f4041859e 0x23c3f9803d1cba)) (q (w 0x367c02088010d7a 0x1ea43bb80b900e2 0x166a020c13f00c2 0x2f0c1178b3d0e66) (w 0x18621c865304a6 0x3872047c4f31c69 0x333c14882a90cca 0xbec15d8bb68173)))) (q (q (q (w 0x2c3c697413f8232 0x10e42468b44829b 0x194c00a88fd0172 0x78e1f4859a83c3) (w 0x7c632983471785 0x17b2115c39b1689 0xaee21c8dc90b96 0x13c46e38db30989)) (q (w 0x231c1df83c9059f 0xcfc10385eb0b96 0x10e43298ccf0646 0x91c1a38df685f7) (w 0x194c0f88352867f 0x78c0f0886e83e3 0x7c20f0c653040e 0x23f432982fb067e))) (q (q (w 0x19243058e6a83c7 0x7c619284f3134e 0x6543e2803317ed 0x78c10381e1027e) (w 0x7c400a88fd029a 0x194c03084390456 0xc8c4c982ba827f 0x194c0f8813f063e)) (q (w 0x10e41158061002a 0x53617281c0827f 0xe5416741e18e0a 0x14c20f1c3bf0792) (w 0x367c67c41f1849e 0xde41df801100e2 0x8ae09f843913fe 0x323c27f873f0749)))))))) (q (q (q (q (q (q (w 0xf0c1158bdd096e 0x5421c8653077e 0x2372115c13f0022 0x5c25884750066) (w 0xe5c3ba42bb86fa 0x17b41a18bc0859f 0x10242058519132e 0x18400884390ca6)) (q (w 0x2d141be82bb059e 0x127c28d40618872 0x1af43fa42bb8a32 0x8bc2cd42cf9006) (w 0x194c1298bc30e66 0x4fc115806113fe 0xda433c40618082 0x1af43a0413f8afa))) (q (q (w 0x1af4388422b8e7a 0xa145e1422f8e26 0x194c4ff828584a6 0x1af460d42fb859e) (w 0x312460c831f9602 0xbee32982fb064a 0x14441b0857b1775 0x30641e8801d0042)) (q (w 0xcfe32983251892 0xd841a1c363075d 0xf4400e80210697 0x18640cc43798872) (w 0x154154419984d6 0x333c3d7840980ae 0x32ac49e8199078e 0x66613586190902)))) (q (q (q (w 0x2c340cc8cc30079 0x2fa0ccc9f90e0a 0x4d41a682730542 0x76c10383c71ac6) (w 0x5a42cd806b1c02 0xdec233846d076e 0x103461b840b10de 0x27d45e185bd1a6a)) (q (w 0x194c0cc82530b86 0xbec1bc89f90872 0x172c0d78bd8826b 0x2f0c2cd81d7040a) (w 0x5a6329825313ea 0x6660da8b9b13c5 0x180400c89211abd 0x6d61db855d00ea))) (q (q (w 0x2fc0798d65023d 0x9cc4b788dd08e2 0x28fc1e68075007a 0x81c0da839f0aaa) (w 0x27e42cd81d9040a 0x21bc25484a708a2 0x26940b489050332 0x194c25883490792)) (q (w 0x26244c940bf8872 0x2fc5e18347129e 0x129c21c82bb067e 0x194c258886f0952) (w 0x29ec0eb859a817f 0x194c48280bf0b96 0x26941e4833f0872 0x1daa05fc2fb026a))))) (q (q (q (q (w 0xf2462489a502d2 0xa143b541358ca6 0x30620ccc8030ca6 0x4d45808199064a) (w 0x10432982fb017e 0x4642e540bf80c2 0x38f4667808f069a 0x196208ccd1f18e6)) (q (w 0x194c15e81691892 0x4642e18dc90872 0x170c68989f51b92 0xd0a08cc65304a6) (w 0x4d6088810f1bae 0x740108361075d 0x372409a80b70cb2 0x10e408c8725026b))) (q (q (w 0x5a605b83d08233 0x43c4d180b70cb1 0x34a4431801c8333 0x10e409a41b58222) (w 0xe1c276886e826b 0x4642278dc507a2 0x10432980bf026a 0x7c405c40bf80c2)) (q (w 0x2e6718865311fa 0x2e4088810f0781 0x1af43f640b99c62 0x37744ff41198ff6) (w 0x2b444a811903e2 0x46209ac65304e6 0x17402a8a211616 0x4d621c81350782)))) (q (q (q (w 0x35e427f843f0229 0x27e45ee8895015a 0x75e1e183bf0ca6 0x27fa142caaf0079) (w 0xaf602d805511aa 0x27fc1298b951819 0x4d42a182bd074a 0x75c1df84390ca6)) (q (w 0x172a09ac1d70456 0x318c4fa81f1009e 0xefc3298253116e 0x4d411589ff009f) (w 0x6e411489fa83af 0x13c39f82ab10fe 0x13f400f827308a6 0x13fc1928a1501de))) (q (q (w 0x75c4fc8bdd112a 0xefc1e180b9026a 0x1043298061017e 0x186526889c809f) (w 0xa0a05fcb110079 0x1aec2c6413583ea 0x22720dcc3d70846 0x11da0ebc315063a)) (q (w 0x18642278b091662 0xbee67a876c857b 0x1af43f4433f8e8a 0xcfc52243438c32) (w 0xa2a1a3c34304d6 0xd1c39c80ad160a 0x394402d834304d6 0x2e1a1a3c26b0e8a)))))) (q (q (q (w 0x27843b6834984a6 0x1fdc0878739067e 0x9ac728805b068e 0x2b439c433f8e8a) (w 0x614399806b050e 0x1db4178824f119e 0x1fda19fc03d067e 0x2d9430183431936)) (q (w 0xa4417e826b0f92 0x1044bb833f0eda 0x2efa19fc03d009e 0xd0e1a6887d1332) (w 0x290c21f89df05f6 0x9ac3a2880f064a 0x59c21e85ec85f7 0x264c179864f0e4e))) (q (q (w 0x5d447a822905d6 0x5d447a81a70ef2 0x277c3ae8e5085d7 0xbae13582f105d6) (w 0x2a244f08dfb0ef1 0x1d745a38bef1006 0x293c2824347958a 0x2d94410860302da)) (w 0x6743bc826b0446 0x18ac40c82a1199e 0x2238eba 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2109625644956748708408589589594131),(2,32040223829836485148057604),(3,1491011),(4,72543998668459206308331653),(7,1805979735667294212),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(30,1474612),(32,16107708528),(33,139649050722388),(39,123708011634800),(40,3837386691972967055367),(48,2190762707686417882119095995187244),(55,981902930092851399),(60,1080970020957642805),(61,279806488733480985624857550895),(65,105014636109975),(67,1220663),(68,2150190464162982029997873553358852),(69,138003609215111),(71,633902378027459205012183679138),(72,62871743399174749788635270),(74,13154131988),(75,125908511531156),(77,4169428067707552964637),(83,378344154771554310),(84,8855419053362740609158),(85,144297005627761386033050434917945397387270),(87,1031445275242373253),(88,896314743211597958),(91,123709756727446),(92,72846082635001209854288004),(93,127008962683044),(94,129757741752484),(95,959372835784204340),(101,5704687635),(109,5704687645),(111,125908511531105),(120,1148541614467342493),(122,218257487486980),(124,968389381894733921),(131,391859351230799900),(132,33853059238005959322599444),(134,423386197420032007),(139,8523374642),(140,126458200227942),(151,58280626528309),(153,9408852908469007302810),(154,490925348289355796),(155,30240126771220),(156,7583670301),(159,125901396811813),(161,123709353992325),(162,9445881507354093740240),(163,8855464082210779734121),(164,1080982120351064196),(165,4021768548371941965830),(166,69826236555293),(168,117111143178387),(170,117571946960034927953240108),(172,3557179421),(173,14966317111),(180,8302003220352572088470),(181,1148550411231920335),(182,56631627399206),(183,60480052568102),(184,56631627628551),(188,80273342496881),(192,1315079681447600132),(193,1315106069726666756),(200,99517413433477),(203,810742502202318980),(204,8302003219251651166355),(205,1026919682631049348),(209,32038674285319895036256262),(210,459414994439020564),(217,127008962437301),(218,1013428127350055047),(219,8523413684433464918150),(220,33853944789822183766851600),(221,1035927981531652230),(223,7315398701),(224,8523710524),(225,1085494518890553540),(233,18611342099260499994968268333807779889),(234,1769972931565568044),(235,314468809833471633322033012780),(238,3984947129367728341068),(240,756690507828920373),(241,1153045214095073436),(243,14905541226988472623148),(244,102266259734690),(248,1153054009516892333),(252,47832446976007),(256,2069021201088611412086966324445188),(257,9002997513400737833108),(260,9408924972109620846761),(265,26941189210134),(271,77078282337941328869294242),(272,105016045478050),(273,5152264411882135278101071997681761),(274,5192928283521582371481575832928444),(275,125908376780947),(277,14363033763),(278,1144046262788145343),(279,117661972529180),(290,631421963886624946462603346077),(299,2271892350333187332726765986005057),(300,9408924951215812640820),(301,6161784539901053427806),(308,14646976032994075500562),(315,144296838723706290810587421937615167987716),(322,77077913330981370321977396),(323,103366241058964),(328,104465887043734),(335,17614360195764928077464284904494039061),(342,1153061706366836926),(344,33539064520726),(345,468430992873889839),(346,262462330902642123870004674578),(347,557140121105158535093331165341),(348,1966243),(349,1153045214363517088),(350,8117535783462358130716),(351,954868684588482621),(352,990909030104211589),(353,3579073717151499558972),(357,262463238002875734110222065670),(359,139652339761278),(365,32989308690452),(368,69822218338743175975985174),(373,72846045642425073868906622),(374,16040583295),(380,1098995419952996404),(381,596754805902719182433116094560),(385,53332152950839),(390,53332153114679),(393,468430991934283783),(399,981902380739707084),(406,468430992672546863),(408,139650796011693),(410,8523595823),(412,3837386693622905667631),(415,869295341920190516),(416,8412530535465772695652),(417,5192928280799765103251849047457926),(418,18611342091828325807745023915065491460),(419,628931877564569615469978304609),(420,8892199937773231210629),(421,936837792733905028),(427,80273342496835),(429,869298643609600052),(431,1080933736537448515),(432,887298196832829572),(433,896305396087570564),(434,950348591616016516),(435,124804368744580),(439,1459212463857246217),(440,3689691126247949647876),(441,1459221260487139332),(448,3579073717151499558941),(449,990909029768396933),(450,8707894651364148945029),(451,1013431426489106595),(452,1026937276964839556),(455,279808000370424893023302664236),(456,1468220762757849094),(457,9445881515601102094555),(460,114363102429319),(464,1040455223410835663),(465,14647012041997536010244),(466,1035945575865442438),(469,120960574726291),(470,990909030036832393),(477,12818243634),(478,15053020595190753755202),(480,923326993851793540),(482,3763563672035219521540),(483,932334193106534532),(485,88255422209552704338296836),(486,986377388634980484),(487,3959857188),(488,119860593524899),(494,1099004218328096973),(499,14966071376),(501,59380540940324),(506,8523489359),(507,6308945990),(511,38387453479846891496267846),(512,125908847091925),(513,77380661380305078200049826),(514,8302034749398522765457),(516,104465886683271),(519,477437091543367700),(520,3557179437),(532,119860794556561),(537,1148541614467752086),(543,1148524020133961863),(546,5839167556),(548,3911146639523953696797),(556,9003029041895120978067),(557,468429893160902701),(565,631422266228760317861628756125),(567,1080964527896445060),(570,120960574849172),(574,34088551882774),(576,117110136438931),(577,1220745),(578,69823804758733514997424190),(589,1080987620258488526),(592,9408965510005369061569),(594,477437092348731412),(597,1098998719897100436),(598,477417848747573303),(608,123160135106716),(614,8523620443),(617,8523620439),(629,69824827506767),(637,122407539720160235898421252),(638,98966516703367),(643,9408924972110761820336),(648,9408924972110761697442),(654,1035927981531652233),(657,15436906723),(660,6510256205),(662,8523358261),(664,1153054009516753069),(666,117108927635517),(669,129757741613220),(671,1148550411231936732),(672,247607957346947703477347958790),(681,468430990793515055),(683,633902377990552206066352316566),(688,1031430430090666036),(693,745532),(696,1085494519159070935),(698,67076987822125),(699,8302030241949530955840),(700,8523751525),(704,4169432590551519699012),(707,123160135065756),(715,131957302001836),(716,131957301805228),(717,130307430383788),(726,33854018585804027250196524),(727,1819482839713095684),(728,311994441502579288907440308268),(730,8449626711987857039533),(731,9445818460257039810735),(738,9372026984762030350542),(739,1080995317645164718),(740,8523364153084907806882),(743,72846267165479696074121385),(744,7248289851),(745,8892344067806324580407),(786,8523595835),(788,7896075762191297069111),(790,9224471039422762508469),(791,120960574595205),(797,8523702359),(800,69826371108911),(805,77077212210552893074104390),(812,981902929958592674),(814,1751936540138848260),(815,1237000),(816,1769950938648330244),(817,1787965337157812228),(819,1751958533056086060),(820,1823994134176776196),(821,1842008532686258180),(822,508963939276202052),(825,3252489),(826,968389930576437382),(827,572010484829003831),(829,207993875794555023565875363844),(832,3219749),(833,3252517),(835,18777495625973131304860960614491979813),(836,3186983),(838,3252519),(840,14352044320389790793794),(841,14499618272979467206722),(842,1783483730447679532),(843,1819512527466643500),(844,1842030525603495980),(848,14942340130748496445506),(849,262462633392378466706752110620),(851,9445881514500583710918),(853,32040223973969267557703684),(854,127008962560166),(856,1148550411433287887),(858,3252551),(859,3318087),(862,712789),(863,14610298737421724516418),(864,80273342496875),(865,92368775725188),(866,277330608654923736974124138512),(867,1026900988382969956),(868,954843394345042004),(869,9002875899716178198676),(870,277331515939669825596911108140),(871,9408852910117939150934),(872,1010192925890979660409793429548),(873,13540387581146570522690),(874,864771401797632064),(875,62126769283089),(876,13540410107939457957927),(877,1143994578694602878),(878,131951194325124),(879,963850593599782998),(881,657604719426961424),(883,5704744989),(887,4169455102501000355844),(893,6375858196),(895,1153061706769506511),(896,1148541614736023735),(897,123709353992214),(899,17614360195764928077450771906454282244),(903,819735405523927094),(910,2150185501824687082370019671310342),(913,7859128224801036189853),(915,9408924951217087725728),(916,1013428127752880263),(917,62129185767492),(919,1099010815733571789),(922,1035908187637710950),(923,140200619008163),(924,1008886589873487968),(925,7583834157),(929,118210788761747),(932,906210194052755325548975734854),(933,1823994134915096582),(935,1031445275242807444),(936,3557064733),(937,9224412494277075681458),(938,5839167541),(939,454892702778163205),(940,10847144912743133528070),(941,5839044627),(943,262470492258846274375257702421),(954,132506252263620),(957,1085494519158710445),(958,1153061707239350462),(959,148380726276937133354443399985792811409452),(960,54429382639636),(961,8523364153083968110728),(962,252559717614778690169397649412),(963,4685981958661636603974),(965,9408969986661927780404),(966,17614360195764928077464281604348329988),(968,9445881515601102069975),(969,3911164653923268198406),(971,122060489285782),(972,2150098844208105591415719610859524),(979,1098995421160906885),(983,1085493419378909320),(990,1040455773166428295),(996,869295345343234198),(998,508966138500735047),(1002,1040491),(1003,1098999269652930707),(1004,1148522920622260288),(1005,5704745013),(1006,32989040254996),(1008,9408663734191759048854),(1010,8523358268),(1016,1783483730917580844),(1023,884787),(1029,12752183459),(1034,9445881521099398504638),(1038,1148550411634647206),(1042,9445818458605624852591),(1044,9445881521098123124919),(1046,4362567735),(1047,2056252),(1048,1080990366620786742),(1050,8523595838),(1051,8523595831),(1052,8188207181),(1053,9408924972109620846768),(1054,7248453700),(1055,1148524020670759074),(1056,123708212650120),(1057,9408852908468268966048),(1058,1103494072113733764),(1059,140202431144086),(1060,46733271195701),(1061,10773348945742050795524),(1062,262474421489161483201370308626),(1063,8523620407),(1064,130857387319462),(1065,5838921748),(1066,1153061708313116883),(1067,1787965339641225239),(1068,51682885394454),(1069,47832917008437),(1070,5839167508),(1071,1040444),(1072,47834259308599),(1073,123709488226454),(1074,9445746397715535241373),(1075,117112082702469),(1076,8449559153044570308740),(1077,495453140528439366),(1078,2271904730338006202848682145497134),(1079,1153054010859307228),(1080,508967237945262128),(1081,1080963426908545158),(1082,631423172849414610433667858594),(1083,127008023134358),(1084,8523726942),(1085,30830043654138991824912388),(1087,1099002018432434381),(1088,8523726910),(1090,125908847075476),(1091,9408924967160811716770),(1092,130857387614374),(1094,1035953273654026336),(1095,631415919036265032420110344324),(1097,30240126828564),(1098,123709353992340),(1099,8892344059559182409885),(1101,12819243073),(1102,262470492037476332793191841836),(1103,631424986791600399434116333730),(1104,9445818447611515347106),(1105,1098981675319402643),(1106,117110606307475),(1107,968383332164452484),(1109,1148524020133937302),(1110,851279847053607069),(1111,1098981675453816980),(1112,262470492258846274375257702404),(1113,7859069666459330330756),(1114,117111746961555),(1118,1148522920622260386),(1121,46733808001044),(1122,69823350874141),(1123,1144045712428294318),(1124,8892402623948336406704),(1126,9224371956933029240979),(1127,869294245496037512),(1129,10939973686),(1130,1085473624411127944),(1131,7584129084),(1132,9003029042996780089491),(1133,117111746961556),(1134,132506252247176),(1135,125909249728676),(1136,8523358256),(1137,32039670540121858879045636),(1139,9003092097790079762628),(1141,32989040255012),(1142,8449568151446926557316),(1143,508963939275997220),(1145,69823350890544),(1149,1040492),(1151,1080989267109191734),(1152,9408924972108614131874),(1153,1153054011731607725),(1155,1148555905367113890),(1157,98966516178965),(1158,1941626),(1159,1099004218327728250),(1160,5704671252),(1162,869298643609600157),(1163,1548410),(1164,9408681751339047633058),(1165,5704785973),(1166,8187912261),(1167,9999917124),(1168,1098981675453816996),(1171,46732935602212),(1172,14228455511),(1174,7248453652),(1175,508966138500915268),(1177,72846082535909922618753184),(1178,5704744980),(1179,5704810556),(1180,450580),(1181,382843355278901268),(1183,46732801359908),(1184,8523276326),(1185,117658147283078),(1186,77378373754332164943773841),(1187,1013431976714281105),(1189,3691397158),(1190,1040437078246555702),(1192,1220630),(1193,4362526758),(1194,30240126844950),(1195,16040058974),(1196,45633423851542),(1197,391851654179504150),(1198,1031448573777313925),(1199,8188207205),(1200,3556835333),(1204,4026966036),(1205,8523726871),(1206,1144031964371361887),(1207,9224471039422963835027),(1208,122060220833942),(1209,67077793030189),(1210,73751559406503730701631636),(1211,1040481),(1212,887271255979106364),(1213,120960574455877),(1214,4362510384),(1215,1098996520874180756),(1216,4362469405),(1217,8523538497),(1218,77380661164111952100982929),(1219,1153054011731583152),(1221,4058752127208035762198),(1223,819740899793092629),(1224,1080990919531602124),(1226,572024230469492830),(1228,9408924972108614082722),(1229,38387896287274702578663487),(1231,123709756727494),(1232,1026940575633997924),(1233,118210789040275),(1234,125909182669013),(1235,9408965501208202059959),(1237,9003042556540749717573),(1238,495453140528439334),(1239,77379554359460933263442077),(1241,815232903998668901),(1242,633893310382804293647429370012),(1243,9372026980363782176934),(1244,314470321470415540720478142508),(1245,77380661294713593589498018),(1246,1148544913941913775),(1248,572019281996062758),(1249,8523538487),(1250,1324087980348203017),(1251,123709689569415),(1253,1153045213960839328),(1256,35737685041172),(1258,138000857333908),(1259,77078245444448234050519202),(1260,1040435979809603759),(1261,53881573171255),(1263,1148524020133937318),(1264,103366240837765),(1266,9445881516151260635312),(1267,8523538494),(1268,103366241058837),(1269,127008760733831),(1271,124807187701924),(1272,6308945939),(1273,124806717800596),(1274,1153054011731746992),(1275,1148541614467629206),(1276,1085491219550183581),(1279,14363033768),(1280,1031441424804364421),(1281,131403921899695),(1282,4132548107403459575873),(1283,127007552766087),(1284,1148541614467727510),(1285,14905446628856175190060),(1286,51682885427219),(1288,9003092097790079803588),(1289,262463238002880245957931704342),(1290,1148524020133961878),(1291,1824004582758588422),(1292,7859209291242790887558),(1294,1153061708312854707),(1295,35737819324452),(1296,1085494518889906311),(1298,819740898450972726),(1299,77380661380303427791585442),(1300,9445881505698315427862),(1301,139650191073343),(1302,47833118335029),(1303,62126769553425),(1306,4685981950963377258559),(1307,1080989267109158966),(1308,131956832239721),(1311,66498779337645340180627590),(1312,4362526749),(1313,1157565304919687264),(1314,1098981675319574661),(1316,59380608049188),(1317,5704810525),(1318,7248240693),(1321,1787965339640979460),(1322,123314603042287727034376258),(1323,64079746868077093224218708),(1324,794715),(1325,62129588469808),(1326,5704491030),(1327,5704704029),(1328,59929088598036),(1329,486445941139087381),(1330,4161200147),(1331,696339),(1332,47833453936695),(1333,1315079681447600149),(1334,990910129817165981),(1335,140202162667727),(1336,1148538315932745878),(1337,2150183031687485842189613885603844),(1338,8080498149338322731155),(1339,981897982156210240),(1340,69822679752751),(1341,633902075796053849198806286529),(1343,7584096333),(1344,5704925237),(1345,62129320009796),(1347,968383331761438748),(1348,9371914363979785339006),(1349,4161200178),(1350,47832447107091),(1351,125351909720131),(1352,3984784978887804551196),(1354,62129387118628),(1355,166076572553016702877468749052934604685334),(1356,9408708777335999340706),(1357,107),(1358,77077322904560024413290656),(1359,491579),(1360,483357),(1361,69827176046639),(1362,696387),(1363,864776896066879509),(1365,127008492937426),(1366,633883637795466583818462560413),(1368,468430990793400358),(1370,712724),(1371,57181383336013),(1372,532539),(1373,468430992873758767),(1374,67075914219597),(1376,468430992672825423),(1377,450568),(1378,100617462005910),(1379,486445941273698372),(1380,9445881489759759950000),(1381,8523702366),(1382,2150158270771006118243477641109550),(1383,1148550411634622679),(1384,62129320009764),(1386,1085476375001964680),(1387,508963937866604583),(1388,8523358267),(1389,486445941139210300),(1390,108312969494662),(1391,572019281391935567),(1392,77078245412924138787963070),(1393,127008023158934),(1394,8523620414),(1395,1148550411634393254),(1396,14966317118),(1398,468429892288651341),(1399,4362461201),(1400,73752740119739232385466516),(1402,5704917069),(1404,13288669265),(1405,1148552611329007782),(1406,69823350833199),(1407,9408852905718818807991),(1408,981902380337037398),(1409,9408924972110560551080),(1410,1548415),(1411,1148548762098712766),(1412,118211594346631),(1414,1220695),(1419,127008492937429),(1420,1837515932202229766),(1421,122060220211335),(1422,127008023117960),(1423,67077256552517),(1424,6510223439),(1425,127008694296791),(1426,508963939276161072),(1427,6510190609),(1428,1476534279),(1430,134153036390452),(1431,114363101937799),(1432,959366236432547868),(1433,1098977825819983900),(1435,15053052129185513553986),(1436,69826371084375),(1437,118211795656837),(1439,884827),(1440,8523726935),(1442,13960265861),(1445,77380661420845722727334094),(1446,936857587298787463),(1447,122060220588167),(1448,8523395679379461947524),(1449,68916594074382001775902852),(1450,745559),(1451,572017629976780822),(1453,9372026980363782439110),(1454,5704925213),(1455,1712225),(1456,8523413684433464918167),(1457,571992890495377430),(1459,98531513050719486512644174),(1461,6778691661),(1463,463906499438460975),(1465,17614360195764928077450771906454241284),(1466,468430992672694351),(1468,1098994319703179412),(1469,35738154803217),(1470,6510215247),(1471,869295345343258793),(1472,1941564),(1473,140202431144134),(1474,47832446869511),(1476,6778691589),(1477,67077457584181),(1478,119859250946199),(1479,69826572509278),(1480,62126769537041),(1481,1153054011127603376),(1483,4169432590549506334773),(1484,131956697530473),(1487,15089914069593136472110),(1489,51682885673015),(1490,995412629462950021),(1491,131956831748201),(1493,594280438199043157025853948038),(1494,118211795796118),(1495,815243902068105350),(1496,959366237707739270),(1499,8486358058452854882472),(1500,990909030104334517),(1501,119860593524904),(1502,1022438075987951764),(1505,1153054011597529264),(1506,1031423832416821381),(1507,508966138433806372),(1508,7748474768760792842387),(1509,532525),(1510,62126769496081),(1511,1153054010859307168),(1512,712712),(1513,5839020087),(1514,134702926586022),(1515,5704802357),(1516,1085473624411127972),(1517,122060489285767),(1518,1153045214564884685),(1519,1098999269653364869),(1520,9445746393866841890961),(1521,5704704053),(1522,9002898420463094104198),(1523,3557007382),(1524,4161200181),(1525,4362526768),(1526,9445881516150522306720),(1527,794711),(1530,69826572509246),(1532,3691421725),(1533,1826913),(1534,120960574529669),(1535,434205),(1536,35737685082148),(1537,1098995421161300116),(1538,140203236540623),(1539,1031424932129874068),(1540,8523726903),(1543,1153061708514320560),(1546,5839020054),(1547,9445881514501254799550),(1548,9445881516150522241214),(1552,125908377288852),(1553,91816133959750),(1554,4362584117),(1556,4362526773),(1557,125908377051269),(1558,8523276341),(1559,122060220809351),(1561,69826572509239),(1562,132505044287624),(1564,30830043577577798159613956),(1565,88859885128367218314625030),(1567,59243416400319521383055493),(1570,8187715629),(1571,8523538514),(1572,9445881507354026451127),(1573,9002997513399798497415),(1574,1035953270835454006),(1575,8523620417),(1576,572024230469492833),(1577,262463237744553761983627837444),(1578,968374537145360519),(1579,4362584093),(1580,1747451633954234372),(1583,1237012),(1584,1122324),(1586,14026547294),(1588,130857387729111),(1589,1148550411634614448),(1590,1004372544080191591),(1591,1153061707239112827),(1592,26575642670),(1594,8523595841),(1595,1071983720276615337),(1597,2435051291319650533380),(1598,1008926177124515936),(1599,262470492037476332790507159556),(1600,4058752127205888016406),(1601,122060220588179),(1603,116558701961237),(1604,4686022496006420889679),(1605,32644834507263269157642261),(1606,7248289845),(1607,990909029970133125),(1608,91812912341014),(1609,46732801130504),(1610,67623992074276),(1611,7584096273),(1612,34156176199688194714189870),(1614,14905478176593689428021),(1615,92369446248509),(1616,25994783133581884581265412),(1617,1008905279020638229),(1618,32039854985043497655476272),(1622,468430992873914404),(1624,1080962874132307989),(1625,508963939276062756),(1626,8302034753246813462673),(1627,1013431426489106600),(1628,32038674276312695781498884),(1629,124802153881668),(1630,14966317121),(1631,77077913371531361771659426),(1633,5838905373),(1634,9408852893623184072861),(1635,1031427681043259561),(1636,88859885128368867582066694),(1637,51683154083866),(1638,1099008066819874980),(1639,869299743725289634),(1640,62126769496111),(1641,35737819324436),(1646,1842018981268070406),(1647,490925348289396781),(1648,4686022496006420889647),(1649,1080989265364328476),(1650,88255274419400942188396548),(1651,77378373722800370482413725),(1652,132505447014536),(1654,1144000075715485717),(1655,1008892084881104917),(1657,4685761259736484134940),(1658,7121294493398921978018),(1659,8191322703127045267539),(1661,1085494518957334694),(1662,7121298999746992775313),(1663,13959757893),(1664,4169459615997977010213),(1665,102266125434927),(1666,32039153918684608174850087),(1667,4169432591651031146543),(1668,55012803184930330922893340),(1669,1013431426018943123),(1670,508966138500735024),(1674,132506520756388),(1675,9445881521099398504543),(1676,99515735351397),(1678,1035927981732978822),(1679,8449478081104519176354),(1680,797199263834374224),(1681,3726688205987186515988),(1682,32038969482774016138862596),(1684,123709756727431),(1686,3320778767722919501884),(1688,132506654990502),(1691,125909249466501),(1692,118209782268051),(1693,1080989269927731296),(1694,1148541614467727558),(1695,126459139391593),(1696,123709689569413),(1697,92369446412309),(1698,89620667342869),(1699,1035913683047981077),(1700,15089945617330784911409),(1701,124807321936022),(1702,1144040764491153513),(1704,126459139350633),(1705,15503483006),(1708,62129185456179),(1709,1031448574247477381),(1710,12282257558),(1712,508963937866588197),(1715,69825095983126),(1716,756683909819277361),(1717,1076480171736342663),(1718,116011228913830),(1720,8302016736099391078512),(1721,1148550411634614491),(1723,35737819275286),(1724,810733704968315012),(1725,1153045214564942029),(1726,65894242622850078675615876),(1727,5838921736),(1728,122601385541654),(1730,8449568166842706763911),(1731,8265123246852460290144),(1732,2292174748450641606618551853170694),(1733,104465885978647),(1734,4169432591651232735311),(1735,1085497266528452719),(1736,1842008535035191302),(1738,1031445275242373267),(1740,1035953271506542656),(1741,1080990364875956252),(1742,1080990367291875392),(1743,1040437629076971656),(1744,1080989267780247616),(1745,13960249479),(1746,132505782591621),(1748,1035927976698978364),(1749,1040435979809628329),(1750,7584129107),(1752,105565196861547),(1753,122060220833990),(1754,134705074331846),(1755,572024230268100628),(1756,5704687638),(1757,32039854985043497655132164),(1760,7342659925882862485639),(1761,4764909575),(1762,123709488251087),(1763,1153045214430683343),(1764,1013428127551381666),(1765,1153045214095073440),(1766,5704687652),(1767,124809469681862),(1769,69822679785494),(1770,1148544913740849359),(1772,3691421701),(1773,180229),(1775,67707705130236722323619988),(1776,117111747141780),(1777,756695456772333702),(1778,477428294980567060),(1781,105564391596119),(1782,32038969482773467121418262),(1783,122060220711091),(1784,8191322731717166416004),(1785,117661972824128),(1790,77379554359468629844836509),(1791,117657878831238),(1792,73751596254952032952402068),(1793,3557007368),(1794,67625804152854),(1795,15503482966),(1796,17614380564842423958690922368594124804),(1797,9999917138),(1798,1472735356159115308),(1799,10000105557),(1800,252559717245803276298761584644),(1801,55529968205861),(1802,15369674915),(1803,1148540514956050595),(1804,2150170653798176453410861072367660),(1805,5704417299),(1807,963856087936049173),(1808,12684271636),(1809,12684795989),(1811,9408852905719489896608),(1813,1751958533525987372),(1814,127008761110663),(1815,8449455562004655816817),(1817,140200686117036),(1818,77380661380303427321823394),(1819,117108927635518),(1820,9445881516150320980175),(1821,4362444817),(1823,140200551833772),(1828,38387564142291986502074414),(1829,1842018981268348936),(1830,3984965149814423953453),(1831,5172633491494854327308035040927906),(1832,7121267469051774681250),(1833,1099004218327728261),(1834,127008962699430),(1835,1148541614467727495),(1837,1026942225304125638),(1838,123709353599109),(1840,59380540940356),(1841,8523276338),(1843,572014334059495469),(1844,279806489139309355246467530796),(1846,1031439227391869092),(1848,123160135106767),(1849,69218862436280206116585609),(1850,1764777630602932318445909328314372),(1851,69823350931501)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fd402186191241 0x27841a4877886f3 0x200c11182911512 0xbec1a383790d7a) (w 0x88e020804f05d6 0xbee4ef880b0685 0x88c192864f087e 0x13c020833f05d6)) (q (w 0x125a111c03d04d6 0x91c1a642eb8cb2 0x32b41ec836e867f 0xb24424434387d6) (w 0xd2622c8020868f 0xdbe13f80c50a81 0x1df21bcc5f51715 0x1f5c0bc43c389de))) (q (q (w 0xb7434c43d797fa 0x108e1bc827e87b3 0x1b0a22cc1610489 0xfe42d64463821e) (w 0x1c440738a5687f3 0x11a657a889c88cf 0xa3a103c2070b35 0x24ba236c26f01ca)) (q (w 0x2e941c144718afe 0x16143bf4383802e 0x8e431b8ab90afe 0x157c6b583b6891b) (w 0x25cc0304499876a 0x129e2df8c1680c3 0x12a64c28a991289 0x23ba101c4510405)))) (q (q (q (w 0x131e2bf8adb1c26 0x24da27fc9eb140d 0x35045a24533858e 0x8b6116855e8a83) (w 0x15162bb8aa708c1 0x151e1cf89eb0769 0x12622aac0171af9 0x2de202dc05500b6)) (q (w 0xb0616080ed0c5e 0x1c4a24ccc9f0ec5 0x2122bbc7b305be 0x216050809f03fa) (w 0x12cc050c01d0151 0x282054c4bb1a16 0x10dc65a40a18042 0x373c5b0849483fb))) (q (q (w 0x155600e8554886f 0x2822bdc5a51931 0x9d41a4458d9706 0xd2648d87e684eb) (w 0x2b9a1e2c3c5090d 0xb9431945bd833a 0xb8c66f86328b7f 0xefc20389b48b87)) (q (w 0x172e1c98b4b0c86 0x175c029820f0345 0x68e25c87d680a7 0x16fe2df857f0f6d) (w 0x3092315c0f308f9 0x16fc385462f8612 0x2e4437445bf8f7e 0x271c59746558f52))))) (q (q (q (q (w 0xbfc0aa46658142 0x19e62768bba82ab 0x372c28d8517085e 0x1bb6179803c8d77) (w 0x2a2254c4a90079 0x13cc5a546fd8dfe 0x1cce30185ff14de 0x1cfe0c982f10511)) (q (w 0x191c3a3c2fd08f9 0x2ec46018dde8ecf 0x2ffc01e477d8c32 0x30bc09d85010efa) (w 0x1d1c01e477d889e 0x1d1e2ff86190c8e 0x191c41f82f117c9 0x2ec457884770946))) (q (q (w 0x1df43a38bff007a 0x30bc09d85010e4a 0x1d1e227849101e6 0x30bc14984810225) (w 0x1dc23bec44f0922 0x1df401e809b0736 0x1ddc227848f0eca 0x1de45fd87470c9e)) (q (w 0x1df65f7876a8e8f 0x1d9422447478e8e 0x1d1e3a387690ee6 0x11f431982650d45) (w 0x29c40798a290532 0x5bc435819f0716 0x15f42c8876f1a7e 0x221c0f583330ee6)))) (q (q (q (w 0x1dc432382fd0e4a 0x189c321859d0942 0x86462946a38c9e 0x376c640826502e2) (w 0x3f45458a6502ae 0x1dcc3b285650a3e 0x82c0a0872682af 0x1c940ab876f0326)) (q (w 0x49c12782f503d6 0x12bc3928887007a 0x1dc432382fd08aa 0x189c321859d0942) (w 0x2fa438286a30c9e 0x193c313864705fa 0x1b141d186be824f 0x142452c8a6709b2))) (q (q (w 0x2e344b841418a0a 0x3040a0814f0ed2 0x1d94091811f1bb6 0xf4c0ed80fd0ee6) (w 0x1c9444382f50102 0x193c71c414f8eee 0x1c14093814f1776 0x1bfc5dd41278eee)) (q (w 0x186c486414f87be 0x38320abc6430bd6 0xfc44718b6713b6 0xdb40d0819f0a12) (w 0x147c656816f10d6 0x1da43b78d3f02f6 0x20425e8b930416 0x16e45dd83d30b26)))))) (q (q (q (q (q (w 0x7ac32787730b3a 0x2063b8824f05ea 0x2c0c040814f02ad 0x221c127864f08fe) (w 0x502040c7770e4a 0x3f409185291bb6 0x20425a87690283 0x1c143b98765024e)) (q (w 0x47c06088da8103 0x2eec07e81410ed2 0x1d9404084f909ee 0xfb2040c7050ee6) (w 0x12f41ba84010b2e 0x376c0238c7e824f 0x3f40488a5914ce 0x49c3b483d3077e))) (q (q (w 0x57403e80a3049a 0x104c21084150dca 0x2042e687730eca 0x14243bc87470e0a) (w 0x1f40318ac280fb 0x12c2fa894a80fb 0x296464b8c7b152e 0x376c091812f14ce)) (q (w 0x36cc3b4409181fa 0x1dcc3b286590122 0x2eec1f783330e4a 0x28e0408bbb09f2) (w 0x25c44668bdb0225 0xfcc0484127896a 0x49c3b485050a12 0xa4c19987730eca)))) (q (q (q (w 0x13dc31387050102 0x1de43a3807d0146 0x211c32c407d8efa 0x1b0c08789a3116a) (w 0x1c942278b0917fa 0xf42218a808103 0x22aa048cb09142a 0x1da404886c304e6)) (q (w 0x44423140918102 0x51c54a40918122 0x1734717817b0ede 0x88c1798baf050e) (w 0x1dcc09740a3807a 0x24400880a30223 0x2063b080810ed2 0x44401e843f0145))) (q (q (w 0x12d45378bba8123 0x1da4051c44f097a 0x2063b080810122 0x1b0a048cd43023d) (w 0xa44087843f1676 0xc943828bff007a 0x44404887688223 0x2ffc01e829101e6)) (q (w 0x1d840408705064a 0x446522803c8103 0x1de403e80810ef9 0x1de4328851880fb) (w 0x20603e876d02c2 0x20427a80a91085 0x1db40b085cd0ef2 0x10bc5dd408180fa))))) (q (q (q (q (w 0x1de427784f50153 0x2192093c07d0eda 0x1f43b687790ca2 0x145a0a7c081024e) (w 0x1da435e876b0dfa 0x19440408127029e 0x1db40b085cd0ef2 0x389c3b6408180fa)) (q (w 0x210a093c77900fa 0x1da43bc84f5196e 0x146403e876d0d7a 0x49c3b587790ca2) (w 0x32da093c07d0eda 0x53e28c851b09ea 0x1bfc5dd8b230f21 0x49c2e6865107be))) (q (q (w 0x1f43b686bd0ed6 0x317c2ab41578ef2 0x194449c8761064a 0x1f43b684f30b9a) (w 0x55c35d415d8ef2 0x1db432886bd0ed6 0x1a5a0abc77900fa 0x2b5c02581db8e96)) (q (w 0x24e4091829d04ca 0x7ac3b080fd1516 0x1d9417e883f064a 0x2a20f5c7250ee6) (w 0xab465b851709de 0x1f43b6865103d6 0x49c20980810e0a 0x2a63bc81570ed2)))) (q (q (q (w 0x10bc21289a51775 0x1da4054820b9732 0x1db42e6812702ae 0x7ac15640a980fa) (w 0x104c04087050ca2 0x1f43b685cd0416 0xc8409841278ef2 0xf42ce83ab0c92)) (q (w 0x1dbc2bf8bf90baa 0x114425789a50ec2 0x10bc5dd8c490c4e 0x1de4328820b024e) (w 0x104c04087050b9a 0x1db4054850d0a1e 0x5743b5412780fa 0x1da40abc6bd1a86))) (q (q (w 0x55a093c081024e 0x151c6f141578102 0xdec05d85210772 0x7ae5cc8ba702bb) (w 0x32dc03a803308e9 0xee41d78397073e 0x1d465d84fe8433 0x1dbc10c836906fa)) (q (w 0x2a40b1812702ba 0x55c3b4807d0eda 0x32dc1d586c2849b 0x9341db8397073e) (w 0xdf456d82e5007a 0x1dbc2bf821906d2 0x7ac040870502ba 0x58c09381570ed2))))))) (q (q (q (q (q (q (w 0x173403e876d0152 0x142c205885482bb 0x22146108bbb0762 0x86644a89a506f6) (w 0x131c1a182e70301 0x1abc34282190ede 0x18c032866b0cd2 0x2f446ed80c10186)) (q (w 0x1d9407f8cc3156a 0x144a10cc7690dca 0x1dac27981e3196e 0x7ac0ae87710432) (w 0x20438285cd0ca2 0x1f43b680a902c6 0x1de40ab8769024e 0x1af45f6876a8103))) (q (q (w 0x2a621c814f0ed2 0x13c3b08d431271 0x2043bb80a902c2 0x1f43b687790ca2) (w 0x49e4f4803c8153 0x2eea0a7c6510805 0x32dc43784ef0e06 0x3f40548769029e)) (q (w 0x2043bb804f0ec2 0x1de403e876d0ca2 0x270c3b5407d8e4a 0x1734027876100fa) (w 0xf8c0e18a7a8103 0xaec28d8bbb07d2 0x20432984390c72 0x2ba45ee40a980fa)))) (q (q (q (w 0x2443b4807d0636 0x1734027876101fa 0x53e05481610ca6 0x32dc0a7867910dd) (w 0x58407e80910ed2 0x173402787610152 0x1d2048c0810ca6 0xe545a283b71636)) (q (w 0x2040488be109e2 0x1d8203ac6530872 0x25b42824081909e 0x1d44bb876c8123) (w 0x14ac232407580fa 0x206040807c8153 0x1c941cd85c901f1 0x31443b840f9889e))) (q (q (w 0x1f403a877701f2 0x1f430e86390122 0x189472440818102 0x139c5aa85a70b4a) (w 0x1d43bb87651682 0x15e43b7409180fa 0x371465b840101f3 0x1ddc048876b089e)) (q (w 0x2043b6807d00ea 0x1f45fa87708103 0xeac0cb40918eee 0xd42ca84b70d86) (w 0x14841dc853711ce 0x82c30a837b0176 0x10da0a7cb99174e 0x31a42e2840d0736))))) (q (q (q (q (w 0x18e403a8b99174e 0x115c361415780fa 0x2d14392814905d6 0xefc1e481570f7a) (w 0x14842e2840d080e 0x2e645d3839b18d2 0x55e03e80750c72 0x24fa0aecb230a81)) (q (w 0x35c2fc85f71a46 0x160c680852e832f 0x79e73b81e68433 0x22ca126c56b1a59) (w 0x74c284424f81d2 0x159c04b87690a52 0x1dc43b987651a7e 0x2c9c59b823e85d7))) (q (q (w 0x1a64333889d0d36 0x136426782eb0aa6 0x1dcc5f7876b0eca 0x21aa175c7711572) (w 0xbce1c583a71b1e 0xbd63b184991059 0xf2190c3070959 0x126416c80eb81d6)) (q (w 0x162c72643978ec6 0xe9e16c89688747 0xf21f8c5850c6d 0x2ad43b5426f84de) (w 0x100e326851309e6 0x2742205c8390779 0x7b464a440d819e 0xb540df833d1716)))) (q (q (q (w 0x2cc0568a08837f 0xcdc0a9811e8167 0xf209ec2df027a 0x61401e415385ee) (w 0xa26144803c830b 0xf2146c28d0079 0xa4401e41918322 0xa2e145803c8523)) (q (w 0xf2178c2f10079 0xa1c01e428f851e 0x3be13c80ee850f 0xf217bc8450079) (w 0x38401e40e781ce 0x396072803c81c3 0xf2076c0ed0079 0x185c01e44218c32))) (q (q (w 0x62e0c5803c886f 0xf2135c26b0079 0xbbc01e426d84da 0x6360c6803c85df) (w 0xf20c9c1930079 0x9e40cd4195832a 0x118e467803c8337 0xf2256c9210079)) (q (w 0x285401e450d915a 0x154e4ba803c8a57 0xf22c1c9ef0079 0x22bc01e459393e6) (w 0x1206240803c8b2b 0xf22cbc8670079 0x2cc401e45c98e46 0x17ae536803c8bab)))))) (q (q (q (q (q (w 0xf230bcbaf0079 0x2f1401e461997ca 0x19e613c88688ccf 0xf234dcb3b0079) (w 0x28fc01e46a3980e 0x1bf650c803c8d77 0xf21a0c3410079 0x9e465146ff9a32)) (q (w 0x1c8e67a803c8e07 0x32c2393c2791215 0x331c01e474784f2 0x1e2654e803c8e97) (w 0xf23c7c9330079 0x2ccc01e47bd912e 0x1f46684803c8f8b 0xf2419c8a30079))) (q (q (w 0x36ac01e483f9a6e 0x2116615803c9087 0x35e2424ce010079 0xeac01e485584f2) (w 0x21965dc803c8757 0xf2316c62d0079 0x229401e415182a2 0x10fe21f803c90cf)) (q (w 0xf2434c2791b61 0xe1401e46cb8d96 0x21f65d5803c870b 0x312a2dac5b50079) (w 0x21cc01e488384f2 0x13f613c84fc90e7 0xf2445ce2f0079 0x6cc01e48919402)))) (q (q (q (w 0x225e562803c8367 0x39ca44cc9d50079 0x347c01e48a384f2 0xaf615e803c914b) (w 0xf20a3c1470079 0x119c01e446d88da 0x9e613c88ec88cf 0xf23bdc77b0079)) (q (w 0xb0401e48a99366 0xf639f803c8583 0x1cfe1b688c30ead 0xae01580291275) (w 0x3443abc9390f39 0x22b62908e529157 0x8bc3f380d11c41 0x15fc02748af82c2))) (q (q (w 0x24b43b5874b0ff2 0x1f9c06d88ab01a2 0x22ae4578161045e 0x2294457c5790ff1) (w 0x182452c8010e82 0x15fc6448b3f19c2 0x13840eb40618c3a 0x2dac03041d789d2)) (q (w 0x2f8c3ce48b38ad2 0x138454b48b78fce 0x2d7411787bd1002 0x20d414c83fd0bf6) (w 0x1f1c3fe83330c7a 0xb3c30e87e70f3a 0x1d0445588b70f12 0x1e24167879d0636))))) (q (q (q (q (w 0x3f43a088ab116e 0x1daa3c4c76b0f3a 0x36c1178789198a 0xac4b047bd8fce) (w 0x1daa45bc7e701ba 0x200432988b999ce 0x8bc3c488ab0e82 0x1bba45dc7e701b6)) (q (w 0x23ec2328461088e 0x16944b546ef81ae 0x1bbc3f345a59176 0xb3c2d288bb116e) (w 0x1f9c06b811f0f7a 0x1734452876a8b4b 0x1ef63a5876a8ddf 0x169429586ef059d))) (q (q (w 0x914167452b8f12 0x1d0452e822f0af2 0x22ac3c485cd0fce 0x1ef2122c52b01e6) (w 0x1fe452e822f0dda 0x169429580f3048a 0x8ba122c7890fce 0x194c3c780db1172)) (q (w 0x22ac3c482451002 0x2122122c7410fce 0x10844fa88d50452 0x47c5f380630182) (w 0x94c32987410246 0x9140b0871301fa 0x14ae027879d1002 0xc9c2d2c85f1005)))) (q (q (q (w 0xd4c1aa82c70c52 0x13c3ce86530a56 0x14ae3b5880104a6 0x1bbe25a84bd0141) (w 0x1fe23c4c5f70a9d 0x159c2b487fb1322 0x2a8c566478f8b9a 0x32242eb8b3f055e)) (q (w 0x187441c88810382 0x13842748a348f7b 0x1096212849a9093 0x16c444e836b1505) (w 0xdac238421d843a 0x126e2bf8b3f113a 0xe4a2d8ca030b8d 0x14645e784251646))) (q (q (w 0x183461048a589e6 0xee402c86fd10fa 0x14f243ec151075e 0xb341ec45938b26) (w 0x22ae0be8ad087b3 0x1e9c5d283951b69 0x29ba3d3c44f17fa 0x18bc3dc48b7889e)) (q (w 0x22e6279853e8c5f 0x25a245dc0e30781 0x2ff445d48bf8182 0x1c2c17288be9177) (w 0x225458487311176 0x22fe227837510ca 0x15fc155825b1021 0x28e441a814d05fa)))))))) (q (q (q (q (q (q (q (w 0x2194200804f0172 0x113c43f860506ea 0x320c26480ad0026 0x4e44a87430736) (w 0x20644108c23054d 0x269c30284010026 0x2b4227887f0bfe 0x22543a1839b0716)) (q (w 0x167c2bf87bc8027 0x1c64390804f0aca 0xe6c009870d0e2e 0x2a6c20088b50e86) (w 0x21fc2ff89a7112a 0x167c38c4013889e 0xcc0f087bd1b3e 0x1c5c67184750afe))) (q (q (w 0x5e472e837d0e1a 0x1c8205cc04f0b9a 0x2f7c2ff80b9134e 0xaf402781791cba) (w 0x2a6c2278b090802 0x20646ac81588173 0x1a6c2ff82e5134e 0x1004027817917be)) (q (w 0x78605c844f1612 0x96e647899f0849 0x20445c7884917e9 0xe6c0a6857f0f9e) (w 0x17340bc825b0d36 0x113c5848401009e 0x66205cc1e10172 0x4e05c801f0026)))) (q (q (q (w 0xcdc17e8c230555 0xb6465e88191042 0x13cc1c5839b117e 0x268c087819904e6) (w 0x100400f83ab1906 0x50c36e40b98026 0x113c05c8b091172 0xfb42be84228287)) (q (w 0xb6406086db0072 0xe6227837510ca 0xe41ba852d10c9 0x225400988bf0286) (w 0x113c58480b9085e 0x59432b85168073 0xee421c843b1c9e 0x13b425780330262))) (q (q (w 0xdf400b85ff08ea 0x371400a8e5d17be 0xe405c8013089e 0x132429a8df08263) (w 0x1b6c18788350fca 0x4c436a86dd1172 0x2e4009844f1612 0x35c42e680a08027)) (q (w 0xe40098b230173 0x18ba009c44f1b8a 0x22e443788210ca6 0x4c59187a309da) (w 0x4c62bf8c8c8073 0xc6c41086510725 0x207c23e81310f72 0x1e5c35d80f30072))))) (q (q (q (q (w 0x20442278729133e 0x1e8c276874d0802 0x371201cc0131646 0x56c4b84131889e) (w 0x4c3d18dd301e6 0x50e227837510ca 0x1c643ee82df0f71 0x22e439988bb0ca2)) (q (w 0x3040a188211cae 0xdd444a887f10ca 0x1d3400987a3089e 0x4c401c80b88287) (w 0x1b7205cc1430073 0x96c05683b100aa 0x2e40e18ae30736 0xe42178375112a))) (q (q (w 0xe745a68bac8073 0x50e05681128173 0xdd405c88950026 0x4dc39041c3885e) (w 0x150c51c87870f56 0x20ac41b87a883c3 0x124c264838b03c2 0x22ec0e1843312e2)) (q (w 0xe400984010572 0x2e444a80c110ca 0x70e2178375089e 0x78641b8bf90e41) (w 0x1e542be865314f5 0x1eac38488c5029a 0x1b6a0a6c54303c2 0x2ff4071870f02b6)))) (q (q (q (w 0xdd405c88950026 0x7860e188b9085e 0x21941df80130299 0xdd422781c31172) (w 0x25c201cc039085e 0xe407181e10226 0x10bc1ba80b90026 0x50c4b84039912a)) (q (w 0x225405c80390992 0xe6009842f06ea 0x124a05cca831055 0x1ca408980b700de) (w 0x4c227806f9b8a 0x2dc01040138072 0x4c01c80ad10c6 0x1e8454187a8816f))) (q (q (w 0x2e605c8818829b 0x13b43cb80b5095d 0x17fc6e280130042 0x113c01c80b708ee) (w 0xb442b6878c8027 0x5f40bf87dd1cc2 0x1c8201cc25f0502 0xe601c80cf185a)) (q (w 0xe601c8bf90e2d 0xe405acbff0e11 0x94c5e14039800e 0x20b43e040b78ca6) (w 0xb1c10380b710be 0xda401c8def0516 0x113c0798db508f2 0x29432c88b709e2)))))) (q (q (q (q (q (w 0x218c05680970972 0x7c0cc84b10042 0xe42408013096e 0x3cc6da847906d2) (w 0x196445b84f1089e 0x12e4052801f0332 0x8443180ad012e 0x70e00984b70962)) (q (w 0xda4236817b1959 0x313430e891703c3 0xe40e187ab0f42 0x22dc0cc80a50972) (w 0xda404b80f30742 0x19642788db508f2 0x8443180ad003e 0x113c00984b70962))) (q (q (w 0x2fa458286188073 0xe441087a30636 0xe8445b81990032 0x19642788db508f2) (w 0x8443180ad003e 0x113c00984b70962 0x20442bc881e8073 0x1e42df41c39042)) (q (w 0xda40f0847116c6 0x1e630e8635058e 0x2e403c8c33102d 0xda40a68a3906d2) (w 0x25c23c80390386 0xe8407980ad1b6a 0x196445b886309e2 0x113c00f81990042)))) (q (q (q (w 0x4c25c84b70962 0x1e602087be8073 0x12c42278dc50141 0xd2a05cc013096e) (w 0x4c400e8387002e 0x12dc01c80b90872 0x1f9a009c0130962 0xc465c40399386)) (q (w 0x15fc52484711542 0x189c27b86428173 0x1844137806e8263 0x5363f7832080df) (w 0x18c58e41c38f86 0x4c3d880d7024a 0x13c42768a77086a 0xc6c421879483c3))) (q (q (w 0x784574820785fa 0x31a20f0c4f30f82 0xaf66d0825b8b8a 0x1e540308c770f6d) (w 0x20d42ce831b040e 0xaf43dd87ad10f2 0x29dc1e981e10f7e 0x13cc3e084f109da)) (q (w 0x422030c7630992 0x14da084c92d14c2 0x2b220f0c3770b1e 0x14ea103c2530c9e) (w 0x193c19f42bd831a 0xd2e6d283b8867f 0x2120aac15518b1 0x38ca042c3bf085a))))) (q (q (q (q (w 0xd6c5ec834d030a 0x52a1d0c2530c9e 0x14bc4498cad018a 0x97c28f8565127e) (w 0x2dd41fd809c8297 0x1a7c35c823d16ce 0x1b7c05286690cd6 0x1c4039806b0de6)) (q (w 0x5f40bf81c900c6 0x6841d0814b02f6 0x5bc435819d033e 0x1f1c3a085650a3e) (w 0x16743d982530f3a 0x20042d987fb0b76 0x12d4228874e813b 0x1f9c5c980c11602))) (q (q (w 0x3f43fb8141023e 0xd440ac871302c2 0x1f1c3fe83bb0c52 0x1e7412f88010c9e) (w 0x15842e781e88297 0x16ec04e87f90296 0x94c3a085b90b66 0x192204ec8010f66)) (q (w 0x52e3278e3317f6 0xbc414380c10ead 0x14ac3fb814b030a 0x31942f6414b9002) (w 0x97c1dd86490992 0x27429587f70296 0x20043d9864f04a6 0x1c4a04ec76b0f3a)))) (q (q (q (w 0x52e3a0891517fe 0x52c2dd8a1d16fd 0xc943b582070e46 0x1ecc3278741013a) (w 0x17d4319409d9002 0xf7c261414b84fe 0x81e284876c82ff 0x142411ece030e29)) (q (w 0xebc03184130872 0x1d4a1a8c37b076a 0x11442518c210162 0xe9405d872f0986) (w 0xd4430a847f0b0e 0x387c04a40b18a02 0x2c61bd80b101be 0x2ec06fc17b0ea1))) (q (q (w 0xd4438a8587074a 0x120c11343a18162 0xe843d78e1506c6 0x228c610422786a2) (w 0xd461bd80710066 0x89e1d087af044e 0x127c26180df1a29 0x25c1a8885512e2)) (q (w 0x2c411380130e2a 0x25c056897081bf 0x17840e7876c8743 0xe841e6803f0a76) (w 0x37c1dc817f093e 0x2c411380970026 0x130a01fc37b1c2a 0x183403581e10f5e))))))) (q (q (q (q (q (q (w 0x13f44418c2104f2 0xdec30a803f0022 0x114c6ad80ee807f 0xfc23984750c1a) (w 0x7201fc37b0c2a 0xd940f0806b186a 0x1f5c30684510cf2 0x185470a8473015e)) (q (w 0x3612057c03f06f6 0x155433c8365084e 0x2c61bd8e1508a6 0x37e00e84270731) (w 0x30407180950e71 0x37c25c80b11842 0xfc05784bd096a 0xd441a5409586f6))) (q (q (w 0xfc05784b5012a 0x20fc1e3403f86f6 0x80c306855501be 0x385407588db1842) (w 0xdec01f81510c2a 0x219421c84c2812b 0xd8c1e08365075e 0xdec01f81511c2a)) (q (w 0x10c46d14095812a 0x21141bd809501be 0x104c1034095807e 0x3fc07e879c815f) (w 0x368c4d280ae8163 0x54470a8845079a 0x2be04a837b007e 0x2bc15e85e10399)))) (q (q (q (w 0xf346d1805900be 0x2540a88e15108a 0xed201fc37b007e 0x3084060803f18c2) (w 0xfe1bd809508a2 0x16622984510aa9 0xecc02b80550555 0x17602e8dc080af)) (q (w 0x14ea02fc26f0c25 0x14ea04ac5910326 0x17402b40af9702 0x176072828c80af) (w 0x1b7206fc1490521 0xfc04b869b01ca 0x7860f3833681df 0x260431a861f0919))) (q (q (w 0x1d943b987630932 0x2043b141e78e0a 0x4c586876a840f 0x270c03e82f4844f) (w 0xaf64c1820684f3 0x10b420284f50ef2 0xa3217ac0130ed6 0x10b404f80850076)) (q (w 0x2f2c1a2403b84d6 0x1dcc3b1849903ce 0x2163828aa10eca 0x234042835b0b29) (w 0xee1f787250076 0x1d8401d81630109 0x334061842100c6 0x2ad46618bd104f2))))) (q (q (q (q (w 0x89c17a870507de 0x306201dc0130ed6 0x217c3bc40858c9a 0x1ddc17e8085011b) (w 0x1d8c24c86d7066e 0xec37280810e0a 0x32cc1bd876e813f 0xa1c23a817b06d2)) (q (w 0x2e444be82c7072e 0x5ac3bb8d690ec6 0x2043b18deb0ef2 0xec372809f0972) (w 0x145201dc0130ed6 0x27e27a816b0416 0x1de40b5820b03d5 0x4c3b580931bd6))) (q (q (w 0x1de2049c4b90076 0x1b940af809f1306 0x4c3b587630126 0x24e04084b90076) (w 0x2e64105837b1b45 0x1ac4046409f829e 0x24c040803f0932 0x1daa01dc03b013e)) (q (w 0x100a046c013057a 0x13bc5dd88950182 0x2343bc84390a7e 0x1082046c03b196e) (w 0xda43b78477172e 0x225423a888500b2 0x2c340408763196e 0xec0468777013e)))) (q (q (q (w 0x1db201dc0130ed6 0xa3a046c03b0a0a 0x135404640938326 0x1d8a046c03b0eda) (w 0x2243b7409f9572 0x1b0c6ed8c21014a 0x30bc3b880f3049e 0x1dcc58b87a712e2)) (q (w 0x2343b5844f0eca 0xcf40df809f17f6 0x1d8c16c8bff0e0a 0x27e01d876d00fa) (w 0x27e04f852d040d 0x25dc3bc80a30bd5 0x1db404f808d0ed6 0x2c841c0408d8076))) (q (q (w 0x27e31a861f0a12 0x1d8c04687050932 0xec3b687650102 0x2e3c03a87768077) (w 0x35ea040cc750ec6 0x350c49a408d89e6 0x28e01d87690932 0x2eea052c4f310dd)) (q (w 0x23405287911b8e 0x654143408d8a86 0x2d3c052c6c30c2e 0xb1c19087611906) (w 0x1b946b48b9112fa 0x1d8c3b2877303fa 0x19343bb80a309e6 0x1f4282876d011a)))))) (q (q (q (q (q (w 0x1d820a7c0810ef2 0x13cc28a41e78642 0x1d8c5c886e502be 0x23432687770146) (w 0x1d8c5c886e50876 0x236046864d0eee 0x79c0da8c830149 0x1dcc04682c705b2)) (q (w 0x28c27987630eca 0x1de403e814f011b 0x206282876d0102 0x204052c6bd0ed5) (w 0x31a2040c03b0ed2 0xec4ff807d12ae 0x7ae01d89fe829f 0x1b0c0db83770331))) (q (q (w 0x10942a084ff075e 0x14843928b230ae2 0x268c0db41fd8736 0x39b422041b78032) (w 0x10a42038da5006a 0x81e1bf8b45076a 0x1b0c2a38d6b09fd 0x31a429081b7040e)) (q (w 0x7ac0dbc1fd0736 0x2b82103c0810ee2 0x13dc3138a710106 0x1db410389770ef2) (w 0x7ac72a839b03fa 0x2060408771029e 0xe6c2648455091d 0x24ea041c081036e)))) (q (q (q (w 0x14dc29c836902f6 0x26ac232414f81ae 0x138427483bc836f 0xabc18e869903d7) (w 0x1d943b9883917ea 0x23ec30e863503ee 0x17a411888e083ef 0x1db444084390b3a)) (q (w 0x1d43b184db061e 0x23ec2be81f70eee 0x7de04187710102 0xed41dc83dd0cb1) (w 0x1834301853d006a 0xd6392837f08aa 0x48c6ed823718f5 0xc1c533833b1bda))) (q (q (w 0x2d3c24a876101e6 0xd41b28047073a 0x1d94392877308ae 0x204264803b0ed2) (w 0xd60fb807d0ec6 0x1d943b98c8303cd 0xbac3b641e78ec6 0x1b9419e8b7b011a)) (q (w 0x11461f82c700fe 0x35c0318195050e 0x47c09187050182 0x1d8c3bc808114ba) (w 0xec3b481f700fa 0xe2c07980830ee2 0x79c361837f091e 0xd4617807d0922))))) (q (q (q (q (w 0xd60fb80810992 0x1542022c1d31949 0x19402586c50ace 0x117c09185f7009a) (w 0x35466e86ab01ea 0x1fe1de86bf1bca 0x292040c4cf04ad 0xd601d8769006a)) (q (w 0x20e71f81490aad 0x95a046c5f50821 0x1aaa0cac4cf09b2 0x117c23083d501aa) (w 0x11941ea8de483a7 0x1404260803483cf 0x1dfc0ee41f78076 0x2f2c55c84cf17d6))) (q (q (w 0x1d943b983f30a52 0x141401d87690a4a 0x9320eec5090ec2 0x14143b283f305b2) (w 0x16d404142078a12 0x181c1f483e3070a 0x196c1c98b4b097e 0x2eda041ce710366)) (q (w 0x6ce0d9826b1c7e 0xda4105c91f051d 0x14340d980950326 0x17343688699041a) (w 0x14a45e58ab90106 0xfcc103843704d6 0x1dcc5fd85050a12 0xd429287650e4a)))) (q (q (q (w 0x25dc3bc83330a02 0x7740fb803b0ed2 0x25dc03e40838efa 0x33da041c0830ec6) (w 0x2562cf85f318da 0x1b9a0c9c03b1251 0xec3b48705193e 0x12ec2598bba8367)) (q (w 0x776041876d006a 0x199c0da81990d85 0x1db401a87250976 0x9ac0c9876b0106) (w 0x55c04a8222806b 0x6cc230876300fa 0xec3b480351a86 0x64c3b581fd0ee2))) (q (q (w 0x265201ac0830eda 0x1f43bb859f1b6e 0x1dc423085f300ea 0x1db40c9876b03fa) (w 0x28c01d87690106 0x55e01d87691a86 0x6663b287730641 0x1f4048831919e5)) (q (w 0x4ec0cc876300ea 0x7f401a876102ae 0x20c3b681930ed6 0x3cc01d87691b72) (w 0x20c3b681dd10c6 0xd60ab81930ed6 0x2a5439d8c8d0d0d 0x20e5cc857f0cda))))))))) (q (q (q (q (q (q (q (q (w 0x2bb45ba8a590d89 0x1d943b98d3f0a12 0x1dc428f803b0ed2 0x652048c0350ede) (w 0x1dc40488d3f164e 0xd428284c91606 0x1d8c4bb87790b9a 0x2463b9876500ea)) (q (w 0xcdc31f83d903d5 0x2384440821516d6 0x1dcc0abc30f0c3a 0x1da401a876f0eca) (w 0x1de403a87630076 0x19642dc86a68327 0x12ec2598bbb032b 0x64c279864d0a26))) (q (q (w 0x1c94048876d0872 0x12cc32c8e5a8123 0xd401d87250976 0x343410e85d68327) (w 0x2ae419d8e3b167e 0x1b946b4857f1732 0x1d943b98193128e 0xd43b7803b0ed2)) (q (w 0x1f43b180910eee 0x2c920c9c4f30c72 0x35a459187710ac6 0x64c209843b084a) (w 0x2443bb80350ede 0x64e31c807d0ec6 0x1db20ccc0c1051d 0x1f43b181930106)))) (q (q (q (w 0x1dbc3b287730c72 0x1ddc01d8769006a 0xd407c40838122 0x20c3bc80910eee) (w 0x24606e873e8107 0x37606a8a170b5d 0xec3b480830149 0x1d603a80a30077)) (q (w 0xd43b78c9f11ad 0xee03a87770076 0xec3b1857900f9 0xd43b780750eee) (w 0xee198834c806b 0xa3a03ac2410069 0x216a03ec17702e6 0x1a8c01a40838622))) (q (q (w 0x16a427183fe8147 0x62401a40a587ea 0x626019897e81f3 0xd20c9c74b0069) (w 0x32fc01a41af835e 0x40432e41b389e6 0x12c3ac40f781ee 0x1a2407b89551926)) (q (w 0x252a07bc84b0cfe 0x1af43ce41b5833a 0x34f20f5c79b03bb 0x2a8c57e41f78736) (w 0x1a841de81e107b2 0x78630e8b27099a 0xd20fec1a118fd 0x36941d8418b8316))))) (q (q (q (q (w 0x73e0e78034840f 0xd20c2c1850069 0x63401a41b18362 0x1804307828a831b) (w 0x194c1238354841b 0x87613682c4842b 0xd20e2c1c50069 0x182c14541ab8356)) (q (w 0x1bfc3f942278bfe 0x61471942378fd6 0x91e26a87e88483 0xd2126c7230069) (w 0x235401a41cb8396 0x375430384a0849f 0xf8463e825789f2 0x1d144cc89e50412))) (q (q (w 0xd42d9864f0262 0x118c0318d7e8413 0x11f4192879f1c66 0x1fdc08582fd006a) (w 0x82610483250f3e 0x261c41d82ad18f9 0x191431387451332 0x82632785b30412)) (q (w 0x156c1c5819d12b5 0x16f213cc1050ab2 0xbf4534829d0716 0x16cc0828279160e) (w 0x191444d898684f3 0x1e545128654853b 0xabe1fe85ac855b 0xcdc20682110f31)))) (q (q (q (w 0x49408f833d0092 0xd215ec0cf05ae 0xd2162c26b18aa 0x247473041ad835a) (w 0x2a0c41042eb8b12 0xcba17ac82b1032 0xc660ef880b0e6e 0x536003814d03d5)) (q (w 0x2e7c44e8a5516f9 0x13c41e8433185aa 0x218c0b4434b89da 0xd460ab86da82d3) (w 0xe161ab86c109e6 0xe14437864d06a1 0xd5c36080b70e62 0xe241f283e30d8e))) (q (q (w 0xd8436e80130d92 0x351462f4351806a 0x36d2078c0f102d2 0x15f429c85e5118e) (w 0xbdc29c416991f6 0x1cc447d891b0afa 0x3c436d81690ca6 0x1b241a883770696)) (q (w 0x1b7470380130872 0xd840ef8add06ce 0x19340a240f188fe 0xfc2cd80b6828b) (w 0xd840ec86dd006a 0x260c36f40b786ea 0xd8405b873101e2 0xe1c39b808482d3)))))) (q (q (q (q (q (w 0x2de05b83610dba 0x14fc0b584ef07a1 0xdd41b086dd016e 0x2dc0b486da816f) (w 0x2dc35e86c8816f 0x1e4a05bc0f10dbe 0x147c560817101ba 0x35c23240dd83ea)) (q (w 0x32b456380dd01e3 0x1b0470387351aa2 0x1b1c1b0836906ae 0x37636480b70e72) (w 0x37436483690889 0x5a67038d5081bb 0x1a4a0ecce0706c1 0xcf411f869d0ad6))) (q (q (w 0x2f620efc2b30a6a 0xd8436e817515ba 0x1d7470b848e85ef 0x77c11881e105e6) (w 0x1cc429a8ac1067a 0x15f42c4837505ee 0x32b456381f5006a 0x5a40ec87350a3e)) (q (w 0xd5c36081790dba 0x2dc39c836106d2 0x37436f844f0d8e 0x76617b8034816f) (w 0x3cc08282ab0e59 0x7220efc17502ee 0x8c40ef812300c6 0x14d471b833d05fa)))) (q (q (q (w 0x5d456e81d90e62 0xd405b80dd06c2 0x11941638198816f 0x3760bb80f1126e) (w 0x1b2406e80f1086d 0xd8405b8add06d2 0x2de1b080b71c2a 0x119a06ec4390849)) (q (w 0x13cc36740f18baa 0x6662b18d8c82ef 0x21a20e4c42105f1 0x3a41c141d98ae6) (w 0xf621b803c83bf 0xcfa0f0c4210581 0x9ac72841f5864e 0x23e326808e8557))) (q (q (w 0x164a160c56d0d99 0x79418c42f3886e 0xbde2b7886c83cb 0x1d7a17cc3591161) (w 0x169c2bd431986b2 0xcfe16c8422864f 0x2921a5c5650e91 0x35401540a5871a)) (q (w 0x5c628f81708057 0x9ac14988d30fc1 0x926124803486a3 0xd2125c24b0069) (w 0x94401a4187830e 0x94e129803484a3 0xd212ac2550069 0x90c01a41bd837a))))) (q (q (q (q (w 0x1ce03980348487 0xd2036c06d0069 0x69c01a406b80d6 0x6a60d48034834f) (w 0xd20c7c18f0069 0x71c01a407180e2 0xd60e68034838f 0x3f44708a130fc9)) (q (w 0x284c19b41cd8612 0x3741d743598676 0x10dc0c6853c86c3 0x1b2463e812f0707) (w 0xd9c360803f06c2 0xf041b186dd016e 0x15721b0c3c7079a 0x197c2494385835e))) (q (q (w 0x2b521c3c36506c6 0x18c1c3438980e6 0xe1e1b180b7076a 0x30021c9c6150a79) (w 0x3c423c437986f2 0x141426884cb0702 0xd94210845d06ae 0x1b7a1c0c739016e)) (q (w 0x5cc1c3839797de 0x287415143998e72 0x35c2be892c8743 0x2dc1b081730a76) (w 0x11fc0b483868767 0x354c1b1855882d3 0x1b6c1b386dd0b66 0x35c0548dcc8777)))) (q (q (q (w 0x1b1c06b892d077f 0x5d40e343b38766 0x1b74129838702e6 0xf1e0d389148783) (w 0xb0a1e0c3c10da9 0xeec39a851f1582 0xe4c36381690ad6 0xf0416c852d0732)) (q (w 0xd9c05b83570a02 0x1ce21c9c3b30d92 0xecc36483930026 0xe664fc86dc8727) (w 0x33c1c98ab50dbd 0xe9a1ccc3990046 0xe6436a8023019e 0x12e458684748047))) (q (q (w 0xe4c36f80b70046 0x1ce41c983968047 0x198c63840238046 0x1c7406980c50727) (w 0xe5e612821105b2 0x8e01183b30d91 0x187431f82fd0521 0x8c26484f30db6)) (q (w 0x125c6ae83648523 0xa46561870f0522 0x3cc1488d5d06c5 0xa46561870f0246) (w 0x18c05b88dd0db9 0x15ac16142918522 0xe6628483f30587 0xb1c16f80f10515))))))) (q (q (q (q (q (q (w 0x1c3c13586c90842 0x8c1ab86c10642 0x1c3c316861b0c6a 0xd9c36083570642) (w 0x1b2422780230842 0xd9c417862c8767 0x8c364844f0842 0x18d42648a288783)) (q (w 0xf04387850501fa 0x1ce44bb86db0c9e 0x1b741d986d50522 0x125c03e83628783) (w 0x3f408f84c90182 0x108438781130a0a 0xa4439c86c9089e 0x1f61e082c70046))) (q (q (w 0x1f4135832505f5 0x1b6c32783c1058e 0xa4439c86dd12ee 0x1f61d986d50046) (w 0x5e411181e5070d 0xacc1c941e58046 0x129406382fb82e2 0x71c39a82530daa)) (q (w 0xe1c703817302ea 0xd5c36381691712 0x1f423f86dd0d82 0x14120b4c2910e72) (w 0x1f1416381738732 0x5a421b8361165a 0x1f40f2870f0892 0x1b041ab82910e72)))) (q (q (q (w 0x1af436f407d8046 0x270c36f416980fa 0x7241b1417580fa 0x5d43878223070a) (w 0x159439a83bb02eb 0x1b24011836702f2 0x5e40ba41e582d2 0x5a4364802306ce)) (q (w 0xbe41e541758776 0x29ac014812486c3 0xd0c05343938046 0xd840008393195a) (w 0x1a8434886850d52 0x5a401186c106ae 0x1874175851f1cce 0x7940ba8735014a))) (q (q (w 0xad2000c07d0dbe 0x121c41a89f1020a 0x2ce426e85fd0b56 0x187473380010896) (w 0x1cd428f80230d82 0x1f436f81e502ea 0x1f45aa86de8003 0x2184175884c814f)) (q (w 0x1b042fa85fb04ce 0x4140ba8735014e 0x2aa133c07d0dbe 0x1ce44298b270632) (w 0xe341c487750dc6 0x2dc36083570716 0x29c36e81690046 0x99c14d819f0626))))) (q (q (q (q (w 0x7940ba8735020a 0xd2a055c07d0dbe 0x122c1fe82eb0da6 0x414055898b1c0a) (w 0x29c0bc86c106ae 0x7940ba87350002 0xe02000c07d0dbe 0x1b540e483630eea)) (q (w 0x5e4000870f0446 0x1b7c01180b70dba 0x1b1c0b486c900fa 0x2dc1b380230706) (w 0x48401482808003 0x61c0e540a781a6 0x333a055c0711c7e 0x2de0e582a3030e))) (q (q (w 0xaf409280290505 0x19a2090c0cf05ae 0x1a20baca171c36 0x19841de8671083a) (w 0x12e06a804b19ba 0x5e6125824303d1 0xd20c3c41516f9 0xdfc00441c9835e)) (q (w 0x6bc4ef4009831e 0x21842a4895483cb 0xe2121c5f7020a 0x183c24242678d7a) (w 0x3cc15482a705fa 0x60a140c1af05c2 0x9841e7827f005a 0x98634081d505a2)))) (q (q (q (w 0x3a415ac0e30001 0x13fc5a2800081d3 0x31a429085c5080e 0xad423a42bd8736) (w 0x11d215ac44f1612 0x31f439c849f015a 0x10c4213806b00e2 0x31f2056c3af076a)) (q (w 0xc941a942d79706 0x1a6c0a8873885c3 0xd5e5d28bfc8687 0x3ac46d820318f9) (w 0x12d444743618842 0xd8e45b83571706 0x4c2096c12d1791 0x126a1b3c5e30bbe))) (q (q (w 0x7121bfc57f0ba2 0x6c42af43818462 0x9540e74389873e 0x14840c7895c8727) (w 0xecc42a88768767 0x159c69d8807012e 0x32821e0c5cd089e 0x153c2a885a1009a)) (q (w 0x5240ce811b004a 0x98c15289df01e6 0x201c13f825d0bf2 0x1f743cf83250f06) (w 0x1f2c06782e50782 0x173423f87150e8a 0x37e19280de8237 0xdd4432817f0761)))))) (q (q (q (q (q (w 0x22dc2278b8318fa 0xe6c29188d884c7 0x1bf4077826f15e2 0x98c1ce86bb114e) (w 0x113c3a284210b2e 0x98c08d87b484c7 0x1e7c17e8be88783 0x13dc31388290c8e)) (q (w 0x20345218ce918fa 0x22dc3da82630782 0x123c6c380ac8783 0x22dc2278b83175a) (w 0xdd41d482d6815b 0x98c0358343116e 0x25604a85fc84c7 0x66c0f48271016d))) (q (q (w 0xd40e5824900ea 0xdc0c440b7835e 0x73c68e81ca806f 0xaa40d381e88313) (w 0x66e3f088bd04e2 0x18d2138c24b039d 0x92401a42d78c96 0xc401788928687)) (q (w 0xb6e16882da805f 0x1ab213ecab104f9 0x8840e343a9835e 0x1b41c943cb8546) (w 0x21e41968e1880db 0x147c4dc863d10d6 0x5f4297432d8c3a 0xfc40643938b16)))) (q (q (q (w 0xf36403888d0ace 0x24e21e7c2530699 0xc941e74127824e 0x1542c88b52879f) (w 0x7427b8a71110e 0x177400c8011114e 0x1ac0d6824e8023 0xf462d983888033)) (q (w 0xe821eac185038d 0x33ea1d0c5bb034e 0x92c2f743dd8356 0x1b641a5424b8b22) (w 0x87a1a5c16d10d6 0x16cc10fc5071206 0xf8e0b184a887c3 0xf0e25383c30141))) (q (q (w 0x269c08a84fd1bc1 0x1164154860b04e6 0xf0c15c81af03ca 0x7401143c3864a) (w 0x191c31380170042 0x1c621f6c4f3010a 0x58455643f597f2 0x7400b800087f7)) (q (w 0x261c21580178042 0x16cc6b982531076 0x5400d8022803b 0x10240e24021803e) (w 0x145c25880dc87ff 0x13bc00b44018a32 0x10064e5840109ea 0xaec28d83e9002d))))) (q (q (q (q (w 0x182c2d842bb9b96 0x2bfc4d386490736 0x71a1f4c4f3064a 0x7c410280110376) (w 0x8428884f3110e 0x17b42dd8c0f1786 0x73a008c43904a6 0xa320ddc1ff040a)) (q (w 0x36e43d841ff8316 0x100e6a483bc840b 0x1c1904405994a 0x14ca204c293080f) (w 0x634179828706d2 0x10364e8870685e7 0x83c14b81b90ffd 0x1a64182833b0466))) (q (q (w 0x2f2c28483f30da2 0x2ae455285050a52 0xafc0b941b99536 0xe8c19e41738f86) (w 0x8ce2f88050841f 0x3734496813f08c9 0x388c179413f81ae 0x5043ca42978326)) (q (w 0x55427d878c85e7 0x6fc19b82ff1416 0x28a0aaca1f05b2 0x1faa211c2c510e6) (w 0x289449a442591de 0x5400d8290884f 0x206c2044291803e 0x924719834e8853)))) (q (q (q (w 0x10ae40d8140869f 0x584376834f06a9 0x38cc637434f8ca2 0x10b616382f10c6a) (w 0x42612f84110211 0xc0419884030679 0x61c3508c9d0616 0xc2e52c8bd714fe)) (q (w 0x19a463d8aef0d2d 0x4944e880fb0056 0x1d1c1a38db914ce 0xc2e54d8bd70616) (w 0x49435f802b01e9 0x81452c818714fe 0xc2c3df80d717ae 0x28bc63d42059536))) (q (q (w 0x299c01580491a4a 0x2f5c092811f13a2 0x8143da880d0e06 0x2bbc34a42059536) (w 0x299c07d80f518f6 0xefc3db430b8056 0x246c06b892d027e 0xd1c5eb830a8663)) (q (w 0x49408f80d713a2 0xbc1b8430b81ae 0x1734084434780a2 0x1c42b811e86e3) (w 0x2f3437844038526 0xa407d8068885f 0x3ee0928283023e 0x60c4e2804d04f9)))))))) (q (q (q (q (q (q (w 0x19a407a80890246 0x1a3407d80c501a6 0x1fc434b86730d06 0x30ea044c2110602) (w 0x3ee01483910f02 0x6fc13ecb910111 0xc0616c8c2512fa 0x1fcc2b387c30fde)) (q (w 0x10c619887b10fda 0x1f7417f823904ed 0x334412f8337067a 0x31420142779bb2) (w 0xb541648b730d2a 0x97c6688dd904ee 0x1f0c3f787f30862 0x9de19887ed0f62))) (q (q (w 0x3d2201c2d90f61 0xa0c08f86950052 0x198a014c12505b6 0x22469282839652) (w 0x31406980898fe2 0x25f40df82110052 0x1fbc3e182d9184a 0x9fc06281548053)) (q (w 0xa412f8dd90806 0xa63d887c30fde 0x55616d82c1067d 0xb04341818306f1) (w 0x34c0df8ab90fe2 0x1a7411f8b2702aa 0xcf419b821104c2 0x1fbc0aac2d9037e)))) (q (q (q (w 0xa42b285cd0fd2 0xcc43f687b104ee 0xbf425d83ec8053 0x19345ff83370e22) (w 0x9dc21c814505b2 0xa619887b10052 0x37ca130c7fd0615 0x1ec213bc0291236)) (q (w 0x28b43cd42c182e6 0xcdc06280888617 0x2ad40df897d1bb6 0x1f0c3f782d901fe) (w 0x1fbc19087ed0fce 0xa413b87b10f86 0x1fa412385048113 0x6f448c42478fce))) (q (q (w 0xc7c5c98d1502f2 0x38fc71a808509de 0x21621c864d0496 0x1fcc3f582470616) (w 0x1f9c04485670aca 0xa413b87b10fda 0xe4461d40298042 0xe1a044c51f02e2)) (q (w 0x11c004828f04de 0x1e84539818d086e 0x30406380d505f6 0x1ba40f382c700e6) (w 0x29fc64b83f30732 0x1c3cf85090a0a 0x11e2e682b91536 0x61414380c11bc9))))) (q (q (q (q (w 0xfcc0dec9bb058e 0x141428484c90732 0x173415c8aa514fe 0x1bfc402427784d6) (w 0xb142e6842310e6 0xcc616f86e68617 0x11c13b830b0e2a 0x173454d80290cb6)) (q (w 0x1e8c32d8276808f 0x2a6c0148047100e 0x2bd404040478b9a 0x206284850507e6) (w 0x9de54d880d0fbe 0x2a6c00380810f3d 0xde655280808617 0x103c06ac0d505f5))) (q (q (w 0x9c60c2827085f7 0x47c03180f306a2 0x299c06a8351824a 0xde43e58297100a) (w 0x2a6c01482770616 0x1f4c5024277808e 0x11c54d8277100e 0x1a3c35a8088808f)) (q (w 0x2bd426c86a10d7e 0xa5c28485050f6e 0x1ee43da879514b2 0xa454d80470f5a) (w 0x341c70440478d7a 0x9de28f872b0062 0x1022185c8090811 0xfb602383799536)))) (q (q (q (w 0x1fa1b5c36b0b01 0x29fc284807f94b2 0x100e3dc87bb030e 0x257c31b862104ed) (w 0x1c2018a950afe 0x1ed43dc87bb0526 0xfb43dd87b50282 0xa40238293000e)) (q (w 0x13240de8398808f 0x196c2848505082a 0x1d04014826b14fe 0x37cc3fb87c70ffa) (w 0x6f62e680470d7a 0x9de454857f1c1d 0x1af41f6c7fd0811 0x11c6f981bd03d6))) (q (q (w 0x1ff43e387f70102 0x1af40238df30ff6 0xedc25982b6808f 0x10ec039894702be) (w 0x171c58340818522 0xa44279883f1b92 0x57e13582a3034e 0x64c0af8221039d)) (q (w 0x57e0c580710522 0x2cfc68684690bb5 0xda4307820a837b 0x82e21b853b0a72) (w 0x15f42eb85a30379 0xb74166823b0416 0x1c32a86e9058e 0x6342e684230102)))))) (q (q (q (q (q (w 0xade4c78426837b 0xb14641815f02d1 0x6f415b440389e6 0x173427984030f46) (w 0x280c28641bd9536 0x64444c828713ae 0x153a207c26b10e6 0xb741c7854d00a6)) (q (w 0x147c59f85d10c6e 0x1e8c3d088ff16d6 0x14e5478a9b0b9a 0xbec34587cd1991) (w 0x15fc0b88a670cc2 0x62c20787190e2e 0xb146418387004a 0x6f4547833100a6))) (q (q (w 0x173414884f31536 0x6f62be820a80a7 0x102452d823b0df1 0x1c6c204423b8102) (w 0x13cc02983310476 0x2d72029c029008e 0x62c207870b1b5a 0x320c20183870f6e)) (q (w 0xa442798795058a 0x6741c0423b8b9a 0x168420c8c810bb2 0x15ac1f886be8703) (w 0xf4c037828e8833 0xe0420c8a73058e 0x30403180650cc6 0x24e45338ddb0246)))) (q (q (q (w 0x1eb404086eb01fa 0x63429282930f76 0x24741c74381886e 0x111c67b8aa10272) (w 0x3445ae84650be6 0x18dc0f98a908833 0x15fc28f83eb1a0e 0x106438583810f6e)) (q (w 0x14c3d687b90476 0x14e02384f30052 0x320c1c3818b081d 0xc843d4423b858a) (w 0x208c198871f0476 0xa4427987bf0fbe 0x12cc0ca80168703 0x193443782910976))) (q (q (w 0x1b41c3419589e6 0x23c6418165030a 0x1b614884f3058a 0x1242047c2b70f29) (w 0x1c2c22180d118be 0x23c54d83210a8a 0x6540f1806d000e 0xe04326886f114a)) (q (w 0x11c01484f300a6 0xf2c0d3850c80a7 0x23e135818d0326 0x19a42d082190d2d) (w 0xacc0b8851f05f6 0x2a0c1b6857f0ba2 0x1ff404787f914ce 0x7aa10cc6bd0f8e))))) (q (q (q (w 0x8bc10c82918812 0x1af43fe822b0662 0x1fe406380d48433 0x1f1c115808506a2) (w 0x1af43fe82910d7a 0x37cc3fd82191002 0xa435e804700a6 0x108c2148830808f)) (q (w 0x159c2e68a391b3a 0x31e6a3813c80a7 0x159c6ce80531b36 0x14e02380290b9a) (w 0x142428283f300fd 0x1e8c2b2807f8a52 0x3560038a9b0f3e 0x223209ec1b90615))) (q (q (w 0x4f429285650856 0x1fa10cc00701aa 0x11203fc565154a 0xfcc1cc8b6b059a) (w 0x20442848a590a0a 0x2a6c446807f0fa6 0x11c0298219011e 0x6c0b440458052)) (w 0xb4c01f002a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9798992004),(1,2109625644956748708408589589594131),(2,32040223829836485148057604),(3,1491011),(4,1080989814583525509),(7,1805979735667294212),(8,5192928280800945807475753027551285),(9,15101255893),(11,14631420108),(12,132504104657031),(14,9445881516150925041857),(16,1335349),(17,80273342496821),(20,1148544363045322805),(21,46732801024005),(23,37936842579973),(26,11812520072),(27,1098996520873697413),(28,963886877013344311),(29,77380624270623806024188077),(30,1031430429486719028),(31,16175112405),(32,16107708528),(33,139649050722388),(34,42373807874515158517945274839463534657),(35,9408875422067284836437),(37,144295842289554139232384481544417858174985),(39,123708011634800),(40,3837386691972967055367),(41,77077507471096997284290645),(43,7674728344656025108615),(44,117112150016204),(45,1040451373978804359),(46,9002970472558433034292),(47,9224471039422762213428),(48,8523409194579947683904),(53,1122439),(54,5172611204040121829465381215109172),(55,8302003219251584196660),(56,1122437),(57,1187977),(58,12953460911),(60,16107044928),(61,279806488733480985624857550895),(62,118207298977924),(63,477439291774738517),(64,1013431976378736785),(65,47832715681845),(66,631422266265797934943435153570),(67,1220663),(68,807225765499196308102884999222),(69,138003609215111),(70,8254824493),(71,1031424930854707252),(72,55531041890309),(73,73752924452052736723288116),(74,532352604789000800607461457970),(75,125908511531156),(77,4169428067707552964637),(78,1148535560240545856),(79,436885452101222429),(80,131956026753228),(81,125906363514932),(82,69825901289551),(83,29140413759493),(84,490947890425143316),(85,1148522920622211205),(86,77077913340000666218184800),(87,125907236061244),(88,14362787863),(89,1148541614467227795),(90,100066027552821),(91,69823878667337790664015925),(92,279806489250093389284672634909),(93,127008962683044),(94,129757741752484),(95,959372835784204340),(99,8486204891529061343261),(101,5704687635),(106,8486511180285529989174),(109,5704687645),(110,15101280465),(111,77077876405968025511034932),(112,86321663205428),(114,117107988783156),(115,86321663090740),(116,117108525670534),(117,117108525670452),(118,117107988668468),(119,1031442526463115316),(120,671110017394835484),(122,218257487486980),(123,252569994295951702154946166788),(124,15369347237),(125,3635421656706043842045700279838135323577073669),(131,391859351230799900),(132,504449891201097748),(134,423386197420032007),(136,1098981675117879348),(139,8523374642),(140,126458200227942),(141,42373686157774010736737660209032069173),(144,477417848747499549),(147,103365099315252),(150,7748474770410060284051),(151,58280626528309),(152,1153061708313092311),(153,9408852908469007302810),(154,490925348289355796),(155,30240126771220),(156,7583670301),(158,8264645803161430794295),(159,15368626229),(160,4132548107403459575863),(161,100065692786822),(162,9408924968811891450064),(163,8855464082210779111476),(164,1080982120351064196),(165,59377654865940),(166,963886880704331841),(167,9003074083391569305653),(168,117111142899764),(169,103915459944500),(170,4132548109053532315701),(171,4685950431813769379905),(172,3557179421),(173,14966317111),(174,1040455223410737285),(175,5172608729671717190693563118166068),(180,1335381),(181,1148550411231920335),(182,56631627399206),(183,60480052568102),(184,6913040391),(185,7822284264149722234945),(186,1824004582758465540),(187,1148541615004549206),(188,132503634845858),(191,1008927827197304988),(192,1315079681447600132),(193,1315106069726666756),(194,11611185204),(195,7584096335),(196,1035927980860309638),(197,11074052148),(198,15369281588),(199,15369281669),(200,95118292983860),(201,125906699345972),(202,1148550411231879325),(203,55531981676597),(204,508963389520404559),(205,1148518521837469846),(209,1099002018432000147),(210,459414994439020564),(211,12282355879),(212,11745419399),(213,15503581351),(214,12282290311),(215,15503646887),(216,15503515783),(217,9408924972110761877666),(218,11207630898),(219,73752924623181821686489108),(220,4132521085805695344695),(221,15906218120),(222,8449455552656189333556),(223,4362510381),(224,8523710524),(225,116553870221367),(226,96768164659336),(227,11812520100),(228,127005875372168),(229,11141415048),(230,572015431222042679),(231,11812503688),(233,32040223973973116251152462),(234,1769972931565568044),(235,38387305910391853193617452),(236,12885778485),(237,262463237744553761984366157830),(238,117659958681654),(239,981901830580838533),(240,120960574332980),(241,1153045214095073436),(242,1148544911525994674),(243,477428295181910036),(244,102266259734690),(245,117661972742198),(248,1153054009516892333),(250,1148550409084174511),(251,1148544913673740498),(252,47832446976007),(254,17614360255192095367082411884791611396),(255,1098976175546474548),(256,2069021201088611412086966324445188),(257,1098998719897116820),(258,8855446078258233909301),(259,8892312537111576248453),(260,9408924972110694588512),(261,8707894630470675767348),(262,124807187431476),(263,3837377684774383484973),(265,26941189210134),(266,8892344059559652221088),(270,9224227824150619832372),(271,5192928283823850755915923607650466),(272,105016045478050),(273,106115153920052),(274,5192928283521582371481575832928444),(275,138001326964788),(278,76775645023129110087983270),(279,117661972529180),(281,4538367473122336456711),(283,8855464092653790593076),(285,631421963776043561212148162612),(286,1008892084880842760),(288,1148524020670701620),(289,463925193283657781),(290,1013427578131193942),(291,123159665344596),(292,12953460909),(293,1153054011127627949),(294,869298644213579828),(295,132504104517768),(296,12953460881),(297,16174817457),(298,16174686353),(299,9408924972110090723521),(300,9408924951215812640820),(301,9372026980363983839438),(304,963817604962066485),(305,77077286110168660109426740),(307,963886877013368887),(308,14646976032994075500562),(309,12282388532),(310,12550823988),(311,12013690932),(312,132502762094644),(314,9003029034749436321939),(315,508963939276202036),(316,9408924972110559502391),(318,1260136400722607882226091577840274811526717484),(320,1040432127760121943),(321,14647012044196626440196),(322,77077913330981370321977396),(323,103365100077108),(324,1098981675118133300),(325,1098981675118002228),(326,1098976176620339252),(327,9002857882567748780084),(331,125906362998836),(334,77380661420846273019879489),(335,17614360195764928077464284904494039061),(341,7121267465752837111860),(342,8855301946575068201014),(343,33854018585813373099032620),(344,33539064520726),(345,468430992873889839),(346,66498853138130784767680644),(348,1966243),(349,9445800442560465469600),(350,9372026980363983839378),(351,954868684588482621),(352,954868684588589140),(353,436892049238138940),(354,118209782014004),(357,262463238002875734110222065670),(359,139652339761278),(363,77077212210542447646261308),(365,3959857172),(368,9445881489759424348320),(373,67077122334797),(374,16040583295),(375,103916399468596),(376,106115557072948),(377,475423985342926598592172408896),(378,9372026979814160187460),(379,277332120254960645426268094510),(380,32039855012066195602448388),(384,279806489250102404181783920693),(385,53332152950839),(390,53332153114679),(393,468430991934283783),(396,32039855012066195602448405),(399,981902380739707084),(400,58278545989687),(403,38387564236884622717763642),(406,21103644626026188297274718012517597228),(408,5704785949),(410,8523595823),(412,3837386693622905667631),(415,59377990410260),(416,8412422444675662381108),(417,106114483273864),(418,18611342091828325807745023915065491460),(419,17282053281010711813675649563399438354),(420,963886874261725237),(421,20937612825962758185617227560899788844),(423,1148541612990898228),(424,1148550408411971604),(427,117111814070405),(428,3911007016940120498198),(429,869298643609600052),(431,1080933736537448515),(432,8265100725002743578676),(433,9408825884122060963997),(434,950348591616016516),(435,9408924965513020973233),(437,4169432590551519764557),(439,30225580730828577084637190),(440,1085414243131891732),(441,1459221260487139332),(444,532535),(447,18777495633401980466433389290580197420),(449,125909249589300),(450,127008761233591),(452,15973802119),(455,279808000370424893023302664236),(456,1468220762757849094),(457,468429893160837165),(459,32040260759363875550666758),(460,436901395086975036),(464,9445881516148173234351),(465,468429893160804397),(466,1035945575865442438),(467,4362510356),(468,127008962560183),(469,120960574447668),(470,990909030036832393),(473,127008962683013),(477,1040411787265081470),(478,15053020595190753755202),(479,59930162405429),(480,631417127814501663619108569152),(481,5192928280498935758537526278021173),(482,252566065176379990021716885508),(483,7121294493397982396573),(485,6973693516461695598754),(486,1035951073892573280),(487,9445881516148374601911),(488,140203907670151),(490,96768634437684),(491,9003002016996808245361),(492,1842030526073380910),(494,132506655146159),(496,633902378396466152879324528802),(497,77380661308229888955785268),(499,14966071376),(500,633902377990565716866308251831),(502,117653516066871),(504,7583932476),(506,1035913683047735349),(507,6308945990),(508,33854018585800178959499308),(509,633893309312767016789217656989),(511,7010587003509603074183),(512,1153061707440627872),(513,5172608729671717190693563117772852),(514,279806488733480985624857550906),(515,100062672199735),(516,7114072119),(517,123314935115211199000199234),(518,1182079702824743918615802531526479991309238276),(520,3557179437),(528,16443416628),(529,8855468597905034813492),(530,68916593646485053943283748),(532,126450682830903),(534,9445881505703014146100),(535,7822068067727235883063),(539,16443547700),(543,1148524020133584948),(548,3911146639523953696797),(556,77077876451004021784985757),(557,468429893160902701),(565,631422266228760317861628756125),(567,1080964527896445060),(568,62129387118660),(570,120960574849172),(574,34088551882774),(589,18777495633401980466433389290110435372),(592,9408965510005369061569),(594,477437092348731412),(597,1098998719897100436),(598,1098981675453677620),(611,62129387118652),(614,8523620443),(617,8523620439),(629,69824827506767),(646,851275997957562420),(648,9408924972110761697442),(654,1035927981531652233),(657,15436906723),(661,1013427576855461974),(662,8523358261),(664,1153054009516753069),(669,129757741613220),(671,1148550411231936732),(672,123709689479301),(681,73751559406502079957729332),(693,745532),(696,1085494519159070935),(698,67076987822125),(699,963875883843239997),(700,8523751525),(705,124807187562548),(710,9408920459713766326470),(716,131957301805228),(722,139652338729020),(726,33854018585804027250196524),(731,9445818460257039810735),(737,67073766473773),(740,7859114711802325475380),(741,5192928283521582371492023139729564),(745,8892344067806324580407),(786,8523595835),(789,83017289097269),(797,8523702359),(800,69826371108911),(805,77077212210552893074104390),(812,981902929958592674),(817,1787965337157812228),(818,8855450585157201887367),(819,1031422181739896884),(820,1823994134176776196),(821,1842008532686258180),(822,508963939276202052),(826,968389930576437382),(827,572010484829003831),(829,207993875794555023565875363844),(833,3252517),(838,3252519),(841,14499618272979467206722),(842,1783483730447679532),(843,1819512527466643500),(845,118211795263540),(848,14942340130748496445506),(853,32040223973969267557703684),(854,127008962560166),(856,1148550411433287887),(859,3318087),(861,66498779337645338905329716),(862,712789),(863,14610298737421724516418),(869,9002875899714097807412),(878,131951194325124),(883,5704744989),(886,106115556941876),(887,1080985420899664029),(893,6375858196),(894,7859209280796557885492),(895,81371444584500),(896,1148541614736023735),(897,1008859098793811989),(915,85767611654165),(917,62129185767492),(919,1099010815733571789),(925,7583834157),(929,118210788761747),(936,3557064733),(938,5839167541),(941,5839044627),(947,77380661420835815377248278),(957,1085494519158644788),(961,8523364153083968110728),(962,252559717614778690169397649412),(964,495453140528291878),(965,9408969986661927780404),(966,17614360195764928077464281604348329988),(967,7896165842426088202326),(968,9445881515601102069975),(990,38387564232380474408632386),(996,869295345343234198),(1000,55011622525754514354896924),(1002,1040491),(1004,1148522920622260288),(1005,5704745013),(1006,32989040254996),(1010,8523358268),(1016,1783483730917580844),(1034,9445881521099398504638),(1038,1148550411634647206),(1042,9445818458605624852591),(1044,9445881521098123124919),(1046,4362567735),(1048,1080990366620786742),(1049,1098981673708707892),(1050,8523595838),(1051,8523595831),(1052,8188207181),(1053,9408924972109620846768),(1054,7248453700),(1055,125909249073204),(1056,123708212650120),(1059,140202431144086),(1063,8523620407),(1064,130857387319462),(1065,5838921748),(1066,702644564997996597),(1068,51682885394454),(1069,47832917008437),(1070,5839167508),(1071,1040444),(1072,47834259308599),(1074,990909030104334388),(1075,117110606028852),(1079,1153054010859307228),(1080,508967237945262128),(1081,1080950232232017972),(1082,631423172849414610433667858594),(1085,30830043654138991824912388),(1086,72543998745044592450879540),(1088,8523726910),(1090,125908847075476),(1091,9408924967160811716770),(1092,130857387614374),(1093,8449455543861774262324),(1094,1035953273654026336),(1096,1031441424602669108),(1097,30240126828564),(1098,123709353992340),(1099,100616455241780),(1102,262470492037476332793191841836),(1103,631424986791600399434116333730),(1104,9445818447611515347106),(1106,1153061707440644256),(1107,968383332164452484),(1108,666594874237952052),(1109,508963389520125997),(1110,1099005318040682629),(1111,1026938371308396630),(1113,38387564214362226198855733),(1114,117111746961555),(1115,140202162692303),(1117,66498779315106999467942022),(1118,1148522920622260386),(1124,8892402623948336406704),(1131,7584129084),(1132,9003029042996780089491),(1133,117111746961556),(1134,132506252247176),(1135,125909249728676),(1136,8523358256),(1141,32989040255012),(1145,69823350890544),(1149,1040492),(1151,1080989267109191734),(1152,9408924972108614131874),(1155,1148555905367113890),(1158,1941626),(1159,1099004218327728250),(1160,5704671252),(1162,869298643609600157),(1164,9408681751339047633058),(1165,5704785973),(1166,8187912261),(1171,46732935602212),(1174,7248453652),(1178,5704744980),(1179,5704810556),(1180,450580),(1181,382843355278901268),(1183,46732801359908),(1184,8523276326),(1185,117658147283078),(1189,3691397158),(1190,1040437078246555702),(1192,1220630),(1193,4362526758),(1194,30240126844950),(1196,45633423851542),(1199,8188207205),(1205,8523726871),(1207,9224471039422963835027),(1208,122060220833942),(1209,67077793030189),(1211,1040481),(1212,887271255979106364),(1213,120960574455877),(1214,4362510384),(1216,4362469405),(1217,8523538497),(1219,1153054011731583152),(1226,572024230469492830),(1229,38387896287274702578663487),(1232,1026940575633997924),(1233,118210789040275),(1234,125909182669013),(1238,495453140528439334),(1239,77379554359460933263442077),(1243,9372026980363782176934),(1244,314470321470415540720478142508),(1245,77380661294713593589498018),(1246,1148544913941913775),(1248,572019281996062758),(1249,8523538487),(1250,1324087980348203017),(1260,1040435979809603759),(1263,1148524020133937318),(1267,8523538494),(1272,6308945939),(1274,1153054011731746992),(1275,1148541614467629206),(1276,1085491219550183581),(1284,1148541614467727510),(1285,14905446628856175190060),(1286,51682885427219),(1288,9003092097790079803588),(1291,1824004582758588422),(1295,35737819324452),(1296,1085494518889906311),(1298,819740898450972726),(1299,77380661380303427791585442),(1300,9445881505698315427862),(1301,139650191073343),(1302,47833118335029),(1307,1080989267109158966),(1308,131956832239721),(1312,4362526749),(1313,1157565304919687264),(1316,59380608049188),(1317,5704810525),(1318,7248240693),(1321,1787965339640979460),(1322,123314603042287727034376258),(1324,794715),(1326,5704491030),(1327,5704704029),(1329,486445941139087381),(1330,4161200147),(1331,696339),(1333,1315079681447600149),(1335,140202162667727),(1337,2150183031687485842189613885603844),(1338,8080498149338322731155),(1340,69822679752751),(1343,7584096333),(1345,62129320009796),(1347,968383331761438748),(1348,9371914363979785339006),(1349,4161200178),(1350,47832447107091),(1351,125351909720131),(1354,62129387118628),(1357,107),(1359,491579),(1360,483357),(1361,69827176046639),(1362,696387),(1365,127008492937426),(1370,712724),(1371,57181383336013),(1372,532539),(1373,468430992873758767),(1374,67075914219597),(1376,468430992672825423),(1377,450568),(1381,8523702366),(1383,1148550411634622679),(1384,62129320009764),(1388,8523358267),(1389,486445941139210300),(1390,108312969494662),(1391,572019281391935567),(1392,77078245412924138787963070),(1393,127008023158934),(1394,8523620414),(1395,1148550411634393254),(1400,73752740119739232385466516),(1404,13288669265),(1405,1148552611329007782),(1407,9408852905718818807991),(1410,1548415),(1411,1148548762098712766),(1419,127008492937429),(1420,1837515932202229766),(1421,122060220211335),(1422,127008023117960),(1423,67077256552517),(1425,127008694296791),(1439,884827),(1440,8523726935),(1445,77380661420845722727334094),(1448,8523395679379461947524),(1450,745559),(1451,572017629976780822),(1453,9372026980363782439110),(1454,5704925213),(1455,1712225),(1461,6778691661),(1463,463906499438460975),(1465,17614360195764928077450771906454241284),(1474,47832446869511),(1477,67077457584181),(1480,62126769537041),(1481,1153054011127603376),(1489,51682885673015),(1502,1022438075987951764),(1507,508966138433806372),(1512,712712),(1513,5839020087),(1514,134702926586022),(1515,5704802357),(1519,1098999269653364869),(1521,5704704053),(1523,3557007382),(1524,4161200181),(1527,794711),(1530,69826572509246),(1532,3691421725),(1533,1826913),(1535,434205),(1536,35737685082148),(1538,140203236540623),(1540,8523726903),(1543,1153061708514320560),(1546,5839020054),(1552,125908377288852),(1554,4362584117),(1556,4362526773),(1558,8523276341),(1559,122060220809351),(1561,69826572509239),(1564,30830043577577798159613956),(1565,88859885128367218314625030),(1570,8187715629),(1571,8523538514),(1574,1035953270835454006),(1575,8523620417),(1579,4362584093),(1583,1237012),(1584,1122324),(1589,1148550411634614448),(1597,2435051291319650533380),(1601,122060220588179),(1603,116558701961237),(1604,4686022496006420889679),(1605,32644834507263269157642261),(1608,91812912341014),(1611,7584096273),(1612,34156176199688194714189870),(1633,5838905373),(1637,51683154083866),(1638,1099008066819874980),(1639,869299743725289634),(1641,35737819324436),(1646,1842018981268070406),(1648,4686022496006420889647),(1650,88255274419400942188396548),(1652,132505447014536),(1654,1144000075715485717),(1655,1008892084881104917),(1662,7121298999746992775313),(1663,13959757893),(1665,102266125434927),(1666,32039153918684608174850087),(1667,4169432591651031146543),(1674,132506520756388),(1675,9445881521099398504543),(1680,797199263834374224),(1684,123709756727431),(1688,132506654990502),(1692,118209782268051),(1701,124807321936022),(1702,1144040764491153513),(1712,508963937866588197),(1715,69825095983126),(1718,116011228913830),(1721,1148550411634614491),(1723,35737819275286),(1728,122601385541654),(1732,2292174748450641606618551853170694),(1733,104465885978647),(1736,1842008535035191302),(1738,1031445275242373267),(1740,1035953271506542656),(1741,1080990364875956252),(1742,1080990367291875392),(1744,1080989267780247616),(1745,13960249479),(1746,132505782591621),(1748,1035927976698978364),(1756,5704687638),(1757,32039854985043497655132164),(1761,4764909575),(1762,123709488251087),(1764,1013428127551381666),(1766,5704687652),(1772,3691421701),(1773,180229),(1782,32038969482773467121418262),(1785,117661972824128),(1790,77379554359468629844836509),(1791,117657878831238),(1794,67625804152854),(1797,9999917138),(1799,10000105557),(1800,252559717245803276298761584644),(1807,963856087936049173),(1813,1751958533525987372),(1814,127008761110663),(1817,140200686117036),(1823,140200551833772),(1828,38387564142291986502074414),(1829,1842018981268348936),(1834,127008962699430),(1837,1026942225304125638),(1840,59380540940356),(1841,8523276338),(1843,572014334059495469),(1844,279806489139309355246467530796),(1850,1764777630602932318445909328314372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720568 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x223440d84490e31 0x35409e85250aca 0x18c0e740d5800e 0x86619e81250462) (w 0x64c05182c70182 0x1fc446422b831a 0x31c38c407f8456 0x35403fca9b00fe)) (q (w 0x5a40238053008a 0x1eb417940458052 0x1ed46cc82970f76 0x11c0148053008a) (w 0xc842b38822808b 0x100c00388310852 0x50c14740539472 0x13144508d29108e))) (q (q (w 0x92c68a8a2700de 0x65421c818d086e 0x1be279864d10de 0x1bc6268a9b0641) (w 0x654452806d000e 0x11c01480530c9a 0x2292029c04502d2 0x1bc326819500da)) (q (w 0x1140298d991b3a 0x1160b480470052 0x14e403830d0ff5 0x159c063c6bd1001) (w 0x5a4047883100a6 0xda405740539472 0x14c6cd82df126e 0x11c0148a39031a)))) (q (q (q (w 0x15943fc4053808a 0x772057c6bd0ff6 0x17340578525027a 0x8740d6894281ab) (w 0x38fc0cd889f0546 0x3041138287030a 0xe641f982c703ce 0x2a6c28285090992)) (q (w 0x9ac047888d154a 0x5a4023802901aa 0x214a06ac053008a 0x7740dc87f719de) (w 0x1fc05785cd0a4a 0x11c014805301aa 0x2fbc3da4053808a 0x14e02280530f66))) (q (q (w 0x1fe4042832103d5 0x1f1c2b385651002 0x1af46f981190ffa 0x11c0b4804500a6) (w 0x11e190879a808b 0x1143e187ef0f62 0x1fe37f87ea80a7 0x14c162842301e2)) (q (w 0x1143f980290276 0x14e02287e90582 0x1e6c3f98081085d 0x206279873d0476) (w 0x940af81810849 0x19fc1628c830002 0x8e44168e2b0f36 0x1c4415f8981066e))))) (q (q (q (q (w 0x159c02984f30102 0x1fbc3d880290fe6 0xd2a029c0450fda 0xb0c16e83d91632) (w 0x147c15981711582 0x1e6c04787eb1572 0x1fbc3d886390386 0x173423f87ed0f86)) (q (w 0x114014873d00a6 0x11a040c0450582 0x1f0c3f787b1011e 0x15943f580290e7a) (w 0x5cc02287ed0102 0x11e02287b10fd2 0xe2c19b82fd05ad 0x1bc3f58e5b0aca))) (q (q (w 0x51445282bf00da 0x13cc21c864d032a 0x1cf40148053008e 0x11e02287ed0f62) (w 0xa3a029c08f0f35 0x175c163857d199a 0x152c0e28231067a 0x18c546875b033a)) (q (w 0x376c09180c10cf6 0x41421b818d10a6 0x1cf402985670626 0x14e09d87f30f86) (w 0x19ec226800313e1 0x5c407f8ab51bb6 0x14c3f581990007 0x1f0c3d880290276)))) (q (q (q (w 0x1fcc2b380470fce 0x1faa029c0450fda 0x8840e2406d91ae 0xc146f6406f8542) (w 0x4141898d8903a2 0x8ac03640818ace 0x1c44040879b057e 0x1ec401487f300a6)) (q (w 0x1f9c3f687c30fde 0x1f9a029c045008e 0x5343d8406d8606 0x376c1c68e748103) (w 0x1f0c09d80ff0006 0x1fac3f381710aca 0xcdc1d187f08007 0x3341658663067a))) (q (q (w 0xacc00187110186 0x159428f835102e2 0x14c040822b0fd6 0x1fbc3e187ed008e) (w 0xe01480450f62 0x36e40c38a591b75 0x65c048836b0053 0x1c3d2879f0f42)) (q (w 0x10409f8a3917c6 0x1af43fb40458006 0x182462f8a08808f 0x22940b087270b96) (w 0x194435e824509e6 0x340a022c003008a 0x67468280f91232 0x15f42a7854d0a76)))))) (q (q (q (q (q (w 0x111c48e8631071e 0xb8c1b485f30bee 0x24d4232846105a2 0x94467e40538526) (w 0x49401580288103 0x2f5c06b8a9b14fe 0x18140a740298082 0x66c1528d4b0376)) (q (w 0x47c09280f300c6 0x2041e38034810b 0x212047c25100e6 0xc9415c80290e06) (w 0x1bda014c003008a 0x325c16383bf0102 0x35c19287db125a 0x2462bf892c810b))) (q (q (w 0x2160428703100a 0x17cc06d895f0e2d 0xa4042872708c2 0xa602280030082) (w 0x194457f839507d1 0xa602280030052 0x11415c80d700a5 0x1ff4001804117ae)) (q (w 0x11601486bd0ff6 0x18dc2f9827b08c1 0x1fe44af857f152a 0x10401486bd008a) (w 0x1d543fd40458006 0xc02080450ace 0x1af412240298052 0x229c537858c808b)))) (q (q (q (w 0xe0c41f861106ee 0x1bb42c188330512 0x14e21b818d0572 0x2161288073039d) (w 0x325c37484490dc1 0x6f2057c0071536 0x33bc373892d058e 0x14c04280af0e2a)) (q (w 0xc0148041031a 0x22a42f98e0a815f 0x33647f87a10c62 0x1bdc0c28e330101) (w 0x24e406088a9050e 0x2063768c97019a 0x2a6c22482770e2d 0xa40208081019a))) (q (q (w 0x49a040c0070006 0x4e405c40d58dda 0x14bc0bd80d50e2a 0x201428f857f1a0e) (w 0x20440488070f3e 0xc0148041015e 0x11240298d9a815f 0x28e441888071036)) (q (w 0x10400380af0ace 0x292a029c0030052 0x61c52c8a7f0d56 0x30454d80910e2e) (w 0x2e42d189ac815f 0x201438a86e705ce 0xa1c07380af100e 0x940c5819d028e))))) (q (q (q (q (w 0x37c54d82a30326 0x14c192826b049a 0xc01480410572 0x2cc216822680a7) (w 0xfa4057ca090226 0x172c0f186090116 0x14c328834f09e6 0x1bca029c0030052)) (q (w 0x63404286bd192e 0x10402980470052 0x9340c940b38006 0x14c02280b281ab) (w 0x20402340b38006 0x14c0598a39008a 0x7cc31b40818006 0x16842bf8a951cd2))) (q (q (w 0xa8c0ce816f0b46 0xdac040832504d6 0x1ff43fd87f90a3e 0x2cc51c86bd0f8e) (w 0xc020802900a6 0x252c0c381fc8053 0x2060da81c480a7 0x2ce01489390f35)) (q (w 0x104431a823306dd 0x3f43c640df84be 0x34c06280df05a2 0x1f0c3f784110166) (w 0x159c3cd825f0a4a 0xc02080290fda 0x9fc6c5811e8167 0x1afc07a82828233)))) (q (q (q (w 0x49e06980c5030e 0xc940478c970de1 0xc02080290572 0x1c4209ec0290fd2) (w 0x2cc09e814397fe 0x1d46fe40b38052 0x1209ec16106a6 0x1f7444982db05c6)) (q (w 0x10441688b72800b 0x85c00280c501be 0x41442d829b014e 0x1c440b088a50fce) (w 0x1f0c3f7825f02b2 0x149402087ed0ace 0xa400180b30ca2 0x9146e483e8800b))) (q (q (w 0x1e6c22c8c87156a 0xae40598651000a 0xbe2002c0030052 0xc40c380b394fe) (w 0x15fc3958bc7167e 0x1fb4020851f0fde 0x143f580030fd2 0x1bec50640df8052)) (q (w 0x31453288a50fce 0x341c3888b7302c2 0x39845fc802f149a 0x1f0c3f7825f1156) (w 0x19443f6851f0ace 0x143f580df0afe 0x1600180410052 0x143cd84590285))))))) (q (q (q (q (q (q (w 0xc01482b901be 0x63456887ea800b 0xa43f6804102f6 0x1bc206fc003000a) (w 0x1fa406f8c97010a 0x37e00180410052 0x172c304808b015d 0xd6a045c65109e6)) (q (w 0x62414381cb0352 0x304031807f031a 0x1f9c08288530246 0x1e6c06f834f0116) (w 0xc00280410572 0xc4059408b8052 0x15fc3958bc7167e 0x6743f7816f0b42))) (q (q (w 0x1fac28f826b13be 0x26ec27a8224815f 0x19441a68249120e 0x277c0d380af0fd2) (w 0xc94135824d01aa 0xa43f680050116 0x1600182b90082 0x191c17e862b108d)) (q (w 0x2e4c00b84f70c4e 0xa63278253181e 0x35c09f84a50f41 0x71a045c79f0f4a) (w 0x7d4057c1cf0a3a 0x35c1b840b384a6 0x462045c0050116 0xc941e782c701ae)))) (q (q (q (w 0xc002864f0116 0x11402780108117 0x1432785cd0116 0xe4c5b9408b8006) (w 0x85c18885650a3e 0xa45f4829b0fd6 0x48c08f8027018a 0x1fbc001800501fa)) (q (w 0x1e6c12f87ed0f86 0xa604582470116 0x2fe417e83fb0e21 0x17b43f385bb10b6) (w 0x1e6c01484390022 0xc002864f04a6 0x50a008c08b0042 0xc941e783a1122a))) (q (q (w 0x193c010808b0022 0x2ca008c003000a 0x193c129834d0482 0x59a010c5cd0446) (w 0x16ec2f689f5087a 0x1bb4327825906b6 0x22e0b4873c8053 0x4412980290041)) (q (w 0xe0458003000a 0x150422b805b06c9 0x2c8c1cd81f713ee 0x22c0018261000b) (w 0x146f982050d7a 0x46001808b040a 0x246c4a680d70211 0x442d985cd1112))))) (q (q (q (q (w 0x1d543d940118006 0xe12008c0111236 0x23fa010c1e50c1e 0x8406b892d027e) (w 0x2ce00180110736 0x11942bf802f01ed 0xbe12f80d7125a 0x1c02085430166)) (q (w 0xc008839b0042 0x325c04286e88167 0x21d40388342810b 0x21441cf85c10776) (w 0x2f546b6860f04e6 0xc940d781e50042 0xc045863903d6 0x2002010c0b30022))) (q (q (w 0xc341498007005e 0x1c0c0d287f6805f 0x150c0598021005e 0x95c00b40218006) (w 0xbe2d9864f0262 0x1282059c0d71259 0x18c4281861b0992 0x20ec2f384130afa)) (q (w 0x94c32785b30412 0x44001802101ab 0x37e04580048043 0xc0088021008a) (w 0x15f41b4883c8023 0x63421b85390a7a 0x2cfc03d40218a42 0x142420a841b06fe)))) (q (q (q (w 0x8451b88ff0f42 0x1ea43ca879f0e76 0xeea03dca9b000e 0x34e416282a30156) (w 0x18e403d826b035e 0x12b203dc0110006 0xeec300818b0796 0x6bc69c82c50ab6)) (q (w 0x4443e840ab84d6 0x315c384850d0516 0x14142648ae105fa 0x6ac30386010c1e) (w 0x1e7c1e88889159e 0x1ec2d980ab0f2a 0x44001808b0c72 0x1ac03883ba80f7))) (q (q (w 0x282c04c833a8157 0x105c1de86a11c96 0x26620e8293000e 0x29ac17486830d49) (w 0x18dc496862108b6 0x19b42bf895f0a4e 0x843db8da1152a 0xde43dd87bf0892)) (q (w 0xa4c00380110006 0xc843da40f780f6 0xa4c00380f71012 0x1c0a040f780f6) (w 0x46654d85cd0526 0x254a098c0f700f6 0x1434106413f833a 0x16cc57385590356)))))) (q (q (q (q (q (w 0x1ed409f88888287 0x1ec07b85b30262 0x1ac6ff407b8006 0x6141e581cb050e) (w 0x6bc15382a3117a 0xc343fc40f784d6 0x15fc70786fe8263 0x8409880c7027f)) (q (w 0xc04580f703d6 0x1e7a010c07b0022 0x8402340c78812 0x9d41dd402180f6) (w 0x22b41ee8c0503d2 0x1dec0c684370e5e 0x4c61e886390a42 0x22c07b8bef0f39))) (q (q (w 0x46403d80110006 0x132413c41198042 0x1fdc07b879f1746 0x22c03d80210232) (w 0x792010c0110006 0xf942c6407b84d6 0x10dc29c853d180a 0x4661cd8521031a)) (q (w 0x2562066ca370199 0x47c09181d30096 0x3f453381870a12 0x33409f881314b2) (w 0x1ec00380410232 0x12e00180110042 0x193c2d98987005d 0x4fc402402f84a6)))) (q (q (q (w 0xbc025880d0232 0x12e00180110042 0xf40dd826f0155 0x14e429e83e50b32) (w 0xf6290818d086e 0x4fc01e8bef0ff1 0x4401086390082 0x12c023804b0006)) (q (w 0x86001802101aa 0x11e01080df0005 0x44001808b01ed 0x441f681ea8023) (w 0x4635e80471be6 0x112023c08b0261 0x22c0108011000a 0x61c16140058006))) (q (q (w 0xb6400287f30f86 0x4600287b10fd2 0x48c0318e55016d 0x8607981af0116) (w 0x9cc0108e2d0229 0x6bc0f282a90c1e 0x1e12010c003064a 0x252c6ed8123018a)) (q (w 0x97c49c8be901fa 0x1f0c0018543008b 0x1400880210f36 0x16cc0d788888023) (w 0x3242010c0030022 0x8c434a81c714a6 0xcf40df830505fe 0x334c0bd802d184a))))) (q (q (q (q (w 0x1e6c016c2d9143e 0x1fbc01787b10042 0xc00880050f86 0x2c1c0818d808043) (w 0xb6419b82fd072e 0x156c3f5838b12fa 0x6bc3d8881d15ce 0x1f0c3f7808b1202)) (q (w 0x1f9c00180110b66 0x21ea025c0050042 0x34c0628955021a 0x694082885b0992) (w 0x12c3cd825f04f2 0x1f0c2a180210fce 0x460018011000a 0x3002010c00301be))) (q (q (w 0x714244817b0bf6 0x18c63d8231009a 0x2f446ed80c5067a 0x2e443e180ff156a) (w 0xc0d787f305b2 0x12e00280210fce 0x4f412e8159045d 0x1ec4328832513be)) (q (w 0x22c0d780210096 0x12e00880050006 0x3144aa82170401 0x216c0d2810501a6) (w 0x12c3cd80210fce 0x143e180030a86 0x181c14e831e8043 0x6bc40e855b0d62)))) (q (q (q (w 0x35cc2d98a2d0f36 0x743d881b30fce 0xc00880210c9a 0xb02008c0050116) (w 0xa9c45e81490322 0x22c13581af0546 0x8600880050006 0xccc01081c30f35)) (q (w 0x8da010c0050fd2 0x3f408f80c1007a 0x1ec403d879b0c72 0x1400180110042) (w 0x845f787e68043 0x1c42010c0050fd2 0xbf40a4819118ae 0x3dc0d7826b0546))) (q (q (w 0xa8c15387b1117a 0x22c13581af00f6 0x12e00280110006 0x8600180df0041) (w 0x14010804b0299 0x30401e807e80f7 0x843f38105023e 0x12c3cd807b0f62)) (q (w 0x1400186390fe6 0x3c40a140218022 0xb0409d83d10736 0x8401781b30fd2) (w 0x1404580030022 0x22f40bc83d4805f 0x9ac0d782a30652 0x1e6c017806c807b)))))))) (q (q (q (q (q (q (q (w 0xc0088021007a 0x12e00287e90116 0xa641f08d1710b1 0xc7c0858307086a) (w 0x35cc32680470d62 0x1e6c01787e70096 0xc0088021007a 0x9e2023c0050116)) (q (w 0x7420987e907ce 0x1ec4129864f1076 0x1e6c01787e7008e 0xc0088021007a) (w 0x24b2001c0050116 0x54c0494005836e 0x21cc4454011886e 0x2a4496401d8dda))) (q (q (w 0x16cc10f88148043 0x2a7a017c4390c9a 0x103408f403d85a2 0x1012023c25f16de) (w 0x2a6c0c38ab914b2 0x2841e980070f52 0x12e00188b70f22 0x229c36e806b0761)) (q (w 0x21940a886ef02fe 0xdd415c844f0d36 0x1024025406d8142 0x196c0ec80c703b2) (w 0x1c2c04388da8097 0x1b4025879517fe 0x22dc32d87910142 0x5fc1dc404b8006)))) (q (q (q (w 0x17fc1ab8bdf006e 0x113c4b88b4b0292 0x196c3c880a106ea 0x12c5fd8003116e) (w 0x201c18087b4806f 0xdc3e5880d079a 0x22dc32d879100da 0xc02582931536)) (q (w 0x12e16f809e806f 0x37643ee82c9008d 0x5400d8000808f 0x29fc0294015803e) (w 0x24e405380c514b2 0x28200dc25f01fa 0x22dc1b18113116a 0x6a00fc0150006))) (q (q (w 0x2f9c05a83f50e36 0x7c003804101e6 0x4c01b844f185e 0x1c5200dc00312e2) (w 0x6c403879f0136 0x113c6178971003e 0xc00980370082 0x2a0c38b401b800e)) (q (w 0x29fc0c38c2105f2 0x2a1c08f80c114b2 0x123c079845d17fe 0x46c0128a9b089e) (w 0x4c01b804100e2 0x25c400d814906ae 0x17a00dc003116e 0x3bc45386270a46))))) (q (q (q (q (w 0x6c210869b00da 0x4c45b8c2f091e 0x6e00a8003089e 0x7e038818f039d) (w 0x712020c809018d 0x6a029c23100c6 0x196200dc003162e 0xd5c1b188a7116a)) (q (w 0x1c2202fc015116e 0x36a2036c70b1852 0xcdc17e86350c96 0x2a843c6407b85ca) (w 0x1f7406c80c90822 0x1e543dd87b904be 0x1c03682e500f6 0x123c079838b00be))) (q (q (w 0x1b6001844f12e2 0x191c17e847d0169 0x3cc32c805f0c4e 0x221c4b88531091e) (w 0x113c03682530c9e 0x1b600a80030036 0x1b60368b170005 0x1aec13788d915e1)) (q (w 0x148c45386fd00be 0xfc34d8c2f091e 0x1ee00a8421089e 0x2c5c001806d0036) (w 0x30a4626406d8006 0x1b400d803f1b32 0x189c3b3407f8006 0x123c62680f30cb2)))) (q (q (q (w 0x221c01f897103e2 0xc227807f0c9e 0x1ec00a806d0036 0xc58b80030036) (w 0x1ee32782e080db 0x1f2c3da81210e29 0xd9c0b3807b16be 0x1c41dc843d1b4a)) (q (w 0x320c011805f06fa 0x6c2278c2f091e 0x8e0368a9b0006 0x113c36586fd092d) (w 0x7fa03dc0150842 0x1ec087800101da 0xa14210826b058a 0x6c001806d0046))) (q (q (w 0x6e0018013002a 0x22ec42a402397f6 0x16c03883df075a 0xe6c57183b5075e) (w 0x1e7a02dc01506ea 0x77c15a80c11272 0xc1ba84bd11b6 0x8c27c84f7002e)) (q (w 0x3182036c01b09e6 0x1b438a83c1019e 0x5c02d80370666 0x13cc01184f909ee) (w 0x8f201bc0030036 0x2b4674805f00c6 0x13dc00b84f30046 0xdc001801b09f2)))))) (q (q (q (q (q (w 0xdc1b08262806f 0x6c27984f90046 0x190444e401b8006 0xdd400b40239372) (w 0x16e00a8458806f 0x540d78ccf17a9 0x12f425a801680bf 0xf241ca820680db)) (q (w 0x1ee1ab807106fa 0x7a2004c0710011 0x541ad407f802a 0x22e00a85c8810f) (w 0x2d42049c0150cb1 0x544d7409b802a 0x28600a846a813f 0xaaa054c0151b91))) (q (q (w 0x5428840ad802a 0x31e00a887c816b 0x23a064c0150279 0x54014408f802a) (w 0x33600a83fa8053 0x1e0a037c01500dd 0x5405b40d5802a 0x36600a8178816f)) (q (w 0x93206fc01507c5 0x541e540ef802a 0x3de00a891881e3 0x237200ac015005d) (w 0x403881cf15ba 0x40e1cd815c805f 0x2102085c4b7002d 0x11ba039c36900e6)))) (q (q (q (w 0xc8c03a89d9003e 0x6bc2908e2d136e 0xc601882f8803f 0x2da086c6510785) (w 0x79413980ab8156 0x16dc06641138c72 0x12e429f40cd8ca6 0x156c3068476822b)) (q (w 0x4662d981af15f6 0x38ca08dc6510801 0x4a466541218492 0x1ac000413189be) (w 0x368c1d2413b80e2 0x34142a7413d875e 0x69c151413f8a9a 0x27604e88028287))) (q (q (w 0x5163ce801b0f55 0x51e410801b0ff5 0x194c2f682ed0199 0x1f0400d87b2819b) (w 0x1fdc00d880e829b 0x54612f829e829f 0x54e2d5831d1101 0x5663fe801b104d)) (q (w 0x5763e3801b0fc5 0x4d617181350295 0x57e08782730f91 0x4920b3c51f0725) (w 0x2aa0b4c11f0092 0x115c09d41739a72 0x374030848f076e 0x2c72030c39b1646))))) (q (q (q (q (w 0x1fe20bccb2301ba 0x20bfc8190036 0x20aa0c0c3b31b2a 0x1f0a0c4c8010036) (w 0x268c5eb813b01aa 0x1c3e987c70736 0x6461d4879a831f 0x2de05b8d390275)) (q (w 0x1fe20c8c1910fd5 0x38b40c04195803e 0x301437741818a42 0x60601f85210302) (w 0xf4403680e90231 0x2a22036c1af1a62 0x1c657180d500e2 0x44c07b89bd00fd))) (q (q (w 0x2b0404440d5835e 0xb240a840e98a3e 0x2dbc149800705aa 0xbfc0a840f784be) (w 0xcf419b88eb03da 0xa4c003804701ee 0x24fa023c25f16de 0x3de06b891119ca)) (q (w 0x3de07b81750d09 0x4fc61d85a90721 0x75434586970d6e 0x4fe1e687e88233) (w 0x494015804901ed 0x1fd2024c0d7023e 0x3de00d880f0026 0x5d6390801b0e25)))) (q (q (q (w 0x5ca022c18f0089 0x44a0b9c1af1caa 0x5cc40180030302 0x51c0a68045028a) (w 0x1165ff897702ea 0x1c600d80710fe9 0xcfc2b581870631 0xfc42bf856915b6)) (q (w 0x1b40c0880102fe 0x51403883491006 0x11416c891b005a 0x63c0a3815902ea) (w 0x2ea016c97717fe 0x11606a811301f2 0xb2038c0030fe9 0x144335402d97de))) (q (q (w 0x170c6b085f114aa 0x159c149800704be 0x5fc01f807880a3 0xb8c475817d00a2) (w 0x47c0cf8151018a 0x2a2c1888a591bb2 0x1c12f80fd1296 0x14642781590526)) (q (w 0x17dc2c28567068d 0x8408480cb08ca 0x35c23080b3124e 0x213c02880030fea) (w 0x29d4049402184be 0x5a407d80f480a3 0x23a049c11f024a 0x25c40186f3064a))))))) (q (q (q (q (q (q (w 0x5fc04980c1024e 0x1afc34786b30112 0x61c53f86a10d26 0x2ffc0ba815d0ace) (w 0x4bc0388a59028a 0x1444d140899536 0x1f454488b501c6 0x1e400d801900f6)) (q (w 0x4bc0388089013a 0x25dc0ba814d028a 0xb45ff80211536 0x862b3827c8033) (w 0x840aa856501d1 0x1a5c0ea86b70d16 0x844627815d007a 0x76419e81bf008e))) (q (q (w 0x6419982d9184a 0x21640534019805a 0xb60468c448043 0x1eca00ccbef0031) (w 0x1e72023c7f70a56 0x1140014051832a 0x201c3da880f0f3e 0x1ec402781ea808b)) (q (w 0x6bc35680b680f7 0x1ed43fb879f0736 0x1443fd407d900e 0x1fb41cd819080a3) (w 0x1443d940898026 0x173431c85790112 0x144459804880a3 0x63c00c8c2d00fa)))) (q (q (q (w 0x22612988c880a3 0x1863dc80610f65 0x2363ce80130f35 0x23406d80cd0e11) (w 0x18402782530f46 0x1e4616807d0872 0x2652028c01900a2 0x20e44b9835f03ae)) (q (w 0x18742e6856717ea 0x59c0b8811880fb 0xfc402803d0a3e 0x54c2a187e9027e) (w 0x5ec6e64093985a 0x35c0928063039e 0x1e43da82530126 0x4c3d8409380fa))) (q (q (w 0x236046804f0f66 0x1c242f781610575 0x10e402782530ca6 0x24ec0b68182812f) (w 0x23741db83690716 0x10e4031802b138a 0x1a0c346812501ae 0x4d40a982db0d2a)) (q (w 0x24c616808d01ae 0x64028807d00f2 0x1c4c70f81368057 0x1c4401811b02c2) (w 0x3f46dc814f01ee 0x2f40bf40518032 0x52c0bd857d0afe 0x1c4c70f82e50ea2))))) (q (q (q (q (w 0x3dc038880300b6 0x1f62e68019029e 0x1f406b80910091 0x1260ae8051028a) (w 0x13c07b8be30289 0x5340a78049013a 0xae54d80190056 0x170c34b8dc30cd1)) (q (w 0xc7456583f70042 0x17ec1ae844d062a 0x187462389e709ce 0x58408d402181fe) (w 0x17a024c7ab0e12 0x2ac0e381a30492 0x43400f87210086 0x1c6200fc071035e))) (q (q (w 0x12400f882100b6 0xda4645401f80e2 0x15fc0608475098e 0x36843db811f00a3) (w 0x1e5438581810972 0x1c400f87b90f82 0x7e2e680450d7a 0x12e444280511031)) (q (w 0x102a02fc0c10e42 0x20a4032861b1b22 0xfbc27a81230dc2 0x1c0408d801702c6) (w 0x225402f865100b6 0x1c6a03ec5cd0182 0x47c02f807d00b6 0x16e03885cd0092)))) (q (q (q (w 0x30402888850f6d 0x1c2c25c811f00a3 0x30545aa8cc300b6 0x1af403880ff0ace) (w 0x4508805680b7 0x11ec6ca8bbd0c22 0x21c202bc61506f6 0xef410985a3083e)) (q (w 0xb41f7812b0d2e 0x19f402b86ef007a 0x1946c8800f0cd2 0x2404786f50246) (w 0x30438a88090b9a 0x298a004c0c501a6 0x330c00488050afe 0x3fc2b38c1516aa))) (q (q (w 0x203c3cf8325023e 0x1af4038805b0f6a 0x8466180ff003e 0x3e07f81f88013) (w 0x7e5e98e110349 0x58438d802d0f19 0x97c0538bd30236 0x1c2c25c8050805b)) (q (w 0x159c062805f005a 0x1e32016c6bd00e2 0x31401688090822 0xc5c007801f10a6) (w 0x216c041894b014e 0x3fc004825f17a6 0x122004c0211986 0x1b4385402d809e)))))) (q (q (q (q (q (w 0xb43dc87c10f2a 0x11fc02286bd00f6 0x13bc01b403d80f2 0x1c2c3588115027a) (w 0x10e401f802d0f82 0x1e423f86bd00f6 0xd3401f80a0805b 0x94c00183251486)) (q (w 0x1ed440787150f3e 0x1e401e8543005a 0x5442b28392805b 0x54201bc71b0e2e) (w 0x1eec3db8d990726 0x150c01f803713f2 0x35c038824317a6 0xfc1c98804806f))) (q (q (w 0xdc404813f02a2 0x150c12180d700e2 0xc5c007801f10a6 0x216c041894b014e) (w 0x1e4016825f17a6 0x3fc66180210012 0x2e2a004c0190056 0x122c70284e51932)) (q (w 0x19bc034800b009a 0x6fc19b82351c56 0x3fc5aa802712fa 0x7645e88ab9156a) (w 0x2e16c8b910666 0x3fc0df8c150689 0xccc0ec82d91572 0x2400580c501a6)))) (q (q (q (w 0x14b4004400b956a 0x1e3c4bc817e801f 0x12e444a888508ea 0x3c0ba80f700e2) (w 0x2c00482d90032 0x3e06780d70182 0x200c44a81770a7d 0x3dc03881890972)) (q (w 0x64007852d02ea 0x35c060800b0012 0x14b40a7400f819e 0x2c0048019001e) (w 0x1ac4258810a8017 0xe9a007c03f0a7e 0x1eca004c0090016 0x2b7c275400b848a))) (q (q (w 0xdf4000401989c6 0x7e09d88dd1442 0x100412a88b502c9 0x31ac00f86b1002e) (w 0xfc6b9864d016a 0xaf422b8dc4803f 0x86c17b402184b6 0xa940d3832e804f)) (q (w 0x9cc22b8d39025a 0xb60ac84088057 0x3c201bc07500fd 0x240c9826b031a) (w 0x1162c18538807b 0x31a024c2c70afa 0x241bd89a501ba 0x1462258130809b))))) (q (q (q (q (w 0x2449c80c10519 0x63421b88df0c1e 0x9bc02e40578012 0x2ef425e859880b7) (w 0x2430780eb0022 0x13601f804c8023 0x290402ec307020d 0x97403a808080bf)) (q (w 0x304143828d010e 0x24561893900c6 0x17622e805c80cb 0x16a034c65101bd) (w 0x24034405b8012 0xf60d6803c80d3 0x1c2402580850f29 0x2f43d488df0022))) (q (q (w 0x634003803f06f6 0x13402b879f0012 0x260402981248023 0x16c01e8000807f) (w 0x6341358891086e 0x2ae40ed403d8012 0x1444cd404d956a 0x42029c61d13ce)) (q (w 0x6ec0224011807a 0x6340e7843703f6 0x19dc3fa403d8012 0x1eaa022c6bd0006) (w 0x116001804509a6 0x44001884f0fe9 0x295434f823e80af 0x79c04c8cdd142e)))) (q (q (q (w 0x404282850909ae 0xd6419b8a7903de 0xc2454d88f3099a 0x1b4413840880db) (w 0x15e00880570006 0x11402b89770289 0x23ea022c011000e 0x10dc0c6885f0092)) (q (w 0x2400880030fea 0x160c06080048093 0x2421b818d050e 0x209c22487210dda) (w 0x1f0400480110006 0xc0038049109e 0x1eaa002c0450022 0x44002800312ee))) (q (q (w 0x73c01e8036800b 0x74144806b04da 0x240c684370dda 0x24486820a803b) (w 0x10dc2c1890e806f 0xa2201ec2c70012 0x2414640458012 0x1b6004828a80af)) (q (w 0xa1a03dc00905e1 0x24075407d8012 0x20600480e480ff 0x1082041c00901d9) (w 0x2413540858012 0x24600482ee811f 0x21a049c0090959 0x242a940878012))))))))) (q (q (q (q (q (q (q (w 0x286004878a8133 0x22a053c00904d1 0x24088408b8012 0x2ce00486668157) (w 0x1bfa05ac0090681 0x241d540b78012 0x2f600488668177 0x1b2a062c009087d)) (q (w 0x2405640c78012 0x32e0048896815b 0x2fa066c0090445 0x2445440bf8012) (w 0x34e00480e0819f 0x1bb206ac00903c1 0x2443940d78012 0x37e00480e681b7))) (q (q (w 0x63205cc0090171 0x2410640e18012 0x396004818a81c7 0x64a073c0090309) (w 0x2405140e98012 0xa600480288147 0xb12075c00904e1 0x2407740ed8012)) (q (w 0xb3416e82ae8013 0x3be42f88351102 0x38401ec03d0c69 0x14001880f0c3a) (w 0x15bc0e640f18022 0x3d618480071102 0xde30e8b05006d 0x3d423f81590641)))) (q (q (q (w 0x37c00040f7800e 0xc07a82ce81bf 0x71a07bc0f70022 0x94c04480af0452) (w 0x2af46ed8a72815f 0x149407e8a8b0bf6 0x1ec4532861d0f76 0x3e623f814d0022)) (q (w 0x16a407c81a11281 0xc6c23f814d1102 0x10e4057814d0f72 0x38423f80070ae2) (w 0xff40138940815f 0x9e30e863f1102 0x2be07880f7015d 0xc16782670015))) (q (q (w 0x3c407b80af0022 0x2bc07b8078815f 0x1e6c0708036815f 0x1eaa078c0af0022) (w 0x4405780f10006 0x4401b87e8815f 0x2d72002c0e1000a 0x30cc05740f18f12)) (q (w 0x3dc01b87ec81ef 0x173401080e10022 0x860028639015e 0x138422381290939) (w 0x4401c40f78c46 0x1ff40e6800a8073 0x1c00880390d7a 0xf2002c021000a))))) (q (q (q (q (w 0x7467684610be6 0x44001802d0f82 0x38400280af0b9a 0x2e002801100e2) (w 0x2a00ec0031005 0x4400280710d7a 0x3240908354800b 0x2e32880d702c2)) (q (w 0x1e6a010c003059d 0x3840088005006e 0x7ac002847f028a 0x862002c0050022) (w 0x30407482c701c2 0x2016c0050146 0x28c04780b301a6 0x1b9c3854037800a))) (q (q (w 0x3b400480370f62 0x1407482c70022 0x21742d2402d805a 0x460088002806f) (w 0x30407482c7006d 0x12401680050146 0x29c08b40058022 0x28ac572400d801a)) (q (w 0x213c3ca40118c72 0x1043da40118022 0x2ac00040118022 0x2016c085017a) (w 0x15a01bc0810106 0xe6042808301ca 0x4040810f018d 0x21404780ed0072)))) (q (q (q (w 0x25dc3f487f7007b 0x55c40240118022 0x25dc54d80050f96 0x25dc3da40118022) (w 0x39403e40118022 0xb2024c0010083 0xb604780ed0012 0x10600080830081)) (q (w 0x2024c0db0091 0x3b407380e502be 0x2034031824e8103 0x25040ce85791586) (w 0x102041c005100a 0x20c3cf4041817a 0x444bb87e9005a 0x28e58f84648107))) (q (q (w 0x6c42ce8d210069 0x37a01ac06b0712 0x159401340a781a6 0x2dac44e8e670ad2) (w 0x13a454582650bf2 0x2d5c10d883709c2 0x9e4a0831b01fa 0x1440487cb100a)) (q (w 0x332041c9770106 0x2014041879f0af2 0x46002801112ee 0x4600889770fed) (w 0x2fbc00840839386 0x2ac4c187b48157 0x3343cf40118022 0x15e400880ab0106)))))) (q (q (q (q (q (w 0x4600280ab100a 0x1440987cf0641 0x20c2e987b68107 0x1400888170872) (w 0x1324641802e8107 0xc3c47088350462 0x1fe43d080ed0022 0x1440b8083000a)) (q (w 0x2ac02787b68157 0x1400880830f42 0x13c3d040ab9306 0x4405587b70106) (w 0xbac44e4083800a 0xff427080ef0157 0x238444088351546 0x18742ba8ad9061e))) (q (q (w 0x10e404440af8106 0xee03d803a8113 0xc6c440859d0111 0x22042b780ae80f7) (w 0x2ce1848293000e 0x2bc551800d0d29 0x18742ba88e11572 0x24403e400d8106)) (q (w 0xbc00080d901ca 0x43c015402f814e 0x32017c0a7005e 0x9a048c0b31536) (w 0xa4c0038c090ade 0x399c05585ac804f 0x138410d85f904ca 0x2504731856f09d2)))) (q (q (q (w 0xa4c0038c09106e 0x182055c61d0106 0x2ac2b2801100f6 0x4203dc0910106) (w 0x2ae03d8091011a 0x440768639005d 0x3dc550832c805f 0x147c733802f0e16)) (q (w 0x1eb455b801100c2 0x1e5405580831536 0x25aa017c07b0122 0x25c0448a5d0b3a) (w 0x2ac017807b0022 0x35c10a809e805f 0x226129865302c2 0x25c068861d0145))) (q (q (w 0xbc2b2808d00c2 0x20c008809100f6 0x11e1998046805f 0x1ecc03d87fd0019) (w 0x8c40e44061805e 0x3cc091833b00c6 0x6bc15182fd054e 0x11c030407b811e)) (q (w 0xbe0088501005e 0x1e441180b30019 0x19d2017c02f001b 0x11e555809b1636) (w 0x1e52015c02b0001 0x18601789831386 0xec01788251681 0x18412980110ca6))))) (q (q (q (q (w 0x8a01dc0050c72 0xbc2738b550c4a 0x1861ae8c468047 0xbac0528e670045) (w 0x18ec030861d0a3e 0xfe2011c02f0106 0x2d041fb8625066a 0x399a030c02f09ce)) (q (w 0x8c62380610bee 0x1ee2011c083005e 0x159402784e70502 0xbc008803b0046) (w 0x3600680910106 0x1e82011c07f00d9 0x3d4002800d0af2 0x1c5c24d8710805f))) (q (q (w 0xb746418049151e 0x13a42d382c7059a 0x22043f28c570992 0x3b400685cd106a) (w 0x141878333007a 0xe6c11682a28077 0x18e451c80a9035e 0x23c00685cd0022)) (q (w 0xbc54d803b000a 0xbc3ce83ed005f 0x1f9c04280228077 0xb3416e85770936) (w 0x70464485a7058e 0x1f1c19985690f7a 0x187401d808f0ffa 0xbc3fc800d0afe)))) (q (q (q (w 0x27040064023800a 0x167c60487a0805f 0x25201dc005001a 0xbc3de87a5052a) (w 0x159c01d857f0a3e 0x3430e859f17ea 0x56c023402f800e 0x1e8400881790206)) (q (w 0x140178811000a 0x4c01387ec8077 0x38c5ad40138022 0x4ec023874309e2) (w 0x18e41cd81790206 0x46008800d0b9a 0xb1c00880130f45 0xbc01d857f0382))) (q (q (w 0xc9c4b54011801a 0x3dc5508a5d11f6 0x1fac03e80b50e2e 0x3b4004802d0102) (w 0x1edc002800d0f9e 0x15e400280110046 0xe240204011801a 0x3400888ae8027)) (q (w 0xcc0a44011800a 0x8e05680cb0686 0x1e82013c9830021 0xb600280111386) (w 0x18746708c891c91 0xac400685690afe 0x15fc0e081051ace 0x1e8a017c011001a))))))) (q (q (q (q (q (q (w 0x167c01781eb0026 0xb1c3ea87bd0b3a 0xb42bf85690382 0x1c008847f001a) (w 0x1c5c00c80528027 0x1f3c3db87eb017e 0x9c00886bd001a 0x342bc80050026)) (q (w 0x460048040801b 0x1e8400288130641 0x512009c005000e 0x660068159080e) (w 0x5a013c6bd00bd 0x1ea444a820302d6 0x12e403f87ab010a 0x25ec395402d801a))) (q (q (w 0x147c03f84b9005a 0xb60138bef0f3e 0xce40b883a30099 0xb43848a251302) (w 0x1af403880270f4a 0x4c28f80070aca 0x25ba009c00d0032 0x50a013c0010142)) (q (w 0x9a016c08f0656 0x6b401f4027806e 0x30403f80370e42 0x1174047804300ae) (w 0x9a017c00d010a 0x254404c4027810a 0x6b415382a301e6 0xb4013c08b004e)))) (q (q (q (w 0xccc0428039005e 0x4c04785430a46 0x2a24015402f800a 0xae00680ed014e) (w 0x1f434a82c7041d 0xac01280e50cc6 0x5d40538a671572 0x3b40b882b30662)) (q (w 0x353428f86bd1006 0xc41387e31032 0x150c199802f00e2 0x4e002800d0026) (w 0x23c0428039004d 0x209c1904025805a 0x9e00680070f56 0x225409d866507ad))) (q (q (w 0x1fc0d184b90406 0x174001402b810a 0x17ec1e28860805b 0x30c5c28c390536) (w 0x47c0918d771bb6 0xb60038105005a 0x7c017cbef0f3d 0xac017401f8006)) (q (w 0x7e001801f0f52 0x28dc156807315b5 0x1e7c17e801511fe 0x1c24512804b066e) (w 0xb43d087a3003e 0x6400380130666 0x257a00ac005004e 0x9400140199452))))) (q (q (q (q (w 0x1400685231042 0x54199801300f6 0x402a806e8027 0x23c042805b008a) (w 0x10c0428064802b 0x1c400680130f82 0x50200fc00d0f56 0x1eac00687e3104e)) (q (w 0x383c0674027801a 0x7c01385690afe 0x9e002800d1032 0x2a0c0cc8031178d) (w 0x297c390402b8afe 0x3400987c10112 0xec469480dc805b 0x5e41ce82f506d2))) (q (q (w 0x1f0406b813b0092 0xbe00680050026 0x20ac01780d3016d 0xbe002800d1032) (w 0xbc0068ced1259 0x84016882b0afe 0x9c407801f08ba 0x1400688190f56)) (q (w 0x1d419183fe803f 0x16c0008087035a 0x10c04280390126 0x23c00987c100e2) (w 0x3c2013c00d003e 0xb9c1698147071e 0x6740d7872114b2 0x8c0538a7f126a)))) (q (q (q (w 0x204004807d0182 0x15a435e801d01da 0x7c40c87e30b9a 0x4c3e0802708ba) (w 0x1f040668005001a 0x76006801f0026 0x51c0b785a30171 0x24d40ce81af05ce)) (q (w 0x3042e685690046 0x34004808100fa 0x1f40538721009e 0x8407680810012) (w 0x117400e880f0d7a 0x209c40c801f004e 0x1400680130f82 0x1ac0758e328013))) (q (q (w 0x193c0148041069a 0x2fbc04e401d84a6 0x3400980090036 0x8603f80b6803f) (w 0x11c452484150061 0x15fc59f8a7f0a12 0x7c0bf81590ad2 0x7e5f78005001a)) (q (w 0x5c05d813b19d1 0x100427a84ef0a16 0x4c3da864d001e 0x2400f8079003a) (w 0x3e00680710026 0x2da00bc1390171 0x8e429801d8182 0x4c3d987950f6e)))))) (q (q (q (q (w 0x14004801b001e 0x2c0108804804f 0x2012005c0050012 0x34002814f0046) (w 0x8600f800f0f3e 0x15a428f8d07002d 0xe7c57c80348053 0x35405d80010276)) (q (w 0x428580188003 0x2c408d80290ff6 0x5140ac81750ad2 0x34328801b02fe) (w 0x107c1ed4019800a 0x4ca00dc58500ee 0x268402c84b10956 0xdcc00d83bd07de))) (q (q (w 0x14444a866b0d5e 0x19c5c280c10186 0x1bdc0828123023e 0x21440987a10e2e) (w 0x8c003c005000e 0x176a00dc0690032 0xac20f80171576 0x11c200bc0510afe)) (q (w 0x1e8c000850f19fe 0x7408e8063002e 0x1c24374811b01fe 0x1c2b4801b0f4a) (w 0x2c01080690032 0x3c00f8071004e 0x52000c00d0012 0xa8c15387d901ce)))) (q (w 0x23c01c8013035e 0x940628010800f 0x1c400080070a46 0x600680050012) (w 0x24000845d0005 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h12 h15 h16 h20 h28 h36 h44 h46 h58 h59 h60 h62 h64 h76 h79 h92 h100 h108 h116 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4129,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1107 85),(R Z1983 u167 167),(R u121 Z2932 121)⟩,⟨Z293,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2181,Z3489⟩,⟨(R u12 Z520 12),(R u15 Z1556 15),Z2435,Z3941⟩,⟨(R Z904 u20 20),Z1755,Z2765,Z4037⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4153,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1157 85),Z2031,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z404,Z1384,(R u101 Z2307 101),Z3557⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1583,(R u121 Z2516 121),Z3960⟩,⟨Z956,Z1808,Z2812,Z4057⟩⟩,⟨⟨(R u65 Z70 65),Z1213,Z2061,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z459,(R u85 Z1487 85),(R Z2378 u126 126),Z3668⟩,⟨Z699,Z1636,(R Z2593 u116 116),Z3998⟩,⟨Z1021,(R u101 Z1890 101),Z2850,Z4078⟩⟩,⟨⟨Z139,(R u57 Z1242 57),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3319⟩,⟨Z491,Z1517,(R u15 Z2398 15),Z3896⟩,⟨Z819,(R u101 (R u65 Z1692 65) 101),(R Z2646 u123 123),(R Z4018 u20 20)⟩,⟨(R u85 Z1066 85),(R u101 Z1934 101),Z2901,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4135,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1112 85),(R u101 Z1995 101),(R u121 Z2940 121)⟩,⟨(R u15 Z305 15),(R Z1336 u92 92),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3498⟩,⟨(R u15 Z530 15),Z1560,(R (R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64) u176 176),Z3945⟩,⟨Z922,Z1763,(R u62 Z2770 62),Z4042⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4161,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1168 85),(R u100 Z2044 100),(R u121 Z3144 121)⟩,⟨(R u1 Z414 1),(R (R Z1392 u92 92) u123 123),(R u101 Z2317 101),Z3632⟩,⟨(R u15 Z622 15),Z1592,Z2553,Z3984⟩,⟨Z968,(R u100 Z1848 100),Z2823,Z4061⟩⟩,⟨⟨(R u1 Z90 1),Z1219,(R u57 Z2074 57),(R Z3262 u123 123)⟩,⟨Z465,Z1501,Z2382,Z3756⟩,⟨Z713,Z1647,Z2610,Z4002⟩,⟨(R Z1038 u116 116),(R u101 Z1895 101),Z2856,Z4084⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1256,Z2150,Z3325⟩,⟨Z503,Z1521,(R u15 Z2402 15),Z3902⟩,⟨Z830,Z1712,(R u60 Z2658 60),(R Z4023 u20 20)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1939 101),(R Z2908 u116 116),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4141,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1131 21),(R u101 Z2000 101),(R u121 Z2944 121)⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1340 u92 92),(R (R Z2219 u108 108) u123 123),Z3517⟩,⟨Z558,(R u15 Z1565 15),Z2477,Z3950⟩,⟨Z926,(R Z1787 u36 36),Z2792,Z4046⟩⟩,⟨⟨(R u1 Z45 1),Z1182,(R u100 Z2049 100),(R (R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨(R u65 Z440 65),(R u21 Z1452 21),Z2356,Z3642⟩,⟨(R (R Z665 u69 69) u79 79),(R Z1605 u79 79),(R (R Z2565 u58 58) u178 178),Z3988⟩,⟨Z972,(R (R u100 Z1866 100) u108 108),Z2832,Z4068⟩⟩,⟨⟨(R u1 Z103 1),Z1225,(R u121 Z2096 121),Z3300⟩,⟨(R u12 Z472 12),(R u62 Z1507 62),Z2387,Z3817⟩,⟨Z723,Z1656,(R (R Z2618 u59 59) u179 179),Z4006⟩,⟨(R u21 Z1044 21),(R u101 (R Z1904 u69 69) 101),Z2863,Z4088⟩⟩,⟨⟨(R u100 Z183 100),(R u121 Z1274 121),Z2163,Z3352⟩,⟨(R Z507 u76 76),Z1537,Z2413,Z3907⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1735 u36 36),(R u37 (R u21 Z2719 21) 37),(R Z4027 u20 20)⟩,⟨(R u21 Z1080 21),(R u37 Z1959 37),(R u57 Z2923 57),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4147,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1141 21),Z2021,(R u121 Z2982 121)⟩,⟨Z372,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2276,Z3525⟩,⟨(R (R Z563 u76 76) u79 79),Z1571,(R Z2486 u108 108),Z3954⟩,⟨Z932,(R u100 Z1798 100),(R Z2803 u126 126),Z4052⟩⟩,⟨⟨(R u65 Z66 65),Z1197,(R u100 Z2054 100),Z3211⟩,⟨(R u65 Z447 65),(R u85 Z1475 85),Z2368,Z3651⟩,⟨(R (R Z670 u69 69) u79 79),(R (R (R Z1630 u16 16) u64 64) u160 160),(R Z2589 u116 116),Z3992⟩,⟨Z985,(R (R (R u100 Z1870 100) u108 108) u116 116),Z2840,Z4072⟩⟩,⟨⟨(R u65 Z118 65),Z1231,(R u121 Z2109 121),(R (R Z3313 u124 124) u126 126)⟩,⟨Z476,(R u62 Z1513 62),(R u15 Z2391 15),Z3825⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),(R u37 (R u1 Z1666 1) 37),(R (R Z2641 u116 116) u123 123),Z4010⟩,⟨(R u85 Z1061 85),(R u37 Z1911 37),(R (R Z2884 u64 64) u184 184),Z4092⟩⟩,⟨⟨(R Z272 u5 5),Z1288,(R Z2167 u108 108),Z3415⟩,⟨(R u12 Z516 12),(R Z1550 u126 126),Z2425,Z3912⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1751 100),(R u101 (R u85 Z2745 85) 101),(R Z4033 u20 20)⟩,⟨(R u85 Z1103 85),(R u37 Z1970 37),(R u57 Z2927 57),Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4132,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1108 85),(R u101 Z1985 101),(R u121 Z2933 121)⟩,⟨(R Z296 u69 69),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2188,Z3491⟩,⟨(R u12 Z521 12),Z1557,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3942⟩,⟨(R Z906 u20 20),Z1756,Z2766,Z4039⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4154,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1158 85),(R Z2034 u36 36),(R u57 Z3117 57)⟩,⟨Z405,(R (R Z1389 u92 92) u123 123),(R u101 Z2310 101),Z3598⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z1584,Z2537,(R Z3981 u20 20)⟩,⟨(R Z957 u20 20),Z1811,Z2813,Z4058⟩⟩,⟨⟨(R u65 Z71 65),Z1215,Z2064,(R Z3258 u123 123)⟩,⟨(R u12 Z460 12),(R u85 Z1488 85),(R Z2379 u126 126),Z3670⟩,⟨Z701,Z1640,Z2594,Z3999⟩,⟨Z1027,(R u101 Z1891 101),Z2852,Z4081⟩⟩,⟨⟨Z141,(R u57 Z1245 57),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3321⟩,⟨Z492,(R u62 Z1518 62),Z2399,Z3899⟩,⟨Z823,(R u101 (R u65 Z1698 65) 101),Z2648,(R Z4019 u20 20)⟩,⟨(R u85 Z1068 85),(R u101 Z1936 101),Z2905,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4136,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1128,(R u101 Z1996 101),(R u121 Z2941 121)⟩,⟨(R Z323 u5 5),(R Z1337 u92 92),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3500⟩,⟨(R u15 Z531 15),(R u15 Z1561 15),Z2465,Z3946⟩,⟨Z923,Z1765,(R u62 Z2771 62),Z4043⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4164,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1169 85),Z2045,(R u121 Z3150 121)⟩,⟨(R u1 Z415 1),(R Z1393 u123 123),(R u101 Z2320 101),Z3635⟩,⟨(R Z643 u5 5),Z1597,Z2560,Z3985⟩,⟨Z969,(R u100 Z1851 100),Z2824,Z4064⟩⟩,⟨⟨(R u1 Z91 1),Z1221,(R u57 Z2076 57),(R Z3263 u123 123)⟩,⟨Z469,Z1503,Z2383,Z3757⟩,⟨Z718,(R Z1653 u92 92),Z2613,Z4003⟩,⟨(R (R Z1039 u92 92) u116 116),(R u101 Z1896 101),Z2858,Z4085⟩⟩,⟨⟨(R u100 Z177 100),(R u121 Z1265 121),Z2152,Z3327⟩,⟨Z504,Z1527,Z2403,Z3903⟩,⟨(R u21 (R u1 Z836 1) 21),Z1729,Z2700,(R Z4024 u20 20)⟩,⟨Z1076,(R u101 Z1941 101),Z2909,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4142,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1132 21),Z2011,(R (R u121 Z2945 121) u123 123)⟩,⟨Z353,Z1341,(R (R Z2220 u108 108) u123 123),Z3519⟩,⟨(R (R Z559 u76 76) u79 79),Z1566,(R Z2482 u108 108),Z3951⟩,⟨Z927,(R Z1788 u36 36),Z2795,Z4049⟩⟩,⟨⟨(R u65 Z63 65),Z1190,(R u100 Z2050 100),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u65 Z441 65),(R u21 Z1456 21),Z2359,Z3644⟩,⟨(R (R Z666 u69 69) u79 79),Z1606,(R (R Z2566 u58 58) u178 178),Z3989⟩,⟨Z980,(R (R u100 Z1867 100) u116 116),Z2837,Z4069⟩⟩,⟨⟨(R u1 Z104 1),Z1226,(R u121 Z2100 121),Z3310⟩,⟨(R u12 Z473 12),(R u62 Z1510 62),Z2388,Z3820⟩,⟨(R u15 Z736 15),(R Z1657 u92 92),(R (R Z2619 u59 59) u179 179),Z4007⟩,⟨(R u21 Z1052 21),Z1905,Z2871,Z4089⟩⟩,⟨⟨(R u100 Z186 100),(R u121 Z1277 121),(R Z2164 u108 108),Z3353⟩,⟨Z512,Z1538,Z2414,Z3908⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1736 u36 36),(R u37 (R u21 Z2720 21) 37),(R Z4028 u20 20)⟩,⟨(R u21 Z1081 21),(R u37 Z1960 37),(R u57 Z2924 57),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4148,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1142 21),Z2025,Z3105⟩,⟨(R (R Z374 u16 16) u136 136),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2290 37),Z3545⟩,⟨(R (R (R (R u12 Z586 12) u16 16) u28 28) u140 140),(R u15 Z1572 15),(R Z2487 u108 108),Z3955⟩,⟨Z934,(R u100 Z1799 100),(R Z2804 u126 126),Z4054⟩⟩,⟨⟨(R u65 Z67 65),Z1202,(R u100 Z2055 100),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z449 65),(R u85 Z1478 85),Z2370,Z3661⟩,⟨Z671,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R Z2590 u116 116),Z3995⟩,⟨Z988,(R u37 Z1878 37),Z2841,Z4073⟩⟩,⟨⟨(R u65 Z128 65),Z1232,Z2112,(R (R Z3316 u124 124) u126 126)⟩,⟨Z478,Z1514,(R u15 Z2392 15),Z3854⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),(R u37 (R u1 Z1672 1) 37),(R (R Z2642 u116 116) u123 123),Z4015⟩,⟨(R u85 Z1062 85),(R (R Z1931 u46 46) u166 166),(R (R Z2885 u64 64) u184 184),Z4093⟩⟩,⟨⟨Z284,Z1305,Z2168,Z3417⟩,⟨(R u15 (R u12 Z517 12) 15),(R Z1551 u126 126),(R Z2430 u79 79),Z3913⟩,⟨Z883,(R u100 Z1752 100),(R u101 (R u85 Z2746 85) 101),Z4034⟩,⟨(R u85 Z1104 85),(R u37 Z1971 37),(R u57 Z2928 57),Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4133,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1109 85),(R u101 Z1986 101),(R u121 Z2934 121)⟩,⟨(R Z298 u69 69),Z1333,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3495⟩,⟨(R u12 Z522 12),Z1558,(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64) u176 176),(R Z3943 u20 20)⟩,⟨Z920,Z1757,(R u62 Z2767 62),Z4040⟩⟩,⟨⟨⟨Z35,Z4155,Z35,Z35⟩,(R u85 Z1159 85),(R u100 Z2042 100),(R u57 Z3118 57)⟩,⟨Z406,(R (R Z1390 u92 92) u123 123),(R u101 Z2311 101),Z3601⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z1586,Z2541,(R Z3982 u20 20)⟩,⟨(R Z959 u20 20),Z1817,Z2814,Z4059⟩⟩,⟨⟨Z87,Z1216,(R u57 Z2067 57),(R Z3259 u123 123)⟩,⟨(R u12 Z462 12),Z1496,(R Z2380 u126 126),Z3689⟩,⟨Z704,Z1641,Z2601,Z4000⟩,⟨(R Z1036 u92 92),(R u101 Z1892 101),Z2853,Z4082⟩⟩,⟨⟨(R u12 Z146 12),(R u57 Z1248 57),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3322⟩,⟨Z495,(R u62 Z1519 62),(R u15 Z2400 15),(R Z3900 u20 20)⟩,⟨(R (R Z824 u76 76) u79 79),(R u101 (R u65 Z1703 65) 101),(R u60 Z2649 60),(R Z4020 u20 20)⟩,⟨(R u85 Z1069 85),(R u101 Z1937 101),(R Z2906 u116 116),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4137,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1129,(R u101 Z1998 101),(R u121 Z2942 121)⟩,⟨Z336,(R Z1338 u92 92),Z2214,Z3501⟩,⟨Z532,Z1562,Z2470,Z3947⟩,⟨Z924,Z1782,Z2776,Z4044⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1170 85),Z2046,(R Z3155 u126 126)⟩,⟨(R u65 Z434 65),Z1447,(R u101 Z2322 101),Z3639⟩,⟨Z650,(R Z1600 u79 79),(R (R Z2562 u58 58) u178 178),Z3986⟩,⟨Z970,(R u100 Z1857 100),Z2829,Z4065⟩⟩,⟨⟨(R u1 Z92 1),Z1222,(R u57 Z2080 57),Z3298⟩,⟨(R u12 Z470 12),(R u62 Z1504 62),Z2385,Z3810⟩,⟨Z720,(R Z1654 u92 92),(R (R Z2615 u59 59) u179 179),Z4004⟩,⟨(R (R Z1040 u92 92) u116 116),(R u101 Z1898 101),Z2859,Z4086⟩⟩,⟨⟨Z179,(R u121 Z1268 121),Z2160,Z3328⟩,⟨Z505,Z1529,Z2409,Z3904⟩,⟨(R u21 (R u1 Z842 1) 21),Z1732,(R u37 (R u21 Z2710 21) 37),(R Z4025 u20 20)⟩,⟨(R u21 Z1077 21),Z1957,(R Z2910 u116 116),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4143,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1133 21),Z2019,(R u121 Z2980 121)⟩,⟨Z359,Z1352,(R (R Z2221 u108 108) u123 123),Z3521⟩,⟨(R (R Z560 u76 76) u79 79),(R u15 Z1569 15),(R Z2483 u108 108),Z3952⟩,⟨Z929,(R u100 Z1796 100),Z2798,Z4050⟩⟩,⟨⟨(R u65 Z64 65),Z1191,Z2051,(R (R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨(R u65 Z443 65),(R u21 Z1458 21),Z2362,Z3645⟩,⟨(R (R Z668 u69 69) u79 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3990⟩,⟨Z982,(R (R (R u100 Z1868 100) u108 108) u116 116),Z2838,Z4070⟩⟩,⟨⟨(R u65 Z116 65),Z1227,(R u121 Z2102 121),(R (R Z3311 u124 124) u126 126)⟩,⟨(R u12 Z474 12),Z1511,(R u15 Z2389 15),Z3823⟩,⟨(R u15 Z743 15),(R Z1658 u92 92),Z2632,Z4008⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1906 37),(R (R Z2880 u64 64) u184 184),Z4090⟩⟩,⟨⟨(R Z188 u76 76),(R u121 Z1280 121),(R Z2165 u108 108),Z3378⟩,⟨(R u15 (R u12 Z513 12) 15),Z1540,Z2416,Z3909⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1749 100),(R u101 (R u85 Z2736 85) 101),(R Z4029 u20 20)⟩,⟨(R u21 Z1083 21),(R u37 Z1961 37),(R u57 Z2925 57),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4149,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1144 21),Z2026,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R (R Z378 u16 16) u136 136),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2299 u46 46) u173 173),Z3546⟩,⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),(R u15 Z1573 15),Z2488,Z3956⟩,⟨Z936,(R u100 Z1800 100),Z2806,Z4055⟩⟩,⟨⟨(R u65 Z68 65),(R Z1204 u20 20),(R u100 Z2056 100),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z450 65),(R u85 Z1481 85),Z2373,Z3663⟩,⟨(R (R (R Z694 u16 16) u46 46) u142 142),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R Z2591 u116 116),Z3996⟩,⟨Z1016,(R u37 (R Z1888 u5 5) 37),Z2842,Z4074⟩⟩,⟨⟨(R u65 Z129 65),Z1235,Z2117,Z3317⟩,⟨Z479,(R u62 Z1515 62),Z2394,Z3866⟩,⟨Z817,(R u37 (R u1 Z1677 1) 37),(R (R Z2644 u116 116) u123 123),Z4016⟩,⟨(R u85 Z1064 85),(R u101 Z1932 101),Z2888,Z4094⟩⟩,⟨⟨Z288,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2169 u108 108),Z3446⟩,⟨(R u15 (R u12 Z518 12) 15),Z1553,(R Z2432 u79 79),Z3914⟩,⟨Z901,(R u100 Z1753 100),Z2753,Z4035⟩,⟨(R u85 Z1105 85),(R u37 Z1972 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4134,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1111 85),(R u101 Z1987 101),(R u121 Z2939 121)⟩,⟨Z300,(R Z1335 u92 92),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3496⟩,⟨Z528,(R u15 Z1559 15),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3944⟩,⟨Z921,Z1758,(R u62 Z2768 62),Z4041⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4160,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1166 85),(R u100 Z2043 100),(R u121 Z3143 121)⟩,⟨(R u1 Z408 1),(R (R Z1391 u92 92) u123 123),(R u101 Z2316 101),Z3613⟩,⟨Z618,Z1588,Z2551,Z3983⟩,⟨Z967,(R u100 Z1845 100),Z2815,Z4060⟩⟩,⟨⟨Z88,Z1217,(R u57 Z2070 57),(R Z3260 u123 123)⟩,⟨(R u12 Z463 12),Z1500,(R Z2381 u126 126),Z3694⟩,⟨Z712,Z1646,Z2607,Z4001⟩,⟨(R (R Z1037 u92 92) u116 116),(R u101 Z1894 101),Z2855,Z4083⟩⟩,⟨⟨(R u12 Z152 12),(R u57 Z1251 57),Z2148,Z3323⟩,⟨Z502,(R u62 Z1520 62),(R u15 Z2401 15),Z3901⟩,⟨(R (R Z825 u76 76) u79 79),(R u101 (R u65 Z1704 65) 101),(R u60 Z2652 60),(R Z4021 u20 20)⟩,⟨(R u85 Z1073 85),(R u101 Z1938 101),(R Z2907 u116 116),Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4140,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1130 21),(R u101 Z1999 101),(R u121 Z2943 121)⟩,⟨(R (R Z350 u69 69) u79 79),Z1339,(R (R Z2217 u108 108) u123 123),Z3505⟩,⟨Z554,(R u15 Z1563 15),Z2476,Z3948⟩,⟨Z925,Z1785,Z2791,Z4045⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1171 85),(R u100 Z2048 100),(R u62 Z3167 62)⟩,⟨(R u65 Z437 65),(R u21 Z1449 21),Z2325,Z3641⟩,⟨Z651,(R Z1603 u79 79),(R (R Z2563 u58 58) u178 178),Z3987⟩,⟨Z971,(R (R (R u100 Z1865 100) u108 108) u116 116),Z2830,Z4066⟩⟩,⟨⟨(R u1 Z102 1),Z1223,(R u121 Z2093 121),Z3299⟩,⟨(R u12 Z471 12),Z1506,(R u15 Z2386 15),Z3816⟩,⟨Z722,(R Z1655 u92 92),(R (R Z2616 u59 59) u179 179),Z4005⟩,⟨(R (R Z1041 u92 92) u116 116),(R u101 Z1901 101),Z2862,Z4087⟩⟩,⟨⟨(R u100 Z180 100),(R u121 Z1271 121),Z2161,Z3351⟩,⟨(R Z506 u76 76),Z1532,Z2411,Z3905⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1734 u36 36),(R u37 (R u21 Z2716 21) 37),(R Z4026 u20 20)⟩,⟨(R u21 Z1078 21),Z1958,(R Z2911 u116 116),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4144,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1140 21),Z2020,(R u121 Z2981 121)⟩,⟨Z360,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2222 u123 123),Z3524⟩,⟨(R (R Z561 u76 76) u79 79),(R u15 Z1570 15),(R Z2484 u108 108),Z3953⟩,⟨Z930,(R u100 Z1797 100),(R Z2801 u126 126),Z4051⟩⟩,⟨⟨(R u65 Z65 65),Z1196,Z2052,(R (R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨(R u65 Z446 65),(R u21 Z1462 21),Z2366,Z3649⟩,⟨(R Z669 u69 69),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R Z2588 u116 116),Z3991⟩,⟨Z983,(R (R (R u100 Z1869 100) u108 108) u116 116),Z2839,Z4071⟩⟩,⟨⟨(R u65 Z117 65),Z1230,(R u121 Z2106 121),(R (R Z3312 u124 124) u126 126)⟩,⟨(R u12 Z475 12),Z1512,Z2390,Z3824⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),Z1659,Z2639,Z4009⟩,⟨(R u85 Z1060 85),(R u37 Z1908 37),(R (R Z2881 u64 64) u184 184),Z4091⟩⟩,⟨⟨Z262,Z1282,(R Z2166 u108 108),Z3384⟩,⟨(R u12 Z515 12),Z1543,Z2420,Z3910⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1750 100),(R u101 (R u85 Z2742 85) 101),(R Z4030 u20 20)⟩,⟨(R u21 Z1085 21),(R u37 Z1969 37),(R u57 Z2926 57),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4150,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1156 85),Z2027,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z401,Z1379,(R u101 Z2304 101),Z3550⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z1580,(R u57 Z2490 57),Z3957⟩,⟨Z954,(R u100 Z1801 100),Z2811,Z4056⟩⟩,⟨⟨(R u65 Z69 65),(R Z1205 u20 20),Z2057,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z455,(R u85 Z1482 85),(R Z2376 u126 126),Z3665⟩,⟨Z698,Z1634,Z2592,Z3997⟩,⟨Z1018,(R u101 Z1889 101),Z2849,Z4075⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1239 57),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3318⟩,⟨Z484,(R u62 Z1516 62),(R u15 Z2395 15),Z3868⟩,⟨Z818,(R u37 (R u1 Z1678 1) 37),(R (R Z2645 u116 116) u123 123),(R Z4017 u20 20)⟩,⟨(R u85 Z1065 85),(R u101 Z1933 101),Z2895,Z4095⟩⟩,⟨⟨Z291,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2170,Z3488⟩,⟨(R u15 (R u12 Z519 12) 15),Z1554,(R Z2434 u79 79),Z3917⟩,⟨Z903,(R u100 Z1754 100),(R u62 Z2764 62),Z4036⟩,⟨(R u85 Z1106 85),(R u37 Z1974 37),(R u121 Z2931 121),Z4128⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
