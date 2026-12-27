import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2721192 : Store4 := (node (node (node (node (node (lf 155655) (lf 4228243471) (lf 6241869909) (lf 126456722931776)) (node (lf 927837190414786694) (lf 1107986125593821334) (lf 860263) (lf 927837190414786694)) (node (lf 14429642899) (lf 9445602264933595480224) (lf 140754200477928) (lf 14429642899)) (node (lf 15369347237) (lf 16040845519) (lf 3326251) (lf 15369347237))) (node (node (lf 11074117765) (lf 4362477615) (lf 6376087639) (lf 138553766936676)) (node (lf 29138736029715) (lf 68723570860085) (lf 68726792429645) (lf 29138736029715)) (node (lf 119307280490633) (lf 1630279) (lf 141304224768237) (lf 119307280490633)) (node (lf 12282290311) (lf 14295916691) (lf 3342667) (lf 12282290311))) (node (node (lf 13355835527) (lf 3959857203) (lf 486445941139456068) (lf 13355835527)) (node (lf 10268876933) (lf 139101174472877) (lf 7315726385) (lf 10268876933)) (node (lf 990895282450497676) (lf 57179302821896) (lf 3252619) (lf 990895282450497676)) (node (lf 127554490237064) (lf 990910679573102740) (lf 3309947) (lf 127554490237064))) (node (node (lf 9731907717) (lf 32988905898004) (lf 495453140528414758) (lf 9731907717)) (node (lf 47832447000599) (lf 12819325111) (lf 2056419) (lf 47832447000599)) (node (lf 1297071879269580816) (lf 14832738501) (lf 3244321) (lf 1297071879269580816)) (node (lf 12685025453) (lf 119311441764505) (lf 138548666662936) (lf 12685025453)))) (node (node (node (lf 1204359) (lf 12819243183) (lf 8389369941) (lf 117661971955796)) (node (lf 7674638247921714299016) (lf 4228358203) (lf 8121032805) (lf 7674638247921714299016)) (node (lf 14429905047) (lf 5704884293) (lf 8389615707) (lf 14429905047)) (node (lf 99517413499013) (lf 14027440272) (lf 3211583) (lf 99517413499013))) (node (node (lf 13221798021) (lf 4362477585) (lf 14967038159) (lf 138555109113976)) (node (lf 46730922074117) (lf 68723570810925) (lf 139104127590573) (lf 46730922074117)) (node (lf 972865490711134356) (lf 5839052807) (lf 1153060609606910172) (lf 972865490711134356)) (node (lf 1035927981531652230) (lf 51132995510293) (lf 3211615) (lf 1035927981531652230))) (node (node (lf 7305658333200028598407) (lf 12282405043) (lf 125909316706469) (lf 7305658333200028598407)) (node (lf 117108257235077) (lf 16980091061) (lf 7248609328) (lf 117108257235077)) (node (lf 10403111055) (lf 1695949) (lf 3350935) (lf 10403111055)) (node (lf 163831125229612) (lf 51682885648406) (lf 117657408552976) (lf 163831125229612))) (node (node (lf 9731940485) (lf 99517749035156) (lf 127008828350631) (lf 9731940485)) (node (lf 10256777027746147745798) (lf 35738356260897) (lf 1859763) (lf 10256777027746147745798)) (node (lf 10805780625) (lf 15906480269) (lf 3227941) (lf 10805780625)) (node (lf 15906218149) (lf 119311374647448) (lf 1474612) (lf 15906218149)))) (node (node (node (lf 2483101701) (lf 11745419407) (lf 139103053766869) (lf 138552693194836)) (node (lf 1543675923) (lf 12819341499) (lf 16712016103) (lf 1543675923)) (node (lf 13745439023113) (lf 6778560517) (lf 16980598971) (lf 13745439023113)) (node (lf 1368103) (lf 6107603027) (lf 3227973) (lf 1368103))) (node (node (lf 2617319431) (lf 106114751783057) (lf 6308986912) (lf 2617319431)) (node (lf 10182981044251920580612) (lf 139101174472891) (lf 138554371571884) (lf 10182981044251920580612)) (node (lf 155037179789339) (lf 12027736550504854511622) (lf 141304224751809) (lf 155037179789339)) (node (lf 11879637129) (lf 50583239688212) (lf 3309933) (lf 11879637129))) (node (node (lf 1140924421) (lf 12282388627) (lf 1062977070778040484) (lf 1140924421)) (node (lf 14295670933) (lf 35738356211759) (lf 811091) (lf 14295670933)) (node (lf 999903581619568790) (lf 1679437) (lf 3227925) (lf 999903581619568790)) (node (lf 1417261) (lf 119311441649815) (lf 98966247473176) (lf 1417261))) (node (node (lf 13758734477) (lf 34088551858214) (lf 9076843046387410583718) (lf 13758734477)) (node (lf 118207768879251) (lf 35738289045536) (lf 16712130775) (lf 118207768879251)) (node (lf 12953329817) (lf 7449862223) (lf 3227943) (lf 12953329817)) (node (lf 8707709976289488437388) (lf 6241869907) (lf 125356540198966) (lf 8707709976289488437388)))) (node (node (node (lf 4630814725) (lf 16040452239) (lf 16980353237) (lf 136353804124246)) (node (lf 10403094675) (lf 9224227824150620029082) (lf 8389501029) (lf 10403094675)) (node (lf 13745371906056) (lf 117111747289221) (lf 68727664902236) (lf 13745371906056)) (node (lf 1324114368627269638) (lf 6107586579) (lf 3195211) (lf 1324114368627269638))) (node (node (lf 4765048839) (lf 12953460881) (lf 6913040483) (lf 4765048839)) (node (lf 117108257235091) (lf 106115557138605) (lf 7449731119) (lf 117108257235091)) (node (lf 846764701211852940) (lf 117661570228358) (lf 3162371) (lf 846764701211852940)) (node (lf 15637717129) (lf 990910679573217476) (lf 3342703) (lf 15637717129))) (node (node (lf 84122371432583) (lf 29140480991253) (lf 1892455) (lf 84122371432583)) (node (lf 30238247673875) (lf 12953575611) (lf 2056439) (lf 30238247673875)) (node (lf 35736342700049) (lf 14027432133) (lf 3211543) (lf 35736342700049)) (node (lf 4094009381) (lf 9076770979996205891734) (lf 117657945423896) (lf 4094009381))) (node (node (lf 13892722831) (lf 105015642742935) (lf 7047274597) (lf 13892722831)) (node (lf 100615582834823) (lf 141300197728433) (lf 16577650871) (lf 100615582834823)) (node (lf 55528894341157) (lf 14027448463) (lf 3195179) (lf 55528894341157)) (node (lf 7449485359) (lf 14967087323) (lf 1490998) (lf 7449485359))))) (node (node (node (node (lf 141838207991812) (lf 7449600047) (lf 8389369947) (lf 136352327729216)) (node (lf 26940249612297) (lf 1107989974220062870) (lf 8121032807) (lf 26940249612297)) (node (lf 118209782145171) (lf 1153027620231053472) (lf 140754200477912) (lf 118209782145171)) (node (lf 12148056197) (lf 16040714383) (lf 3211569) (lf 12148056197))) (node (node (lf 13221601413) (lf 3288719377) (lf 6376054863) (lf 1867876)) (node (lf 46730922074131) (lf 35738221977645) (lf 68726792429613) (lf 46730922074131)) (node (lf 119307817394313) (lf 5839118407) (lf 141304224653533) (lf 119307817394313)) (node (lf 15503646887) (lf 14698602707) (lf 3277139) (lf 15503646887))) (node (node (lf 11208417415) (lf 3557187603) (lf 486445941139456036) (lf 11208417415)) (node (lf 12147957909) (lf 16980123837) (lf 7382859880) (lf 12147957909)) (node (lf 990895282853150860) (lf 6979895304) (lf 3260675) (lf 990895282853150860)) (node (lf 127555161342088) (lf 1761367) (lf 100065222246416) (lf 127555161342088))) (node (node (lf 10268778629) (lf 103915996881045) (lf 468430992672604198) (lf 10268778629)) (node (lf 47832446984211) (lf 12819292335) (lf 2056403) (lf 47832446984211)) (node (lf 1319065) (lf 15906480325) (lf 3326241) (lf 1319065)) (node (lf 15906250925) (lf 136903762043033) (lf 1245208) (lf 15906250925)))) (node (node (node (lf 9798992004) (lf 11879702671) (lf 8389369933) (lf 125358553464916)) (node (lf 7674638256168252850316) (lf 4094124083) (lf 991337) (lf 7674638256168252850316)) (node (lf 118209782145159) (lf 6778626117) (lf 8389615675) (lf 118209782145159)) (node (lf 125906229502117) (lf 14027423888) (lf 3277119) (lf 125906229502117))) (node (node (lf 7231862348606289805445) (lf 11215908654132681342992) (lf 122610177982670) (lf 2031736)) (node (lf 46732801155093) (lf 11658900736126696767532) (lf 139104127393965) (lf 46732801155093)) (node (lf 972861642219094152) (lf 6912794631) (lf 1153060609606779068) (lf 972861642219094152)) (node (lf 11879637157) (lf 50583239802948) (lf 3318163) (lf 11879637157))) (node (node (lf 1122313) (lf 12550840499) (lf 128108474179749) (lf 1122313)) (node (lf 117110136316053) (lf 16980091053) (lf 1007715) (lf 117110136316053)) (node (lf 12819062935) (lf 1794253) (lf 3211529) (lf 12819062935)) (node (lf 1433773) (lf 47834259308566) (lf 126453501706256) (lf 1433773))) (node (node (lf 95117487743109) (lf 846776247694688404) (lf 9076870068535266394310) (lf 95117487743109)) (node (lf 10256777044238822162438) (lf 35738356162593) (lf 1728691) (lf 10256777044238822162438)) (node (lf 12953329817) (lf 1695823) (lf 3309861) (lf 12953329817)) (node (lf 12684992653) (lf 136354006220952) (lf 105565330604086) (lf 12684992653)))) (node (node (node (lf 4630585349) (lf 16040452263) (lf 14832853205) (lf 1736788)) (node (lf 3422724115) (lf 12819325083) (lf 16712016101) (lf 3422724115)) (node (lf 18143619768329) (lf 55531042086981) (lf 138555311210682) (lf 18143619768329)) (node (lf 56628540203047) (lf 5704933395) (lf 3342661) (lf 56628540203047))) (node (node (lf 4764803079) (lf 12953460909) (lf 770080) (lf 4764803079)) (node (lf 10182981059645083369476) (lf 12685107381) (lf 1957999) (lf 10182981059645083369476)) (node (lf 1269907) (lf 127008023109831) (lf 17249042680) (lf 1269907)) (node (lf 15637815463) (lf 121510599237829) (lf 3342701) (lf 15637815463))) (node (node (lf 1677795333) (lf 12550824083) (lf 1044961022799544484) (lf 1677795333)) (node (lf 117110136283269) (lf 1432179870104240174) (lf 811059) (lf 117110136283269)) (node (lf 999903581619568782) (lf 6241755205) (lf 3277077) (lf 999903581619568782)) (node (lf 3288703013) (lf 9076798002144061571270) (lf 100065759117336) (lf 3288703013))) (node (node (lf 918828891648401540) (lf 34088551858198) (lf 9076870068535266164902) (lf 918828891648401540)) (node (lf 10268893319) (lf 35738154827808) (lf 16712130743) (lf 10268893319)) (node (lf 12953329809) (lf 14027448519) (lf 3309863) (lf 12953329809)) (node (lf 1433647) (lf 8255152219) (lf 126456051843126) (lf 1433647)))) (node (node (node (lf 10000343173) (lf 8781505959783715618958) (lf 16980353229) (lf 138552827412566)) (node (lf 12013756563) (lf 1548349) (lf 7315693645) (lf 12013756563)) (node (lf 17593863946248) (lf 125908377182341) (lf 68727664902204) (lf 17593863946248)) (node (lf 12282355879) (lf 12470404365078758055954) (lf 3244363) (lf 12282355879))) (node (node (lf 10134560903) (lf 864788446912544912) (lf 194620404039779) (lf 10134560903)) (node (lf 12147925139) (lf 12953559221) (lf 1648378493358686254) (lf 12147925139)) (node (lf 990879889287708812) (lf 126457663250566) (lf 3187075) (lf 990879889287708812)) (node (lf 96768164659336) (lf 990910679573217428) (lf 3252619) (lf 96768164659336))) (node (node (lf 9731907719) (lf 32988906012708) (lf 61029808365607) (lf 9731907719)) (node (lf 47830433718291) (lf 106115691372719) (lf 2023651) (lf 47830433718291)) (node (lf 2214797329) (lf 14832771277) (lf 3277079) (lf 2214797329)) (node (lf 7315234853) (lf 9076798002144061472918) (lf 125354526933016) (lf 7315234853))) (node (node (lf 113811198713999) (lf 855784546461073558) (lf 66527500755045) (lf 113811198713999)) (node (lf 118207768879239) (lf 141300197630113) (lf 2039929) (lf 118207768879239)) (node (lf 1315106069726666756) (lf 14966972615) (lf 3244331) (lf 1315106069726666756)) (node (lf 4228243495) (lf 14967070875) (lf 116561118134336) (lf 4228243495))))) (node (node (node (node (lf 1106053) (lf 4058562945784431820814) (lf 68725718605909) (lf 138551351017536)) (node (lf 6493974569610265067656) (lf 9076653868811560468630) (lf 8121032805) (lf 6493974569610265067656)) (node (lf 12282159239) (lf 1153027620096835744) (lf 136905708339416) (lf 12282159239)) (node (lf 15369412773) (lf 8781650092566125265038) (lf 3277117) (lf 15369412773))) (node (node (lf 11074183301) (lf 35737416605713) (lf 1576312102422495310) (lf 138553901154406)) (node (lf 46732801122323) (lf 68723839311925) (lf 13429788191944442740780) (lf 46732801122323)) (node (lf 720660063086346376) (lf 6912860231) (lf 141304224653501) (lf 720660063086346376)) (node (lf 15503515783) (lf 14430134419) (lf 3244381) (lf 15503515783))) (node (node (lf 13355901063) (lf 3959873587) (lf 468429893160960036) (lf 13355901063)) (node (lf 14295441557) (lf 12685058221) (lf 7382859824) (lf 14295441557)) (node (lf 10805797015) (lf 6979878920) (lf 3293443) (lf 10805797015)) (node (lf 127555161325704) (lf 52232641372183) (lf 105562780467216) (lf 127555161325704))) (node (node (lf 10268844169) (lf 103366241173668) (lf 495453140528185382) (lf 10268844169)) (node (lf 47832446984199) (lf 864796144299327662) (lf 2056371) (lf 47832446984199)) (node (lf 1319057) (lf 13758931085) (lf 3178789) (lf 1319057)) (node (lf 12684992677) (lf 136903762026649) (lf 100067638165556) (lf 12684992677)))) (node (node (node (lf 1089541) (lf 16040468655) (lf 68725718556749) (lf 126458065109076)) (node (lf 7674638256168252850312) (lf 8254890043) (lf 136904835916005) (lf 7674638256168252850312)) (node (lf 1253401) (lf 6778691653) (lf 1702428837122097210) (lf 1253401)) (node (lf 125906229436549) (lf 1728595) (lf 3350935) (lf 125906229436549))) (node (node (lf 1105927) (lf 12953460911) (lf 6376103969) (lf 2064508)) (node (lf 46732801122309) (lf 106115557187765) (lf 138554371768524) (lf 46732801122309)) (node (lf 972865490711134344) (lf 56630687948871) (lf 1139548160517701820) (lf 972865490711134344)) (node (lf 11208532105) (lf 50583239802900) (lf 3342687) (lf 11208532105))) (node (node (lf 1140924423) (lf 12148170899) (lf 130307497435301) (lf 1140924423)) (node (lf 12147925125) (lf 1564735) (lf 1007699) (lf 12147925125)) (node (lf 855771900466610318) (lf 1794255) (lf 3326217) (lf 855771900466610318)) (node (lf 1532079) (lf 51682885550102) (lf 136349106503696) (lf 1532079))) (node (node (lf 11611021453) (lf 103366241058964) (lf 9076870068535266394278) (lf 11611021453)) (node (lf 10268893331) (lf 35738221944865) (lf 1126035161941164210) (lf 10268893331)) (node (lf 12953329809) (lf 6375989319) (lf 3326245) (lf 12953329809)) (node (lf 15906349229) (lf 136354006204568) (lf 116560447045686) (lf 15906349229)))) (node (node (node (lf 2483200005) (lf 12819226767) (lf 16980353243) (lf 125358687682646)) (node (lf 3025491222364862709779) (lf 12550824091) (lf 136355080093924) (lf 3025491222364862709779)) (node (lf 18143619751945) (lf 11953940565911115702276) (lf 2072701) (lf 18143619751945)) (node (lf 56628540137479) (lf 6107619411) (lf 3227975) (lf 56628540137479))) (node (node (lf 2617434119) (lf 11879686289) (lf 753696) (lf 2617434119)) (node (lf 10268876947) (lf 139100906021045) (lf 7449927759) (lf 10268876947)) (node (lf 1532059) (lf 118211393151111) (lf 17249042624) (lf 1532059)) (node (lf 15637733513) (lf 121510599237781) (lf 3211631) (lf 15637733513))) (node (node (lf 1677860873) (lf 837769598330101906) (lf 1062975421309026468) (lf 1677860873)) (node (lf 7822230218758660702340) (lf 1432179320012849198) (lf 679987) (lf 7822230218758660702340)) (node (lf 999903581619536014) (lf 7315497029) (lf 3293461) (lf 999903581619536014)) (node (lf 4094042157) (lf 8191327264458147414166) (lf 105563317338136) (lf 4094042157))) (node (node (lf 9731956871) (lf 30239925518358) (lf 9076870067985174806694) (lf 9731956871)) (node (lf 12282175639) (lf 141300197744829) (lf 16577781975) (lf 12282175639)) (node (lf 1351717) (lf 14966989007) (lf 3326247) (lf 1351717)) (node (lf 3288719399) (lf 6376087635) (lf 136351656640566) (lf 3288719399)))) (node (node (node (lf 11074084997) (lf 1450033) (lf 1135028616763703500) (lf 1753174)) (node (lf 7748434236364146507923) (lf 35738222026805) (lf 8389501005) (lf 7748434236364146507923)) (node (lf 17593863929864) (lf 116561924366468) (lf 68727664771132) (lf 17593863929864)) (node (lf 11745419399) (lf 14430150867) (lf 3260747) (lf 11745419399))) (node (node (lf 11208302727) (lf 1466419) (lf 15504023779) (lf 11208302727)) (node (lf 14295408787) (lf 139101174472885) (lf 131407143362735) (lf 14295408787)) (node (lf 990895282853200020) (lf 4765294601) (lf 3195139) (lf 990895282853200020)) (node (lf 127555161342116) (lf 972894631594852500) (lf 3187075) (lf 127555161342116))) (node (node (lf 10268778631) (lf 32988906012692) (lf 56631493189671) (lf 10268778631)) (node (lf 30238247673863) (lf 12953575607) (lf 2023635) (lf 30238247673863)) (node (lf 4362346521) (lf 15906513101) (lf 3195163) (lf 4362346521)) (node (lf 7315365933) (lf 9076798001593970114710) (lf 126454038577176) (lf 7315365933))) (node (node (lf 11745222791) (lf 1107989974220161190) (lf 7047274597) (lf 11745222791)) (node (lf 118209782161559) (lf 869299194305052832) (lf 141303956185305) (lf 118209782161559)) (node (lf 12148121765) (lf 16040714439) (lf 3260715) (lf 12148121765)) (node (lf 3154436111) (lf 9224371956933029675162) (lf 117660629778496) (lf 3154436111))))) (node (node (node (node (lf 1204357) (lf 11879702695) (lf 6241820749) (lf 1572928)) (node (lf 7674566190327676371080) (lf 1531963) (lf 860261) (lf 7674566190327676371080)) (node (lf 14429642887) (lf 1613893) (lf 2056315) (lf 14429642887)) (node (lf 15369281669) (lf 14027440332) (lf 3326269) (lf 15369281669))) (node (node (lf 13221666949) (lf 4362477613) (lf 14967070935) (lf 1884262)) (node (lf 29138736029701) (lf 68723839311917) (lf 139104127590605) (lf 29138736029701)) (node (lf 7969714099905612644488) (lf 6912925767) (lf 141304224522429) (lf 7969714099905612644488)) (node (lf 127005875364007) (lf 1744981) (lf 3277149) (lf 127005875364007))) (node (node (lf 13356032135) (lf 3691405331) (lf 486445941139210276) (lf 13356032135)) (node (lf 99516071190661) (lf 139100905971885) (lf 7382827056) (lf 99516071190661)) (node (lf 14966595727) (lf 181425459019852) (lf 3326211) (lf 14966595727)) (node (lf 483373) (lf 51682885648454) (lf 116557896908816) (lf 483373))) (node (node (lf 684626317392527492) (lf 103366241173652) (lf 128108608413863) (lf 684626317392527492)) (node (lf 10256632912558071889926) (lf 1581121) (lf 1859795) (lf 10256632912558071889926)) (node (lf 1581217) (lf 14832738445) (lf 3195173) (lf 1581217)) (node (lf 11611185293) (lf 136354006221012) (lf 105565196386356) (lf 11611185293)))) (node (node (node (lf 1409359877) (lf 12819226791) (lf 12839492372788973043788) (lf 136353669906516)) (node (lf 7674638256168252833928) (lf 4228341787) (lf 15638257893) (lf 7674638256168252833928)) (node (lf 18143619768341) (lf 5704818693) (lf 16980599003) (lf 18143619768341)) (node (lf 1026919682631049348) (lf 5839167571) (lf 3178821) (lf 1026919682631049348))) (node (node (lf 1543577607) (lf 11879702673) (lf 770140) (lf 1543577607)) (node (lf 10182836929063844724740) (lf 12953559227) (lf 130307430383788) (lf 10182836929063844724740)) (node (lf 972865490711117960) (lf 56630687883271) (lf 1153060608667254972) (lf 972865490711117960)) (node (lf 15637733541) (lf 46734747664404) (lf 3309923) (lf 15637733541))) (node (node (lf 1677795335) (lf 12550856883) (lf 1062977070778040516) (lf 1677795335)) (node (lf 14295408773) (lf 35738356244535) (lf 1007667) (lf 14295408773)) (node (lf 999887088542466190) (lf 14631420108) (lf 3178773) (lf 999887088542466190)) (node (lf 12483674284) (lf 135804653084887) (lf 1179664) (lf 12483674284))) (node (node (lf 13758505101) (lf 1499191) (lf 8781695141208057757862) (lf 13758505101)) (node (lf 100615582834835) (lf 35738289143840) (lf 16712130791) (lf 100615582834835)) (node (lf 10805780625) (lf 7449731143) (lf 3211559) (lf 10805780625)) (node (lf 15906218125) (lf 6376104027) (lf 117659958689846) (lf 15906218125)))) (node (node (node (lf 4630683653) (lf 16040583343) (lf 14832804045) (lf 126458199326806)) (node (lf 10134659219) (lf 16845856923) (lf 1941613) (lf 10134659219)) (node (lf 17593863946260) (lf 125908377247941) (lf 68726792364093) (lf 17593863946260)) (node (lf 1324087980348203014) (lf 5839151123) (lf 3162443) (lf 1324087980348203014))) (node (node (lf 4764917767) (lf 106114751766673) (lf 1859683) (lf 4764917767)) (node (lf 99516071190675) (lf 16980091067) (lf 7449927727) (lf 99516071190675)) (node (lf 1794203) (lf 127008023044231) (lf 17249009856) (lf 1794203)) (node (lf 15637815461) (lf 119311307415701) (lf 3285391) (lf 15637815461))) (node (node (lf 9739988966106397196292) (lf 1482805) (lf 1062977070777794724) (lf 9739988966106397196292)) (node (lf 1237015) (lf 106115691405495) (lf 67076786634802) (lf 1237015)) (node (lf 1318945) (lf 7315628109) (lf 3326229) (lf 1318945)) (node (lf 7315267629) (lf 9076798002144061571222) (lf 116558433779736) (lf 7315267629))) (node (node (lf 11745239183) (lf 34088551759894) (lf 1908841) (lf 11745239183)) (node (lf 14429659287) (lf 141300197744817) (lf 16577781943) (lf 14429659287)) (node (lf 29140078338053) (lf 16040730831) (lf 3162411) (lf 29140078338053)) (node (lf 4228259887) (lf 6376087579) (lf 138550679928886) (lf 4228259887)))) (node (node (node (lf 13221568645) (lf 35737416622097) (lf 1826911) (lf 126459138850916)) (node (lf 1220629) (lf 68723839311931) (lf 8389500973) (lf 1220629)) (node (lf 119307280507017) (lf 125358017388676) (lf 68726725247036) (lf 119307280507017)) (node (lf 15503581351) (lf 14698586323) (lf 3293515) (lf 15503581351))) (node (node (lf 13355786375) (lf 3691421747) (lf 1876069) (lf 13355786375)) (node (lf 117110136283283) (lf 12953559213) (lf 16040706222) (lf 117110136283283)) (node (lf 990895282853200012) (lf 6979895364) (lf 3227907) (lf 990895282853200012)) (node (lf 1044931881714614408) (lf 990909030104334484) (lf 3219847) (lf 1044931881714614408))) (node (node (lf 84122371432581) (lf 29140413874196) (lf 495453140528414790) (lf 84122371432581)) (node (lf 47830433718279) (lf 12953575599) (lf 2023603) (lf 47830433718279)) (node (lf 4362346513) (lf 14027432077) (lf 3326235) (lf 4362346513)) (node (lf 11879686309) (lf 136903762043093) (lf 136349643374616) (lf 11879686309))) (node (node (lf 13892968591) (lf 1107989974220161174) (lf 8121032807) (lf 13892968591)) (node (lf 12282159251) (lf 1153027620231151776) (lf 1153058410315186392) (lf 12282159251)) (node (lf 11611185285) (lf 13893165199) (lf 3309867) (lf 11611185285)) (node (lf 7449468967) (lf 1810525) (lf 125357211287616) (lf 7449468967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ca317c327078d 0x1064296447f88fe 0x9ec26f82828c63 0xa0e055811684f7) (w 0x3340c482c504d9 0x18ce124827e8313 0x18d6066818304d9 0x4e231bc38f0791)) (q (w 0x111a31cc1e503ce 0x18ee24c830d090e 0x18f611f80ab04b9 0x18fe23184d304e9) (w 0x14ec320c56502f5 0xbf2321c0030a72 0x86404041b18362 0x137c274846c8103))) (q (q (w 0x191e07081168c8b 0x9ca324c0550235 0x13541e4464b899e 0x193e11f82728c9b) (w 0x2a328c38f0759 0xf6a329c0ed01e6 0x14a21eac3d509ba 0xb7c0e743db89b2)) (q (w 0x5ac09642d985b2 0x195e21c845e8cab 0x196631685310c0d 0x18aa32dc5bf0b31) (w 0xb742fc465d8cb2 0x19861c783ae8cbf 0x1572331c1a50091 0x58c096455d8b7e)))) (q (q (q (w 0x39e2ac80e68ccb 0x4922acc4df04cd 0x8cc0e7466782c6 0x19ae11f825e8cd3) (w 0x7f610081fd04e1 0x14b2100c163029d 0x125c296466d86d2 0x13c430e466f87fe)) (q (w 0x17a406586128ce3 0x15fc2d5859e8ce7 0xa0233ac1c9068e 0x13cc28146778342) (w 0x19ee12682668cf3 0x2fc005467d817e 0x1a060be826c8cff 0x1602341c2cd04fd))) (q (q (w 0xeea2c0c1c90a92 0x68413d4685873a 0xb24295468785ba 0x1a2e28881ce8d13) (w 0x99a346c4190775 0x4cc04e468f8492 0x2f4349c2510d23 0x68c27b84728d2b)) (q (w 0x1a6616482668d2f 0x97a34dc19b04f5 0x13ac140469d847a 0x13541d7469f89ba) (w 0x15fe2bf81c88d43 0x1a62351c1a50385 0x34c33f46998492 0x1a9624c851e8cff))))) (q (q (q (q (w 0x12c2353c0c1025d 0xfec21546a986c6 0x5360aa814d06f6 0x14fa1fdc4d504b9) (w 0x7a4258442b8b76 0x712355c44f08a6 0x1ab625881e303d2 0xad615a82c7039d)) (q (w 0xd1c001842b0b35 0x10ae152851a858f 0x96a357c19104e9 0x16ec2cd46b1847e) (w 0x1ad626584428d67 0xeaa35bc24904d1 0xfa428246b9861a 0x1af603081c48d77))) (q (q (w 0xff609b841507f9 0x94e129851109d9 0x9c235fc4d304e1 0xb2c0e746c1847e) (w 0x940f842b7856e 0x53c14982e48d87 0x15242a3429382aa 0x114c0f186a885cb)) (q (w 0x6142a3c451038a 0xeac26884408a93 0x1b1e186833e8d8b 0x99c17081e5039d) (w 0x1b26124863304d2 0x2c33dc0bb0cf5 0x2ec34c46cb8c6a 0x1b3e12781ce8d9b)))) (q (q (q (w 0x1472368c4ef0a01 0xc342ff46d3854a 0x1b5e0ae84348dab 0xbca36cc2a505e5) (w 0xafc16c46db843a 0x1b760b383050606 0xa36fc30d0761 0xeb229fc5410a7e)) (q (w 0x10d22a0c25f09aa 0x4d40a846e182b6 0x1b9606b81168dc7 0x1b9e0d386cf04fd) (w 0x992374c2e70a69 0x93400546eb8492 0x73a376c2670c6a 0x4d409f46ef833e))) (q (q (w 0x1bce055866a8de3 0xec237ac23905f9 0xd8c18e46d58daa 0x1144229801f0def) (w 0x152628a81850a92 0x1be60ba830708a5 0xa9405584cf04b9 0xc1c1d846d38da6)) (q (w 0x5d42a046fb88a6 0x15242f480ab0df6 0xe9c2f1846908ce 0x1b7c31145418812) (w 0x10242f180ab0a93 0x15ec0e446fb8a82 0x1bf620484348af7 0x10242a446ff82ba)))))) (q (q (q (q (q (w 0x166e2cd83468e03 0x1c02381c2ad039d 0x121c36345418a82 0xb1415981ce8d8f) (w 0x11c0cf86ed0567 0x1c06266851c8ddb 0x27c37647058756 0x150637d85410bd2)) (q (w 0x1bb631183210d8d 0x94a37dc01f0d59 0x60400581cf074a 0xa540a04253830e) (w 0xe8c013802309da 0x129c0e7834f063a 0x149429185210952 0x67c129845108a6))) (q (q (w 0x11a4233804709de 0xe9c376862d0666 0x50a129c4670da2 0xbc2234c43507fe) (w 0x79413345238452 0x1c1e29885008ddb 0x7c204dc09b04a9 0x574219425580da)) (q (w 0x94e2a082528e13 0x114214cc1350531 0x14e400145418952 0xb7417e45398a76) (w 0x1c2e07083ca8a77 0x1c3620480ab0ca1 0xe9c23384ef0d75 0x5b417e425384a6)))) (q (q (q (w 0x1c4604f81168e1f 0x184a389c23f04e9 0xffc1dd425384a6 0x10441a74715813e) (w 0x1c5e1de83bb06c2 0x1c661e584d504e9 0x1c6238dc31b08a5 0xacc365471981c2)) (q (w 0x472365c047033e 0x59c17e471d814e 0x1c861ef85048e3f 0x9d416680d70299) (w 0x4cc09e472384e2 0x1c9e16682ee8e4b 0x22a394c22905e5 0x133c28e408b80da))) (q (q (w 0x1c8419c472b84ba 0x1cb623384ef008e 0x1cb419987190c39 0x17e412981910642) (w 0xc6c1e042538bc6 0x1cbe0b285ce8e5b 0x1a42398c09f077d 0xe8434a4733817a)) (q (w 0x94e0d182528d2b 0xe1a39ac3e50a09 0x1cde042808d00de 0x1412365c6cb0bd1) (w 0x119c277873987c6 0x17c043446784a6 0x17e411f872280bf 0x1b2c129819102c6))))) (q (q (q (q (w 0x11c19c837f0346 0x58c094408788ce 0x119e04f83ac84a7 0xa5e14b829509d9) (w 0x1b2e24f82a90a35 0x10941a3865b0b51 0x17e034805e8b53 0x10d20a7c133029d)) (q (w 0xae4381465b82be 0x1c0e35c86228573 0x73a391c1570869 0x1c2a39dc2af057e) (w 0xe3c1e5473d871e 0x1d061ce83bc8e7f 0x2323a1c4d108bd 0x10f4238474580ee))) (q (q (w 0x11523a3c4ef091a 0x10e42304749860e 0x11402382808e97 0x1d361be84be808f) (w 0x1cea3a7c4d108c5 0x1d46181830505b6 0x11d23a9c4990a35 0x6c09447558642)) (q (w 0x12342824757825a 0x30c136475989de 0xc1411b82d88eb7 0x1d3c1e5475d85fe) (w 0x1d7e19383cc8e9f 0x4f23b0c3070889 0xc9c1e54763826a 0x1d9e01f84708ecb)))) (q (q (q (w 0x9923b4c0cb0779 0xc1c1a2476b89d2 0x1dbe27482688edb 0xa3b8c39d0ed1) (w 0x1dc0aa42e585ca 0x6360c682688ee7 0x924319820f0501 0x1bb637682688eeb)) (q (w 0xb8c13d821102a9 0xc9c21c84628eef 0x1b263ba86c88ef3 0x9f239fc3270e7d) (w 0xac40e740438086 0xb7413d477b8582 0xd1c35985908efb 0x1dfe18686208d67))) (q (q (w 0x18ca040c3830101 0xa5404d463389e6 0xa5627985008137 0x1dc2390c4f10e41) (w 0x414343477187c2 0x17e0b7805e8d0f 0x1b9a3bcc47d0ef1 0x5b43ae46e789ee)) (q (w 0x15162a280028ebb 0xa29ec53d0005 0x15dc0e440038a86 0x15de2bc81c88a87) (w 0xd1a0e4c57d0391 0x16641a345798b2e 0x165e2ce83468afb 0xd1a2ccc59f068d))))))) (q (q (q (q (q (q (w 0x168c1cd43478b42 0x10ee2d7843a8737 0x150a286c5c10a19 0x16f42bc45438b7a) (w 0x159e2df85668af3 0x15da29ec5bf0a79 0x16fc2be45778b7e 0x15462dd85508afb)) (q (w 0x15c22b4c5bb0ad1 0x16ec2c845718b76 0x16562dd85948b23 0x722001c5b70005) (w 0x16dc2cb41c98b6e 0x15562d585548b2f 0x16622a2c5ab0a89 0x16342b645998b56))) (q (q (w 0x157e2c6855e8adb 0x15322bac58d0ae9 0x16342ab454d8b1a 0x161e2c685868aaf) (w 0x9ea2b1c58d0ac5 0x125c22a458d8dce 0xffc273859d8a3e 0x11c22cfc3c1077a)) (q (w 0x14aa2d0c1a309ee 0x9722d1c4af03da 0x93413445ab847e 0x126426445af830a) (w 0x188a2ddc2290b6f 0x121431145bd861a 0x1a7c0d0800a8b7f 0x168e2d185288b83)))) (q (q (q (w 0x1322373c3b906c6 0xb6c18147818916 0x1e1618383be8f07 0x14623c3c02504c9) (w 0xb1a3c4c4430996 0x11123c5c3930722 0x27c268826d02ea 0x9723c6c3b10756)) (q (w 0x78c34546a18d42 0x140a345c52f0a56 0x73a3c7c4f107be 0x14fa11bc2370462) (w 0x126c261479181b2 0x109c1d183fc8f27 0x40404e43fd8a1e 0x2ec099824d074a))) (q (q (w 0x156e001855a813b 0x16c425240eb81d6 0x91c13945b18b32 0xeaa3cbc0d90f2b) (w 0x135413947998802 0x154e00185528f37 0xc7a3cec1650b89 0x125c261479f8052)) (q (w 0x1d403680848f43 0x1e9622186228f47 0x2a3c8c0dd0f21 0x126422047a78216) (w 0xb4c0e4858a8f53 0xc7a3d6c2890f57 0x1ebe1df83650046 0x135a3d8c0d10286))))) (q (q (q (q (w 0x142c28e4245848a 0x404083800a8f67 0x7dc0fa82768f6b 0x1ee60ea851e8f6f) (w 0x2ca3ddc29f0f65 0xdc23140b38aa6 0x7e40fa874a8aa7 0x1ef621c84428e97)) (q (w 0x1efe1b6837108bd 0x11022a9c0350aa5 0x28c20747c18872 0x166c2cb853f0b4e) (w 0x9ac272852a8f87 0x1f1e1ab84408f8b 0x154a2d2c5a5081d 0xe741df45538872))) (q (q (w 0x1f2e24b85288f93 0x1f3625181d50a35 0x2a3e7c0910165 0x1ad43e647d18052) (w 0xd541a347d38946 0x1ee60eb87b88fab 0x1f5e1ce80d1077d 0x1f66190841f07a9)) (q (w 0xb523edc1650ee5 0xe441d542d58b16 0x106c20a834e8b17 0x1f7e288852c8fbb) (w 0x1a3a3f0c3110681 0xd8418f468f81a2 0x2fc3f1c3bb077a 0xe443cc4007800e)))) (q (q (q (w 0xe741ef83ba8f33 0x1f9e1b983868fcb 0xf723f4c4070869 0x11c23f5c0d70642) (w 0x1c123f6c3dd09ce 0x1b123f7c78d0536 0x9b2362c4090932 0xa9c17947f18576)) (q (w 0x1fd620f84328fe7 0x2a3c3c78704cd 0x100c2d447f7874a 0x34415982668ff3) (w 0x1ff603a80848ff7 0x10ca3ffc0550689 0x46a400c33f06da 0x1d2c1784803809e))) (q (q (w 0xc2c2508440900b 0x20261b1831e900f 0xcfa405c7bf0865 0x12c0df480d864a) (w 0xb440c98270837f 0x1e440ca8274901f 0x20462bf857b0a8a 0x1fba409c321067d)) (q (w 0x21c23647ef861a 0xf8c281481588d6 0x56c219481789e2 0x206e06b827a9033) (w 0xcea40ec0c304cd 0xf43b3481f807e 0x208615286a48ecf 0x140a411c4970881)))))) (q (q (q (q (q (w 0xdec19d48258a62 0xe94413c3d907ae 0x3cc096482989e2 0x117a02cc05902d2) (w 0x14b2415c4b5064a 0x12243f7482d8952 0x123421e844e8fdf 0x20be1ce83d8889f)) (q (w 0x92427980430c65 0x18ce10e85b68087 0xabe15782370db9 0x13bc246843d1029) (w 0x5cc11b83049063 0x20d619383429067 0x1112157c2af0eb9 0x8dc17e475d861a))) (q (q (w 0x84042483782da 0xc341d74839803a 0x20f6066818c9077 0x20fe20184210861) (w 0xeb2420c40b0869 0xeea421c3ef07ea 0x1a9a422c3b9004e 0x9343e8484780c6)) (q (w 0x45a424c26d04ce 0x21241df484b82ba 0x2136161852a9093 0x912427c18504d9) (w 0xb0c2974245851a 0x214e22683be90a3 0x4ba42ac56902f5 0x15408e485782c6)))) (q (q (q (w 0x216e0b582fe90b3 0x21761eb837b07b1 0x217e27883df07ad 0x21860b480650249) (w 0xd861dd83610779 0xf5a431c2a505dd 0xf52432c3d3008a 0x219219ac107066a)) (q (w 0x219e278839d07be 0x70a434c10707b9 0x314346486b80ba 0xbf2436c39d07c2) (w 0x138c295486f85b2 0x21ce079812490e3 0xeea43ac2bb109d 0x7bc25848778742))) (q (q (w 0x21ee21e845290f3 0x12c243ec4e30a51 0xe8c432487f83da 0x220624885048747) (w 0x115a441c2a504b5 0x153402b488582ea 0x221e19d83d28a9b 0x9d2444c4090755)) (q (w 0xf84342488b81ae 0x94414046858196 0x223e0d181c0911b 0x1322448c4f30a09) (w 0x57c1794893892e 0x11041ff87ca912b 0x225e0d182808f97 0x9a244cc0cb04d1))))) (q (q (q (q (w 0x4b244dc185016e 0x3d4092489d82ae 0x22860c286b6913f 0x114a451c0d70ef9) (w 0xcdc3fb48a5876e 0x1fde27a83d507ae 0x198e19b80750cc5 0x229e05a80c10015)) (q (w 0x992454c20d097d 0x19a2455c1850496 0x13dc13e4669845a 0xd5c1f78346915b) (w 0x22c60708648915f 0x117c23181ff032d 0x22d621e85a09167 0x146445bc353067d))) (q (q (w 0x120441548b9893a 0x73c15b87de9057 0x29405682e48fbf 0x22f620487049177) (w 0x7b445fc291039d 0x9ea460c52b0a52 0x6c0dd48c381ea 0xf9c09448c5804a)) (q (w 0x22d624788b4918f 0x147a42ac8550af5 0x2326154825b03b6 0x39413a80390795) (w 0x636063818c9197 0x19da466c3e50ed1 0x12643c446778216 0x66c171827a919f)))) (q (q (q (w 0x234e275826891a3 0x110a331c05b0cc5 0x137c44c48d58932 0x102432848998e6a) (w 0x23660b5886e91af 0xce2156c2ad1155 0x49246dc46d06fa 0xbfa46ec0f900ba)) (q (w 0x93c13e48df8a66 0xda40f784ae91c3 0x239605583ac91c7 0xefa473c3e91121) (w 0x8bc3a248e989c6 0x23ae12782988e8b 0x1caa476c15d05e5 0x3dc12948ef8812))) (q (q (w 0x23c6031812e84a7 0xd12479c365063d 0x144c27648f58096 0xa5c04d8513826e) (w 0x21e61b4887891ef 0x154a42fc39d10bd 0x13bc40a455388f6 0x19de27c8676902b)) (q (w 0x16ea083c1070cc5 0x11ec3de45bb890e 0x2600488288cc7 0x1fca3dec1d30fa5) (w 0xd241c447d3844e 0x136c23943898716 0x93444d438b88de 0x1e1d0800688df)))))))) (q (q (q (q (q (q (q (w 0x11ce2008407068d 0x14bc3e284e310a5 0x34416484190a56 0xefc01488088fe7) (w 0x1a243e2852f09c6 0x20a620c80d10592 0x14bc429c8e30285 0x238e1c786b89137)) (q (w 0x11ca47cc0e10c6d 0x23ee35c83af1176 0xc9c1cb80db0795 0x64c144881091fb) (w 0x9c247fc27504e6 0x1182480c2890516 0x1afe0fc81f70d7e 0x112e014844b063d))) (q (q (w 0x10e422fc32708bd 0xcfc1c687849207 0x38408c4785878e 0x241e0188196920b) (w 0x242602e81a10381 0x242e07d80f10015 0x1102486c3ff0869 0x9d224dc30b0936)) (q (w 0x12ea487c0e3048e 0x153c057491183fe 0x8b446c49138a72 0x32c15d826d02fa) (w 0x5f4133824b039e 0x245606582bb04da 0x1ad624c86b50ea5 0x244a3a9c0170689)))) (q (q (q (w 0x244e07080e301ca 0x7d60fa81ff098d 0x130c26381d70b61 0xe6e1fa839a8b63) (w 0x4f410a81eb117d 0x7ae0a882010276 0x9cc138803501d1 0x2fc2d7800681d3)) (q (w 0x85627383be8403 0xfd602e81a10385 0x139e2a285730331 0xa022cbc5970b4d) (w 0x66c14045a78c8a 0x14b43ef84d909ca 0x22fe14a85f88b5f 0x65e2bd8571032d))) (q (q (w 0x1d7248bc4931121 0x13bc313475d8872 0x246e191833e9233 0x125c24c84550bb5) (w 0x740de491d89d2 0x1394294491f8386 0x7bc0f681429243 0x1fdc19d83d49247)) (q (w 0x97400a8642924b 0x14f4073492784b6 0x24a60bc825a81cf 0x13d40d2833708e1) (w 0x108c210859a9257 0x9fc0cd86ce925b 0xb1a497c4f304f6 0x13dc44b49318612))))) (q (q (q (q (w 0x8fc0708272912f 0x1fbe20487ee9267 0x11d2434c33710d1 0x3f414049358672) (w 0x219c1ce8886926f 0x127c33a488789e2 0x24ee193833e9273 0x1c2a49ec17508a1)) (q (w 0x49249fc27509aa 0x38c1e449418182 0x3843cd870a9287 0x1d863b083be8e17) (w 0x1c2a3cdc2d10ce9 0x3dc0924945864e 0x252607e827a928f 0x9ea4a5c15d05e1))) (q (q (w 0x1024369494d8212 0xcbc072874e8da7 0x142420285188e9f 0x42434f83dc929f) (w 0x254e26f826492a3 0x16e240dc2cd1035 0x12dc33a45b98b02 0x255e1f1889092ab)) (q (w 0x1ce24acc30d0cc1 0x1024352473989e2 0x22cc2a2857292b7 0x253616e894c8ae7) (w 0x4a2362c30d0d89 0x10419d495d818a 0x257e05088108083 0x10ba4b0c7910af5)))) (q (q (q (w 0x36408b49638806 0x28415488fe92cb 0x259e05082c691ff 0x1f3a4b4c24104b5) (w 0xc3435047cf802e 0x10142c546a18156 0x25ae12180ea8b17 0xe8412880ff0e65)) (q (w 0xd141a984348e67 0xc2c3e3843492db 0x36c06f82e48f8f 0x142c150851a92df) (w 0x131c0eb84c292e3 0x218e0ae886292e7 0x24fa4bac3ff0dad 0x24fe07080330062))) (q (q (w 0x15ba147c28f0261 0xdb419f49778aee 0x25ee4bb819892f3 0x1cb24bec1750c75) (w 0x74c12d472d819e 0x15ec2a880b092ff 0x250603189409303 0x14fa4c1c203098d)) (q (w 0xb3c2bd498581ca 0x26261f3812c930f 0x11823a7c1950e9d 0x1322230c1fb0406) (w 0x3a24c5c1db03a6 0x77426440e98ab6 0x25760b8895c8ab7 0x14fa291c15f0a45)))))) (q (q (q (q (q (w 0x5d4335498d815a 0x26461b884c6931f 0x11ca4c9c3f309ad 0x10b4211811712de) (w 0x146a4cac38f075a 0x143426b49978a16 0x26660ae811c8a1b 0x265421680130239)) (q (w 0x26561c783af075a 0x266e14084f70c4d 0x161615581c90b09 0xb1a4cbc29f132d) (w 0x135a4cec30f0646 0xb6c0e7428d851a 0x267e13f82db85ae 0xd1a1b7c36f0985))) (q (q (w 0x12a422a49a18612 0xc9c2cc843a88ab 0x1664286443b8646 0x166a4d1c3230876) (w 0x25a2202c40d080a 0xd5428f440d8542 0x268c146825c92d3 0xe3c21d899d0486)) (q (w 0x101c23988bb075e 0xa36191838f0802 0x267221dc02f0685 0x13224cec3090652) (w 0x2524d2c34706aa 0x38c1e5409581c6 0x1e560718794934f 0x130c26481f90975)))) (q (q (q (w 0x178c44f85f883f3 0x39e04880e6913f 0x155c3b28091015d 0x15fa2abc017068e) (w 0x59c3ce49a985a2 0x17a447285e28f3b 0x26b604f86509357 0x22ec465c23f1195)) (q (w 0x4544ce8342935f 0x247428f49b18146 0x213c0c2829b04d2 0x108421a89b10bb6) (w 0xe3c4448307013e 0x222443a86209113 0x238c1c783ad013e 0xd0a43ac38f1356))) (q (q (w 0x26740b0804d809a 0x2944d285631176 0x88e11181608ac7 0xae433482df0605) (w 0x1b72156c2ad109e 0xab42f48563043a 0x1084299843502d6 0x27c08684fb0846)) (q (w 0x238c43a83ab0c46 0xa6c2ce4563871e 0x16760c2884f0ede 0x26822b1c5630ca1) (w 0x15ea43ac8cb1176 0x181a111c5610446 0x19a417e45638ac6 0x59c48ec2d91113))))) (q (q (q (q (w 0x9b4133817d0496 0x26ac15e8651013e 0xc0a4d2c563071e 0x60c00549b18cd2) (w 0x231c136824d01e6 0xaf44d689b384ce 0x5ac27d83c3074e 0x227c0d888c2935b)) (q (w 0x5ac08685f90cbe 0x27c16183ab10ea 0x17a42108423071e 0x19a20d8c651135a) (w 0xb5e18282ff05ae 0xac43bd86690f05 0x6c44d2478385ae 0x174a0d8c6070ac6))) (q (q (w 0x26ba2b1c5e50156 0x155c0cc45e5871e 0x43ca890f05a2 0x24b42a88571015e) (w 0x155e00b84210846 0xf2a43ac2a50a3d 0x25bc08d82e50066 0x227e1c7815d0146)) (q (w 0x188a4b7c4cf04b5 0x95c2ab83130b3a 0xe3c1d58307013e 0x1f5443a43138c5a) (w 0x17e418985e90bca 0xe3c1d586510c5a 0x6c421184210dae 0x16760b188c68627)))) (q (q (q (w 0xe9c2f187d581ea 0x194404f84fb0786 0xc4e18981b10dae 0x66243dc48f10f5) (w 0x9cc13a82d108ba 0xa8c2bf445d878a 0x25bc28e49a5853a 0x9cc17584c8935b)) (q (w 0x9ac2ab823d06aa 0x95c21a89130592 0x238c2ed81850626 0xeac1d68017013e) (w 0x155e0d8838f0ba6 0x155e2ab86d70361 0x155c1d6809f0d31 0x14322abc313071e))) (q (q (w 0x1e541e5845d059e 0x2bc48980010126 0x39419483ca815f 0x17c4164884e88bb) (w 0xb3c18489a28a1b 0xf2c28a80930f2a 0xeac00b82571226 0xf2c4ce838f0ca2)) (q (w 0xeac00b82571226 0x238c2868651071e 0x6c42108651013e 0x10e422240938626) (w 0x66c17188c28a1b 0x194404f8267056a 0xc4c2ab80930492 0x17442f289a08127))))))) (q (q (q (q (q (q (w 0xeac21184210dae 0x24c1c783ad0ac6 0x1bc25745578362 0x158e0a1852d00da) (w 0x15442b885e5015d 0xe3c4968599068e 0x145418484210846 0x4341d580170626)) (q (w 0x6c41d685570bf2 0x27c3ea40af871e 0x24c05789ab075a 0x13ec1c783c3074e) (w 0x46c49f87c28127 0x2a444f40af8152 0xc4e14f82ee8363 0x24a2abc18510f5))) (q (q (w 0x2bc4ca45d38812 0x3841f7842d080e 0x212057c73d06da 0x50c0a482b7045e) (w 0x2120a4c0690276 0x6c44ca45f180ee 0x1e5414780948363 0x97c1d780190a7e)) (q (w 0xe3c465823f0bca 0x4d40e7428f8abe 0x50c09e806d0abf 0x61437545e5856e) (w 0xb8c17081ce8d33 0x1cf645a86268dd7 0x1e1c34386cd0015 0x18b42f48249057a)))) (q (q (q (w 0x2652366c5f90c0e 0x178c2e986cd0156 0x108c0d884728d9b 0x6c604985e30d9a) (w 0x2622366c1351111 0x30405a800b00ba 0xe9c07a87d502c6 0x6c42fc84fb0786)) (q (w 0x13940c285628363 0x1e1e164826704da 0x174c04980af0bc5 0x30c4d940af8362) (w 0x58c14785e90592 0x108c2038473125a 0xfbc27d83c3074e 0x6c42e9862d0126))) (q (q (w 0xda40394093815e 0x13940be85630a5a 0x2074427814304da 0x2be16480c30c6a) (w 0x6c61d7899d078d 0x231a147c30d0519 0x194404f843102ae 0x35c27d83c3074e)) (q (w 0xa3c47d43698c6e 0x10241c7828d0646 0xa3e0af8432851b 0x2a0f5c13303d5) (w 0x24a2218c0bb019a 0x94444b45638546 0xf1c19386268ba7 0x92431b80d7112e))))) (q (q (q (q (w 0x1f5647c85f9071e 0x2ac31b80db0361 0x1f544d585e90802 0x6c604985e3071e) (w 0x6ce0d981ab08a5 0x225a1b4c40906d1 0x24c1b447d58492 0x155c2de43698362)) (q (w 0xc9c31383ab060e 0x2226049838f078e 0x22241ff8163015d 0x2be1b4862d0362) (w 0xf1c01b828d085d 0x2bc2f48637071e 0x88417840378126 0x1d8c0e7409385a2))) (q (q (w 0x7ec0cc40af856e 0xa3648787950363 0x5f403984e50cd9 0x9b40a182670f0e) (w 0x1b3409e42f18c6a 0x19b609a891c86d3 0x8e403946cd827a 0x1b3409c82fd06ce)) (q (w 0x21ca1b3c66d05b2 0x3b40f5476380ba 0x1e1e24b844683d7 0xc14439c23305b1) (w 0xc3c498485b90b6 0x28c05482e49113 0x2a60e982f28147 0xd0244fc889075d)))) (q (q (q (w 0x23ee19483cb005e 0x73a487c1db04b5 0x1672371c6eb0dc6 0x14fc202459d813e) (w 0xebc1d580a5015a 0x24760ec817a9227 0x1d44494c22d0e75 0x3fc00542d785ae)) (q (w 0x11c24c4c1051263 0x1d4a46dc49111b6 0x85c3a64753801e 0x268615d8606932b) (w 0x2a4d1c0370c55 0xb6c34d49ab820a 0x23760b188dc935f 0x124432289950b41))) (q (q (w 0x13cc14084e904f6 0x26ce20483ac932b 0x1502368c4910da1 0x1a041b349b58302) (w 0x2562340c2bb0c6a 0x16c3d149b7813e 0x1d6e164875a8f47 0x1d6a4dcc4a9039d)) (q (w 0x15040e749bb830a 0x81c15a88ab0ed6 0x256a2a0c1c1038a 0x25f4061826d0536) (w 0x25f602e800a9157 0x92c40e49bd80c6 0x18b24dfc2b3039e 0x1aa422848ab9156)))))) (q (q (q (q (q (w 0x7124e0c49308a6 0x270431149c389fa 0x30c136876f058a 0xb140c28622858b) (w 0x1142162c8ab1346 0xacc13648ab8dee 0x17446d42b38186 0x21aa4e0c19f0382)) (q (w 0x13a423688db041a 0xb244df881d033e 0x21ae14785ca903b 0x1d6c0ba875d0c4d) (w 0x5f440e475d858a 0x1d6c3ae83c30922 0x15623aec9a3058a 0x26dc3ae82c50592))) (q (q (w 0x149422845598c46 0x1502292c26d0ede 0x11bc4de8541830a 0xb144d185590926) (w 0x67c11781bc858b 0x1d7620488e28ab3 0x24ea40ec4ef1101 0xfa440e8627061a)) (q (w 0xb144d183c3074e 0x7b435448818c46 0x114401386f68d53 0x137c134802788a6) (w 0x61435d86f789b6 0xf0c1d388810926 0x73a162c2c51346 0x99c136824b02fa)))) (q (q (q (w 0x1e8e11a87a29103 0x238e211832d0799 0xeaa49cc49d1271 0x12fc23549b7871e) (w 0x236c19c89bf833e 0xb142f449c589de 0x1f2e3e583aa938f 0x1aaa4e4c2c30bcd)) (q (w 0x1bdc28046ab863a 0x9a4e5c493030a 0xd0a4e6c84f0ed6 0x96422249cf80aa) (w 0x46212cc4d7075e 0x68c4ca49d1809e 0x1c164ce8704932b 0x10f446dc1a311b5))) (q (q (w 0x1bac497499d89e6 0x275615285aa93a7 0x2a4adc2a512b5 0xc9c3634047808e) (w 0x22ec48d847293af 0x1e6e167879a93b3 0x6a24edc1631281 0x81e0e281c1040e)) (q (w 0x1a6c119873b05f9 0x52c09e49dd93a6 0x38c44f414b86d2 0x151e21e854686d3) (w 0x1412489c8891225 0xb744ee49df8926 0x5ac423865293bb 0x211e1e183a707ce))))) (q (q (q (q (w 0xdc37486030bbe 0x278e0fd87ac93c3 0x279e49989e584ea 0x10241c788e513c1) (w 0x278601b89c70c52 0xe9c0b58467118d 0x119e204838f0786 0x1ba44f086290c06)) (q (w 0x2392463c0370bbe 0xe3c31488e58812 0x231e01b89c7118e 0x81a4f0c6e90c0d) (w 0x244a2a3c1870a8e 0x244e1c784230842 0x1d5a4f4c0f50bc5 0x2c0f280631386))) (q (q (w 0x5ac119825105fa 0x178c34389d304fe 0x27a4279826f0cbe 0x151a4e1c8c713c2) (w 0x2c03187030926 0x10241c780f301da 0x151e46389c30bc6 0x18c040814f0015)) (q (w 0x27c09288610ec6 0x188c3138831075a 0x10241c786b90e7e 0x53e07289128103) (w 0x17e40b5808101c6 0x278421789c7083e 0x151c2f18409118e 0x1ba401b865d1386)))) (q (q (q (w 0x151e0b389dc8103 0xdc040870d0cb9 0x2382040c6e9138e 0x1c12374c66905ee) (w 0x2941e586370842 0xa941c780d70e56 0x1caa381c409138e 0xf0c1d387030b3a)) (q (w 0xdc2ef89c7054a 0xdc31486030812 0x1c0e0ac87288b3b 0x1672382c2e30509) (w 0x18a44e386030da6 0x211c233459d806e 0xdc314859d0bbe 0x18a44e3838f11ca))) (q (q (w 0x13cc46d4467806e 0xa52314c1050b3b 0x4dc09d47298926 0x4ee0bf86ea826f) (w 0x278a423c4930a01 0x15c449648c78552 0x238648f818e91b7 0x1cfa3aec75d0c45)) (q (w 0x18bc1d680a5029e 0x124c28088bf1232 0x2044e3838f0eba 0x206316840908ce) (w 0x14b42d784e11369 0x22244ec83aa829f 0x2942108423071e 0xeae4e3838f08ba))))))))) (q (q (q (q (q (q (q (q (w 0x5ea1b4c0e506d1 0x119e12e825f0546 0x73a2d7c5390aca 0x152a3aec235045e) (w 0xe3c44f45678ace 0x26a244fc0df01b6 0xb644d848bf859e 0x5ac42d82c10562)) (q (w 0xb06070884a8563 0xc7242dc1d90b09 0xb2c22b814f0836 0x124c0c084a913b6) (w 0x274c31389d70c46 0xe9c2f180f5132a 0x212c32c441b8bf2 0x271c20d80ab0a2a))) (q (q (w 0x108c44f89a30102 0x268c20d80ab0842 0xeac20dc9c70102 0xb942b8828c88af) (w 0x117449683470eca 0x10841d7830f0612 0x115c1c7841b0846 0x1084211845706d2)) (q (w 0x18dc1b4c38f0836 0x194c06081488837 0x2184435414980ca 0x115e4d1899506d2) (w 0x13f41fa81df1211 0x2d4005805d025a 0x274c0b189db08ae 0xa3c2e743f59346)))) (q (q (q (w 0x27c07a845790c2 0x20428a865906d2 0x12a40a7486b9346 0xb2c1ff86230926) (w 0xfd44e9865113ae 0x178c2fc886b01ea 0x268c04085150cb2 0x106c06b8456829f)) (q (w 0x268c32c85e306d2 0xfd604f80810a2a 0x1984187830d0b5d 0xfd431b80e501c6) (w 0x271c0a7823f0cb2 0xda44d180810a2a 0x21ea0a7c3690e12 0xdc32e4369860e))) (q (q (w 0x53e0a780810a2a 0x10e412c85070f95 0x189a12cc38f061a 0x1ca431143f58da2) (w 0x271c2fc83f504b2 0x106e0a780811346 0xfd64d1814f07e9 0x115e42386c70c45)) (q (w 0xfd41c783ab0c5d 0x1be412f43ab8836 0x9643118493075e 0xc9c22b84db0756) (w 0x2044d1814f047e 0xfd41c789c70836 0x53c15886068103 0x21cc17f42598bc6))))) (q (q (q (q (w 0x191a158c1670dba 0x2ac47c8651085a 0xfa433c85f88757 0x4341e183a70756) (w 0x9660a78259138e 0xa4a1d5c2090d15 0xa4e25e83810706 0x85c10c814d0e8d)) (q (w 0xa4e14984bf0426 0x12fc19c82130e8d 0xfd649e86f28427 0x1c1a20dc1330c71) (w 0x8ea22bc25908ee 0x27041bb838300be 0x3cc0c38213038a 0x58c149811f0ca6))) (q (q (w 0x20c421e83c304de 0x265407c859c8427 0x10f44da82130bd6 0xf0c40e84870bfe) (w 0x1802109c25908ee 0x175412c82130902 0x5140a0421388ae 0xe9c35d41458286)) (q (w 0x43412c84770786 0x120448c42138426 0x70a109c2590426 0x122c01b42598cd2) (w 0x12be257852c88af 0x141e379891d0c79 0x18aa2cec1851399 0x14aa109c4570426)))) (q (q (q (w 0x13dc2d345af882a 0x175647581ce8b4f 0x105628784150a59 0x16320f7c1ef0271) (w 0x15144d246378dd6 0x144628889b88c8f 0x14b425486eb0ba9 0xa4e14988308bab)) (q (w 0x14ba328c35d0b45 0x144615b852b0a22 0x14ba294c6510a51 0x194615b81cf0956) (w 0x2552330c1a70e09 0x13dc3304679896a 0x1f410c89348cc3 0x9240c6407d80fe))) (q (q (w 0x6361ef888680ff 0x254210cc4f50fd9 0x91c04a46bb89f2 0x1f6108807c812b) (w 0x19b2108c1930d7d 0xb24178466d82ce 0xa36000828c85e3 0xd9a35fc1670d99)) (q (w 0x59c0a5436782ce 0x5260b281488297 0x2022366c2c90cf5 0xefc2268849000a) (w 0x99c272852d09d6 0xb24068826d0832 0x1be63f98828800b 0x252382c47d1205)))))) (q (q (q (q (q (w 0x5943d14095872e 0x7ae05a81ea8e0f 0x1752340c1670d01 0xb0410945d5856e) (w 0x1e8e23b80808e8f 0xe9c2fc83e91122 0x1d1e3a3810d0786 0x26723e5c4870101)) (q (w 0x1204313899501f2 0x17e431185e30102 0x1fce4ac87ed8786 0x2c0c38369075d) (w 0x58c14980f301da 0x188c2f184810c4e 0xb9c1c783c30102 0x1d1c3f9826f0426))) (q (q (w 0x56442c436992b2 0x141409083e882b3 0x6144e586f70a4a 0x1f2c31141218a82) (w 0xe9c1e18121075f 0x136427282848243 0xda61b4862a8a4b 0x150637587730dc5)) (q (w 0x17a22dcc5b90975 0x1b8e1b485e30156 0x1d1e08687cb0fd9 0x61c02f823b0389) (w 0xe0c00584bd06ee 0x47c07689c5136a 0x1d8c21e8831103a 0x12040b186270526)))) (q (q (q (w 0x9bc1d780810926 0xda404f83c30e8e 0x48410982e70dc6 0x8842c0405f8f46) (w 0xad44404081844e 0x17e02f862a8243 0x84e26d84e904fd 0x189a02fc45700bd)) (q (w 0x225a11dc62308f6 0x3d4109429381ae 0xad6270852a8427 0xda60e3829d124d) (w 0x168a1c1c3a10d21 0xe8434643af8a1e 0x106442844bd817a 0xc04118868a89b7))) (q (q (w 0x1a4627d85368b47 0x1b8e03480cf0285 0x1e40aa83750119 0xbfc1d5830480f3) (w 0x183c24888e685ff 0xa52182c05f0786 0x139414943ab8922 0xeac42586028527)) (q (w 0x63a149c52b0526 0x1d1e0de891f03d2 0x9f43a381e30dd5 0x1384274843d0a5a) (w 0xf0c24889950c52 0xa4a0f1c1a309ee 0x72416a42938a6e 0x10640f182928393))))) (q (q (q (q (w 0x1c9c14241e3860a 0xa4e12e823d0dca 0xa44104c209039d 0x18a40f084e9115a) (w 0x68c2488995037a 0x68c27b829285ab 0x5d416a860302ba 0xf0c0f1829b04c2)) (q (w 0x1c720f1c5f90bd2 0x14c41d5429380a6 0x7c3e881ba85ab 0x19a446283eb077a) (w 0x3fc4c484eb049e 0x1a1c16e877d04fa 0x183c1e181a309ee 0x1b4216ac05f05aa))) (q (q (w 0xb542fa83058a62 0x17c30941e383c6 0x47410e81be85ab 0x35c42541bf85e6) (w 0x1d3410b85250dcb 0x14ac15a846d0b42 0xb540d184f70832 0x5d40ae81be856b)) (q (w 0x68c15a829b04c2 0x1c6a0dfc6070bd2 0x6fa15ac43d030e 0x223a0dfc1e30d22) (w 0x3fc00586eb02fe 0xc2c49642d5820a 0xf14029853f067e 0x45c08e80db01be)))) (q (q (q (w 0x1496305815d0866 0xee44228651063d 0x198417088c109c6 0x2482142c4f7050a) (w 0xa1427284eb0dce 0x1b9427d84190a6e 0xf0c1f585250346 0x11dc24784fb00be)) (q (w 0x6fe30381e3037e 0x5d4130829b0a75 0x12c3c186e90376 0x228c08b811902ae) (w 0x6fc2f481a309ee 0x157409841bf8bf2 0x972098c3c907ee 0x6fc2f141e38482))) (q (q (w 0x254098856e837f 0xa242738199072e 0x16ac0fd804f00a6 0x8fc4998275120a) (w 0x6fc22c85e901c2 0x4c605e8724812b 0x2a615180a904c1 0xdd410d855f02a5)) (q (w 0xf320a9c38706ee 0x66607282750072 0xd3a04ac0950bc5 0x57417741bf862e) (w 0xb862c78314850b 0x10d42da88af03f1 0x45429e82e50792 0xd1448d88fb0222))))))) (q (q (q (q (q (q (w 0x1a341e0838d060e 0x27c1e1848b07d6 0x18ac20c80a1014e 0x73a0fcc09508b2) (w 0x7e430943f78956 0x7c44741f980be 0x41400582150052 0x12444ca80ff0c52)) (q (w 0x27c0fc84190786 0xb340a94105812a 0x67c042893300de 0x1dc0e5822f0e8a) (w 0x1542e781650bca 0x574070811b0096 0x7e420c83050c0e 0x4142fc8095013e))) (q (q (w 0x17a404ac05f0c26 0xd7443e83be820b 0xe541e441f986b2 0x14e42a780b0842b) (w 0x149400a825a8a4b 0x14ee1cb89428a57 0x1792082c1050bc5 0xe5c1e4455d82ca)) (q (w 0x174a073c52501ce 0xb6c2c6455f81de 0x8fc29585aa8ba7 0x179624b87488a57) (w 0x194606284191135 0x19861c684d10ec1 0x173a348c4191099 0x24fc2a246e58472)))) (q (q (q (w 0xb3c2bf80a1014e 0x158c08b811b05a2 0x1b9e11f80e11266 0x23f44158395058d) (w 0x38408d42c78eca 0x194632885e2872b 0x149238dc2c91391 0x138c3d747258a76)) (q (w 0x5c442981430c62 0x1c9e1618419018a 0xbcc1778227117d 0x103e2cb840e8e8f) (w 0x165e20c88530c61 0x195e25a832d0cad 0x14923a4c3970795 0x1c9c30347538ea6))) (q (q (w 0xa6c29b86508ec3 0x19460ab84fb0b56 0x1944178c2f10bd1 0x17c3c283290ea6) (w 0xffc29d8157021a 0x3142198727085e 0x1dce34a800a8ca3 0x31446e80f51282)) (q (w 0x52443045eb8bd6 0x1e0e4a0800a8293 0x170c2e580f50abe 0xffc0ab87630292) (w 0x1e14193815f085e 0x17ac062842f07fe 0x10cc0ab87270ca2 0x170e3b187828abf))))) (q (q (q (q (w 0xa6c062814b0262 0x1d4c21785ab07fe 0x55c29d810d00be 0x181c11f81990866) (w 0x52c09887828b97 0x213c2f387630832 0x17c2e586730e36 0x172e2af843302ae)) (q (w 0x125c2f3c5370a5d 0xffc14d82ed0992 0x6643a9842f0b56 0x43427d805f047e) (w 0x10cc2e582e70a76 0x10bc1ff82f08b97 0x10cc0ab85cb0ce6 0x1cf42fc42f180be))) (q (q (w 0x1e142e5c321064e 0x157c21783ff018a 0x3140a442f185e2 0x38c4c241498832) (w 0xb44167897a8abf 0xf142f5c64f04ea 0x134421c833f11f6 0x158c20787c70616)) (q (w 0x10d411f84210846 0xbc402f85150c46 0x142f446518ec2 0xc52328c6510e4f) (w 0xc561a1833f0026 0xf14193891104e9 0x16442da85b1062a 0x1084211892d0afa)))) (q (q (q (w 0xb0c0a581248afb 0x10d402583ff018a 0x181c2be816b12da 0x52e21f805f0a2a) (w 0x193c2da82cf0aed 0x89c1e283270976 0x130c264833f0442 0x108c2be835706a6)) (q (w 0x145421f8435047e 0x194411f814b00be 0x26ec2f4414b85e2 0x189a0a5c6510296) (w 0x230c0c881a30ef2 0x181c2fc86230cbe 0x1f1c46d8906878b 0x1de421c84b70686))) (q (q (w 0x230225dc3270e0a 0x225c46181cb09ca 0x189c1ff81a30c6e 0x3d429b84bb086a) (w 0xf1417385f90c46 0x16c60a582f109f6 0x16d618a85911259 0x18de21a833f06a6)) (q (w 0x16c42e5843f00be 0x1d220a5c2f10296 0xc2c496853f0abe 0xc9c3a7833f0622) (w 0x19461cb89a68b63 0x1c16193874f0a4a 0x15c2a586510a79 0x15c2b384668ca3)))))) (q (q (q (q (q (w 0xcfc1a180130e0a 0x119e11f83270e9e 0xcfc1a180130ca1 0x11d22b3c3270e9e) (w 0x14a41bb84d909c2 0x14dc0fc83870fce 0x1942ae8745033e 0x57c2e78419018a)) (q (w 0x16c4313876105ce 0x52c0ab84fb0c46 0xd543c0452985e2 0x159c19f83430106) (w 0xb0c1b34355864e 0x123c4da82b5018a 0x15f41aa8627087a 0x43402f85150c0e))) (q (q (w 0x10fc11f82f10296 0xddc1c543558a52 0x14dc0fc83870fce 0x15742478745033e) (w 0x1064062862700ca 0xb9c0af84670b9e 0x17c294843f06aa 0x52c0ab810d09f6)) (q (w 0xc1c0d941f98e4e 0x1dec19f821305fa 0x181c2e5865f0efa 0x107c07a8777078a) (w 0x55c0fc82f10bf2 0x5242e741b38296 0x5260a581b302be 0x52e2618357081d)))) (q (q (q (w 0x6ce05380a105c9 0x17c19385b10c6d 0x52412b81050bba 0x52c21a41f98866) (w 0x7e400285d08297 0x116c22041f98292 0x52c4938353115e 0xb4c0e38289086a)) (q (w 0xb940fd85890b36 0x28413a853d0a7e 0x17a4313823f1266 0x10843038681020a) (w 0x24fc00784330846 0x38408b811b013e 0x52402f851503f2 0x71e0a485e28297))) (q (q (w 0x181c2f480d10d01 0x2141af815283f3 0x1c1c03a8191011a 0x2c13a82cd00b6) (w 0x8e4371823f1266 0x7e416184190262 0x3840ad86070b9e 0x2360a58157038e)) (q (w 0x20444d2897f05e5 0xda4168854509ce 0x1b9c49980a104ea 0x52e070815d047e) (w 0x52c2f485370df1 0x212c08d893f001e 0xb9c0e3815d01c2 0x18da046c4fb011a))))) (q (q (q (q (w 0x23421983270976 0x524082862700be 0x197c37a4149800a 0x181c161814b8b9e) (w 0x56c0ae808d02ae 0x23624581c70292 0x178a0a4c4830c4d 0x2e44be41538ce6)) (q (w 0x84e02987e0838f 0xb4e19388fd0ae5 0x1492178c2390e1d 0x59c42943558122) (w 0xd7e20c82c309b6 0x13ac3b483610f3d 0x32c1f2826d04ce 0xdde24386c486d3))) (q (q (w 0x14921e2c3fb0759 0xc0a1fdc53f080a 0xa62181c1c309fa 0x208a14cc4d909be) (w 0x11f43e044058872 0xd0a233c30d08b7 0x25aa25dc11b0fd6 0x9740178053047e)) (q (w 0x171a017c117023a 0x86a26dc11d00aa 0x19c0e1421b86fa 0x120449d4525923e) (w 0x127c24c89268a53 0x46c00781168ae7 0x65419787188afb 0x16261f785a8865f)))) (q (q (q (w 0xd1a073c72501cd 0xcc23145b18806 0xc62a9811b0062 0x154e2f7805f0bd9) (w 0x172e2c085b30949 0x169a2e8c48d08a5 0x72c0d3858d042e 0xae615c8880834f)) (q (w 0x12c22c6c4990629 0xd8418f45ed862e 0x29405680e88c6f 0x2944c640e9847e) (w 0x2941c983ac8ca3 0xcee1b9833a8dcf 0x1f221b9c8af0869 0x1bd604f81150eda))) (q (q (w 0x8ae1a180830455 0x150237cc22112c1 0x1fd41ee45418212 0x1c3e4df84708e0b) (w 0x25ba392c3df0779 0x1b2e36582a902f2 0x10ba39ec1a308e9 0xf2a3a2c4030842)) (q (w 0x133435c4749899a 0x3e400545198a32 0x118440240ef81de 0x112c1de40f98872) (w 0x124c2ce444b86c2 0x1676204862c88c3 0x126c2cd475380be 0x238c3af853f0842)))))))) (q (q (q (q (q (q (q (w 0x10e441a8111009e 0x28404a80a70c4e 0xf7c2f1861d090e 0x178a04ac5e907ca) (w 0x17c055861d07c6 0x2562f480950c26 0xda60c282c906d1 0x137431bc6371199)) (q (w 0x18da3afc3e50a0a 0x11dc46a463787ca 0x188c31384390ebe 0x18b40c28183103a) (w 0x5d433983e506d2 0x14a21b4c5e90c26 0x18b429383c1060e 0x99c30e84430932))) (q (q (w 0x140c21c84eb073a 0x188c23b87e309ba 0x1f8a221c81d0c4e 0x110e221850509ba) (w 0x110a282c9890501 0x6140c1817501a2 0x178c16081f88887 0x20ca160c3df0c3a)) (q (w 0x64412c84fd0576 0x12c02a87190b9e 0x7341ef861d064e 0x181c1a1809f0572) (w 0xc9c311847d0bd2 0xb1a0e6c3df0c3a 0x38423e84390936 0xcbc08d800f04b3)))) (q (q (q (w 0x38416081cd02ba 0xf7c30e86230bc6 0x13c16941cd8c26 0x26244e942c180a6) (w 0x734169c5f9058f 0x8bc12587fa839b 0x14d224dc1c30eba 0x7e2339c2b90242)) (q (w 0xe5430e475f82ba 0x1a8e02d86a28ec3 0x67c24d804b0ec1 0x110c1ef82630ce6) (w 0x18ac24886d10bc6 0x69424d46738b9e 0x19cc33e800b00b6 0x18ac24881830b9e))) (q (q (w 0xb4c070875f0c92 0xf7c30e81cd0c4e 0x6140c1817d0886 0xda42f185e90c26) (w 0x5744d041cd8c56 0x23c1bc808485a7 0x4a21bcc17306d3 0x71e329812d038e)) (q (w 0x2e40ab890d0775 0x7400581c70742 0x194a0e3c3e500ba 0x31409583bd0052) (w 0x71c1f2873509ba 0x35c3b2861c8887 0x112c095838d073a 0x20743138443018a))))) (q (q (q (q (w 0x4ae31581c707ca 0xa6c15286bf0c0d 0x11341ed862d0d62 0x60426e8175077e) (w 0xa941588606838f 0x106431686b10536 0x9620e3c175038e 0x71c3118259865e)) (q (w 0x5d412f809f014e 0x13cc2fc823f1232 0x9f20e3c5e30ce2 0x20d209dc5050276) (w 0x187421c82c18582 0x1e3c313862308ee 0x17e41d58729052a 0x1e3c12c861c8757))) (q (q (w 0x124c24886230c4e 0xf3621183cc84b3 0x263c05382590a01 0x71e2f181c70756) (w 0x96636e89290561 0x187437488b10bf1 0xbdc39085cf0532 0x8e40d582f90cd2)) (q (w 0x71c30385e3036e 0x97c04f84688357 0xb6432f81e7047e 0x79e0b3817505fa) (w 0x4ec18184eb0779 0x66c00e8029004a 0x1ac42fc84f3058e 0xa6c0f282f50e76)))) (q (q (q (w 0x5d40b381ab03ce 0x20e20d5c1c70c0e 0x151c39d898900ee 0x173c11c85f90296) (w 0x1dc39d82f08297 0x840bf808505b2 0x106a0e3c239003a 0x79e383800b017a)) (q (w 0xb64178829b0d61 0x173c0a581c703ce 0x181c0d5815702b6 0x18ac09585e302ea) (w 0xa401287248297 0x207441341ab873a 0x8f411f85f90cee 0xd3c1b0809f04be))) (q (q (w 0x1ed442f8429084e 0xf7c1ce84f10356 0x27c34e41ab82ea 0x22440d7844b0276) (w 0x1dca0d7c4f302ea 0x97c11e82810342 0x68411e813a838f 0x1a54152800b04b6)) (q (w 0x6bc0e380950c5a 0x4ee12b817509e6 0x27c31680950d19 0x8fc358825f054a) (w 0x262409d41af84ae 0x4ee0ba81af0bf2 0x18b20d7c9890b81 0x17e435882a50c62)))))) (q (q (q (q (q (w 0x4ec27183a1035e 0x5d40c781e903ca 0xf0209dc62304ae 0xa9431680950832) (w 0x95c11f86b104be 0x18b420c8144812b 0x189a0a2c29b054a 0x135413e81a30eca)) (q (w 0x35c0a2825b047a 0x17e427986eb125e 0x840bf8025012a 0x6ac30e813b0052) (w 0x7340a581750c46 0x1ac204ac6130c56 0x60416385f902ea 0x18ac0e68095030e))) (q (q (w 0x51621481be8277 0x1ed442f83fd0772 0x6ae20c83df073a 0x203c05080a70c8d) (w 0x38411f880304be 0x6ac30e81050c4e 0x17e409d82a50c5a 0x2540c38181058e)) (q (w 0x18ac0ba814b02ba 0x73409585e304ae 0x1b3c4cf40958c26 0x188c2df86b48257) (w 0x26b438a82608277 0x19dc2fc414b854a 0x17a404f81750cd6 0x97c11e80250016)))) (q (q (q (w 0x2f40ba809f0bd2 0x49a0d5c613030a 0x242c1dd83ff0e46 0xe741f083bd0052) (w 0xef2093c6130356 0x6ac1ce83e10eda 0x49e093804b0c26 0xf641fc837b037d)) (q (w 0x49c0a484f50fee 0xef41dd80291216 0x184c1ce809507c2 0xe041e941278356) (w 0x1ed20a4c4f508d6 0x6ac1ce83bd0052 0x1f6421741af8c26 0x122c1ff8307067e))) (q (q (w 0xef41dd81af012a 0x6be30981ab073a 0x13d40e3c81307b9 0x44447f41cd860e) (w 0x17a411f866b0d62 0x189c0ba8053030a 0xf7427c85f9068a 0x734183862d1026)) (q (w 0x184c1ce81270bc6 0x61435885e8839b 0x13e429685f90536 0xd0419083dd09b2) (w 0xecc226830702ea 0x734309839d035e 0x8bc10d83dc83d3 0x1f7c26c81bf00f6))))) (q (q (q (q (w 0x18c41668191082a 0x44414d864f04ea 0xe7411f866b0d62 0x17e427c81c680f7) (w 0x6042f4807b060e 0x5d40e681e9030a 0x1ffc2e783b3089a 0x49c2f181af060e)) (q (w 0x181a03dc613073a 0x5120e3c2c30e12 0x178c0e3852d0a1e 0x184c1d9844d024e) (w 0x23da0a2c1af083e 0x181c09e82ad05ae 0x14cc219815702ba 0x71e20f844909f6))) (q (q (w 0x45416982610bd1 0x71c14d8433068a 0x1ec20f83cf028a 0x178c0d5839d02ea) (w 0xecc1838095024e 0x25424581af0c26 0x106429982ae80f7 0x1b5c30386e10b9e)) (q (w 0x13ec03d87c907fe 0x25409385e30356 0x61c3da407b8c26 0x51608187a6824f) (w 0xd3a03dc12700f5 0x49e20b841306f2 0x6ae20b8413069d 0x6be014839d0fc5)))) (q (q (q (w 0x71e313823b0a19 0x51e0448147011d 0x11c20dbc1b70e1d 0x6dc0a381b9035a) (w 0x189c27a881307ba 0x1ffc21b84390b9e 0xc1c1ce8175088a 0xd643da81478bc6)) (q (w 0x16fc18f834906ca 0xa431181af07c2 0x6de06285e2835f 0x254309807b035e) (w 0x71e0e38622839b 0x10a41b28359028d 0x71c3fb85bf063e 0x188c0ba81cd021a))) (q (q (w 0x6bc1db8029060e 0x1ed4309809500f6 0x233c31640298052 0x5d41dc83ff0832) (w 0x188c01485bf073a 0x51e309809500f6 0xa943168419077d 0x97c0d7c25b013e)) (q (w 0x68c4a641cd8c0e 0x86e48687c883d3 0x17a412f8299813e 0x1c12156c23d0492) (w 0xa040c884630642 0x10e427c839d055a 0x173c0f3818e855b 0x55c3af815b04ae))))))) (q (q (q (q (q (q (w 0x16fc3118175055a 0x93c34d81ce83cf 0x79c0bf899f05b6 0x7a4313810909f2) (w 0x22ba0f3c3e10bc6 0x10d421988b30aea 0x3aa156c80b067a 0xab408e811b0122)) (q (w 0x10e433180310622 0x5743118627038e 0xcf43fa84ba81d7 0xa9429f85a4855b) (w 0x17a40e682610486 0xe7406b81110faa 0x5d41e1826f01d6 0xfbc02783110616))) (q (q (w 0x181c0ae8433086a 0x16fc31183e10bc6 0x25403d802903ce 0x45a157c613028e) (w 0x10d41ff82af0e62 0x181c0ae82ad0686 0xf842f184f903ce 0x1ec01485bf028e)) (q (w 0xabe309839d012a 0xb1e0c181450fa9 0x73426982af0889 0x181c07582c70bd2) (w 0xf0c0ba826f03ce 0x51c1f085e3073a 0x1ec01485bf0c46 0x6ba075c613012a)))) (q (q (q (w 0x6be2f4866b047e 0x56400581070b9d 0x25d43e4809f017e 0x7740eb82f2839b) (w 0x135c1f9843483af 0x16642a282470732 0xc1cd843283bb 0x22fc1778797048a)) (q (w 0xc440eb81dd0afe 0x198c40580310616 0x189c0e3843901f2 0x5740d78183039a) (w 0x178c1ce83c302ea 0x16fc311814707c2 0x184c04a807b0052 0x10ca001c0eb0bf2))) (q (q (w 0x3e640582e506e6 0x36408b80a103f1 0xc40e3831101f2 0x5d422c84390cc6) (w 0x188c0a383e10bc6 0x184c04a807b0b7e 0xc600180eb0bf2 0x3e602780dd0235)) (q (w 0x80c0d7c1f7098d 0x16fc0fc86b10f5a 0x3ac2fc800302ea 0x73604a807b0c26) (w 0x19ac083867f0bd1 0x154088821b0b9e 0x5d422282ad0686 0xc431384f5073a))))) (q (q (q (q (w 0xf842f180eb0bf2 0x184c01485bf028e 0x77604a807b0c46 0x9c40f3c1f509cd) (w 0x1e5c01881dd09a6 0x3ac2fc80f9039a 0x16fc0a383e10bc6 0xc604a807b0c26)) (q (w 0xc4029871d03f1 0x184c0a383e10bc6 0xa6408b40318006 0xf842f18031039b) (w 0xc63098029028e 0x17a417882630435 0x15408885cf0cd6 0x7440ba81cd05b2))) (q (q (w 0x18b420c81428223 0x63c14d82a90042 0x7e434081670d62 0x63e0e8860702ea) (w 0xc4088811d013e 0xa40a383e10bc6 0x3ac2fc861300f6 0x278a014c0030c0e)) (q (w 0xc61398275031e 0x8fc358809f021e 0xc014875f0cd6 0x51c1f085e302ea) (w 0x3ac2fc861300f6 0xa60c189888007 0x4d40f9817f039d 0x942a281390afe)))) (q (q (q (w 0x45c0ab800d0042 0x98415482410486 0x97c26a83cb0066 0x4640ba808d0c5a) (w 0x262430e85e901ae 0x4e40bf866c80f7 0x27c4c4802102ce 0x7cc49c402180f6)) (q (w 0x146c1e5836d07de 0x1354120864d0e76 0x5d44d6825b099e 0x35c30e808d0c5a) (w 0xa4010829b0bd2 0x8630980950006 0x23427d85330561 0x26bc39d40298c3a))) (q (q (w 0x184c010802903ca 0x2202010c003012a 0x55c17e80d1045a 0x8b438f4029822e) (w 0x384014809f1102 0x842fc80030c3a 0xaec0be82d90c26 0x9d446386b08053)) (q (w 0x8fc07082e71266 0x17a40ba808d0c5a 0xc30e86130052 0x8604a80210bf2) (w 0x17a40c284990c45 0x18b40ba85170d62 0x6143d24029811a 0x1ac428d85e90996)))))) (q (q (q (q (q (w 0x57408d407b82ea 0x198422383cb067a 0x17a40c280d10c46 0xffc014807b054a) (w 0x384046862d02ea 0x1ee0c285e88053 0x5d43c488750c46 0xcf4059890481d7)) (q (w 0x1c2c3ca82770072 0x23f4146410f81c2 0x15dc07c85450ade 0x43c16882e9117e) (w 0x25dc0d8410f8622 0x9cc13a845d05a2 0x111422c84d309a2 0x1e6a088c623038e))) (q (q (w 0xf2c284864b0646 0x44408787010a3a 0x61431184a30942 0x1eec070817504ae) (w 0x84303802901d6 0xc30e808d0c5a 0x220a014c0950c26 0x16fc01440eb847e)) (q (w 0x181c07585e9030a 0x184c046862d0042 0x5d404a80030c3a 0x23424c862c8053) (w 0x254001861d0c26 0x4460fb81c8821f 0x5740eb82f305de 0x6142f482a50482)))) (q (q (q (w 0x234316810f0c46 0x181c001861d0c26 0x43e01480950042 0x10ac14d868f0bd1) (w 0x18b4267810f0a36 0xc30e8613011a 0x17e404a80210c0e 0x2624468410f8052)) (q (w 0x17e412481830ff6 0x43c44185e90052 0x181c046862d02ea 0x254001861d0042) (w 0x52c2f440218c26 0x7aa014c3a10402 0x10d421983ff083e 0x17400580290246))) (q (q (w 0x2343168175003a 0x58c0f540298c3a 0x10cc1ff841f021f 0x58c3b14119886a) (w 0x46606281190016 0x89410f898104c1 0x220c17982410486 0x340c185e9054a)) (q (w 0x178c31681750232 0xc30e808d0042 0x44208cc0950c26 0x133c12082ef0f9a) (w 0xa9444180eb05e6 0x60c0c385e90c46 0x1874046862d02ea 0x44630980950006))))) (q (q (q (q (w 0x444091c6530249 0x31408c85cf02de 0xc01085e30052 0x4ea014c613012a) (w 0x60c0c385e9054a 0x23431681750246 0x173a088c0c502ae 0xa4088806502be)) (q (w 0xc30e80950c26 0x9ca001c0210bc6 0xc4358402993ca 0x61c07a85f9047e) (w 0x3140ba80d70ca6 0xc630389150bd2 0x18e4358829b06cd 0x5d43be81330bf2))) (q (q (w 0x4940d6805d0016 0x3140b880311282 0x178c30989150bd2 0xe00186070042) (w 0x6fa010c43d0ba1 0x104c1dd4031884e 0x4461f1881c812b 0xf440d3874d0b4d)) (q (w 0x48e11c86bc8233 0x114422983630df5 0x126422d413b830e 0x52e14b8512828f) (w 0x14fa09cc1350271 0xf4a0b7c053009e 0x107427883df073a 0x61e1ad87e7069a)))) (w 0x63e21984010b51 0xcfc1a280330661 0x34f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1351764),(2,16980287669),(3,1026939476591943827),(4,9187514495383337353363),(16,1121523316177797284),(19,8560320698774942154901),(20,2361457991252017774614),(23,3173110225794890932244),(24,8449613206687674122437),(27,66527433515093),(32,126457663250575),(33,1121500773102297223),(35,9076694401208206639236),(38,57179302404103),(44,118757524643975),(47,16979255381),(60,62568921720526574835605640),(61,15369281588),(62,9076838540038198648975),(63,1031424932129742981),(64,224854490431537),(67,136904701436071),(69,7674638263316085088398),(70,139102516093015),(73,35737819275296),(74,986407079945846932),(77,100067639189659),(78,14429888659),(81,1842018978516606982),(84,292763115857379348),(87,9335043388884110278804),(89,3099287203109908037636),(115,28412966872728175315566596),(116,212951378718396210410770571270),(117,562985691240636452),(119,100615582834820),(124,30238717452295),(130,1139537711398584407),(131,127008022601863),(135,122060555886739),(136,136904701567129),(140,70126220910809875941351590),(144,139100369043604),(145,1044941227429077125),(147,66801010715975157009186952),(149,9076667379610174193814),(152,990909028627644563),(155,990912325283381388),(156,846779545021481100),(157,1135034664815968389),(162,118209782145156),(163,68726389776452),(164,574474002033400409435856822470),(165,9298267022916855414939),(166,7896102784337878106254),(167,141294224203861),(169,81919253839896),(172,35735805788177),(183,218254735982601),(195,76171514114190973104431311),(196,12148121733),(198,9187514498681872752846),(199,3431481754012409757728),(203,2140065532221906542598),(204,423386197420032007),(211,12027745566500739203140),(213,14832804046),(215,60480119365679),(217,1842001386330562566),(219,14295408664),(223,1031444175731146949),(228,283758665985802284),(235,59927746158624),(241,32989308690452),(243,3837382155935263277060),(244,127008022995127),(247,8744603462786767601812),(254,30239925592079),(259,8560325178182092259462),(260,105015844151468),(264,468430989786751023),(265,468429891281559557),(266,51683154124822),(268,70126220933327874010955926),(273,119686017586325442493947928),(277,752698978539653615133821075489),(283,106115355779217),(285,126459139006569),(297,118761685459092),(298,8707709976289488437393),(300,2097345),(317,104465886920854),(321,382835107532316694),(322,35738289143833),(326,1324114371378864147),(327,6308765713),(329,29139205824517),(330,140754200363191),(345,99517480599705),(346,1044962122512638085),(347,16980091054),(348,106115020210324),(352,3837386691975114571801),(354,99512782348373),(362,8560329686730797146248),(364,12953575596),(368,14315123807345938309124),(370,224851335888900),(376,106115624304785),(383,9445872497404247769248),(386,139104932913345),(393,562985691710447648),(394,11953958589106255134790),(407,463918594066161671),(410,999917878962151559),(413,126457864577158),(419,224306412503116),(426,3099161103420054618116),(431,9445872501803636498580),(432,972894631594926228),(435,869298093719453828),(436,7637744768020833730696),(439,59380607868999),(443,8389435477),(449,959364587232329875),(452,1712272),(453,1071984270166769830),(458,391843406298685448),(465,9076798003793396162695),(471,9445872501804106473676),(482,414377898989232148),(486,47834057981974),(490,999917878962077846),(506,584377824689863784252215566361),(507,1139541011611467950),(509,309513120224451282288920018948),(510,16980336855),(514,1067410293204492356),(518,68723436593188),(519,4575211414528975290444),(533,563017030878896181),(536,12147925126),(541,57179302453255),(551,1121526065091354820),(554,9335083949869669654692),(555,8120885333),(559,495453140528414807),(560,1121522215525253301),(563,59380540940373),(567,125906229338259),(569,224306613887054),(575,1035927977974374454),(599,76473782489603825087250604),(605,609133602644441471963172642824),(606,139102718173331),(621,7822068051780827291668),(627,3763342978061292322820),(643,88255274563518880117104644),(648,1153060608197492910),(652,563009333827960917),(657,4362584081),(658,8560081975005315989638),(660,6912925764),(661,25389656068923175989297158),(668,213856219611140),(669,51682885427219),(670,216055242866692),(672,8191322743263783551121),(673,213858904293420),(674,222652312633348),(676,125350500278292),(678,15089544747482167164932),(680,3252501),(681,1139528367697477686),(682,3318037),(683,127008962543797),(684,1044962118888358033),(685,57178698678317),(686,1139531663681945745),(687,1787976884513071108),(689,454899300049502253),(691,3837386685925652889616),(692,3252517),(694,3350821),(696,3252519),(697,37782953523410348447776774),(699,216057927548972),(700,213861052039244),(701,217707194990636),(702,17593863946245),(703,222105241501740),(704,224854020571180),(706,4575080794195117850668),(707,3350845),(708,427893097662890060),(709,68725584339012),(710,97927603565752930164899910),(712,3252549),(714,3252551),(715,76473782489599975722582164),(716,222657145061452),(717,217709342736460),(718,16912195669),(719,567041827846159126976353247292),(720,1044962122311188663),(721,633901772789642017670159401105),(723,8781695141205171814550),(724,427891448395448396),(725,32989040254996),(727,1153060609606770876),(728,1837537373685661772),(730,31435761086684899446456390),(731,68726456885296),(732,4095636594410358423596),(733,68726255263761),(734,15301517381),(735,15301812329),(737,720660063086346386),(741,37480722248663321169739820),(745,1040437629076996246),(746,9335178527112722571438),(754,1031448570488528965),(755,9335169523761758601404),(757,252559415088166880182555295750),(758,9298226492169678004396),(760,6494042131851214160008),(788,9187519004480456024215),(791,56631157776466),(793,97315168518245),(794,12617949317),(795,616563056195096241600810090628),(796,779213455983067284),(797,68726255427620),(798,382838957366747161),(799,3837386676579804168214),(800,1747451633954234372),(801,3689546993467687747588),(802,1071984270166614182),(804,17593863946257),(807,34088551882774),(808,1787975784867209222),(809,10268893316),(810,972883632652992648),(811,468430992874070095),(812,141303955292224),(813,6174547985),(814,141295566651456),(815,12953575478),(818,118757524684936),(819,84122707067016),(821,30240126828564),(823,1139548157295566941),(824,16712130646),(826,3320765255823988736044),(827,118209782366343),(828,4095641104608263618604),(829,12617949331),(832,12953493652),(833,1107986125593690175),(834,990910129817165977),(835,12953510023),(836,1153060609606779061),(837,9445872497403912134830),(838,1139529467276443796),(840,1153060609606721729),(841,945856537129287827),(843,1071984270166769847),(844,125906699346101),(847,116010759012502),(848,454910295635566617),(849,1044962118955311239),(850,68726255484988),(851,972865490711019653),(852,138554371514557),(853,76170886956420412948971652),(854,1135037413796184200),(855,91812912316438),(856,32989040255012),(857,178676679950412),(859,100617461989524),(860,55531511914578),(861,999917328065290406),(864,34088551882790),(865,71333560125763488272449669),(866,68726456885333),(867,6778691654),(868,1107986125795016852),(869,68726255165485),(870,16980025491),(872,17181909223),(873,562996687028002841),(874,8412580039323250327572),(875,6174547993),(876,562985691106377760),(877,97311141625888),(878,17181450416),(879,55531511914516),(880,6174220305),(881,8117526762517664243845),(882,12953460752),(883,50583239565331),(884,9482734445510197125286),(885,12819292332),(886,99517749108884),(887,127006076666023),(888,990895284665188492),(889,382836208453320729),(890,66498853138080197165391893),(891,9113736533434378395812),(892,160949736560846396540644941828),(894,8389304352),(895,68725181521945),(896,68725651431484),(897,35738154639377),(900,6308765721),(902,562997787881807897),(903,9076843046387410649286),(904,81915763957782),(905,30240126844950),(906,972894631594008597),(907,9335025395928628052116),(908,391851654179504153),(909,139100905013300),(910,238708374114467845),(915,16980287540),(917,563000534983155732),(918,1031445275444158597),(919,1318928),(921,14295687315),(922,1121531562716471449),(923,7600851279873414643848),(924,136904768675993),(925,12953559214),(926,9076870067985174806711),(927,56630687997974),(928,972895731307806868),(929,495453140528291910),(930,8389353559),(931,1819489987612565536),(932,67625804152854),(933,468430992873758767),(934,16040648878),(935,468430991934283783),(936,1153027619761291424),(937,6241837141),(938,9076870067985174544455),(939,972865490711134341),(940,136904701681880),(941,139100368961689),(942,12483698833),(943,117101478289433),(946,56630687973398),(947,9076843046387410083975),(949,124807187701924),(951,124806717800596),(952,968391031027835033),(954,1107986125795221654),(955,999899734335553686),(959,1135032458745126981),(963,1067410293070004260),(965,3136320334185749331972),(966,56826191711672146827321412),(967,140754200223957),(968,1787959290313760772),(969,60480119677005),(970,47832917008403),(971,34088551653395),(972,6107603012),(974,10805051408),(976,15905701992),(980,563007134804754500),(981,288265014660677676),(982,288265014862004268),(984,68916889244808477129744544),(985,68725651243067),(986,14429642884),(987,30239858483222),(988,68725651152941),(989,68725651284027),(990,563007134804353069),(991,468430992672809039),(993,2515249074903823188992562502352900),(994,77380587498732848476881044),(995,468429893161033760),(996,990910129817288852),(999,3099363781346339233798),(1001,68723839180832),(1003,990910129817288885),(1005,999903582626168977),(1006,16980353230),(1007,1139540462862188716),(1009,8412688192243149996164),(1010,1121517267924459668),(1012,5704884256),(1015,815220260151795797),(1016,106115020128404),(1018,1826848),(1020,4612113911525050794060),(1021,117110136520878),(1022,6493974569610130817159),(1023,57179168251921),(1024,57179906801696),(1027,563007134804754509),(1029,468430992672677920),(1030,57181517504580),(1031,463906499438460975),(1032,2089231806845254059076751080964100),(1033,13355515972),(1034,1121527164670107874),(1035,140754200223897),(1036,6308438033),(1037,100616454529047),(1038,16711999704),(1039,126457663250569),(1040,563005484933062709),(1042,1139547611432943809),(1045,6913015887),(1046,9335178527112722612397),(1047,9076770979996407218326),(1048,136905171460325),(1051,869299194305134737),(1053,55531042127892),(1054,125906229543045),(1055,68725584355360),(1056,8389238816),(1057,52232909922324),(1058,990910679573217413),(1059,140754200477925),(1061,35735805804564),(1063,125906699329684),(1065,8744783632612264771732),(1066,3689610048812018343940),(1067,118757524668552),(1068,17593863929873),(1069,4575080794195117850661),(1070,9076770979996205965462),(1071,1121518367436087446),(1072,84122707067025),(1073,562985691710398489),(1074,9076798002144061571207),(1075,1121518367436087431),(1076,9076838537839242788999),(1078,139102651064473),(1079,869298093988085920),(1080,1153060607593439420),(1082,563009333223759925),(1083,990910679572709523),(1084,16913375373),(1087,138554371571901),(1090,1062977070777794597),(1092,3320796782121629925382),(1093,83016819294246),(1094,1107986124788383891),(1096,136904768684215),(1097,15905652784),(1098,35738154827793),(1099,127005875388566),(1100,9187523500931043066009),(1102,972861642218995745),(1104,125906363785364),(1106,70126147164367078200475797),(1107,10268876934),(1108,16040706225),(1109,70126147164364328347664516),(1110,1040435979809603750),(1114,127008962560183),(1115,57180846399558),(1116,563017030610559046),(1117,1842018980395655174),(1118,68725181546556),(1119,1819489987813892140),(1124,563000534513369133),(1125,391858251249393671),(1128,12282355862),(1129,116010624778388),(1131,68725315903508),(1132,869298093988085913),(1135,9298276011972826202272),(1136,70126110063690805182513317),(1140,1130524467044843668),(1142,35738154827801),(1143,562996686692458516),(1144,972865490711117957),(1145,125357547167876),(1146,9194766404),(1150,56630687506451),(1152,33539064520742),(1157,118207768879236),(1159,490925348289396781),(1163,136904567357623),(1167,127555161342085),(1169,1067474069577007252),(1170,67103352950438941372235908),(1171,30225359338372845508116486),(1173,1044962122311327879),(1174,217709678354508),(1176,100615448477828),(1177,391847256133115929),(1179,9076766458802244731033),(1180,4612176960270029504558),(1183,391843405828792327),(1186,463918594536169497),(1187,968361891083747464),(1188,968378385771577497),(1189,35738289045529),(1191,68726725238869),(1193,135802303979684),(1195,1121523864993980569),(1197,563005484463300661),(1198,972894630453649558),(1199,17114986961677228093904426061900455940),(1201,8389378139),(1202,247715573369307155),(1203,222852783928994738480156295172),(1204,563000536124137532),(1206,57179772289032),(1207,67623992074276),(1208,68726724976693),(1209,7382827053),(1212,57180980633668),(1213,3763397025106856566790),(1214,84122438541444),(1217,57178832896047),(1219,14610114074992051601452),(1221,6979690533),(1224,57180980633648),(1225,441403896880578610),(1226,136904701304982),(1227,68726725025851),(1228,35735805788168),(1229,824256599484973158),(1234,1819489987679658030),(1237,100615448576132),(1238,563000534983155748),(1241,68725181661204),(1242,1139538264443338925),(1243,50583374045252),(1246,10268852361),(1255,57179302469649),(1256,13745371906055),(1258,562985691240636436),(1263,136905708314840),(1267,1764728110280871985248071909056534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721192,get4 s2721192 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721192 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24aa0d6c1650a81 0xa020d8c43d091e 0x71e27c82510206 0x2a0e6c5350f1d) (w 0x25e433885f012e 0x192209bc413026d 0xc643e441dd82b6 0x8dc39d86f083cb)) (q (w 0xc6c3e441eb8462 0x211404b87e483eb 0x130a0fcc39d07be 0x85c25f4201890e) (w 0x10f424789b48437 0x8c1b2831c843f 0x8c607b8654844b 0x82614881e10411))) (q (q (w 0x8de42e881f07b1 0x1c7405380110cd5 0x62e0c584548487 0xad2122c4370ea9) (w 0xccc0a44247891e 0x61e1ba81868293 0xf32128c0cb0c6d 0x5cc0f542618646)) (q (w 0x98e27b873c83d7 0x189213bc4c10b19 0x125c44242918906 0xc1c1d48875135a) (w 0x6144554297854a 0x28a0c2c43d0aae 0xa6608e811b01ba 0x13c3c887c31095)))) (q (q (q (w 0x166c1a3829900a6 0x101c200840902ba 0xb940518964855b 0x14e14c8053009e) (w 0x180c2fd84570bf9 0xa2c14482728147 0xa2e05e88768513 0xa6602f808d0c19)) (q (w 0x15ea157c5cb0985 0x80c23242b182de 0x1140a642b583f6 0xdf403e82170672) (w 0x4ec0c2407d8e9a 0x55c179414d887a 0xb1e3bf83b0830b 0xeb41c883931111))) (q (q (w 0xd5c3c542d38762 0xb5e18683b11076 0x108c2108841068d 0x1f4c33a42db8866) (w 0xbde1d083bc85eb 0xd1a17cc6291329 0x8940f8405380a6 0xc0e1688542844b)) (q (w 0x472185c0dd13a1 0xdfc02042b18562 0xaf615e85e88083 0x9b2188c0d91021) (w 0x182a18ec76b114a 0x1b22191c08d08ae 0xb444c3433189ba 0x15a42aa80b10f2a))))) (q (q (q (q (w 0xce600a817b0ad6 0x17c20ccc19901cd 0x2220f5c73b03d6 0x2f4005408980d2) (w 0x2ac477433d819e 0x6a610781a88683 0x216a107c2a10f65 0x9d4139828903f6)) (q (w 0xf401d827a8513 0xa6614c8616869b 0x1142191c3230c29 0x123421e80210bda) (w 0x11440f681ee86af 0x29c4b341ed8c72 0xd66204887483df 0x245c45a811905f1))) (q (q (w 0x17e4246843d0346 0x16841e882f88233 0x13bc13e827b09d2 0x9f624888910346) (w 0x86c1c081a30d75 0xbe613e82170e9a 0x41430a8487098d 0x77c257435b8a6a)) (q (w 0xd6c0908265076a 0x82410e83e90a6a 0xa540d184ef0dd2 0x86c1a484b31122) (w 0x1d342d084e909c2 0x124408c827d042e 0xec498412185f2 0x68c090891f0386)))) (q (q (q (w 0x1d342d084e9112e 0x3d4248827d042e 0x1d342d084e9112e 0x48613e8491042e) (w 0xd0a0e1c94b0bb1 0x70a0efc5ff090e 0x1bb40ef8535020a 0x1bac023804b0036)) (q (w 0x87437480ff05aa 0xc8416682950346 0x224413e83d101ea 0x24c200dc4ef0922) (w 0x12440d1801b123e 0x1a5c2d38645008a 0x124408c81a30242 0x1b8c098800a8037))) (q (q (w 0x67c4708558808b 0x1a8c02282bf0e76 0x11624885350472 0x17e2023c4990a31) (w 0x18d4005401b8036 0x160207fc6cd0592 0x10643f24119854e 0x70e1bb862c8243)) (q (w 0x18b20efc7670015 0x188a10bc05f0e1a 0xe9c1628487029a 0x53630e849100be) (w 0xa9445e82970b79 0x17c31682a50e56 0x1f4387427d8ea6 0x4ec355816b0692)))))) (q (q (q (q (q (w 0xddc311843d1062 0x17a41f4827d0c0e 0x18b41d384ef029a 0x536248861d00be) (w 0x1d6413ec3770c45 0x187402f82958c5a 0x235c316414d829a 0x5cc29242a780be)) (q (w 0x1c3c45482fd010e 0x4ec35583490436 0x13bc21e88310362 0x21e248814d074e) (w 0xa6c04380470c45 0x178c36983410c0e 0x18b4204829507c6 0x1c0c2e7413b829a))) (q (q (w 0x5d414d82b70ab2 0x2054270825f0a5a 0x131c26484b3092e 0xc3424383b107fe) (w 0x2ac00d8491047e 0x181c0a681110bc6 0x12441fa42bf860a 0x53408885e30036)) (q (w 0x12cc2628497087a 0x4ec15f86231062 0x10dc24384408277 0x20c440a86230b7a) (w 0x1f6c25f42bf8922 0x35c1b5841f0436 0x57442582ad0866 0x4ec11485cf055b)))) (q (q (q (w 0x1b5c00d80ab057e 0xc1c22785bc857f 0x2ac15683b0858b 0x14b414d86a0855b) (w 0x20c440a862309c2 0xb141d883ff055a 0x1b4c31682bf092e 0x173c00d84910156)) (q (w 0x178a09dc13b0452 0x4460a6813b0222 0xd0414d80870a91 0x10241f185e30156) (w 0x181c182862d052a 0x1daa043c14d0222 0x2c31d892b02ea 0x118431a867b0c46))) (q (q (w 0x13ec303865d0576 0x17a4280814d074e 0x44624884ef010e 0x27c100866f0761) (w 0x13a41c582670966 0xcdc31185bd09c2 0xb240d881a51256 0x14040a6853501fe)) (q (w 0x124427780870bd2 0x7e2043c11105ce 0xedc40e40ff8fea 0x46a088c0870c26) (w 0x1b6c09dc1c50096 0x95c082862d054a 0x178c070860702ba 0x7e00f81de829b))))) (q (q (q (q (w 0x7040e281e10ddd 0x9b4125824d003e 0x5342f4876f04d2 0x124439a80030036) (w 0x1874043861309de 0x21c30981110fca 0x4462108214803f 0x248c3b3817300cd)) (q (w 0x114418b83570d5a 0x124439a843d048e 0x20741db830509de 0x55c17d813a80cf) (w 0x56c02285ce8277 0x13bc24887350bc6 0x712022c0870c26 0x6c602580550dca))) (q (q (w 0x4ec08d80670089 0x178c0d886d1060a 0x1cd412b8003003e 0x21c30984ef0922) (w 0x67c11681bc80cf 0xedc03385e90572 0x1cd42f1881d01c2 0xc00d84ef0922)) (q (w 0x7e00f80870c26 0x1874033c3df1039 0x7e0438613003e 0x184c00f83b31039) (w 0xf7c1dc401f810e 0x3443f8413b873a 0x19c30941df8bd2 0x1429a4067810e)))) (q (q (q (w 0xc173814d0bd2 0x20741f286d109fa 0x19c30e80870c26 0x1d7c08d40058036) (w 0x9541b3414d84ae 0xed420b873b095a 0x11409185590472 0xe540ab815b0b9e)) (q (w 0x19c30e80e1029a 0x178c0d885310036 0x184c40e84fd07ca 0x8436880050c0e) (w 0x160438003003e 0x225200dc2cf0625 0xd4074401f8452 0x8611f827304e2))) (q (q (w 0x252022c78d0bd1 0xfbc2074067873e 0x17c2fe40878866 0x1f423640958bf6) (w 0x1543ce407d88e2 0x3a61738157023a 0x15e4170412385fa 0x6c624387a8829b)) (q (w 0x786154890f0a35 0x4061d2810107ad 0x17a2100c2cf0605 0xd2c1d742158576) (w 0x126424e831484ab 0x956208825484e3 0x260a0f2c0cf03c9 0xfc19d42738f6e))))))) (q (q (q (q (q (q (w 0x104036808b010a 0xc6409b834e807f 0x5940d580690f92 0x34606885e88117) (w 0x17a209bc92d0865 0xa9439540c38186 0x93612685e8852b 0xbcc21581d312dd)) (q (w 0x17a20ebc2a303ae 0x9942f4417d82fa 0x9a613485e884cb 0x17a20c4c1890bd1) (w 0x32c2f4426784ce 0x9ae13585e88197 0x352136c26d0bd1 0x3342f440d584ae))) (q (q (w 0x2ee05d85e8819b 0x17a205bc0b70bd1 0x31c2f440bf817e 0x34e06985e8818f) (w 0x17a20c1c1830bd1 0x92c2f442498492 0xab616485e88497 0x17a215cc6890bd1)) (q (w 0x1adc2f442bb8d92 0x26e12b809a857f 0x17a2162c7710bd1 0x1dd42f442c98dda) (w 0xb863b585e885ab 0x17a217cc76f0bd1 0x1f5c2f4409d813a 0xc0e3d885e885f7)))) (q (q (q (w 0x17a2003c0070bd1 0x1fec2f443058f8a 0x10e02185e88627 0x17a219dc84f0bd1) (w 0x22842f44341907a 0xd5e34285e88697 0x17a21adc46f0bd1 0x254c2f443679132)) (q (w 0x1fe03f85e886e7 0x17a21bac7ef0bd1 0x1a642f443798862 0xdf634085e886f7) (w 0x17a2159c2b30bd1 0x1d6c2f4437f8dee 0x41612b81048717 0x17a2128c2510bd1))) (q (q (w 0x234c2f4418b8316 0xcc619885e884af 0x183218ec31d0bd1 0x15121c9c60f000a) (w 0x17c30b439581b2 0xbe422943938726 0x46614f81188733 0x9a214fc05f0c59)) (q (w 0x804320439b89be 0x2b401086b1073f 0xa541ac849f0743 0xeae4de812c86b3) (w 0x2d609480b51379 0xa5415282971179 0x80c36042958812 0x9341c141ff83fe))))) (q (q (q (q (w 0xa6c061833a8407 0x6444458860852f 0x87411481bb0b92 0xafc2f7835b137a) (w 0x1ec0618269047a 0x1d7435781ba8453 0xe0c44a85c88707 0xd6c4de829701ae)) (q (w 0x92c11e82bf0bde 0x8a403d80c304d2 0x8f40c28124847b 0x26f414b80c30452) (w 0x85419d418586b6 0x6160c285fd0186 0x9b2114c15b0b91 0x1d0c1e3423d90fe))) (q (q (w 0xa5e21184b5065a 0x78a172c03305c9 0x101c2d4432d853a 0xd6e01682d28677) (w 0x13e41d2810307b9 0x1b0401a864e8207 0xd6615283588707 0x152c4bc828f00ad)) (q (w 0x294328853d0b36 0xd14203833f0066 0x60c13640338f32 0xe96271868c80af) (w 0x17aa1d6c7870a59 0x611f80010122 0x2a048c3970ec9 0x2141d7c06100b6)))) (q (q (q (w 0x33c0454085843a 0xed638a851c8117 0xd1419f800f05c9 0x36406e853885cb) (w 0xef64b8857e876f 0xf1e309805f0c39 0x9a21e6c53104b1 0x251a05bc0b7049a)) (q (w 0x30c1be43cf82d6 0xf5e3ab897c86fb 0x99a02bc0c700ad 0x12040a7426789ca) (w 0x53e00282590c4e 0x3dc118800907ad 0x8c61f1800502d6 0xf8c00280f10011))) (q (q (w 0x53c118861c8013 0xed42d5414f8c26 0x3cc478800a8463 0x257406280ed81da) (w 0x53e0b5814f07ca 0xe0c0b5c01506a9 0xb2437543558c9e 0xaca164c249069a)) (q (w 0x49400e839b05aa 0x7607a8157018e 0xcc416486930015 0x3d40ab80c3024a) (w 0x92433b401d803a 0xb260ae85e2818f 0x51c313401d803a 0xf1a0a3c62d0c46)))))) (q (q (q (q (q (w 0x2342a942d5811a 0xe0c16943318bde 0xb5c23340218042 0xb5e002862685a7) (w 0xe4a19ac4290669 0x140c643938532 0xed623c8656831b 0x7aa093c069024d)) (q (w 0x12241a241eb82da 0x9de24e827687af 0x9ec17e819b0e75 0x24da17ec10905ba) (w 0xc9416943d989f2 0xf6e11c82fc85a7 0x23a1dbc3b70511 0xfce035823500c2))) (q (q (w 0xfd628782c30b5d 0x1740da888d0015 0x123c22841b580c6 0x2341c94411887a) (w 0x5ea1c9c3c3020a 0x42c13d4413802a 0x33c04b410b8342 0xb1618d82c4812f)) (q (w 0x1c126807b04d1 0x6400b866a800f 0x1b2c4b887aa802f 0xa840f140198932) (w 0xf2c1b683c883c7 0x6e405b800a8637 0x1ff20dcc05d00c6 0xc3c32143c980b6)))) (q (q (q (w 0x73c0be81c48797 0xf60de819d007a 0x604036823503e1 0x6d60da812c8303) (w 0xd1a20ac68305dd 0xea401940818102 0x2941d482e48067 0x7560ea855a814b)) (q (w 0xd664ad840906b1 0x5c33580110689 0xedc2b240ad815a 0x2a418843b78a0e) (w 0x103c1f889928153 0x65431f4311847e 0x18f411f83b6832b 0x3c33543b78de6))) (q (q (w 0x3e00b83450022 0x257a008c1710d4d 0x23b42d582cf044e 0x90c049823f050a) (w 0x12a40c0428582ba 0x75c21688c88303 0x103e250887487e3 0x8fc19c83f10331)) (q (w 0xce64ea80eb002a 0x16a41b887a10bcd 0x26ca1f8c3ff0802 0x6ea20dc4090e02) (w 0x215213cc2790412 0x16ac33581e30552 0x10cc1f88434883b 0xe1a1f8c4fb0fd2))))) (q (q (q (q (w 0x23c1b481f106ba 0x5fc005408f80da 0x79e00781e686bb 0x8f2076c0ed0251) (w 0x1144229802706c6 0x4a621e848f00f6 0x22dc3e384b30489 0x8042a7423d8f26)) (q (w 0x80600a80b106aa 0x10340f184990825 0x8842b68581132e 0x57447682db03ae) (w 0x41004245854a 0x80619c81790003 0x4da026c3290099 0x88c2db41379082))) (q (q (w 0x78c2b581d902f6 0x39c2a2866b0b56 0x6420e40e78a76 0xa3432780b104e6) (w 0x662a885710abe 0x2752058c08f039d 0xaba0f1c0eb0402 0x7543d642018cf2)) (q (w 0xa361fb852c84e7 0xabe2c585e5129d 0xca600583ed10c9 0x3aa013c2e1004d) (w 0x2a4425435586aa 0x2a60ae823f101e 0x16a4400830705f5 0xbee42083ff0806)))) (q (q (q (w 0xf221aac35513a9 0x22c1a7800b00de 0x16ac14e80a88117 0x2a054c15d0486) (w 0x2162008c9bd0022 0xe0c0f3436382b6 0x10ca0f3c7970d82 0xdc41b785830456)) (q (w 0x130c0ff85b90aee 0x8ae24c85b712e2 0x2c18380bd0f91 0xf741908337067e) (w 0x10d205ec39d028a 0x44ea4087810e 0x1e44389436f81d6 0xfde06781f48707))) (q (q (w 0xd82064c0c90015 0xd861ce83e10196 0x184a206c3fd0c59 0x184a206c40d0dfa) (w 0xc8408144138812 0x40e02589bd0686 0xdac1e1833b0c25 0xc86219843507de)) (q (w 0x13a41ee838108e9 0x3f40d183d90d3e 0xd3a19dc33309ea 0xfc2190c40d0642) (w 0x17e417e8777056e 0x16cc2b6817b0cd6 0xea42618973094a 0xdc410e830f061a)))))))) (q (q (q (q (q (q (q (w 0x58c07b89911002 0x107c1a883c30b52 0x10d4204862d0802 0xc8430985e30866) (w 0xb7616e810a8703 0x1dc020821f0fbd 0x16f40b28737094e 0x264440085cf043a)) (q (w 0x18b4025805507aa 0x1bf408e80d70b52 0xf0c30980ab0506 0xfb419083510692) (w 0xffc20f84fb021a 0xe04219843507de 0xc8607e8124843f 0x132435881db0741))) (q (q (w 0x17e401082eb05d2 0x210c35c809f0642 0x10b40ab83c30722 0x178c0af85cf00ca) (w 0x16b417283b083b7 0x76c2d484250612 0x76e21686e70786 0xe8404f83210bf1)) (q (w 0xbb411386c7078a 0x1940ed899106da 0x55c1e1815f0b9e 0x229a0edc42d0bc6) (w 0x40e081832105ba 0xf3c04f835b114d 0xb340a88133137a 0x3dc08185f90042)))) (q (q (q (w 0x862f1841f0786 0x173c161818111b1 0x16f436e80830a66 0xdb44bc821d0686) (w 0x76c30380211322 0x10b42f1815709f6 0x1bac11a803e8043 0x1d408581a10092)) (q (w 0x3dc19088a7020e 0x224c297403f80ca 0x16aa024c29b05da 0x10bc1ff80490066) (w 0xd643168537001e 0x57c2e7803f0bf2 0x55c1e184fb05ce 0x2ba019c0210bc6))) (q (q (w 0xb74119822d114e 0xb4c0d3403f85fa 0x240418686c7006a 0x754155828902f6) (w 0x165405285ab0cd6 0x11cc2cd856d0b0e 0x2b411f84070802 0x12ac0f840498812)) (q (w 0x1c616188d900e2 0x73c25c82870b09 0x874119822d098e 0x19ac0ea817500e2) (w 0x23d41e740718b56 0xd3c038809f0752 0xfc2fc804906d6 0xffc204862d07fa))))) (q (q (q (q (w 0x10bc30381570786 0x862f180210066 0x8cc11681090255 0x86010821e8067) (w 0x181c2e783db0bf1 0x55c0ae815b007f 0xeda024c021043e 0x44c1a2830f061a)) (q (w 0x8fc0ae84090512 0xf2a038c6f30c7a 0x1c437383b10dbe 0x18f4379830b03b2) (w 0x84055821f0092 0x6d2010c48b0c26 0xf8c07e895702c6 0x12627c862b0bc6))) (q (q (w 0x4fc04c86c301a9 0x1bac15b855d0956 0x1c6037816505c6 0x93c0cd82b70519) (w 0x1c413f827b09ca 0x874040836b069e 0x4241fe85cf1296 0xffc1d3832d0a46)) (q (w 0x43427c84070802 0x101429640718156 0x175415b86230b7a 0x9fc13d84e50336) (w 0xb3427c83ff0212 0x14313804900e2 0x102431685f90c56 0x88406c82b08093)))) (q (q (q (w 0x189c33c84c7022e 0x8fc12e832d0546 0x1c6055800502ba 0x21401280770161) (w 0x4cc09a800b075e 0x8740a1813f0792 0xdc41a784c700de 0x59438485a906d6)) (q (w 0xa6c29185cd07fa 0x2ac11f83c304ba 0x1004203804900e2 0x34492407587fe) (w 0x15ec08b80d70f22 0xb4410e82270792 0x1bc0b284c7059e 0xdc40ac834f0b9a))) (q (q (w 0x107c2d483fd06d6 0x1c41f680750e12 0xf0c08680ab02ba 0x1242038401074e) (w 0xf8c00483aa801b 0x178c037c16301ee 0x189a006c00d0c56 0x3431580050902)) (q (w 0xb2407f400d8c26 0xffc315800d10da 0x1c617381cc801b 0x1d6006862b0826) (w 0x1de14183950e8d 0x19e426386f90505 0x97c0bc8077053a 0x2ac24086210526)))))) (q (q (q (q (q (w 0x80203bc23f01f2 0xa7433c84c70442 0x1dc21f863d0546 0x1bc2f040778902) (w 0x57403b8048810b 0x143128481010a 0x1d430884070802 0x36006862b00e2)) (q (w 0xc2024c0c50bb9 0x9404740318852 0xf2409983af0016 0x72c0b2855d027e) (w 0x9603682350596 0xc1c3da8813105d 0x277a036c5ff08f2 0x8bc2f8407189e2))) (q (q (w 0x5541e8838480eb 0x82c10683890852 0x129c18085a3069e 0x14440b3852f05be) (w 0x6a203bc2c307ea 0xbc40de81c500b6 0x18f4379829b02ea 0x3a417f40858472)) (q (w 0x1e3c30980ab0586 0x145432e83ff0c0e 0x184a006c5e3001a 0xcac0f740998b3a) (w 0x277c0a340a5864a 0x1409d83df060e 0xffc04c80ad89e2 0x1e4045400d801a)))) (q (q (q (w 0x8e41d7802505b2 0x59c161813107fa 0x1a403081ea80f3 0xbf2057c1670dc6) (w 0x13d443440b182ce 0x36006862a81ab 0x36006806f0c55 0xce27c80330161)) (q (w 0x1be15082a90af5 0x22c11782b70d15 0xff401281ad0852 0x4b2012c1650832) (w 0x314129408b816a 0xadc09c81ce8163 0x5fc04740b580ea 0x1d405a82b7046a))) (q (q (w 0x211c2a4406980d2 0x178c32c86130156 0x1d628a83df09e2 0x178a034c0690015) (w 0x18ac00680750dae 0xfc019808480eb 0x10d40ab815b0b9e 0x11c30386230926)) (q (w 0x178c309862d0da6 0xf7c002800d00ea 0x1b5c2fd403f8c56 0x1f8c1d78088808f) (w 0x63408081870082 0x140fc83d3012e 0xe7427889df104a 0x6ac05640418472))))) (q (q (q (q (w 0x20942e780410852 0x184c21a815b09e2 0x1d616b862a8083 0x10413e80ab058d) (w 0xfc4ef8825001a 0x1062f1862b09e2 0x21600286d70c01 0xee2038c0710c55)) (q (w 0x48420c80cf00da 0xe74278843502ba 0x18ac0068071008e 0x34315803f010a) (w 0x1b5c36a40478082 0x13c402389df0156 0x34315803f0082 0x1b624984fe808f))) (q (q (w 0x18b431188210c0d 0x34023853500da 0x10401f862b09e2 0x3dc44e403f8bc6) (w 0x244de83e3086a 0x26315803f001a 0x3600580fb10b9 0x279a01fc09b0295)) (q (w 0x45a020c0e1047e 0xd0c1a3804f0366 0xc9c0ae883f04c2 0x5bc0d98998808f) (w 0x20fc211892d068e 0x14cc12c406d82ba 0x1aca042c51500e3 0x13242638271096a)))) (q (q (q (w 0x129c25480728113 0x8c474859680e7 0x32204bc143048e 0x1ccc2e140ab8172) (w 0x2b606280f502c6 0xda40158319070d 0x8d41f9806b02fe 0x164055812e8057)) (q (w 0x173c0b4806507ca 0x178a02cc6130bc6 0x962035c607029e 0x2ae31586070cb2) (w 0x157205ac9bd10ad 0x57420c822f0e22 0x1542e781bb01c2 0xd0c0c880030096))) (q (q (w 0x1204193829f0e32 0x2430e80ab05ae 0xb0205cc5f90c56 0x187413784390902) (w 0xcf42ae40c98012 0x7042e7819b0342 0xd0c20c804b00aa 0xc06486230926)) (q (w 0x120419380b9053e 0x18ac004861d05ae 0x43c05a40b98c5a 0x10642f181b707ca) (w 0x107c14780588193 0x18ac30e829f0192 0x16605580090172 0xf94055c16301d9))))))) (q (q (q (q (q (q (w 0x1642f080c50193 0x184202cc62b0172 0x2e630e829f078e 0x18ba02cc0590012) (w 0x2430e40cf871a 0x1ccc343800a81b3 0x2bc1d7812681d3 0x2be39980e90472)) (q (w 0x6ec27e828b075d 0xc2e78239037a 0xcf417b40e9874e 0x16c03083af063e) (w 0x6f40dd84fd0926 0xc2e784170472 0x6444e7825901d2 0xe9c193848104ea))) (q (q (w 0xb5c11f860701c2 0x173a02dc0d90c56 0x12042fc80af139e 0x36431582d7064e) (w 0x1b202dc60700b6 0x210402380db01be 0x1d40ae80590902 0x574219805b01b2)) (q (w 0x124064404780b6 0x18aa024c0050bba 0xc9c2da405b80d6 0x1b624e887480c3) (w 0x11c31583e50bc5 0x1264216887480eb 0x1864208060815f 0x184216806d0b69)))) (q (q (q (w 0xe3426b4061864e 0x2041dc850b0482 0x1a94179830707fe 0xa9442084390362) (w 0x10841d38061015e 0x12403a84810846 0x2430e805b0c56 0x15e202dc059008e)) (q (w 0x1b618a858f052e 0xd0c2c980130a99 0x2c016833f062a 0xa2c1d385db0e5a) (w 0xb406280b4805b 0xee200fc28b003e 0x10e40d88307019e 0x12041ff840b003e))) (q (q (w 0xa94024842f064e 0x16430e862b00d6 0x1d402d8009008e 0x185433889de803f) (w 0x164315860906ee 0x7c004810d07d2 0x11e10b8612805b 0x1832016c02d003e)) (q (w 0xb4035404986ee 0x124c14a402d8c56 0x1430680490c3e 0x164016801f0c56) (w 0x16e24080608093 0x10bc4b1840b00d9 0x16e193848100b6 0xa9c45d843b0ec9))))) (q (q (q (q (w 0xc242108423068e 0xe3c20489b70c5e 0xb4240832700b6 0x124004861d00b2) (w 0x7c1bb86128013 0x2aa004c00900b2 0x67c10c401f813e 0x18043da8333091e)) (q (w 0xff403b8031069e 0x7d418b84190a22 0xb61ce8419077e 0x11440b381ed0bd9) (w 0x123c21e803f08a6 0xb4302862509ea 0x1882016c39d04de 0x27c01685ff06be))) (q (q (w 0x8fc12e84fb07d6 0xb600486b102ea 0x122c1a281150869 0x1d041dd830707fe) (w 0x1a42018c09f073a 0x27c2fe861b074a 0xc601880088093 0x123c21e81490e2d)) (q (w 0xc42ee85db0bc2 0x27c0168049073a 0x1ca016c23f04ba 0x26c0a0813d02e6) (w 0x10f4228852109da 0x7d431384f5091e 0x27c13782c30832 0x2427d85330a6e)))) (q (q (q (w 0x8fc12e8623073a 0x1f2018c6b102ea 0x2c26e8167034a 0x91c21e84bd0d1a) (w 0xfac30b8323091e 0x13ec29b85330062 0x2411f825d013e 0x21e443f81408063)) (q (w 0x114c22883b3062e 0x13d4247843d007e 0x5d41378627073a 0x8fc12e809f0d62) (w 0x2427d83eb0a2a 0x10f40a4403f8c46 0x18741ce8627091e 0x27c2cf8067037e))) (q (q (w 0x5d401f823f04ba 0x188c018802d0d62 0xe34118862c805b 0x139c01c88cb0e92) (w 0x24cc1f5827503f6 0xb41e1839301c2 0x1ac400a84fb087e 0x2411f825d0142)) (q (w 0x181a018c623005b 0x8fc12e809f06be 0xefc47981428073 0xb0c20c8167012e) (w 0x8fc12e809f0c4e 0x1ac40bc822a807f 0xe401f85368093 0x18741ce80490c5a)))))) (q (q (q (q (q (w 0xe6004848b09f6 0xe41c9822b0c59 0xc40bc802d0916 0xb62f180090d62) (w 0x9cc24b81f70991 0x79c247843d08a2 0x2424586270006 0xe0a018c623074e)) (q (w 0x7fc0d7403992f6 0xc424481e704e6 0xe42bd40318012 0xb401885e28073) (w 0x84023861c805b 0x1762018c02d0012 0x122c2eb80370042 0xb6004802d0062))) (q (q (w 0x7dc16780f90071 0xbcc35882ef03a6 0x24c01c40318486 0xc4151829d01f2) (w 0xb42f1815d0486 0xc7c21f8926805b 0x1bd41b2802301f2 0x106430e81430f92)) (q (w 0x184c241808d0586 0x974050809f0c7a 0x652011c009047e 0x15cc20180a501ba) (w 0x18b44b8820f093a 0x3c40881670046 0x8fc12e80a10906 0x84426340238012)))) (q (q (q (w 0xc6004848303fe 0x120c358898b0045 0x2162011c0310012 0x25b41a183ef014a) (w 0x15440c815b0dc2 0x18b420c80790b9e 0x1e4430e806f0042 0x754014804101ae)) (q (w 0x181c00780310046 0x8e0048483047e 0x3e42a289a50509 0x203c0ae80a70142) (w 0xb411f80230152 0x7a430e40238bc6 0x13ec042862d020a 0x2401185f90c4e))) (q (q (w 0xd3c1b58086805b 0x7943118255047a 0x841d380bd07ee 0x13dc31681050c3a) (w 0x107c1ff848b0346 0xaa018c0090866 0x6b41d7800b067a 0xe7406a873302ca)) (q (w 0x264381861d0b9e 0xc428a82a5048a 0x57436b8433083e 0x17e401685370c0e) (w 0x2401184fb0c4e 0xcac02783428057 0xc616a861c805b 0x214004862d0066))))) (q (q (q (q (w 0x92019c00909f6 0x12ec02a85cf0e66 0x107c010839d09f2 0x18b4004815d0866) (w 0x96004862d0062 0x2944cb859304ed 0xbc0fb81c90366 0x218c12286d91082)) (q (w 0x9415281d70da6 0x57436b843307de 0xb401985370c0e 0x13ec01584830bf2) (w 0x8e2f180090046 0x1322012c2990c49 0x83c464849d0446 0x134073842d125a))) (q (q (w 0x3c00c856102c2 0x1ef41de402b847e 0x5342c8874b04ee 0x4c2cd85990112) (w 0x159c0cb40138686 0x1ee40418463006a 0x13242658749096e 0x210445c820f0986)) (q (w 0xd0c009840b093a 0xcc42fb40138a52 0x16ac0ec866a805b 0x117c1b8862e805f) (w 0x5dc26584cd07f6 0x1ac407188c903c2 0x120c11f874f005e 0xcfa017c2a90012)))) (q (q (q (w 0x782018c40b12d2 0xc9c11f802f0e92 0xce20585b0805f 0x22c07880fb0021) (w 0x6ec19b835c8023 0x86c4de823304c6 0x25240e385d309d2 0x68c07e833b07b2)) (q (w 0x4401140358046 0xe606280228023 0xfe01180ad0bdd 0x17e4020c0ad0045) (w 0x8c08681e2808f 0x96c000825c8093 0x8fc2b18023021a 0x234024862c8003))) (q (q (w 0x11c00483a708b2 0xc5c0e884b0809b 0xd542298411073e 0x3ac4ea8175002a) (w 0xe9c011810d0a2a 0x123c21e843f008e 0x8c436861c809f 0x136026804f0c5a)) (q (w 0x13e011810d06dd 0x11641d38001008d 0x58c42985e68003 0x414d80c50832) (w 0x188c2b1804f0c5a 0x116427d8023009a 0x11c11f82e7074e 0x5ac12e40018012))))))))) (q (q (q (q (q (q (q (w 0x11e011810d04b6 0x5c430e83e10021 0x4600086070046 0x24008808d0c59) (w 0xac00c8136809b 0x24011810d0916 0x8fc07280468033 0x8c08681988057)) (q (w 0x8fc12e825b002a 0x64245800e802b 0x4008800f8012 0x460268459074e) (w 0x237a00cc0010c0d 0x5c400484fb0cbe 0x2404680110046 0x14cc3a840478032))) (q (q (w 0x11c39d822d0bf2 0x8c00884fb02e2 0x6600c8009011a 0x17e430380350c39) (w 0x600080110032 0x184c30e801f054d 0x2427d83e70046 0x30432940118002)) (q (w 0x66011808b0156 0x2400080210021 0x402486008003 0x1664019840e8023) (w 0x22fc21184210b02 0xa941aa8015059e 0x43440783390ac6 0x44303823f0046)))) (q (q (q (w 0x10e41884011874e 0xcfc32d83530b6a 0x8c08684230ace 0xa3c2b34015864e) (w 0xa440128605002a 0x4011810d0022 0x46004808d074e 0x8440ff82b50409)) (q (w 0x5611f819303fa 0xb9c000800f0c49 0x157c00b833e801f 0xb9c11f806f0052) (w 0xac048852a802f 0x120c3a78023021a 0x5401780170012 0x8c0868483064e))) (q (q (w 0x241d3808d001e 0x44004808d0c5a 0xa5c009400f8c3a 0xc9c011810d0e8a) (w 0x423f80010be6 0x104004800f074e 0x6004808d0c5a 0x6000800f007d)) (q (w 0x13ec0b183e70031 0x600480230002 0x8c1f0803904a5 0xf84058400f8002) (w 0x2401080008023 0x19c0df4001801e 0x1c1cd800c8013 0xe741f080cb00f6))))) (q (q (q (q (w 0x18b2003c001058a 0x45a006c0010e4e 0x3e0cd82ef1036 0xd3c00583f90745) (w 0xd5c162839b016e 0x1e065800707c2 0x4e00081850bb1 0xd84000807b000d)) (q (w 0x410140078002 0x10443548452802b 0x1ec0068515091e 0x1440a640178002) (w 0x14a42b380310686 0x1d143138327052e 0x6141d3843f0916 0x3400b80070536))) (q (q (w 0x32c03d82f904da 0x1e2f1862b0002 0x5e12680bf04d1 0x1ffc0ee87cf06c5) (w 0xbec21940198002 0x4245815d0dae 0x8600081de803f 0xf042d4836b0011)) (q (w 0x21041ff840307d6 0x57436b801f0866 0x43406880210c0e 0x4006800700f6) (w 0x166408c87468013 0x2cc1cb831b05b6 0x210408d857d127e 0x4440ae884b0126)))) (q (q (q (w 0x181a011c00101c2 0x1ec1d380230042 0x40038009001a 0x400b40078c56) (w 0x1e00385f88013 0x6f40e082090699 0x3441a540178342 0xe6a003c0070002)) (q (w 0x1c03d89df01a2 0x21fc22840258002 0x14541cc82f9062e 0xc740688001001a) (w 0x1c03d8493004a 0x46417940078002 0x18c10340258066 0xe2c31640298016))) (q (q (w 0xaca015c00100f6 0xa402e81c1033a 0x1454094807b016e 0x1efa014c001000e) (w 0x147c21789390996 0x189c15787bb0a3a 0x7cc14d86130132 0x30c15982f904da)) (q (w 0x11dc0008515000e 0xac28a81290052 0x178c000807b000e 0x181c1be85e28053) (w 0x1b5a014c0290002 0xae309805f0132 0x3341a784290651 0x21c418284d9094e)))))) (q (q (q (q (q (w 0xff415682b90bce 0xbe0008007013a 0x262018c0070c25 0x14dc00383ff005e) (w 0x43403d861d0dae 0x1c015800105ce 0x56c26d402b8052 0x1c16c88370b8e)) (q (w 0x994125826d013e 0x62a019c00100f6 0xcc2548233044a 0x1ec03882bd05c2) (w 0x1c2fd8001000e 0x181a019c0290056 0xba01ac02b00e2 0xbe00380950a6e))) (q (q (w 0xec11b82290239 0x6ec1f6804b075e 0x43401e819d091e 0xe6000807b000e) (w 0x73c11682d90245 0x27c272824b105a 0x1c6c017826d04ca 0x403d810d07fe)) (q (w 0xcd41bc8068807b 0x1f7404e83af07da 0x1b8401785c50f3a 0x1ec003810d012a) (w 0xe41bc402f8002 0xc1c0c581cf045a 0x13ac126824b0762 0x9941b982e1013e)))) (q (q (q (w 0xf401782bd04da 0xd4000807b00be 0xa601580290066 0x4003802704d9) (w 0x9e000807b0926 0x14d2015c29f0c39 0xbe0008215055a 0x1ec1bf8847004e)) (q (w 0xa400080070926 0xa60008264804f 0x622019c00104d1 0x413640358002) (w 0xf600080d28073 0xab201fc0010491 0x415d40418002 0x12600082be808f))) (q (q (w 0x112025c0010139 0x418140458002 0x13e0008214809b 0xc4a028c0010165) (w 0x402140598002 0x16e00083408087 0x1fa02ec00106cd 0x41ba405f8002)) (q (w 0x19e00082b280c3 0x54a034c0010715 0x4128406b8002 0x1be000825680db) (w 0x30a038c0010175 0x406640738002 0x1de000839a80eb 0xdf203cc00100f5))))) (q (q (q (q (w 0x4133407b8002 0x1fe000818280fb 0x5f200ec0010039 0x405b40838002) (w 0x21e00081b8810b 0xd2a044c00106f5 0x402b408b8002 0x246000826a80af)) (q (w 0x1052000c001018d 0xa6c01f811701ae 0x74045809f0112 0x2140054093804e) (w 0x178c013807900be 0x2a02fc0270002 0x22c01f805b00e2 0x9c000805b804e))) (q (q (w 0x5e00b805a80e3 0x9c27c809300bd 0x4c00782b680b7 0x22414d829f0c5a) (w 0x9c00e808b013e 0x106a007c03100b6 0x22c04f80890536 0x3e018800f004e)) (q (w 0x28a009c493002d 0x9c0448007009e 0x2240098071001e 0x492003c02700f2) (w 0x1cc0b1807f12fa 0x3e07b80690096 0x1c02084190099 0xf403f80328027)))) (q (q (q (w 0x3e007862c802f 0x1f40ba83ff0759 0x1cc0208069008a 0x2c01a86ea804f) (w 0xfc084804b04fe 0xce00084f90063 0xd6027816710dd 0x627880010061)) (q (w 0x11c14081a10679 0xebc041808e8063 0x8e4027804b006a 0xb42fa403582da) (w 0xf6021833c805b 0xda018c03f0061 0x26ac4684043890a 0xfc00b80590e66))) (q (q (w 0x11e03f8278808b 0x2e2026c0070c45 0x3e00685e3001e 0xe9c00980190e5d) (w 0x10cc2c486d68027 0x10e40ae880b0f8e 0x144425401988f6 0x38419388fd0426)) (q (w 0x641e1802d065e 0x3c026847b074e 0x1fa43cc80528033 0x17e42de880d02ba) (w 0x13423d80190c26 0x63a007c007001e 0x20ac0ae86d70fd2 0x3c31540198872))))))) (q (q (q (q (q (w 0x184c008861c801f 0x178c0078061005b 0x1b14309404f809a 0x134007847d0022) (w 0x13e02786190bbe 0x201c36b87f90865 0x3c21c815d1016 0x18ac026847b009e)) (q (w 0x16dc4cb8080809f 0x201c24c83b50e8a 0x11ec027800f0872 0x1fc1034051809a) (w 0x14e2ef80f30ca6 0x58c03980150b85 0x47c24a8052802b 0x1cc0b180ed002a))) (q (q (w 0x3b41f380070bbe 0x13c22c83c302c6 0x14e02885df00e6 0x20fc403826105e9) (w 0xc9c38c81930872 0x134007801b08fa 0x1442fa805301c2 0x3e029815d009e)) (q (w 0xcc30e4045808a 0x114309823b006e 0x18ac003800f08b2 0x57407c8012801f) (w 0x1874309839d0b7e 0x1541eb4013800e 0x12c00581070b9e 0x187400786270b7a)))) (q (q (q (w 0x1872019c0070c46 0xb42f1401f803e 0x16fc2de8026805b 0x1c2f18623005a) (w 0x440308612804f 0x188c2f180270c5a 0x18b2008c0070c3a 0x4e3098013003e)) (q (w 0x10403f80750071 0x4400981c30066 0x4600386230bf2 0x67c03186330375) (w 0x16fc00a80670ca6 0x184c001808d0c5a 0x178c311800f0c4e 0x8c3164013800e))) (q (q (w 0x115c3098013011a 0x4631585f90022 0x3bc031804700ad 0x68c4cd88ad0bc6) (w 0xe2009c03f0c4e 0xbbc03f809f0536 0x7430e8145022e 0xa6c048401581ae)) (q (w 0x45c1778003013e 0x742df8015006e 0x266c45682cd01ae 0x4c313803f0346) (w 0x3e0038011001e 0xa4005803b04f1 0x18aa004c03f0012 0xc02e400b801e))))) (q (q (q (q (w 0x1cc333400f874e 0x21c1f186648023 0x4e00585e30e72 0x4c485802f00ad) (w 0x178c005861d102e 0x4600885e28027 0x1b442285270a69 0x1bc03b80390a06)) (q (w 0x184c001806b07ca 0x1c2f1800b05ce 0x189c00880d70e7e 0x46009800b000a) (w 0x173c00785bb0171 0xf0c0088065010e 0x2c31185e30026 0x204012400f800e))) (q (q (w 0x20fc00d86d705a2 0x1e3c30e83b5128a 0xb9c0ae8535100e 0x145421c800f0bf2) (w 0x2c002862708f2 0x184c00680070c46 0x189c00c8622801b 0x3414f800f000a)) (q (w 0x3c37f80070016 0x2401e4005801a 0xc01880170092 0x14279803f0c26) (w 0x401540098016 0x14005862306ee 0x82000c0070012 0x430386130006)))) (q (q (w 0x1ffc01a85ce8007 0x1214021861d0b7a 0x1ec2f186230006 0x1c31580010c0e) (w 0x60008606800b 0xddc00083cd0c59 0x1c00280030c46 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h44 h48 h56 h58 h59 h63 h64 h78 h79 h92 h100 h112 h120 h122 h127 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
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
  have u84 := (R (R (R Z4033 u20 20) u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2721192 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1143 21),(R u48 Z2330 48),Z4072⟩,⟨(R Z349 u69 69),(R Z1391 u92 92),(R u56 (R u36 Z2653 36) 56),(R Z349 u69 69)⟩,⟨(R u79 Z551 79),Z1656,(R (R Z3100 u92 92) u122 122),(R u79 Z551 79)⟩,⟨(R u84 Z922 84),(R u101 Z1998 101),Z3525,(R u84 Z922 84)⟩⟩,⟨⟨(R u65 Z67 65),(R u56 Z1191 56),(R u48 Z2383 48),Z4146⟩,⟨Z462,Z1507,Z2770,Z462⟩,⟨Z606,Z1765,Z3186,Z606⟩,⟨(R u84 Z970 84),(R u121 Z2100 121),Z3670,(R u84 Z970 84)⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1242 57),(R (R Z2562 u58 58) u178 178),(R u65 Z127 65)⟩,⟨(R u78 Z496 78),Z1541,(R u56 Z2872 56),(R u78 Z496 78)⟩,⟨(R u78 Z722 78),(R (R (R u36 Z1842 36) u44 44) u164 164),Z3322,(R u78 Z722 78)⟩,⟨(R (R u84 Z1039 84) u92 92),(R Z2169 u122 122),Z3871,(R (R u84 Z1039 84) u92 92)⟩⟩,⟨⟨(R u84 Z179 84),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2616 u59 59) u179 179),(R u84 Z179 84)⟩,⟨Z522,(R u79 Z1591 79),(R u121 Z2939 121),Z522⟩,⟨(R (R Z798 u14 14) u15 15),(R u101 Z1936 101),Z3471,(R (R Z798 u14 14) u15 15)⟩,⟨(R u85 Z1104 85),Z2253,Z3938,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1157 85),(R u48 Z2341 48),Z4114⟩,⟨Z402,(R u21 Z1449 21),(R u36 Z2661 36),Z402⟩,⟨(R u79 Z557 79),(R u36 Z1723 36),(R u57 Z3111 57),(R u79 Z557 79)⟩,⟨Z926,(R (R (R Z2062 u100 100) u112 112) u120 120),Z3608,Z926⟩⟩,⟨⟨(R u65 Z71 65),(R u56 Z1202 56),(R u79 Z2426 79),Z4165⟩,⟨Z474,Z1518,Z2797,Z474⟩,⟨(R Z614 u92 92),(R u36 Z1774 36),(R Z3205 u122 122),(R Z614 u92 92)⟩,⟨(R Z988 u81 81),Z2135,Z3752,(R Z988 u81 81)⟩⟩,⟨⟨Z139,(R u121 Z1265 121),Z2577,Z139⟩,⟨Z500,(R u78 Z1545 78),(R (R (R u56 (R Z2885 u40 40) 56) u64 64) u184 184),Z500⟩,⟨(R u79 Z761 79),(R u101 Z1889 101),Z3328,(R u79 Z761 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3908,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z1338 u92 92) u122 122),Z2636,(R u78 Z284 78)⟩,⟨(R Z534 u15 15),Z1609,(R u121 Z2943 121),(R Z534 u15 15)⟩,⟨(R u79 Z808 79),(R u101 Z1941 101),Z3491,(R u79 Z808 79)⟩,⟨(R u85 Z1109 85),(R (R Z2271 u100 100) u112 112),(R (R Z4049 u63 63) u127 127),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1167 85),Z2361,Z4122⟩,⟨(R u1 Z408 1),(R u85 Z1475 85),(R u84 Z2682 84),(R u1 Z408 1)⟩,⟨Z567,(R u36 Z1728 36),(R u121 Z3138 121),Z567⟩,⟨Z936,(R u57 Z2070 57),Z3635,Z936⟩⟩,⟨⟨(R u1 Z91 1),Z1216,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),(R u1 Z91 1)⟩,⟨(R Z481 u14 14),Z1530,(R (R Z2803 u117 117) u120 120),(R Z481 u14 14)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1791 u33 33),Z3303,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u84 Z1021 84),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3816,(R u84 Z1021 84)⟩⟩,⟨⟨(R u36 Z154 36),(R u121 Z1277 121),(R Z2589 u122 122),(R u36 Z154 36)⟩,⟨(R u78 Z504 78),Z1558,(R u57 Z2926 57),(R u78 Z504 78)⟩,⟨(R u79 Z773 79),Z1905,Z3415,(R u79 Z773 79)⟩,⟨Z1076,Z2205,Z3923,Z1076⟩⟩,⟨⟨(R u78 Z293 78),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2644,(R u78 Z293 78)⟩,⟨Z542,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z3028 121),Z542⟩,⟨(R u78 Z815 78),(R u37 Z1972 37),Z3501,(R u78 Z815 78)⟩,⟨Z1128,(R u37 Z2281 37),Z4057,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1171 85),(R u78 Z2374 78),Z4130⟩,⟨(R u65 Z437 65),Z1496,(R u56 Z2764 56),(R u65 Z437 65)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1756,(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R (R Z959 u17 17) u20 20),(R u57 Z2083 57),Z3663,(R (R Z959 u17 17) u20 20)⟩⟩,⟨⟨(R u1 Z104 1),(R u84 Z1225 84),(R u57 Z2490 57),(R u1 Z104 1)⟩,⟨Z489,Z1537,(R u56 Z2816 56),Z489⟩,⟨(R u78 Z718 78),(R (R Z1813 u97 97) u100 100),Z3317,(R u78 Z718 78)⟩,⟨(R u84 Z1031 84),(R Z2164 u122 122),Z3825,(R u84 Z1031 84)⟩⟩,⟨⟨Z172,Z1296,Z2594,Z172⟩,⟨Z515,(R u79 Z1582 79),(R u121 Z2935 121),Z515⟩,⟨Z794,(R u101 Z1932 101),Z3424,Z794⟩,⟨(R u21 Z1081 21),Z2220,Z3930,(R u21 Z1081 21)⟩⟩,⟨⟨(R u79 Z335 79),Z1384,(R u56 Z2648 56),(R u79 Z335 79)⟩,⟨Z546,Z1647,(R u121 Z3041 121),Z546⟩,⟨Z901,(R u101 Z1988 101),Z3519,Z901⟩,⟨(R u21 Z1133 21),(R u101 Z2304 101),(R (R Z4064 u63 63) u127 127),(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1144 21),(R u48 Z2332 48),Z4076⟩,⟨Z370,(R Z1392 u92 92),(R u36 Z2655 36),Z370⟩,⟨Z554,(R Z1657 u92 92),(R (R Z3101 u92 92) u122 122),Z554⟩,⟨(R u84 Z923 84),(R u101 Z2000 101),Z3546,(R u84 Z923 84)⟩⟩,⟨⟨(R u65 Z68 65),(R u56 Z1192 56),(R u48 Z2387 48),(R (R Z4147 u63 63) u127 127)⟩,⟨Z463,Z1511,Z2771,Z463⟩,⟨Z609,(R u36 Z1770 36),Z3198,Z609⟩,⟨(R u84 Z971 84),(R u121 Z2102 121),Z3703,(R u84 Z971 84)⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1245 57),(R (R Z2563 u58 58) u178 178),(R u65 Z128 65)⟩,⟨(R u78 Z497 78),(R u78 Z1542 78),(R (R (R u56 (R Z2880 u40 40) 56) u64 64) u184 184),(R u78 Z497 78)⟩,⟨(R u78 Z723 78),(R (R (R (R u36 Z1843 36) u40 40) u44 44) u164 164),Z3323,(R u78 Z723 78)⟩,⟨(R (R u84 Z1040 84) u92 92),Z2170,Z3902,(R (R u84 Z1040 84) u92 92)⟩⟩,⟨⟨(R u84 Z181 84),Z1331,(R (R Z2618 u59 59) u179 179),(R u84 Z181 84)⟩,⟨Z528,(R u79 Z1596 79),(R u121 Z2940 121),Z528⟩,⟨(R u79 (R u78 Z804 78) 79),(R u101 Z1937 101),Z3475,(R u79 (R u78 Z804 78) 79)⟩,⟨(R u85 Z1106 85),Z2259,(R (R Z3939 u63 63) u127 127),(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1158 85),(R u48 Z2343 48),Z4116⟩,⟨Z403,(R u21 Z1452 21),(R u56 (R u36 Z2664 36) 56),Z403⟩,⟨Z558,(R u36 Z1724 36),(R u57 Z3112 57),Z558⟩,⟨Z927,(R (R (R Z2063 u100 100) u112 112) u120 120),Z3610,Z927⟩⟩,⟨⟨Z87,(R Z1203 u20 20),(R (R Z2429 u112 112) u127 127),(R (R Z4166 u63 63) u127 127)⟩,⟨Z475,(R Z1524 u14 14),Z2799,Z475⟩,⟨(R Z615 u92 92),(R u36 Z1775 36),(R Z3207 u122 122),(R Z615 u92 92)⟩,⟨(R u84 Z1016 84),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3756,(R u84 Z1016 84)⟩⟩,⟨⟨Z141,(R u121 Z1268 121),Z2583,Z141⟩,⟨Z501,(R u78 Z1546 78),(R u57 Z2923 57),Z501⟩,⟨(R u79 Z762 79),(R u101 Z1891 101),Z3352,(R u79 Z762 79)⟩,⟨(R u85 Z1060 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3911,(R u85 Z1060 85)⟩⟩,⟨⟨Z285,(R Z1339 u122 122),Z2641,Z285⟩,⟨(R Z538 u15 15),Z1614,(R u121 Z2944 121),(R Z538 u15 15)⟩,⟨(R u79 Z809 79),Z1958,Z3495,(R u79 Z809 79)⟩,⟨(R u85 Z1110 85),(R (R Z2274 u100 100) u112 112),Z4050,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1168 85),(R u78 Z2362 78),(R (R Z4123 u63 63) u127 127)⟩,⟨(R u1 Z414 1),(R u85 Z1487 85),(R u84 Z2688 84),(R u1 Z414 1)⟩,⟨Z570,Z1729,(R (R Z3155 u117 117) u127 127),Z570⟩,⟨Z954,(R u57 Z2074 57),Z3641,Z954⟩⟩,⟨⟨(R u1 Z92 1),(R u84 Z1219 84),(R (R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64) u176 176),(R u1 Z92 1)⟩,⟨(R Z484 u14 14),(R u78 Z1532 78),Z2806,(R Z484 u14 14)⟩,⟨(R u79 (R u78 Z645 78) 79),Z1808,(R (R (R Z3311 u112 112) u120 120) u127 127),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u84 Z1022 84),Z2154,Z3817,(R u84 Z1022 84)⟩⟩,⟨⟨(R u36 Z156 36),(R u121 Z1280 121),(R Z2591 u122 122),(R u36 Z156 36)⟩,⟨Z505,(R (R Z1577 u15 15) u63 63),(R u57 Z2927 57),Z505⟩,⟨(R u79 Z774 79),(R u37 Z1910 37),Z3417,(R u79 Z774 79)⟩,⟨(R u21 Z1077 21),Z2217,Z3924,(R u21 Z1077 21)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2645,(R Z296 u69 69)⟩,⟨(R u79 Z543 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z3029 121),(R u79 Z543 79)⟩,⟨(R u78 Z817 78),(R u101 Z1985 101),Z3505,(R u78 Z817 78)⟩,⟨Z1129,(R u37 Z2284 37),Z4058,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1180,(R u78 Z2375 78),Z4131⟩,⟨(R u65 Z449 65),Z1500,(R u56 Z2765 56),(R u65 Z449 65)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1758,(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u84 Z967 84),(R Z2086 u33 33),Z3665,(R u84 Z967 84)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1232 u120 120),(R (R (R Z2511 u17 17) u33 33) u53 53),(R u65 Z116 65)⟩,⟨(R u78 Z491 78),(R u78 Z1538 78),(R (R Z2832 u53 53) u63 63),(R u78 Z491 78)⟩,⟨(R u78 Z719 78),(R (R Z1814 u97 97) u100 100),Z3318,(R u78 Z719 78)⟩,⟨(R (R u84 Z1036 84) u92 92),(R Z2166 u122 122),Z3854,(R (R u84 Z1036 84) u92 92)⟩⟩,⟨⟨(R u84 Z173 84),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2607,(R u84 Z173 84)⟩,⟨Z516,Z1584,(R u121 Z2936 121),Z516⟩,⟨(R u48 Z795 48),(R u101 Z1933 101),Z3427,(R u48 Z795 48)⟩,⟨(R u21 Z1083 21),Z2221,Z3932,(R u21 Z1083 21)⟩⟩,⟨⟨Z336,(R Z1388 u92 92),Z2649,Z336⟩,⟨Z547,Z1652,Z3052,Z547⟩,⟨(R (R Z906 u17 17) u20 20),(R u101 Z1995 101),Z3521,(R (R Z906 u17 17) u20 20)⟩,⟨(R u21 Z1140 21),(R u101 Z2317 101),Z4068,(R u21 Z1140 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1154 u151 151),Z2335,Z4077⟩,⟨Z400,Z1393,(R u56 Z2658 56),Z400⟩,⟨(R u79 Z555 79),(R Z1658 u92 92),(R (R Z3102 u92 92) u122 122),(R u79 Z555 79)⟩,⟨(R u84 Z924 84),Z2009,Z3602,(R u84 Z924 84)⟩⟩,⟨⟨(R u65 Z69 65),Z1196,(R (R Z2408 u15 15) u63 63),Z4152⟩,⟨Z469,Z1513,(R Z2778 u53 53),Z469⟩,⟨(R Z612 u92 92),(R u36 Z1771 36),Z3199,(R Z612 u92 92)⟩,⟨(R u84 Z972 84),(R u121 Z2106 121),Z3745,(R u84 Z972 84)⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1248 57),(R (R Z2565 u58 58) u178 178),(R u65 Z129 65)⟩,⟨(R u78 Z498 78),(R u78 Z1543 78),(R (R (R u56 (R Z2883 u40 40) 56) u64 64) u184 184),(R u78 Z498 78)⟩,⟨(R u79 Z751 79),(R (R (R (R u36 Z1844 36) u40 40) u44 44) u164 164),Z3325,(R u79 Z751 79)⟩,⟨(R (R u84 Z1041 84) u92 92),Z2188,Z3903,(R (R u84 Z1041 84) u92 92)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1336 u92 92) u122 122),(R (R Z2619 u59 59) u179 179),(R u84 Z184 84)⟩,⟨Z532,(R Z1601 u127 127),(R u121 Z2941 121),Z532⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1938 101),Z3488,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 Z1107 85),Z2265,Z4034,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1159 85),Z2346,Z4117⟩,⟨Z404,(R u21 Z1456 21),Z2675,Z404⟩,⟨Z565,(R u36 Z1726 36),(R (R Z3129 u53 53) u63 63),Z565⟩,⟨Z929,Z2064,Z3613,Z929⟩⟩,⟨⟨Z88,(R u84 Z1213 84),(R u48 Z2439 48),(R (R Z4167 u63 63) u127 127)⟩,⟨Z479,Z1527,(R (R Z2800 u117 117) u120 120),Z479⟩,⟨(R Z616 u92 92),Z1782,(R Z3209 u122 122),(R Z616 u92 92)⟩,⟨(R u84 Z1018 84),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3757,(R u84 Z1018 84)⟩⟩,⟨⟨(R u36 Z148 36),(R u121 Z1271 121),Z2586,(R u36 Z148 36)⟩,⟨(R u78 Z502 78),Z1553,(R u57 Z2924 57),(R u78 Z502 78)⟩,⟨(R u79 Z771 79),(R u101 Z1895 101),Z3359,(R u79 Z771 79)⟩,⟨(R u85 Z1066 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3915,(R u85 Z1066 85)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z1340 u92 92) u122 122),Z2642,(R u78 Z287 78)⟩,⟨(R u79 Z539 79),Z1620,(R (R u121 Z2945 121) u122 122),(R u79 Z539 79)⟩,⟨(R u79 Z811 79),(R u37 Z1969 37),Z3496,(R u79 Z811 79)⟩,⟨(R u85 Z1111 85),(R (R Z2275 u100 100) u112 112),Z4054,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1169 85),(R u78 Z2365 78),Z4125⟩,⟨(R Z429 u137 137),(R u85 Z1490 85),(R (R Z2694 u100 100) u120 120),(R Z429 u137 137)⟩,⟨Z576,(R Z1737 u33 33),Z3158,Z576⟩,⟨Z956,(R u57 Z2076 57),Z3645,Z956⟩⟩,⟨⟨(R u1 Z102 1),(R u84 Z1220 84),(R (R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64) u176 176),(R u1 Z102 1)⟩,⟨(R u78 Z486 78),Z1533,(R u56 Z2812 56),(R u78 Z486 78)⟩,⟨(R u79 (R u78 Z647 78) 79),Z1809,(R (R (R Z3314 u112 112) u120 120) u127 127),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u84 Z1025 84),Z2156,Z3820,(R u84 Z1025 84)⟩⟩,⟨⟨(R u36 Z159 36),(R Z1282 u81 81),(R Z2592 u122 122),(R u36 Z159 36)⟩,⟨Z509,(R (R Z1579 u15 15) u63 63),(R u57 Z2928 57),Z509⟩,⟨(R u79 Z775 79),(R u37 Z1911 37),Z3418,(R u79 Z775 79)⟩,⟨(R u21 Z1078 21),Z2218,Z3925,(R u21 Z1078 21)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2646,(R u79 Z331 79)⟩,⟨(R u79 Z544 79),Z1636,(R u121 Z3039 121),(R u79 Z544 79)⟩,⟨Z883,(R u101 Z1986 101),Z3506,Z883⟩,⟨(R u21 Z1130 21),(R u37 Z2287 37),Z4062,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1182,(R Z2376 u112 112),(R (R Z4132 u63 63) u127 127)⟩,⟨Z455,Z1501,(R u56 Z2767 56),Z455⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1760 u97 97) u100 100),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u84 Z968 84),(R u121 Z2093 121),Z3666,(R u84 Z968 84)⟩⟩,⟨⟨(R u65 Z117 65),Z1235,(R u121 Z2516 121),(R u65 Z117 65)⟩,⟨(R u78 Z492 78),Z1539,Z2851,(R u78 Z492 78)⟩,⟨(R u78 Z720 78),(R u36 Z1822 36),Z3319,(R u78 Z720 78)⟩,⟨(R (R u84 Z1037 84) u92 92),(R Z2167 u122 122),Z3866,(R (R u84 Z1037 84) u92 92)⟩⟩,⟨⟨(R u84 Z175 84),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2610,(R u84 Z175 84)⟩,⟨Z520,(R u79 Z1585 79),(R u121 Z2937 121),Z520⟩,⟨(R u48 Z796 48),(R u101 Z1934 101),Z3443,(R u48 Z796 48)⟩,⟨(R u21 Z1085 21),Z2222,Z3933,(R u21 Z1085 21)⟩⟩,⟨⟨(R u79 Z343 79),(R Z1389 u92 92),(R u36 Z2650 36),(R u79 Z343 79)⟩,⟨Z548,(R Z1653 u92 92),Z3095,Z548⟩,⟨(R u84 Z920 84),(R u101 Z1996 101),Z3522,(R u84 Z920 84)⟩,⟨(R u21 Z1141 21),Z2325,Z4069,(R u21 Z1141 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1156 85),(R u48 Z2340 48),(R (R Z4078 u63 63) u127 127)⟩,⟨Z401,Z1447,(R u56 (R u36 Z2659 36) 56),Z401⟩,⟨(R u79 Z556 79),Z1712,Z3105,(R u79 Z556 79)⟩,⟨(R u84 Z925 84),(R (R (R Z2058 u100 100) u112 112) u120 120),Z3604,(R u84 Z925 84)⟩⟩,⟨⟨(R u65 Z70 65),(R u56 Z1197 56),(R u79 Z2421 79),(R (R Z4153 u63 63) u127 127)⟩,⟨Z473,Z1515,Z2796,Z473⟩,⟨Z613,(R u36 Z1773 36),Z3200,Z613⟩,⟨Z980,Z2117,Z3746,Z980⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1251 57),(R (R Z2567 u58 58) u178 178),(R u65 Z130 65)⟩,⟨Z499,Z1544,(R (R (R u56 (R Z2884 u40 40) 56) u64 64) u184 184),Z499⟩,⟨(R u79 Z759 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3327,(R u79 Z759 79)⟩,⟨(R u21 Z1046 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3907,(R u21 Z1046 21)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z1337 u92 92) u122 122),Z2630,(R Z189 u100 100)⟩,⟨(R Z533 u15 15),Z1606,(R u121 Z2942 121),(R Z533 u15 15)⟩,⟨(R u79 (R u78 Z806 78) 79),(R u101 Z1940 101),Z3489,(R u79 (R u78 Z806 78) 79)⟩,⟨(R u85 Z1108 85),(R (R Z2270 u100 100) u112 112),Z4035,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1166 85),(R Z2354 u14 14),Z4121⟩,⟨Z405,(R u21 Z1461 21),(R u84 Z2677 84),Z405⟩,⟨Z566,(R u36 Z1727 36),(R u121 Z3137 121),Z566⟩,⟨(R Z934 u81 81),(R u57 Z2067 57),Z3632,(R Z934 u81 81)⟩⟩,⟨⟨(R u1 Z90 1),(R u84 Z1214 84),(R (R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64) u176 176),(R u1 Z90 1)⟩,⟨(R Z480 u14 14),(R u78 Z1529 78),(R (R Z2802 u117 117) u120 120),(R Z480 u14 14)⟩,⟨(R Z617 u92 92),Z1785,(R Z3210 u122 122),(R Z617 u92 92)⟩,⟨(R u84 Z1019 84),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3773,(R u84 Z1019 84)⟩⟩,⟨⟨(R u36 Z150 36),(R u121 Z1274 121),(R Z2588 u122 122),(R u36 Z150 36)⟩,⟨(R u78 Z503 78),Z1554,(R u57 Z2925 57),(R u78 Z503 78)⟩,⟨(R u79 Z772 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3412,(R u79 Z772 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2202,(R (R Z3917 u63 63) u127 127),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u78 Z288 78),Z1341,Z2643,(R u78 Z288 78)⟩,⟨Z541,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z3027 121),Z541⟩,⟨(R u78 Z814 78),(R u37 Z1970 37),Z3500,(R u78 Z814 78)⟩,⟨(R u85 Z1112 85),(R u37 Z2278 37),Z4055,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1170 85),(R u78 Z2373 78),Z4126⟩,⟨(R u65 Z434 65),(R u85 Z1493 85),Z2753,(R u65 Z434 65)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1755,Z3178,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R (R Z957 u17 17) u20 20),(R u57 Z2080 57),Z3661,(R (R Z957 u17 17) u20 20)⟩⟩,⟨⟨(R u1 Z103 1),Z1222,Z2488,(R u1 Z103 1)⟩,⟨Z488,(R u78 Z1536 78),(R u56 Z2813 56),Z488⟩,⟨(R u79 (R u78 Z648 78) 79),Z1811,(R (R (R Z3315 u112 112) u120 120) u127 127),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u84 Z1028 84),Z2158,Z3823,(R u84 Z1028 84)⟩⟩,⟨⟨(R Z162 u20 20),Z1288,(R Z2593 u122 122),(R Z162 u20 20)⟩,⟨Z512,Z1580,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z512⟩,⟨Z777,(R u37 Z1913 37),Z3420,Z777⟩,⟨(R u21 Z1080 21),Z2219,Z3929,(R u21 Z1080 21)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2647,(R u79 Z334 79)⟩,⟨(R u79 Z545 79),Z1641,(R u121 Z3040 121),(R u79 Z545 79)⟩,⟨Z900,(R u101 Z1987 101),Z3517,Z900⟩,⟨(R u21 Z1131 21),(R u37 Z2291 37),Z4063,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1190,Z2382,Z4141⟩,⟨Z459,Z1504,(R u56 Z2768 56),Z459⟩,⟨Z600,(R (R Z1761 u97 97) u100 100),(R (R (R Z3184 u58 58) u64 64) u190 190),Z600⟩,⟨(R u84 Z969 84),(R u121 Z2096 121),Z3668,(R u84 Z969 84)⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1239 57),Z2541,(R u65 Z118 65)⟩,⟨Z495,(R u78 Z1540 78),(R (R (R Z2856 u117 117) u120 120) u127 127),Z495⟩,⟨(R u78 Z721 78),(R (R (R (R u36 Z1839 36) u40 40) u44 44) u164 164),Z3321,(R u78 Z721 78)⟩,⟨(R u84 Z1038 84),(R Z2168 u122 122),Z3868,(R u84 Z1038 84)⟩⟩,⟨⟨Z178,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2615 u59 59) u179 179),Z178⟩,⟨Z521,(R u79 Z1587 79),(R u121 Z2938 121),Z521⟩,⟨(R u48 Z797 48),(R u101 Z1935 101),Z3449,(R u48 Z797 48)⟩,⟨(R u85 Z1103 85),Z2252,Z3937,(R u85 Z1103 85)⟩⟩,⟨⟨(R u79 Z346 79),(R Z1390 u92 92),(R u56 Z2652 56),(R u79 Z346 79)⟩,⟨(R u79 Z550 79),(R Z1655 u92 92),(R Z3099 u122 122),(R u79 Z550 79)⟩,⟨(R u84 Z921 84),(R u101 Z1997 101),Z3524,(R u84 Z921 84)⟩,⟨(R u21 Z1142 21),Z2329,Z4071,(R u21 Z1142 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
