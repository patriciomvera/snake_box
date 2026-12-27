import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15771828248) (lf 57349) (lf 57349)) (lf 8560081976655523119240) (lf 14027432077) (lf 137454121795762)) (node (node (lf 1171471) (lf 12080144436) (lf 1171471) (lf 1171471)) (lf 97318524493969) (lf 14430036119) (lf 1144050660901912768)) (node (node (lf 14429642899) (lf 139653278580836) (lf 14429642899) (lf 14429642899)) (lf 136902151184553) (lf 1859683) (lf 3522869)) (node (lf 1335331) (lf 1597507) (lf 68726792429645) (lf 3539303))) (node (node (node (lf 4630814725) (lf 10469859356) (lf 4630814725) (lf 4630814725)) (lf 1417261) (lf 16040730831) (lf 9372081034554964132026)) (node (node (lf 7674566190327676371080) (lf 125357211287616) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8855234388183685070992) (lf 14967070875) (lf 3547567)) (node (node (lf 1270046982634954770) (lf 138554572243056) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 68723839311931) (lf 1062977070778040484) (lf 3342661)) (node (lf 29140078338053) (lf 125907840311429) (lf 9298226494919463764140) (lf 3473779))) (node (node (node (lf 11208302727) (lf 14362632278) (lf 11208302727) (lf 11208302727)) (lf 8707709976289488437388) (lf 62128917192721) (lf 2089087)) (node (node (lf 15944596496389) (lf 1597547) (lf 15944596496389) (lf 15944596496389)) (lf 1387141674136010772) (lf 139103053766813) (lf 3424537)) (node (lf 8117288054694580748428) (lf 106115557187741) (lf 1071984270166999206) (lf 3408215)) (node (lf 8412490009117514285188) (lf 1035945575865442498) (lf 140203773452495) (lf 3473791))) (node (node (node (lf 756688309476966532) (lf 17046986878) (lf 756688309476966532) (lf 756688309476966532)) (lf 1450033) (lf 1728659) (lf 17114734785)) (node (node (lf 10537312389) (lf 138552827412566) (lf 10537312389) (lf 10537312389)) (lf 101167016493206) (lf 140202699579599) (lf 3457321)) (node (lf 10805813393) (lf 9298023808194401697948) (lf 1117024664621449384) (lf 3490145)) (node (lf 8486285992611741450374) (lf 1925325) (lf 16175194345) (lf 16644177936)))) (node (node (node (node (lf 1204357) (lf 139648178307096) (lf 1204357) (lf 1204357)) (lf 385069) (lf 15906480269) (lf 2056315)) (node (node (lf 113809185431687) (lf 125356405981236) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849681) (lf 2040023) (lf 3195139)) (node (node (lf 14429642887) (lf 16644882534) (lf 14429642887) (lf 14429642887)) (lf 1531963) (lf 8634112179769926238370) (lf 3309887)) (node (lf 811043) (lf 811075) (lf 110016824881924623630434348) (lf 3211631))) (node (node (node (lf 13221568645) (lf 138548935098396) (lf 13221568645) (lf 13221568645)) (lf 7315234853) (lf 13893165199) (lf 1711436586065690684)) (node (node (lf 7674638256168252833928) (lf 131954281152576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959857203) (lf 68725987057755) (lf 3440913)) (node (node (lf 12550627475) (lf 139654889193596) (lf 12550627475) (lf 12550627475)) (lf 35738221977645) (lf 1892455) (lf 3457353)) (node (lf 88255274414894044026257412) (lf 5839118407) (lf 62129856897071) (lf 3219847))) (node (node (node (lf 11208417415) (lf 15302156388) (lf 11208417415) (lf 11208417415)) (lf 7449485359) (lf 132506252353741) (lf 210015244632126)) (node (node (lf 10182836931262867980292) (lf 2031811) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 103916265447573) (lf 139103322218653) (lf 3195163)) (node (lf 8117414157133615890572) (lf 139100906021021) (lf 132506789404901) (lf 3539287)) (node (lf 56628003282983) (lf 180325276237892) (lf 8855513644349823500462) (lf 85771570872336))) (node (node (node (lf 86321394720901) (lf 13087604776) (lf 86321394720901) (lf 86321394720901)) (lf 35737416605737) (lf 1728661) (lf 16980582593)) (node (node (lf 1237015) (lf 15033262176) (lf 1237015) (lf 1237015)) (lf 12416622761) (lf 9371954918371161194702) (lf 3195179)) (node (lf 12953329817) (lf 69823350956079) (lf 1007723) (lf 3309923)) (node (lf 1333091880732508196) (lf 1794243) (lf 1007699) (lf 10200834072)))) (node (node (node (node (lf 1335431) (lf 98966515908636) (lf 1335431) (lf 1335431)) (lf 1417379) (lf 7449747535) (lf 8523833435)) (node (node (lf 13892706439) (lf 131953475846196) (lf 13892706439) (lf 13892706439)) (lf 106114751766673) (lf 1843353) (lf 3260675)) (node (node (lf 153933305790484) (lf 16108052592) (lf 153933305790484) (lf 153933305790484)) (lf 12685107355) (lf 1603340847750594628) (lf 3440961)) (node (lf 1859747) (lf 1859779) (lf 139104396091597) (lf 3375473))) (node (node (node (lf 11074183301) (lf 12080021539) (lf 11074183301) (lf 11074183301)) (lf 11879686285) (lf 1712209) (lf 16980599005)) (node (node (lf 10403094675) (lf 14362001475) (lf 10403094675) (lf 10403094675)) (lf 12148170899) (lf 53332555702301) (lf 3277077)) (node (lf 1286173) (lf 68723839311917) (lf 1612345298024710182) (lf 3195211)) (node (lf 99517145063557) (lf 6912794631) (lf 69826438291503) (lf 3441021))) (node (node (node (lf 84122371432583) (lf 1925283) (lf 84122371432583) (lf 84122371432583)) (lf 7449600047) (lf 1080987069898670284) (lf 17114833145)) (node (node (lf 10537312403) (lf 17047249022) (lf 10537312403) (lf 10537312403)) (lf 828761849185206420) (lf 139103053652125) (lf 3309861)) (node (lf 10805764239) (lf 106115557073053) (lf 132506789404841) (lf 3277149)) (node (lf 11745435815) (lf 22012362820) (lf 62129856946257) (lf 105562780467216))) (node (node (node (lf 112710479126669) (lf 126455112319016) (lf 112710479126669) (lf 112710479126669)) (lf 35737416572945) (lf 120960373522580) (lf 16712081633)) (node (node (lf 1252047976952643590) (lf 138553498501216) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 12953526425) (lf 23623114832) (lf 3326251)) (node (lf 88521223381137) (lf 35738356260913) (lf 2056427) (lf 3457381)) (node (lf 162730942472228) (lf 5436448837) (lf 679987) (lf 105563317338136)))) (node (node (node (node (lf 873787397950718084) (lf 117658213859356) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532079) (lf 7449731087) (lf 16980598971)) (node (node (lf 1225005488064806924) (lf 12885450816) (lf 1225005488064806924) (lf 1225005488064806924)) (lf 132504104607913) (lf 6241869907) (lf 3350935)) (node (node (lf 12416393365) (lf 16913358972) (lf 12416393365) (lf 12416393365)) (lf 1126003273486450842) (lf 125909316706469) (lf 3547567)) (node (lf 55528357437477) (lf 6778560517) (lf 130307497500845) (lf 3482023))) (node (node (node (lf 2617434119) (lf 1597475) (lf 2617434119) (lf 2617434119)) (lf 15906218149) (lf 7583965261) (lf 16980484317)) (node (node (lf 1220629) (lf 15301640259) (lf 1220629) (lf 1220629)) (lf 33538661720085) (lf 12839492372788972978204) (lf 3277079)) (node (lf 10478164998020038557708) (lf 68723570810909) (lf 128108608413863) (lf 3342667)) (node (lf 125905692565637) (lf 127008023109831) (lf 110621361574202983892762670) (lf 3359103))) (node (node (node (lf 92918464454789) (lf 2031779) (lf 92918464454789) (lf 92918464454789)) (lf 11745419407) (lf 6107619411) (lf 17114800369)) (node (node (lf 99516071190661) (lf 14362173526) (lf 99516071190661) (lf 99516071190661)) (lf 12416508055) (lf 17114603743) (lf 3326247)) (node (lf 122056529363086) (lf 139100905971869) (lf 136904835899561) (lf 3375457)) (node (lf 127004935774343) (lf 12175328519692063703106) (lf 13577312605488510795824) (lf 125353990062096))) (node (node (node (lf 112711552835717) (lf 16644374568) (lf 112711552835717) (lf 112711552835717)) (lf 91880723694654925561987088) (lf 1540278906820018198) (lf 1144052860462170336)) (node (node (lf 10268893319) (lf 15772450916) (lf 10268893319) (lf 10268893319)) (lf 16711622809) (lf 15101305041) (lf 3391797)) (node (lf 123708011454621) (lf 175926223011888) (lf 62129722662957) (lf 3408231)) (node (lf 128105521160359) (lf 7315497029) (lf 2056371) (lf 123155503644696))))) (node (node (node (node (node (lf 155653) (lf 131951596797976) (lf 155653) (lf 155653)) (lf 8560118005452542083208) (lf 15906480325) (lf 2040041)) (node (node (lf 1216014783430647814) (lf 13087703092) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 132503030849705) (lf 122609976533143) (lf 1135043461647171776)) (node (node (lf 1237127) (lf 15435915366) (lf 1237127) (lf 1237127)) (lf 136902151184537) (lf 6913040483) (lf 3277117)) (node (lf 303139) (lf 565315) (lf 68726792429613) (lf 3178861))) (node (node (node (lf 9463472261) (lf 15771861020) (lf 9463472261) (lf 9463472261)) (lf 3288703013) (lf 14027448463) (lf 2072701)) (node (node (lf 7674638247921714299016) (lf 126456722931776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855301943827497287824) (lf 16846119067) (lf 3383707)) (node (node (lf 10537361555) (lf 139654083887216) (lf 10537361555) (lf 10537361555)) (lf 33539064504349) (lf 1044961022799544484) (lf 3375433)) (node (lf 55528894341157) (lf 15369543813) (lf 1957999) (lf 3252619))) (node (node (node (lf 13355786375) (lf 15033172003) (lf 13355786375) (lf 13355786375)) (lf 1433647) (lf 101553901350691461298487312) (lf 210015244730478)) (node (node (lf 29139004497941) (lf 16107044931) (lf 29139004497941) (lf 29139004497941)) (lf 103915996995749) (lf 15101305037) (lf 3473689)) (node (lf 8117414157133615939732) (lf 139101174472891) (lf 1044962122311188646) (lf 3424599)) (node (lf 8412526037914533249156) (lf 963883583311200390) (lf 140203773452463) (lf 3506559))) (node (node (node (lf 756688309946753158) (lf 98967321215016) (lf 756688309946753158) (lf 756688309946753158)) (lf 35737416622121) (lf 14698602707) (lf 17114603713)) (node (node (lf 12147990677) (lf 139652339056726) (lf 12147990677) (lf 12147990677)) (lf 12349390998) (lf 14967038159) (lf 3506473)) (node (lf 12953329821) (lf 9298023808194401632412) (lf 893035) (lf 3514795)) (node (lf 1384489) (lf 1695939) (lf 16175194321) (lf 138548129792016)))) (node (node (node (node (lf 1335429) (lf 10469269532) (lf 1335429) (lf 1335429)) (lf 483373) (lf 8707854109071898083468) (lf 8523849851)) (node (node (lf 11745239183) (lf 126455917625396) (lf 11745239183) (lf 11745239183)) (lf 106114751766697) (lf 1761433) (lf 3219847)) (node (node (lf 1253401) (lf 138553901154406) (lf 1253401) (lf 1253401)) (lf 4228358203) (lf 1876069) (lf 3350935)) (node (lf 1351843) (lf 1614019) (lf 139104396091621) (lf 3244399))) (node (node (node (lf 10000375941) (lf 139648446742556) (lf 10000375941) (lf 10000375941)) (lf 7315365933) (lf 14966972559) (lf 1711436586065559612)) (node (node (lf 1204243) (lf 16644571200) (lf 1204243) (lf 1204243)) (lf 3557187603) (lf 53332555816989) (lf 3457297)) (node (lf 14698111123) (lf 35738221977629) (lf 61029808136231) (lf 3490121)) (node (lf 99517413531813) (lf 6912860231) (lf 69826572574799) (lf 3375485))) (node (node (node (lf 13355901063) (lf 15435874339) (lf 13355901063) (lf 13355901063)) (lf 4228243495) (lf 123709085556881) (lf 17114816751)) (node (node (lf 99516071190675) (lf 16912449603) (lf 99516071190675) (lf 99516071190675)) (lf 101716973625493) (lf 16980353229) (lf 3391773)) (node (lf 10805797015) (lf 106115557138605) (lf 136904835916005) (lf 3359067)) (node (lf 56627600613383) (lf 180325276237892) (lf 9372026984762365821102) (lf 10939924496))) (node (node (node (lf 95117487743109) (lf 117659019165736) (lf 95117487743109) (lf 95117487743109)) (lf 62125695672361) (lf 1810629) (lf 16980517089)) (node (node (lf 47830433718291) (lf 15772418144) (lf 47830433718291) (lf 47830433718291)) (lf 12416622745) (lf 1843297) (lf 3244331)) (node (lf 12953329809) (lf 1432179870104240174) (lf 1941739) (lf 3375461)) (node (lf 1333091880732508196) (lf 1925339) (lf 1007667) (lf 10939990040)))) (node (node (node (node (lf 1597575) (lf 105563585773596) (lf 1597575) (lf 1597575)) (lf 1532077) (lf 5436465167) (lf 8523833403)) (node (node (lf 13892968591) (lf 16644472884) (lf 13892968591) (lf 13892968591)) (lf 132504104607917) (lf 2039961) (lf 3293443)) (node (node (lf 18790686742) (lf 2031723) (lf 18790686742) (lf 18790686742)) (lf 16845873339) (lf 1603340847750594596) (lf 3473729)) (node (lf 1351717) (lf 1613893) (lf 139104396091565) (lf 3408241))) (node (node (node (lf 13221798021) (lf 12080930868) (lf 13221798021) (lf 13221798021)) (lf 15906250925) (lf 6510223439) (lf 16980598973)) (node (node (lf 10403111059) (lf 14362894422) (lf 10403111059) (lf 10403111059)) (lf 1532083) (lf 68725987057693) (lf 3293461)) (node (lf 51131384569877) (lf 68723839311901) (lf 128108608643239) (lf 3244363)) (node (lf 125906229469349) (lf 56630687948871) (lf 69826438094895) (lf 3473789))) (node (node (node (lf 92918464454791) (lf 16107044899) (lf 92918464454791) (lf 92918464454791)) (lf 11879702695) (lf 1080987069898670224) (lf 17114833137)) (node (node (lf 12147925139) (lf 123159664394326) (lf 12147925139) (lf 12147925139)) (lf 846776247694688404) (lf 9298167940976811278492) (lf 3211559)) (node (lf 10403111055) (lf 139101174472877) (lf 136904835915945) (lf 3293533)) (node (lf 127005338443943) (lf 647245) (lf 62129856946225) (lf 13087408144))) (node (node (node (lf 112711552868493) (lf 11275165736) (lf 112711552868493) (lf 112711552868493)) (lf 62126769446953) (lf 1761367) (lf 16712081601)) (node (node (lf 10268893331) (lf 139653010145376) (lf 10268893331) (lf 10268893331)) (lf 16711688377) (lf 193520556802128) (lf 3178801)) (node (lf 106113677893785) (lf 1441187619047702576) (lf 1941613) (lf 3506533)) (node (lf 97318121824421) (lf 6241787981) (lf 1666398938913718322) (lf 10201096216)))) (node (node (node (node (lf 1089541) (lf 123155772080156) (lf 1089541) (lf 1089541)) (lf 1925295) (lf 12322920481182758518798) (lf 17114816731)) (node (node (lf 1225023082331250702) (lf 13087801408) (lf 1225023082331250702) (lf 1225023082331250702)) (lf 132503030800529) (lf 12765696388745191374874) (lf 3416479)) (node (node (lf 12416458905) (lf 17046683755) (lf 12416458905) (lf 12416458905)) (lf 1548349) (lf 130307766132901) (lf 3178821)) (node (lf 29139809902597) (lf 11953940561512599404548) (lf 139104127393965) (lf 3506545))) (node (node (node (lf 4764917767) (lf 1335363) (lf 4764917767) (lf 4764917767)) (lf 12684992653) (lf 7584096337) (lf 16980484285)) (node (node (lf 15944596496403) (lf 15302418532) (lf 15944596496403) (lf 15944596496403)) (lf 1387141674136125476) (lf 15101305051) (lf 3293463)) (node (lf 88521223397525) (lf 68723570745373) (lf 127008828350631) (lf 3359055)) (node (lf 125906229436549) (lf 118211393151111) (lf 140203907735783) (lf 3383707))) (node (node (node (lf 92919001325701) (lf 16912449571) (lf 92919001325701) (lf 92919001325701)) (lf 16040452263) (lf 5839151123) (lf 17114800353)) (node (node (lf 10268876933) (lf 15772336214) (lf 10268876933) (lf 10268876933)) (lf 12013854871) (lf 140202699612375) (lf 3375401)) (node (lf 122056529330318) (lf 139100905906333) (lf 136905372803241) (lf 3408225)) (node (lf 11745419399) (lf 1695949) (lf 1657386792661942320) (lf 126453501706256))) (node (node (node (lf 112711552966797) (lf 138549740404776) (lf 112711552966797) (lf 112711552966797)) (lf 91882494582086001678942224) (lf 188022327394326) (lf 1144052860462170304)) (node (node (lf 14429659287) (lf 131956697071716) (lf 14429659287) (lf 14429659287)) (lf 136902151184565) (lf 1843409) (lf 3424565)) (node (lf 106113677861009) (lf 12953559217) (lf 68727060930637) (lf 3424615)) (node (lf 101716705222821) (lf 7315628109) (lf 1859795) (lf 125354526933016))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16644243480) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123400) (lf 13758931085) (lf 2039993)) (node (node (lf 9731956871) (lf 117659824472116) (lf 9731956871) (lf 9731956871)) (lf 106114751783057) (lf 999917328870719638) (lf 3162371)) (node (node (lf 14429642887) (lf 15772467302) (lf 14429642887) (lf 14429642887)) (lf 136901614182553) (lf 106993846205060452603936802) (lf 3211583)) (node (lf 319523) (lf 581699) (lf 68726792233005) (lf 3309933))) (node (node (node (lf 10000343173) (lf 131951865233436) (lf 10000343173) (lf 10000343173)) (lf 4094042157) (lf 14966972615) (lf 68726792364093)) (node (node (lf 7674638256168252850316) (lf 12885778496) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8855301943827363070096) (lf 9224371956933029675162) (lf 3211535)) (node (node (lf 12550643867) (lf 16913465468) (lf 12550643867) (lf 12550643867)) (lf 68723570860085) (lf 1062975421309026468) (lf 3408201)) (node (lf 55528894275589) (lf 1026932878448541828) (lf 69826572574823) (lf 3449251))) (node (node (node (lf 11208351879) (lf 15033720928) (lf 11208351879) (lf 11208351879)) (lf 3288719399) (lf 123709085573265) (lf 1720444884832075838)) (node (node (lf 29138736029701) (lf 16107724912) (lf 29138736029701) (lf 29138736029701)) (lf 103915996995733) (lf 16980386013) (lf 3490073)) (node (lf 8117414157133615939724) (lf 103916399665309) (lf 1071984270166769830) (lf 3473751)) (node (lf 8412526040113556504708) (lf 1035941177349128326) (lf 131407143362735) (lf 3539327))) (node (node (node (lf 756688309946753156) (lf 105564391079976) (lf 756688309946753156) (lf 756688309946753156)) (lf 62125695688745) (lf 14430134419) (lf 16980582641)) (node (node (lf 12147925125) (lf 125359358771296) (lf 12147925125) (lf 12147925125)) (lf 11946737814) (lf 17114587351) (lf 3522857)) (node (lf 15100813469) (lf 9298023808193998979228) (lf 909419) (lf 3539297)) (node (lf 26940786663461) (lf 1794255) (lf 8892402629997261095088) (lf 139647641436176)))) (node (node (node (node (lf 1597573) (lf 10940022812) (lf 1597573) (lf 1597573)) (lf 10994736881380318609442) (lf 1695823) (lf 8389615707)) (node (node (lf 13892722831) (lf 12080472116) (lf 13892722831) (lf 13892722831)) (lf 97318390276241) (lf 16711950551) (lf 3227907)) (node (node (lf 153933305790484) (lf 139653412798566) (lf 153933305790484) (lf 153933305790484)) (lf 4228341811) (lf 55531981545509) (lf 3375425)) (node (lf 1368227) (lf 1630403) (lf 132507057823949) (lf 3285391))) (node (node (node (lf 11074117765) (lf 11274616867) (lf 11074117765) (lf 11074117765)) (lf 11879686309) (lf 16040714383) (lf 1711436585126035516)) (node (node (lf 1543675923) (lf 138551351017536) (lf 1543675923) (lf 1543675923)) (lf 11289668610479358230546) (lf 68725718605853) (lf 3522833)) (node (lf 14698373275) (lf 68723839311925) (lf 1612349146651181126) (lf 3539273)) (node (lf 95119098552453) (lf 6912925767) (lf 69826572574767) (lf 3391869))) (node (node (node (lf 13356032135) (lf 15436374118) (lf 13356032135) (lf 13356032135)) (lf 7449468967) (lf 132505178579089) (lf 17114718431)) (node (node (lf 10268876947) (lf 16913031292) (lf 10268876947) (lf 10268876947)) (lf 846777897163571364) (lf 14832738461) (lf 3490077)) (node (lf 10805797007) (lf 106115557138589) (lf 128108608659625) (lf 3490139)) (node (lf 10846892702916925472774) (lf 22012280900) (lf 9372022478413690945710) (lf 92368640737296))) (node (node (node (lf 112709673787525) (lf 123156577386536) (lf 112709673787525) (lf 112709673787525)) (lf 35737416605713) (lf 1810581) (lf 16980517057)) (node (node (lf 47830433718279) (lf 131956428636256) (lf 47830433718279) (lf 47830433718279)) (lf 16711622837) (lf 193520556802128) (lf 3260715)) (node (lf 15100813457) (lf 1432213954964701230) (lf 1958123) (lf 3391845)) (node (lf 162730472685604) (lf 1053962173398220994) (lf 811091) (lf 92369177608216)))) (node (node (node (node (lf 1335443) (lf 10469531676) (lf 1335443) (lf 1335443)) (lf 1925293) (lf 7449731143) (lf 17114833147)) (node (node (lf 927837190414786694) (lf 138550545711156) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030833297) (lf 136354475983000) (lf 3318163)) (node (node (lf 18790686740) (lf 2031851) (lf 18790686740) (lf 18790686740)) (lf 12550824091) (lf 1603336999258325028) (lf 3506497)) (node (lf 29140078370853) (lf 6778626117) (lf 139104127590605) (lf 3441009))) (node (node (node (lf 7231862348606289805445) (lf 12885426211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12684992677) (lf 7583965263) (lf 139105067180253)) (node (node (lf 14161207443) (lf 15033172035) (lf 14161207443) (lf 14161207443)) (lf 1466515) (lf 68725718491165) (lf 3211543)) (node (lf 10478020865789331144716) (lf 33538661785629) (lf 131407277777095) (lf 3260747)) (node (lf 125905424130181) (lf 47834057990151) (lf 110620845065368920025317422) (lf 3506557))) (node (node (node (lf 92919001325703) (lf 16107462768) (lf 92919001325703) (lf 92919001325703)) (lf 11879702671) (lf 1080987069898653840) (lf 17114833121)) (node (node (lf 86321931657349) (lf 125358687682646) (lf 86321931657349) (lf 86321931657349)) (lf 846777897163456660) (lf 15101321435) (lf 3227943)) (node (lf 87971266216078) (lf 103915996946589) (lf 136905372803301) (lf 3342685)) (node (lf 11342766215) (lf 647235) (lf 1657386792662171728) (lf 117657408552976))) (node (node (node (lf 95118293049477) (lf 15771959336) (lf 95118293049477) (lf 95118293049477)) (lf 62125695639569) (lf 188022327492678) (lf 16711950529)) (node (node (lf 10268893319) (lf 126459138850916) (lf 10268893319) (lf 10268893319)) (lf 12416524441) (lf 15101321425) (lf 3227955)) (node (lf 106113677893777) (lf 175926223028284) (lf 68727060930661) (lf 3539301)) (node (lf 101716168335525) (lf 7315529805) (lf 2056419) (lf 13087473688)))) (node (node (node (node (lf 2483200005) (lf 125354795368476) (lf 2483200005) (lf 2483200005)) (lf 1532067) (lf 14027448519) (lf 17114816699)) (node (node (lf 1225023082331250700) (lf 117660629778496) (lf 1225023082331250700) (lf 1225023082331250700)) (lf 132504104607889) (lf 14967087323) (lf 3449251)) (node (node (lf 6789122479188201341064) (lf 17047576702) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35738222026805) (lf 128108474179749) (lf 3227973)) (node (lf 55528894308389) (lf 15369609413) (lf 8855504637150434525356) (lf 3539313))) (node (node (node (lf 4765048839) (lf 1597603) (lf 4765048839) (lf 4765048839)) (lf 15906349229) (lf 6510223377) (lf 16980353213)) (node (node (lf 29138736029715) (lf 15435874371) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674136125460) (lf 16980353243) (lf 3375385)) (node (lf 103914386186381) (lf 95509714830349899919622172) (lf 131407143297191) (lf 3178833)) (node (lf 6641602578041397330052) (lf 127007486173319) (lf 132507192058063) (lf 3408255))) (node (node (node (lf 92919001391241) (lf 16912769148) (lf 92919001391241) (lf 92919001391241)) (lf 16040452239) (lf 1761491) (lf 17114800321)) (node (node (lf 12147957909) (lf 131955757547606) (lf 12147957909) (lf 12147957909)) (lf 12349489318) (lf 14967070935) (lf 3408169)) (node (lf 122056126677134) (lf 7084401006900703232156) (lf 1117024664621465828) (lf 3440993)) (node (lf 15503581351) (lf 1679555) (lf 1657386792527724592) (lf 15771762704))) (node (node (node (lf 918828891648401540) (lf 139649252048936) (lf 918828891648401540) (lf 918828891648401540)) (lf 91882494649641645491191824) (lf 14967038151) (lf 1144052860462039232)) (node (node (lf 1237139) (lf 16644866148) (lf 1237139) (lf 1237139)) (lf 136901614280873) (lf 15101206689) (lf 3473717)) (node (lf 123708011454609) (lf 12953526449) (lf 68727060930605) (lf 3457383)) (node (lf 6789194545579406164104) (lf 14027432133) (lf 1859763) (lf 126454038577176))))) (node (node (node (node (node (lf 1106053) (lf 138548666662936) (lf 1106053) (lf 1106053)) (lf 8560118009301034107016) (lf 15906611405) (lf 16712016057)) (node (node (lf 96216999387271) (lf 123157382692916) (lf 96216999387271) (lf 96216999387271)) (lf 132504104607919) (lf 1843415) (lf 3187075)) (node (node (lf 1761431) (lf 131956831289446) (lf 1761431) (lf 1761431)) (lf 9150449853405299277976) (lf 15504023779) (lf 3277119)) (node (lf 417827) (lf 680003) (lf 110016382146554406048989228) (lf 3342701))) (node (node (node (lf 11074084997) (lf 16644276252) (lf 11074084997) (lf 11074084997)) (lf 7315267629) (lf 16040714439) (lf 1711436586065690716)) (node (node (lf 7674638256168252850312) (lf 15772155968) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1466419) (lf 1810525) (lf 3293455)) (node (node (lf 14698127515) (lf 17047683198) (lf 14698127515) (lf 14698127515)) (lf 68723570860061) (lf 1062977070777794724) (lf 3424585)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 62129856897103) (lf 3187075))) (node (node (node (lf 13355835527) (lf 15301640227) (lf 13355835527) (lf 13355835527)) (lf 4228259887) (lf 132505178595473) (lf 210015244730430)) (node (node (lf 10182728842672787832836) (lf 2031683) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 103916265447589) (lf 15101304989) (lf 3522841)) (node (lf 8117414155484147122316) (lf 139100906021045) (lf 1071983720075411622) (lf 3490135)) (node (lf 1368103) (lf 5436399685) (lf 140203773255855) (lf 83572547584016))) (node (node (node (lf 1155085) (lf 11274838056) (lf 1155085) (lf 1155085)) (lf 62126769446959) (lf 1728709) (lf 16980582625)) (node (node (lf 6641530511650192507012) (lf 126458870415456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953526453) (lf 17114587343) (lf 3162411)) (node (lf 10805780625) (lf 69823350956091) (lf 876643) (lf 3162467)) (node (lf 1333091880732508196) (lf 1925327) (lf 1007715) (lf 85772107743256)))) (node (node (node (node (lf 1204359) (lf 92369446043676) (lf 1204359) (lf 1204359)) (lf 1433773) (lf 5436465223) (lf 8389615675)) (node (node (lf 11745222791) (lf 15772057652) (lf 11745222791) (lf 11745222791)) (lf 132503030833321) (lf 2040033) (lf 3252619)) (node (node (lf 153933305790484) (lf 16107044971) (lf 153933305790484) (lf 153933305790484)) (lf 4228341787) (lf 59930162274341) (lf 3408193)) (node (lf 1466531) (lf 1728707) (lf 132507057823917) (lf 3342703))) (node (node (node (lf 13221601413) (lf 11275624488) (lf 13221601413) (lf 13221601413)) (lf 12685025453) (lf 8781650092566125265038) (lf 16980599021)) (node (node (lf 10134659219) (lf 139650862661696) (lf 10134659219) (lf 10134659219)) (lf 1482931) (lf 68725987057741) (lf 3178773)) (node (lf 981886983818403986) (lf 35738221912093) (lf 1612349146651181094) (lf 3162443)) (node (lf 125905692598437) (lf 5839052807) (lf 69826438291535) (lf 3416479))) (node (node (node (lf 7305658333200028598407) (lf 1335403) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228243471) (lf 132506252353681) (lf 140204511707358)) (node (node (lf 99516339626131) (lf 17046683715) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163571348) (lf 16980353181) (lf 3178789)) (node (lf 14966595739) (lf 139101174472885) (lf 136905372803303) (lf 3178845)) (node (lf 10847144907794593103878) (lf 22012362822) (lf 1974385) (lf 98965710602256))) (node (node (node (lf 95118293082253) (lf 125355600674856) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446957) (lf 1613973) (lf 16980385985)) (node (node (lf 1252013892092182534) (lf 16644833376) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 12953526441) (lf 23623114844) (lf 3309867)) (node (lf 15101075617) (lf 1581121) (lf 1925347) (lf 3424613)) (node (lf 162730942472230) (lf 1679437) (lf 811059) (lf 98966247473176)))) (node (node (node (node (lf 1597587) (lf 13087506460) (lf 1597587) (lf 1597587)) (lf 1433763) (lf 5302181903) (lf 16980599003)) (node (node (lf 1187857) (lf 139650057355316) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 1794139) (lf 3326211)) (node (node (lf 10268893321) (lf 16912449643) (lf 10268893321) (lf 10268893321)) (lf 16845856923) (lf 1603340847750348836) (lf 3522881)) (node (lf 24741763391493) (lf 5167947781) (lf 139104127590573) (lf 3457393))) (node (node (node (lf 1105927) (lf 12886237248) (lf 1105927) (lf 1105927)) (lf 11611185293) (lf 6510223437) (lf 139105067180221)) (node (node (lf 7748434236364146507923) (lf 15033983072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482805) (lf 12839366271999406604316) (lf 3227927)) (node (lf 10478164998020038606868) (lf 68723570810925) (lf 131407277777063) (lf 3293515)) (node (lf 125906229502117) (lf 56630687883271) (lf 110621361578709332567638062) (lf 3539325))) (node (node (node (lf 84122371432581) (lf 2031651) (lf 84122371432581) (lf 84122371432581)) (lf 16040468655) (lf 1728595) (lf 17114833089)) (node (node (lf 10537345173) (lf 126458199326806) (lf 10537345173) (lf 10537345173)) (lf 12416606375) (lf 15101321423) (lf 3309863)) (node (lf 122056529363094) (lf 139100905971885) (lf 132506789388457) (lf 3318163)) (node (lf 15503532199) (lf 745551) (lf 1657386792662171696) (lf 123154966773776))) (node (node (node (lf 112710479093893) (lf 131952670539816) (lf 112710479093893) (lf 112710479093893)) (lf 62126769446929) (lf 188022327492630) (lf 16175079617)) (node (node (lf 1253527) (lf 15301697636) (lf 1253527) (lf 1253527)) (lf 16711622825) (lf 1843423) (lf 3375413)) (node (lf 123705863938193) (lf 175926223028272) (lf 62129722662989) (lf 3359079)) (node (lf 128104984289447) (lf 6241755205) (lf 2056403) (lf 117657945423896)))) (node (node (node (node (lf 4630683653) (lf 126454307012636) (lf 4630683653) (lf 4630683653)) (lf 1053944579064430754) (lf 14966989007) (lf 16846119099)) (node (node (lf 6493974569610265067656) (lf 123158187999296) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8855301943827497320616) (lf 16846135515) (lf 3514795)) (node (node (lf 1269787) (lf 16644964464) (lf 1269787) (lf 1269787)) (lf 35738222026781) (lf 1062977070778040516) (lf 3293509)) (node (lf 55528088969221) (lf 13758931077) (lf 9298240007368015970476) (lf 3391859))) (node (node (node (lf 10134560903) (lf 14362001443) (lf 10134560903) (lf 10134560903)) (lf 15906218125) (lf 7583965201) (lf 1139548160517701820)) (node (node (lf 29139004465171) (lf 15436636262) (lf 29139004465171) (lf 29139004465171)) (lf 1387137825643986964) (lf 14832853149) (lf 3408153)) (node (lf 103914654638229) (lf 106115557187765) (lf 1071984270166999238) (lf 3359063)) (node (lf 8412526040113757855906) (lf 127008023044231) (lf 132507192058031) (lf 3441023))) (node (node (node (lf 756683911430455428) (lf 17046683683) (lf 756683911430455428) (lf 756683911430455428)) (lf 1071953480082833550) (lf 1794259) (lf 17114734817)) (node (node (lf 99516339626117) (lf 16644751446) (lf 99516339626117) (lf 99516339626117)) (lf 12349489302) (lf 17114587355) (lf 3424553)) (node (lf 10805813401) (lf 9298023808194401697964) (lf 1117024664621465768) (lf 3473761)) (node (lf 15503515783) (lf 1794253) (lf 16175194349) (lf 131951059927056))) (node (node (node (lf 918828892453707908) (lf 105565196386356) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751783081) (lf 14967038103) (lf 1144052859925168320)) (node (node (lf 14429642899) (lf 138553766936676) (lf 14429642899) (lf 14429642899)) (lf 106115288604825) (lf 1843361) (lf 3506485)) (node (lf 8265006124671490523280) (lf 869298094524989600) (lf 62129722466349) (lf 3506535)) (node (lf 8560118009301034123428) (lf 15906513101) (lf 1728691) (lf 10201423896))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11d2495c3ad08e9 0x133c413492d8766 0x24be18d832b0c7e 0x1b04498c7a50eb9) (w 0xb7a49ac4ef1267 0x182c3234937855e 0x24ee2f486469273 0x1e4c49ec7af0ed9)) (q (w 0x1a8c39f847a927f 0x250e08989418d7a 0x1cfa03ec40500f9 0x251e39189458f76) (w 0x25261d683cd08f6 0x1d6c4a5c7af0f59 0x13bc4a7c627129b 0x254e2c084af12a3))) (q (q (w 0x1af24aac5fd0a81 0x256623b8957928a 0x17c423b495b8226 0x257e3dd87b892bb) (w 0x189c4b0c94b0f25 0x30c15e49638baa 0x259e2f8832b12cb 0x25a615a82b3025d)) (q (w 0xc16455830510c9 0x25ae3348667113d 0x25ac47886751159 0x25be281852c92db) (w 0x22aa365c7af0d95 0x1c3a4b8c8ef02de 0xc0c18249738f5e 0x197432888ac8607)))) (q (q (q (w 0x24a433488ae92eb 0x1ea4398497592ea 0xc0c17f887892ef 0x1eec3ac4303860a) (w 0x13c44bcc7b9060b 0x1bee3d286fa92f7 0x249449386571155 0x1e643a2497d92ea)) (q (w 0xc1439f497f8efa 0x1d824c0c475060b 0x261638a89838ec6 0x25cc37c498789e2) (w 0x262e2f486429313 0x5a40aa498d88ea 0x26463d7875a931f 0x1b224c9c7bb0e19))) (q (q (w 0x1ad407746c98f52 0x265e0af8154932b 0x87a4ccc1ab043d 0x15cc31f499b8516) (w 0x190c1b6499d894e 0x1e424cfc5eb0552 0x268e3bb89a18f76 0x1b3234ac6950d75)) (q (w 0x1d64278469f8d3e 0x1cda366c6a30d77 0x8341ec86ef0eae 0x34c15882ce934b) (w 0x26a60698018934f 0x105e20b84191319 0x106610686990de1 0xb7a378c1d505c5))))) (q (q (q (q (w 0x17bc28a498d856a 0x1ade3d186b69357 0x624d6c7af0df1 0x1bfa464c8591192) (w 0xd6416749af8ec6 0x26ce0e882e29363 0x26c607182af1361 0xde24dac9930f71)) (q (w 0x63410149b79312 0x1eec3bb49b98316 0x26f630886469377 0x12924dfc5ff05c1) (w 0x1bbc10649c18c2e 0x26864d087b88ddf 0x38c16749c38bb6 0x6340c782e0938b))) (q (q (w 0x272637d87b0938f 0x12cc19c862b057a 0x1e943d849cb8186 0x273e4e4862a939b) (w 0xb024d4c0e51351 0x27460ce8273136e 0x1fba4e9c4b30c55 0xdd24eac2f905da)) (q (w 0x25cc3d649d78e1a 0x1be43d786dc92e7 0x9cc15d81e913b3 0x1e9438849db833a) (w 0x277e1bc89dd8dbe 0x10944f0c4a109d1 0xaea4f1c15b02aa 0xce425989cf939e)))) (q (q (q (w 0x279e39f847493cb 0x16d41ec89770f11 0xf224f4c36912ef 0x27b639189eb8726) (w 0x1efc4f7c7a50e85 0x1c9a4f9c47513e3 0x27de3ae89f58f4a 0x27ee27889f9879e)) (q (w 0x1e8c34649fd8876 0x1fea4ffc0050dd6 0x15cc2ba83930a3e 0x1eb439386270792) (w 0x1d74259869b0d3a 0x58c27887e70eb6 0x1cfc23d80e902b6 0x10ec366860b0876))) (q (q (w 0x8e42cf46cd8fe2 0x201a500c51f0a46 0x10943f886690d9a 0x14ec1c683c30852) (w 0x1fdc29c83a7009a 0xd5c10f46cd8912 0x18f631e84709407 0x281616882d50bfe)) (q (w 0x1be423a85f1057d 0x1b74351869b0e7e 0x281e0ce81e90db6 0x148c2cb80310379) (w 0x1fbc50387fb0a3e 0xe9c1c680b91352 0x1e9436f4a078fda 0x7a4505c7951413)))))) (q (q (q (q (q (w 0x148c2b981930bba 0x129c2384a0d8a3e 0x11d42768457141f 0x1a8c34e873f0eba) (w 0x1fba508c6db0dbe 0x1fec0c9819d140a 0x280a502ca0d03d2 0x28361678a03868e)) (q (w 0xe9c5038a111409 0x14e402681c7031a 0x19041b7867f0a76 0x1fb413984eb0b9e) (w 0x1a743ae84f0940b 0xe4c503c3c90e4e 0x10ec36681d7140a 0x12243fb83a70c0a))) (q (q (w 0xf6425484ee8d9b 0x16d43c4868b0e62 0x1efc49c864306d2 0x182c3f987ff0eba) (w 0x190c1b485b48d17 0x25a2502c60b1272 0xb7c0ad815d02c2 0x18a2509c0e91423)) (q (w 0x284c23d4a158ae6 0x1a2c3e3869d0e86 0x1a2e4038437087a 0x27ea3a1c3f709d9) (w 0x1a2e3fb83a70d16 0x1a2a509c98309e1 0x1094214840d07ca 0x1fc4026838d0786)))) (q (q (q (w 0x1b3440186730cca 0x1a2e24486050a52 0x12bc366c94f09d9 0x285e2fc864e929f) (w 0x286634d87ad0c55 0x18aa50dc98d0031 0x287e2798a1d929a 0x193c510c5f905bd)) (q (w 0x26664cc82d09447 0x1fba512c3a31401 0x64c0ce831b059a 0x1db43d685130c52) (w 0x15d42ee87930d36 0x289407e8018944f 0x1fb41398a270ff6 0x17b451181d705b6))) (q (q (w 0x1340c6838d0bd2 0x200429d853d0a72 0x10ec3f888071012 0x27b45004a239006) (w 0x1a8c4f348019002 0xe9c401843b1002 0x144a400c53b0a72 0xabc16849e78bce)) (q (w 0x6743f789a913db 0x1a7436f81e90326 0x1fb413985dd0f2a 0x20043fd857503ae) (w 0x1fc4401843b1446 0x194432e8659100e 0x1094302868b1012 0x12243fb83c307b6))))) (q (q (q (q (w 0x1340e3818d071a 0x200602c82068d17 0x288e09384c10949 0x87a513c31b059d) (w 0x14521a4c34906b6 0x25e43234a29833a 0x1a5e34c86969457 0x6234cc2b1016d)) (q (w 0xacc3004a2d819e 0x28c64a287aa945f 0x7a23a3c7630e8d 0xacc10f4a33833a) (w 0x28de305862a946b 0x13c24c8c9910df1 0x25342794a398876 0x13bc4c283749477))) (q (q (w 0x26064c084ee947b 0xaf451fc98906e9 0x290e21d84f29483 0x13ba50eca1d09dd) (w 0x187410f4a45860a 0xde44b98628948f 0x252c35f4a49865a 0x1caa525c1150c5a)) (q (w 0x293e3718a4d8ec6 0x9cc21d81ef079e 0x294e2e9862894a3 0x454363c6a10d8d) (w 0x295e074811294ab 0x1252cc44109e1 0x1a3e3478a5b8d1a 0x45252ec6bf0229)))) (q (q (q (w 0x4940ab4a5f926a 0x298e20c878e94c3 0x299621885730bc9 0x189a533c0e9021d) (w 0x2e45134a6987f2 0x29b621885e494d7 0x6340ee8a3505bd 0x29c615782cc94df)) (q (w 0x1b92498c9310dbd 0x74c10f46e58d42 0x29d621d83ce94e7 0x1c0253bc1250289) (w 0x27fc1064a798d42 0x29ee17689ec93ff 0x224253ec9f709e5 0xf2253fc87f14a2))) (q (q (w 0x1bac1064a818876 0x2a0e2f385108dd7 0x87a542c73307b1 0xd1410f4a87867e) (w 0x25cc3164a8986aa 0x17e418989989517 0x1e643cb49998ae2 0x1774546c75f0f2f)) (q (w 0x29f453a4a8f89e6 0x27dc1e44a918876 0x19444804a9389e6 0x19644904a9591fe) (w 0x19944914a978ca2 0x129254bca971252 0x186c26f8a99824e 0x1be43d786be9537))))))) (q (q (q (q (q (q (w 0x2a7e49e8724953b 0x7b2519c2731465 0x22a453a872d0dca 0x1a843ce4aa190ca) (w 0xb3a350c7170bba 0x8d41674aa38062 0x1ca63cc8728954b 0x2aa608a8aa78d86)) (q (w 0x29c2555c0690291 0x1c441bb4aad85da 0x2aa65548a74955f 0x2ac608a893309e5) (w 0x1482559c2ed126d 0x17ac3234ab58b2e 0x1a1c3428004956f 0x1a1e09181568d0b))) (q (q (w 0x28b255cc70f06f1 0x2a2455682cf0062 0x1802516c2af05da 0x1e6437040b5816a) (w 0x11ea55ec6c31577 0x2bc4c64abf81d2 0x2ab416780310032 0x2aca560c2af05da)) (q (w 0x15c45234ac381d2 0x6340ee8a2c948f 0x67429188a0945b 0x1e943604ac58326) (w 0x43c564c711158f 0x2b361c683c29597 0x2b3e4358a5111b9 0x21f2568c4891599)))) (q (q (q (w 0xd9c5314ad394a2 0x190c32382510b6a 0x2b56062811494c7 0x21fc450819d1541) (w 0x264c39f4ad790ca 0x2b0c23d499386f2 0x2b3c44e4ad98e7e 0x4ec4f58470959f)) (q (w 0x278c407815d099e 0x11ec22b896701d2 0x1cfc37c872708ea 0x1d74351869b0d3a) (w 0x218c27887590eb6 0x13ac1d38a510876 0x109421481d7038e 0x27ae026838d0786))) (q (q (w 0x119c10f862f145d 0x64c5628ab50a42 0x219443f8ad71542 0x44a317c6650cd2) (w 0x115c074847512ae 0x1864159860114de 0x255e0ee818d043e 0x1bc550c1610291)) (q (w 0x129c41287df0692 0x13bc05c80c3087a 0x1af43ac811509e2 0x11d42f48a6295b7) (w 0x2b6c351873f0f72 0x214c44889570442 0x2b3c31789eb121e 0x12241e183e7081a))))) (q (q (q (q (w 0x14a41d3838d0c0a 0x14e402681c7031a 0x199432886690a76 0x18be0ee81d70d16) (w 0x238a4abc43b140d 0x75c56949eb8912 0xe9c3178975152e 0x18be3288623038e)) (q (w 0x281e0c682af1419 0x1344d4860503ba 0x2836317838d031a 0x28344538a511221) (w 0x199433481c7074e 0x1d643dd8ad8941b 0x10ec1dc8acf09e2 0x71c1d3887715a2))) (q (q (w 0x18bc50681d7009a 0x148a317c6690cca 0x1af40894a0d8746 0x44a56dc6a315a7) (w 0x22741bc8add9592 0x2b864ee81e695bf 0x98456f8adb15b1 0x640dd85a10bca)) (q (w 0x2acc33f846101d2 0xcfc189864f0c02 0xf9c20e8425043e 0x122418d83c307b6) (w 0xabc53d82cf046a 0xe344d481dd05da 0x1340c684eb074e 0x1a2c29d853d0a72)))) (q (q (q (w 0xc4c1b145a18c5e 0x9845324ad9847a 0x1eac1bc84f10c52 0x7b2532c70d0eb2) (w 0x1345664adb833a 0x2b8e091814295bf 0x18aa572c06f0149 0x1eb415e8ae78bd6)) (q (w 0x2b7a574c69b0df2 0x26bc15e4aeb8912 0x122444e49af8d8a 0x1d414880a495db) (w 0x3f40928019043e 0x20643ea89e302b2 0x2bbe026818d071a 0x87c1a880750291))) (q (q (w 0x56400c812501c2 0x250c46e4af181fa 0x11ec18284f095e7 0x15d42538a8e95eb) (w 0x2bbc46a8af104ea 0x10ec57a881910d6 0x1340c683a7071a 0x75c27589e301d2)) (q (w 0x109420e83e703ba 0x1341c683c30852 0x4dc36586be95df 0x30c2598339021e) (w 0x645128af315de 0x278c08f80b301d2 0x63427583a702b2 0xf9c1ed853b0a72)))))) (q (q (q (q (q (w 0xe341e184250852 0x2a9c08940b3809a 0x260209bca75023f 0x182c25989cb0be2) (w 0x272e46e8923104a 0x29d421d84b314f9 0x58c4fe89ca954f 0x197433984890166)) (q (w 0x2ce317868b074e 0xe4c537858f0a3d 0x1c9c56d83cb1142 0x13c43ae869d0dbe) (w 0x75c43288a7038e 0x10f450887d09397 0x10944a180e91396 0x18141e183e50852))) (q (q (w 0x14e402683a7071a 0x18bc33f868b0a76 0x272e059889d09d6 0x286a09bc0e9026d) (w 0x2b5c1e183db144a 0x229c1d3838d0c0a 0x196445481370cb2 0x71c0c683a71396)) (q (w 0x1a2c29d8539009a 0x75c05985a10c5e 0x27f449040b38912 0xe9c05988ad0ce6) (w 0x10f44fd40b38c5e 0x18141d38a110fc6 0x10a4212894301d2 0x238434583a707ca)))) (q (q (q (w 0x259c23a41378c5e 0x1a8c34d873f0df2 0xf0a4e5c6bd0d7e 0x1224026838d026e) (w 0x179423d8ace826f 0x1cfc388837904c2 0x1af436086a30d3a 0x44c074836f074e)) (q (w 0x3a430486290ae6 0x1a6c35f81128787 0xcb407483c30f5a 0xf0c3028a208787) (w 0x14e40e38adf083a 0x4dc34581d70a7a 0x19fa1e1c4890166 0x1a8e1b784eb0c9e))) (q (q (w 0x674508c5231201 0x182c15d887d0326 0x17942b986290bd6 0x1c343d5837904c2) (w 0x1f9250dc32d0dee 0xde4138815b02c2 0x2b6c0c98a109443 0x1a7437c86df0576)) (q (w 0x288438787110d36 0x17a42f5847901d2 0x2404415851f142a 0x1b7c08a8adb0186) (w 0x1ebc3d287ad0d82 0x1a6e196870f0e22 0x29405380230031 0x984510816101fa))))) (q (q (q (q (w 0x1a761bc82710fca 0x20ac06184b31495 0x9842f285730d3a 0x21f4471869b06f2) (w 0x1cfc196818d038e 0x45234dca1b0f76 0x3a40ad469d8186 0x1f5440c81610226)) (q (w 0xaf405c84708d83 0x17c422b84a71423 0x1ebc3ad847509de 0x1edc38c87010f5a) (w 0x9c434e86c08e03 0x1a2c1dc8429084a 0x18a43d687af0d7e 0x14e413085e50ae6))) (q (q (w 0x13ac317836f0cfe 0x182c196853d083a 0x18a4380886b026e 0xde413085e50ae6) (w 0x286c3dd873f065a 0xdbc33f869b0c16 0x10a41dc84eb0c5e 0x14f43458425083a)) (q (w 0xe3402685390a76 0x298a34ec137074e 0x182c416886f0b06 0x115c50846c18ac6) (w 0x2b6c46a47018be2 0x147c360870108ea 0x18a43158573094e 0x1e9437c87ad0dbe)))) (q (q (q (w 0x1a7438787110f5e 0x1cfc3dc869b0c16 0x19fc50d85cf0f76 0xe341d38529038e) (w 0x14f429d8539009a 0x1094206862f09d6 0xdbc1dc8429083a 0x1a6e09b832d0d16)) (q (w 0x1a6c32c83c30d45 0x1a6e212862f0a7a 0x240234ec75b09dd 0x1964290887d1452) (w 0x15cc15d86a30326 0x17ac30485e70c16 0x1db43d6862b0c5a 0x14e434e87af0df2))) (q (q (w 0x1094317853d0a76 0x1a6c1c98137065a 0x118415a86008d3b 0xf345278ada8d83) (w 0x3ac0768a5a8df3 0xf6439989430f46 0x211c45c88f711aa 0x1ee450246f98df2)) (q (w 0x29943d487bb0f12 0x21f41ec860b0e62 0x6c37c886710e6 0x196436080190746) (w 0x12a41e186a30b9e 0x1a6c1c9869d095e 0x6340e38137065a 0x1341c683a70a52)))))))) (q (q (q (q (q (q (q (w 0x18bc29e853b0a72 0x1a2c1dc8425081a 0xf0e22c8980826f 0x1f0c531469b8952) (w 0x1d8450e87630662 0x2da34ec60b09de 0xad4351c0d10246 0x6c00c86f988c2)) (q (w 0x1ccc3d1868d000a 0x12cc257881107b2 0x3ac076869b0d3a 0x196444b894301d2) (w 0x22344318a7f14a2 0x221444a88311102 0x6340e3836f026e 0x1341c683a70a52))) (q (q (w 0x10342d0862f0d16 0x27f444841378772 0x2cc43f86730c5f 0x75c2d083a7026e) (w 0x4de0eb88648167 0x30c2d0c9cb0229 0x1a3652a87648d17 0x2cc568469d8172)) (q (w 0x1142059c493009a 0x5c404f80a700e2 0x1cce4a38a748e03 0x29c04f840108a1) (w 0x1cfe3dd86da8803 0xaea3b0c1270285 0x15d4313476d947e 0xc5c18a86008f5b)))) (q (q (q (w 0x15f419b8628862b 0x281621b84ec9397 0xd7a50ac30509d9 0x18743274a1b8622) (w 0x25612c80949443 0x1eca51fc27106f1 0x17ac37086290f32 0x15d419689db1466)) (q (w 0xd2e1a58a8693b7 0x2b04510823506c5 0xe340c68a2d14f6 0x288632e853d009a) (w 0xd861b0821306c9 0xd9632189a10bad 0x23b2516c5ad04ca 0x123c4784a33891e))) (q (q (w 0x295624788f29497 0x282c0f74a5b8166 0x276c50088e494cb 0x44405c8a21110e) (w 0x23c4475853b0a72 0x1b0c21283db0ca2 0xf341c986e10f32 0x7bc37187630e56)) (q (w 0x23b432e889f04e6 0xe9c24987f90cb2 0x296c32d80b3038e 0x221c19683788a77) (w 0x1c4429d80e91566 0x71c0f786df0f4a 0x23b4139865111e2 0x196c32e889f0cb2))))) (q (q (q (q (w 0xde229dc0b314b6 0x14ec57546df9596 0x1b8619983788a77 0x196c29d81d710d9) (w 0x1daa29dc0b314b6 0x17bc289472b8f76 0x452510c2bf13b7 0x14b252dc1ef157a)) (q (w 0x2a1e23c8a7f8bda 0x562560c43f079d 0x16943214acb8126 0x1cae39587b8959f) (w 0x1efa3dcc9c30c85 0x141c2a149c38f4a 0x1dba56bc54b15a3 0x2b7e31489cd939a))) (q (q (w 0x2a8e1578aa31559 0x2bae1a08351043d 0xb7a577c3930a49 0x1341704af181d2) (w 0xc44644af38096 0xabc1678a71015e 0x2be621385ca95ef 0x52257dca9f0799)) (q (w 0x16c44d24afd846e 0x17b42984aff8b5e 0x26a61c689a89603 0x1e52581c5070a81) (w 0x1e442ed4b058f4a 0x2c262f3852c960f 0x1dba585c0dd05a1 0x1d8c3b9476f8f4a)))) (q (q (q (w 0x270e4e1877a961b 0x1df23dcc60b0f71 0x1cfc3bb477d8f32 0x1dde2ba86288e7f) (w 0xb82587c3a70a8d 0x1dc2588c1c701d2 0x37416747718f32 0x1c9e58287269627)) (q (w 0x10fc582c3d10bba 0x2c5e045825e962b 0xc6258cc1dd05b9 0xe4c28a4b1b824a) (w 0x2c7e0928142963b 0x150a590c3ad11b9 0x25842ee4b238086 0xa42914b258c4e))) (q (q (w 0x2ca61c983d0964f 0xb42595c43f07a1 0x1a5c0024b2d8bfa 0x2c963058b248d2f) (w 0xb82597c2330a49 0x22c0ad4b3183be 0x2cd610c83629667 0xb7259bc1bb05a1)) (q (w 0x26d43244b3984b6 0x2cf639383ce9677 0x2cfe21f85a50bb6 0x175a552caa505a1) (w 0x9c43ef4b418b4a 0x1c6438b4b4384e6 0xb8c12c815a8e2f 0x2d1e0168148968b)))))) (q (q (q (q (q (w 0x2d261d685030a61 0x15cc5a5c6090c7d 0x2d3e116829e969b 0x2c3628b8b0d0d89) (w 0x2d4647d82750fb1 0x1dea5a9c04905b9 0xd0c10f477b8f4a 0x141c29f434386a6)) (q (w 0xabc07b82de8f4b 0x2d5e2fa852496ab 0x2d6601682370381 0x25203ec02f00f9) (w 0x62c5ac4095808a 0x18862b8862096b3 0x17222e6c56d0b99 0xe341e045c98ada))) (q (q (w 0xf161c683c48783 0xe92284c3910a11 0x6340f043a58716 0x172e2b685ca83c3) (w 0x167a2cec56b0b39 0x62c0e0459f8ad6 0x6f60c581bc8383 0x7120e1c18b0385)) (q (w 0x62c0df41c58316 0x18de31b8ad8837f 0x2d5256cc2e7126d 0x15b457c4b5b85d6) (w 0x16262b1858895f3 0x7322c3c5630b0d 0x6140e741cd830a 0xab60c382ac839f)))) (q (q (q (w 0x16da1cdc3830735 0x15942dc45b78aca 0x16d62b285b48b73 0x69a282c5670a09) (w 0x60c0d441a78306 0x1bc608186f08353 0x2c52551c2ed1545 0x159457f4b1584ea)) (q (w 0x1a4e349800495ff 0x12344c6890009 0x1b9c10640058d22 0x1b9e374820c8d23) (w 0xab2106c6ed0419 0x1cbc1ec42ad8dea 0x1bb639883d88dd3 0xf6237ac73507b1))) (q (q (w 0x1ce41ec472f8e6e 0x106e39d841a87b3 0x126a398c74b0935 0x1da4282449b8e9a) (w 0x14163b385048e6b 0x17ca39bc79f0be5 0x1eec20d45f38f42 0x1cc63dd87308837)) (q (w 0x1aaa39bc7af0e6d 0x1d8c36246ab8f32 0x126e3b1849a8d8b 0x1a42356c7190d59) (w 0x1e9c37446918f4e 0x14163d385048dd3 0x1b9a344c7a90d11 0x1ea437646e78f52))))) (q (q (q (q (w 0x1b563d186d48ddb 0xab238cc7a30e39 0x1e3400242ad8f46 0x8363c6820c800b) (w 0x1a9a37ac78d0de9 0x1d5c35946a78eae 0x1c763ab871e8d67 0x1a4a38fc7570ea5)) (q (w 0x1d5c39746938eae 0x1b6638586d88e5f 0x621f1c3e30031 0xe2c00c438f871e) (w 0x1c2e41c80188717 0x6239cc8c10031 0xe3400c43818702 0xe461c88018871b))) (q (q (w 0x621eec3dd0031 0x21a400c43e987d2 0x1d2e45d80188e77 0x623a6c89b0031) (w 0x234400c4753919a 0x1d8e46280188eaf 0x623b3c8b30031 0x1fd400c4769917e)) (q (w 0x1e6645b80188f1b 0x623cfc8830031 0x205c00c47a18fa6 0x5e00b83ec8033) (w 0xfb23d1c83d07d9 0x4c1f6400d801a 0xfb642887a28027 0x1c2a284c1910a11)))) (q (q (q (w 0x213c39c470b8302 0xe0641d83808e73 0x1bc21c8c1910721 0x62439a46f185de) (w 0x14160c485048e6b 0x1d2a39dc82f0e75 0x20dc3a6474b9092 0x1d4e42e87528e9b)) (q (w 0x1d8a3abc8610ead 0x21043b3476390aa 0x1da642687688ecf 0x1e623c6c7eb0f19) (w 0x20cc3cf4799908a 0x1e863e587a08f3f 0xb8a00cc80d0031 0x67451047a394de))) (q (q (w 0x1ea60ce85168f4f 0x1ebe0ce89ab0575 0x1eee15582a913fd 0x1f2e16082bd0336) (w 0xb4455280270381 0x26b449e87ae8fa7 0x4c00b88c88f5f 0xe2a3fac915001a)) (q (w 0x2322406c0f901e6 0xaea40bc0f901e6 0x1ec453c876f13b6 0x6742ba86290f6e) (w 0x20f60eb85429073 0x18745528363059d 0xfe44d2461d8bf2 0x144c28a8563044e))))))) (q (q (q (q (q (q (w 0x21261d6888a87f3 0x11ec22d83af0d1d 0x282c2ee484f88ee 0x9d422081f110a3) (w 0x1bf43b8851290bb 0x67441c82bb0bce 0x26dc15d48698aea 0x20e42f588689107)) (q (w 0x21a618d83789073 0x52244dc0310599 0x179c31348b396b2 0x22de49e894b0a26) (w 0xf4245dc43b07a1 0x72c4ff48bf94fa 0xa1410f48c18392 0x184432148c58522))) (q (q (w 0x23462fc863e919b 0x17724d5c0c10229 0xde24cec4f3133a 0x60c0f449b784e6) (w 0x118c51141e9830a 0x2da4ffc61709ba 0x48c158846501fe 0x23143f04465819e)) (q (w 0x13c2510c859122a 0x1435c4a238eca 0x42457b46b981e2 0x29f608382de94df) (w 0x1fd257bc2af05ce 0x64c1694b5d89b6 0x2140ad4b5f8172 0x4545af81f096c3)))) (q (q (q (w 0x1ac25b1ca09158e 0x12ac2774005800a 0x2d9e202807e96cb 0x2da63e881611025) (w 0x1fd25b5ca130f35 0x1a025b6c4e309ba 0x237c2e784eb15ee 0x1d743ca899c95ef)) (q (w 0x2bdc30a843b16c6 0x2ec349499d855e 0x140c2d2852c95ef 0x4c00b874c96c7) (w 0x143c2ee4b6f801a 0x10ec1e881f116e3 0x28244fa879711fa 0x22ac1bc87110e26))) (q (q (w 0x26764ce831b069e 0x247400680130ead 0x2dd6173837e96e7 0x2dde042806f013d) (w 0x60c0c48513108d 0x283e05c8a0e96f3 0x394464810905bd 0xabc17382cf01a6)) (q (w 0x9cc45588df069e 0x15d4288499d933a 0xe0c1c488b91196 0x2df6305877696f7) (w 0x11c4202802f0749 0x189a5bfc0e30292 0x183c3154b818ad2 0x2dfa5c2c3271707))))) (q (q (q (q (w 0x2b625c3c34d08ba 0x1b1c0898b8981d2 0x9cc4558a430eca 0x209c0ba8b869717) (w 0x22ac5c584a70966 0x237c13a82730fc2 0x2a3a5c3c99d124a 0x4144644b8b8876)) (q (w 0x15d45c54b8d81fe 0x2e1c4ce892511fa 0xe4c21d8b04971f 0x209c22e80e308e2) (w 0x2e1c5c784a70966 0x23f446f89250aea 0x924322499d933a 0x9243244b05848e))) (q (q (w 0x2e408a4b87848e 0x2e4615782d2971f 0x44c5c9c03903d9 0x16225cac6e50d8e) (w 0x89c2b186e90f06 0x2e660c981ec972f 0x9f613e86910de5 0x162239ec6e90e79)) (q (w 0xb9c1674589844e 0x7c08a4b9b855e 0xe141c183cc973b 0x2e862b38512973f) (w 0xab618682ad0dd5 0x1cda5c0c5631701 0x60c0f64ba38a06 0x8943164ba5830a)))) (q (q (q (w 0x2ea61908b82974f 0x2e42002c0050191 0xec2984bab8326 0x2ebe1a78b9a975b) (w 0x14425d6c0391759 0x10cc5424bb18a06 0xb9c1a78a709767 0x1d4405d84b8976b)) (q (w 0x2ede54286f50d1e 0x1e1a5dcc10705c9 0x16262b185890832 0x2eee2b485650c85) (w 0x2ef61b386130c8d 0x2eb25dfc3fb0a21 0x11742384bc18a06 0x3c25e2c3931787))) (q (q (w 0x140c0e786d70d2a 0x10443214bc78a2a 0x158c5d04bc989e2 0x160c11286289743) (w 0x2f361b383749797 0xf3a541ca830c51 0x2b40024bcf8866 0x2f4e019838a97a3)) (q (w 0xc5ce8bc703d9 0x2e7621e83d08007 0x2f1e2c189e71795 0x2dfa5eac1dd05c9) (w 0x2f5e22e835902c2 0x1b1c5ca8b5f0229 0x2f5e2678bd696bf 0x3400b80130e95)))))) (q (q (q (q (q (w 0x2e9e1138ba697b3 0x2f425edc19f03e1 0x7bc08981150072 0x3943a94bdd83d2) (w 0x45455e81f097bf 0x2f8e2f38bc897c3 0x4540f880b91755 0x1174071847097cb)) (q (w 0x22ce4598b9097cf 0x2f725e9c18b17a5 0x1b945f24be997b6 0x229c5b74be58d8e) (w 0x2fae3c585b496df 0x92c37586b701e1 0x7a438b83771752 0x1b940f780391702))) (q (q (w 0x1b1c0898115015a 0x2e06309864483d3 0x2fb604684470149 0x111c2de83b9085d) (w 0xb92217c4e3011a 0x2fc60748bef838e 0x1e1639787850b0d 0x44a5f9c78f0b69)) (q (w 0x2f325fac4ef1266 0x9a43774bcd8642 0x7742a04bf784c6 0x4c3b34bf98b7e) (w 0x2fee46d8017001a 0x98c00281930005 0xadc5f28b5f1722 0x2b4392893d0dca)))) (q (q (q (w 0x1cb43638113022a 0x10f40b087e08007 0x78c459800307a2 0x22ac47e88c710ae) (w 0x38c5f38393055e 0x237c25384b3104e 0x13c44fb83d08007 0x41c0b08b3293ef)) (q (w 0x2ff613887e109ca 0x1c445638a0917d1 0x2ff44934be986f2 0x237c25988271156) (w 0x2ffe38b8bcc97fb 0x3006386895f0c8d 0x10cc4d28367179a 0x9a45fe860b13ee))) (q (q (w 0xc6c544824317d2 0x209c5f383930006 0x129c25984af0952 0x244c42b8859056e) (w 0x237c47e88c7122a 0xccc5ee40039156 0xdb25eec37917b6 0x295c172436d8e0e)) (q (w 0x1fd422685e50a66 0x14242dd864f09b6 0x2694206845d0c02 0x182430685730b02) (w 0x231c48a8a1d0c5a 0x1d943638927055e 0x98c13887e104c2 0x13bc3ad894b1752))))) (q (q (q (q (w 0x9a442b891311fa 0x3c400080c889b7 0xccc0898115015a 0x2fdc359869509b6) (w 0x237c4898857056e 0x1d94363899d123e 0x13bc3ad894b1752 0x1c5c36386e517ba)) (q (w 0x231c15b84ef0eca 0x27740f740c991fa 0xdc449c40f186ee 0xcc44a5895f03d2) (w 0x28743b2875b0eb2 0xc064860b09de 0x21a45f240039156 0x117424240c98e2e))) (q (q (w 0x136e4fc84f283d3 0xd9c1b4832f0ddd 0x2492299c37706f2 0x30041ba46b38ca6) (w 0x184c25c831f10d3 0x1ba44d2874f06ce 0x295e0e381ec93f3 0x12ac5ebcbd7104d)) (q (w 0xfcc21989f917bb 0x1b1c5c78bc293f3 0x13c44fb87650726 0x244c42b89f9171f) (w 0x1f842538925118e 0x249c131826904e2 0x27e6455891f0d66 0x2f6c0f78039176d)))) (q (q (q (w 0x2b1c5048113022a 0x1d3c25c85330e22 0x215c5ee86e90e5e 0x23f449288c71226) (w 0xfcc21e84330fc2 0x27e4064876509e2 0x22ac48f86b3124e 0x1ace5de89a48a67)) (q (w 0x77428685311211 0x2d7c01d8a03079a 0xb9435c81c7172a 0x231c48a885710b2) (w 0x45405680e9055e 0x26ec06086c70226 0x1f845eb86c7022a 0x1d7406489f504e2))) (q (q (w 0x14cc27787650eb2 0x2494455899d11be 0xdd2001c8fd0006 0x452064cac70e22) (w 0x2cec1bb450d9592 0x134426087f48a67 0x134630c863e8983 0x27e6361872907a1)) (q (w 0x26744938661123d 0xe641e6499d8006 0xd340718b9a9677 0x2d7e2598827069b) (w 0xb54170819314ad 0x45408980b901d2 0x1d9418d86c70dca 0xb9c5af84ef143a))))))))) (q (q (q (q (q (q (q (q (w 0x2674001860b055e 0x295e26587f4933b 0x7b40e38a6f05c1 0x64c08a86c31576) (w 0xb9c5d78bb50172 0x2674492834f055e 0x282001c00311be 0x23422384d302c2)) (q (w 0x1224001434f87ca 0x29be55e81ec933b 0x29ea5afc3930799 0x28725cacabb1732) (w 0x341d24b998c16 0x247400b8b72976b 0x2ede537811296e7 0x44a5dec98509dd))) (q (q (w 0x2f5e0f78abd957a 0xb7449b81c701d2 0x15d42ee4bdd855e 0x2fa625984ee97cb) (w 0xa4e1498287043d 0x2ff60c7818b0599 0x300e08a893309e1 0x301607180e50031)) (q (w 0x189a603c2890149 0x2a2c1bc4c098c1a 0x302e4b983789517 0x2aba602c0d31809) (w 0x15bc2844aaf958e 0x226e44d82ce8a13 0x190a606c98309dd 0x190a607c4ef12f2)))) (q (q (q (w 0x1c40a44c118c16 0x2f761398bdc9827 0x1d9c36180e51729 0x40c07e81c70226) (w 0xbb416f82dd01d2 0xe001899d055e 0x2676144808b0149 0x2e560718a89059d)) (q (w 0xb7408981c714dd 0x271260ac19314df 0x21404f49c58636 0x30663bd8710982f) (w 0x1442210c4210b95 0xf2260dc3950b02 0x14b260ec3850706 0x13c460fc411081e))) (q (q (w 0x14c02c874c9843 0x30963c485b69847 0x309e05380230149 0x1502614c26d06f1) (w 0x14ee320853f0a76 0x2b32615c32d0c51 0x109602584250906 0x13c2241c4b312a1)) (q (w 0x8c03f4c2d887a 0xb8a011c0a5014e 0x182c1b24c2f81d2 0x1e5c2ea43658b4a) (w 0x30ce3cb85da9863 0x2c8a59fc3ad167d 0xeb44fd4b238082 0x30de2f48476986b))))) (q (q (q (q (w 0xc16277830508ed 0x78261cc5e91439 0x30ee026825b0a7a 0x30f62d383ab0a59) (w 0x176c546ca8d09e5 0x28ee51d862c987f 0x31061688aa50381 0x18fa621c5970c7d)) (q (w 0x117c2384c458466 0x31264aa82dc988f 0x1502580cb011255 0x1482625c53f0166) (w 0x251423b4c4d8a0e 0x35402b811c989f 0x152c283851e98a3 0x2b5a62ac57318a7))) (q (q (w 0x2d4c5594c5783be 0xeb423d4c59855e 0x31760e382e298b7 0xb7405780490e75) (w 0x28ac2774c5f85be 0x152c2838c4a9457 0x3ac076869698c3 0x318e54283d9109e)) (q (w 0x16ac1d484170835 0x14b220bc95f128a 0x15cc618441b92fe 0x31964bf85309863) (w 0x169456789a10ba9 0x5ac462837e9343 0x25144dd8a8698cf 0x31a639183ce950f)))) (q (q (q (w 0xc12635c5030a25 0x18b2636c4a908b2 0x12bc2bd8a43129a 0xcc45d3837898df) (w 0x31c62838600974f 0x22d2639c32d1071 0x168c6304c75891e 0x31e612e815a98ef)) (q (w 0x28a263dc09302b5 0x6f263ec3890706 0x17042a34c7f8472 0x320e1d184709903) (w 0x18fa63dc4d718f5 0xbec44d4c85899e 0x322617d82ce990f 0x1452645c493118d))) (q (q (w 0x1212646c6fd0ee2 0x162c2904c8f820a 0x324e2cc81bc9923 0xe141e48a9f16f5) (w 0x1d1c4954b7b8706 0x2040ad477f8efe 0xeee1dd84848103 0x167a64ac5731909)) (q (w 0x141c2914c97847e 0x9dc21f85da9933 0x327611e859e9937 0x176a64fc9f50e21) (w 0xcb415d4ca184e6 0x24ac4a38c1c9947 0x192260ec3870876 0x1c40544ca592f6)))))) (q (q (q (q (q (w 0x31fc28f4ca7889a 0x32ae2fd8ca98a46 0xde2656c1d70405 0x75c1704caf8e2e) (w 0x32ce36a81ce9963 0x27b265ac2370379 0xb9265bc2e90366 0x14b40e385a3142e)) (q (w 0xcb41ba4a178a62 0x32ee03881409973 0x266a65ec2570b95 0xcc0de499b84fe) (w 0x14c412681cc997f 0x141c41e41cd8a5a 0xbb407182d09983 0xd242684cc3855e))) (q (q (w 0x34c34c44d1843e 0x1eec15e4cc588c2 0x182c19c89d28f77 0x331e19b862a93a7) (w 0x3302664c5990a49 0x10b42e44cc18a9a 0x15d42894ccb84ba 0x60c0c38ca2999b)) (q (w 0x303660686fe9947 0xeb45a4897f08f5 0x44c0748936999f 0x12cc1998a1c99a3) (w 0x33560eb82dc99a7 0x43a66bc0e50e15 0xbb462c40c98192 0x335e0578cd718b3)))) (q (q (q (w 0x33660748abd1749 0x336e17682af05b9 0x1c2c4cc85090169 0x336c02481d103ae) (w 0x33644168cb70362 0x335c53d82cf0302 0x12655982af05da 0x1fa205ac489107d)) (q (w 0xeb429841818926 0x6020c2c189030a 0x273431340498092 0x606423857516f2) (w 0x80a024c04910ad 0x11c2385c1b1004a 0x77458147e9963a 0x262e4c58476907f))) (q (q (w 0x20b24ccc5ff05a1 0x182c5674b03974a 0x2b3c63b884a963b 0x10ec2ed4cb78c86) (w 0x336625984f299af 0x2b3266dc43d09e5 0x337e2a08cdd884e 0x6042768979196d)) (q (w 0x1e5c2d185d48303 0x32dc42587c118c2 0x6043128b791342 0x1974429885f0876) (w 0xaec24788430ce6 0x20c449e89ad0306 0x20c20c0c1870092 0x20d24bcc0491946))))) (q (q (q (q (w 0x6064d689790302 0x215a4d0ccdf1079 0x26b44bc41818302 0x25e432e883492f3) (w 0x60442b860b10be 0x25e636e8ba48303 0x215c17b882d0302 0x168c0eb8c4896f3)) (q (w 0x217c4bc8c11105a 0x614425854f0cb2 0x2de40c087bd0ef2 0x28e4421482d90ae) (w 0x20b4429875b091e 0x14ea0c0c18110ae 0xacc16e482d8b76 0x2de653c82ba92f3))) (q (q (w 0x2e96204823f0b39 0x31260c0866910b5 0x3214651c5f708e1 0xcac05c880b099e) (w 0xafc1c985730636 0x61c28a85130576 0x12441881890306 0x1d6c49e876514f2)) (q (w 0x17a41d384748093 0x1244238cb71982 0x312441a81851096 0x194442f866510a6) (w 0x123c421818110b6 0x1d644af89bb128a 0x13c43b286e51606 0x216c33288530876)))) (q (q (q (w 0x12624788430302 0x11d20c0c3f30971 0x60e5e4840f0bd2 0x215a0c2c2b31635) (w 0x153c41640498092 0x12602480b4830f 0x215a05ac5a314d9 0x322c3f940498092)) (q (w 0x1cd61c487348313 0x325a1c4c3890a09 0x185430e45058812 0x1fce1118bc68c3b) (w 0x1921a7c3db069d 0xa92031c063000e 0x114a032c2a3041e 0x105a151c45507b6))) (q (q (w 0x140c51442a5886a 0x1240608af6882f 0x11565d2814888a7 0x7b2405c1a5057d) (w 0x2b0c4a1482d8396 0x3ac23c4831875a 0xafa41ac3ad08b6 0x15d451d4843991a)) (q (w 0xeb429648478876 0x2f62425c5030a5b 0x1854300485391f2 0x216e075847690af) (w 0x80e02a81d50405 0x15d452188b70eb5 0x28a61d6847890bf 0x17b41ca85770a21))))))) (q (q (q (q (q (q (w 0x5740af812e8aef 0x3a46674a6d82b6 0x139c26f87f495ef 0x2e9642388fc9607) (w 0x1dda5e3c5c30c9d 0x124c4774bd993ce 0x3400b87a09893 0x18fa3eec7dd0026)) (q (w 0x9342ed4c8b8992 0x24f43d34c8d848a 0x32de4bd8ace992f 0x333e22584450019) (w 0x13ba2fdc5fb08e1 0x298a670c4f107e6 0x12457f4a638092 0x1f2e02487ca95ff))) (q (q (w 0xfe2460c0491181 0x12434243f98092 0x1a2602486888d0b 0x1a3a34bc0490d2d) (w 0x124349468f8092 0x1bbe02486ee8d27 0x1baa20cc0490831 0x12434846eb8092)) (q (w 0x1b9e02486e68d23 0x213a106c0490419 0x12435c484f8092 0x1ace02486b28d73) (w 0xab24d2c0491349 0x1245fb42ad8092 0x9f6024827c97ef 0x2f42002c0490009)))) (q (q (q (w 0x1242c44bd18092 0x318e0248c628b13 0x2692024c0490f75 0x122443547bb8866) (w 0x201424588de99c7 0x122424987f699cb 0x241a672cce519cf 0x200a674c5ab0b5e)) (q (w 0x33841ec4ceb8926 0x1d4637a875099db 0x262415d41818302 0x33be34986ee9313) (w 0x1e2a298c3b10a61 0x10541d785b50d1e 0xb823c5c92b08ea 0x6744354cf192aa))) (q (q (w 0x17342f24cf391aa 0x69c34986d099eb 0x340098798834f 0xf62368c8eb002e) (w 0x53c0a44cf78d2e 0x67415f414f828e 0x81401381fe99f3 0x8fc11e814883ff)) (q (w 0x29ce0c68a72847f 0x12da57dcafb0a21 0x69a374c6e90e9e 0x69e15d82bd003a) (w 0xd723a7c6891329 0xdb24cac20f0432 0xba4538436d841a 0x33ee12485b494e3))))) (q (q (q (q (w 0xb8c16f81d11469 0x2cda67ec2f7146b 0x11c267fc0d905d6 0x71c5874d0181ca) (w 0x2b32587c3cf03de 0x6740f84d038086 0x341e23486009a0b 0x15b42a0804d0a7d)) (q (w 0xefc6474d098ade 0x342e2448bfa991f 0x2452577c19315dd 0x16943dc4d0d8ce6) (w 0x2464368891d0876 0x157c33486750cba 0xfac1f383e104c2 0x64c29089110a52))) (q (q (w 0x15bc2b5826103e2 0x343e43a88f91a1a 0x1b4448e85a519ad 0x1e7448a86750cba) (w 0xf841308d0f0dca 0x343448883eb07ce 0x343e2be89a49a1b 0x2a32688c5ef0a59)) (q (w 0x2452546ccd70876 0xfac6854d138cba 0xd92685c3e107ce 0x246433989110aea) (w 0x247413089150cd2 0x236a686cd0d1a26 0x98448a8489167e 0xfac1f382970fba)))) (q (q (q (w 0x2444689891d07c2 0x23aa1f0cd0d0532 0x34246258acd091a 0xf9c2b686030a7e) (w 0xf861f089050ade 0xfae17283a7157d 0x1f7648c8c851045 0x147a1f0c3e11229)) (q (w 0x1482411c521197e 0x116c39b4abf83e6 0x2cfe1d185248e6f 0x15b4625867111d5) (w 0x85414f89150ade 0x2c2a686c21b07c2 0x2452585c2af05d6 0x85414f8d0d0a9e))) (q (q (w 0x245210ac3e10436 0x312c48a421b8aa6 0x8542b7856d0436 0xcac3ee421b91d6) (w 0xc6c2b58571065a 0x14fc2468acc853f 0x15b448a85531a12 0x86c10a856f07ce)) (q (w 0x86e22c8474842b 0x10621f3c9851471 0x264a246c31d0652 0x3a4447847b053e) (w 0x98416e82e3055e 0x24aa3eec3e1114e 0x264e4a2895f1276 0x34260a2802b0285)))))) (q (q (q (q (q (w 0x343615482ab1181 0x7c4509ca130dc5 0x342c1d687dc9a27 0x24543028215120a) (w 0x26ec1d68b008fbb 0x7dc55f4b01928a 0x7de3ee856f0ad6 0x29ea55fc5a91349)) (q (w 0x15bc2b882af1a0e 0x15c63ee891503e6 0xde260ccc191691 0x122448a4d078572) (w 0xa7c60c83789a2b 0x71c10a890504c2 0x223c1f088a70fba 0x236c0fb88f90ae2))) (q (q (w 0x2c0436d41f79a2a 0x71c1308d0b03de 0x245410a87dd120a 0x28e20fbc1f710ea) (w 0x169460887c31306 0x24743348919042b 0x15b462589050cba 0x23ac33989110ade)) (q (w 0x26ec296429f8cea 0x13c465b87590bce 0x24141f0c5a50876 0x24442b7856d1896) (w 0x23ac328891d0cca 0x28a22b8cd0b0cce 0xeb457a47dd928a 0xeb44fe48758876)))) (q (q (q (w 0x15b429d8905111f 0x244432d88eb0ade 0x196e24488db0cb2 0x734453c6930dad) (w 0x24142188c3491f3 0x19fc46d8c4b0bca 0x15b4247848911d6 0xa7c0fb856f0ad6)) (q (w 0x2bfa0fbc65b0ae2 0x1b1408a429f8952 0x794297456b8dfe 0x79649e877b18d6) (w 0x14b20fbc60303ed 0x27bc3bd892b0bda 0xf222b6cc110f7e 0xde2288c511153e))) (q (q (w 0x14341bc456f977a 0x196e4f98ace8ae3 0x1efc2f6877b0a59 0xeb42d28acf0cb6) (w 0x236e0ce82ba8cb7 0xde4475c9dd03e1 0x24464c18a42920b 0xde2346c68d1485)) (q (w 0x11c1e24919930e 0x140c0ce8ccc923b 0x2ef605e8cf6930f 0x190a60cc2a90575) (w 0x7c5e84ccd8b5e 0x1fce3f98cee9a17 0x1e0a10dc3ad0435 0x1a4c5fb47838d22))))) (q (q (q (q (w 0x66413481f099df 0x110e39e84429a2b 0x118415a80fd0d45 0x10dc3a183d08d47) (w 0x1d0e00e85148e7b 0x10dc1ca8bbf09e5 0x345e1b38b80977f 0x1a3a68cc1c705b9)) (q (w 0x3b434b4d1b88b6 0xc943144d1d81d6 0x16b43754d1f8c1e 0xda41b386ee9a43) (w 0x7de0fb89149a47 0x14ba3e9c7d30239 0x1abc06349158bce 0x94429746af8d0a))) (q (q (w 0x8ac2ee4d258496 0x349e0e282008457 0x3042694c0ed0221 0x22ca695c475082a) (w 0x18a2696c3590992 0x9140e74d2f8b06 0x7b2698c1ed03e2 0x8240e74d33807a)) (q (w 0x34d62ea890e8413 0xb0269bc2770bb9 0x1c0a69cc19d0656 0xb0219ec33d041a) (w 0x34ba381c3290346 0xbc41714d2f8662 0x32ce65986ea9a77 0x150a69ec2f105bd)))) (q (q (q (w 0x740f84d3f83be 0x214028804e9a83 0x35163698d309a87 0x351e0ca83290581) (w 0x7c26a4c61107b1 0x2140274d4b844e 0x184c18586469a9b 0x7bc12685d88c27)) (q (w 0x99437545d984ca 0xc9460c4d4f84d6 0xf6436c81ce9833 0x20a6a8c3a9075a) (w 0x10b43274d53849e 0x2e4c23c4d5582b6 0xb465a4b939a66 0x63c0c682dc996b))) (q (q (w 0x65419a82c09a67 0x35661d783cc9aaf 0x6f26adc5490a3d 0x141c6ad4d5d8b2e) (w 0x87e0fb821e9ab7 0x1e8a512c1f71449 0x7dc1a447a383ee 0x2a260fb8a888693)) (q (w 0xd2a500c1f71401 0x7dc575434b83ee 0x281e0fb8a0695d7 0x280a1a1c1f70685) (w 0x7dc0064a0383ee 0x23160fb88c4801b 0x5a009c1f70025 0x7dc5da401783ee)))))))) (q (q (q (q (q (q (q (w 0x2e560fb8b94976b 0x319a149c1f70525 0x7dc4cd4c6783ee 0x13460fb84d09337) (w 0x33f2667c1f7199d 0x7dc5394cfd83ee 0x7de0fb8a3494e7 0x28d60c480ad0e9d)) (q (w 0x17726afc10305c5 0x8fc2ce4d6184e6 0x194c2cec63f0812 0x5946964d638292) (w 0xa242df8b169a5b 0x5c3a94b1783ba 0x16762ce81489acb 0x358e1ac86151ac5))) (q (q (w 0x3400b80130ed1 0x22a40b188249acf 0x5ac0b187c89ad3 0x5bc40d4b6996d2) (w 0x163c290416f82c6 0x7326b5c557035e 0xcb431641cd975a 0x35b62f582ba975b)) (q (w 0x359264cc54d1931 0x1bba6b2c00d0026 0x18aa6b7c31d0652 0x140c28a4d719ada) (w 0x57c0b387c89ae7 0x35d63c785b88f93 0x27a6bbc5750a2d 0x49410f4d798116)))) (q (q (q (w 0xd240a4814300de 0x17241f28a6c9af7 0x6cc5384a6d9996 0x5c009801894e3) (w 0x16a42ed4019801a 0x32c61578cb09afb 0x35fe1a48b1f043d 0x360607e81030f31)) (q (w 0xaea6c1c5ad0c89 0x298410f4d858452 0x362658283729b0f 0xb926c5c5ad0bad) (w 0x31e457c4d8d8bfa 0xf2263cc83d0a82 0x3f446443c987e6 0x25fc5a44d8f8206))) (q (q (w 0x337c2a14d919452 0x15026c9c55319bf 0x7c45d4d9595f2 0x366640b89369b2f) (w 0x222a6cdcccb02b1 0x2b3e567864318ee 0x150255ac1af1569 0x112c3fa45bf8b7e)) (q (w 0x135c3fa4c77888a 0x2dde0298b769b3b 0x367e15283a918d1 0x368629084030b3d) (w 0x362a4bfc97f1095 0xa345bb4d8b960a 0x228c32e890c96ef 0x343e2bd8d0e9b47))))) (q (q (q (q (w 0x36963ca89f51655 0x44a6d3c1270fe9 0x171c3274aaf955e 0x2a6c3fa85c789ce) (w 0x27e40894da98bfe 0x36ae39483ce93f3 0x36226d6c5c10fe9 0x75c1714d8986d2)) (q (w 0x2d8e1d68b629b5f 0x193a6d8cd1d07b1 0x33da665c15b1996 0x75c6c94db3875e) (w 0x13cc4c283789b6b 0x2a7654e810e9b6f 0xe324bfc97f1255 0x40c3a94db995e6))) (q (q (w 0x1e0c2c34dbb81fa 0x10ec50a892a8f07 0x17541c98c54942b 0x24ac2f3841a98ab) (w 0x106e2d2865b075a 0x15c24bcc9791335 0x14341ba4dbd84ee 0x36fe07982e08a1b)) (q (w 0x2ad26e0c1270281 0x16543fa4dc38bea 0x1e5c2ee4dc58c7e 0x3726045821e9b8f) (w 0x151a6e5c26f06f1 0x16fc10f4dcd959a 0x16fe17285fd0566 0x17526d7c2f71b5d)))) (q (q (q (w 0x17526e7c2a50f22 0x11c5664dd196d6 0x37563cb8cd69ba7 0x375e1d381c715ad) (w 0x34c40f886d51a9d 0x376e12d82e29bb3 0x87a6abcd570f95 0x52c0a34b1b9636)) (q (w 0xa9c16e414b8292 0x377e11a81bc9bbb 0x278a6f0c08f043d 0x35742914de384ba) (w 0x266c1024d5d8a3e 0x170c2a0499b9372 0x9840e381ea9373 0x20fa0f5c37f05c6))) (q (q (w 0x36542a1425784ae 0xb940ee8b1a9b2b 0x87c6f185429637 0x378e15982d712aa) (w 0x26e610f8a731371 0x2dca539c27111d5 0x1fd25b9c5bb0b7a 0x50c0a4812700f6)) (q (w 0x379e55b82be9bcb 0x2ada0c2c185043d 0x8b42904ab7936a 0xd9c57f4de99046) (w 0x2b6a57fc6470c86 0x15246264deb838e 0x1e8c2fe8de2989b 0x2eec3958ba09bc7)))))) (q (q (q (q (q (w 0x18fc2cb81848e57 0x37b63978d22830b 0x37be2d18c611111 0x2692453c8a7039d) (w 0x10ec6014df18552 0x37d62b98d609be7 0x150429f81df1599 0x309e6678c269bef)) (q (w 0x2c1a667c93f1ac1 0x2c1e21a82a50b56 0x35ba6aec3931ab9 0x293c45d4df984ce) (w 0x20fa6a0cd411bf7 0x169c55f483f8b86 0x37f607b8cca957f 0x2aaa6ffc1950575))) (q (q (w 0x2adc52040d581aa 0x2ade3cb8d609557 0x3732700c0511191 0x976049808f04ba) (w 0x33fa5b3c02f16cd 0xba46584cff855e 0x80e17a82029963 0x1622565c4e71595)) (q (w 0x6243a74589844e 0xdf61be89788e9f 0x2afa4bcc5631a1d 0x96412e4abf8aca) (w 0x343e21a8d9e84bb 0x36a26a8c3af1aa1 0x2eec5314d9f8bf2 0x2dde0b08b7694c7)))) (q (q (q (w 0x6126a8c3851aa1 0x2bcc62b41858692 0x186455a821e95e7 0x224255ac1850bea) (w 0x75c63c4da98cca 0x37362fc82e498f3 0x369a26ac4d51b39 0x13540ad81570126)) (q (w 0x7446e68c8b0b2a 0x209c2648165156a 0x24e42c831b0656 0x361a264cd2306ed) (w 0x49c0ab4ab59666 0x361e4d68de69667 0x361a6cec19b057d 0x361e386870f12be))) (q (q (w 0x79a555caab06e9 0x37ec0f841e797ee 0xbac67f8d989b4f 0x152c2e0853a9b33) (w 0x16b42994de78a0e 0xabc07b87d28a67 0x171456647d385d6 0x380e2fe82de9bf7)) (q (w 0x7da252c12d0949 0x36342a141f785ea 0x11d423b83a701d2 0x40c3ab4e05928a) (w 0x162618e85889c0f 0x1d9416087a70e7a 0x98c4d6893d0e52 0x2f8435f86c30d8e))))) (q (q (q (q (w 0x225c3d3c19d022a 0x27a2704c87d1202 0x2eec49d86431792 0x17a43b287c519c2) (w 0x17ac53149e9870e 0x9a44d6895f057e 0x10cc5f086bf0d7a 0x23f4601819d022a)) (q (w 0x3824332889310f2 0x194c2e785290c46 0x382e24789269c13 0x224c706c48f110d) (w 0x384633588ee9c1f 0x2012704ce090cca 0x43a704ce090cca 0x384e074895992b2))) (q (q (w 0xafa6c3cd8706ed 0x385615580eb153a 0x2f8270bcbc914c5 0x14cc3774e1984e6) (w 0x3ac4ac45339a46 0xca4299495988b6 0x25040874e1b863a 0xb040d280489283)) (q (w 0x37e470d47038e06 0x386e07684769bf3 0x2f8264bc9ad192d 0x23ea70ec273033a) (w 0x188c6f987a78f4e 0x388669183749c3f 0x37cc43b4e239bf2 0x30ca70fce1f1c4b)))) (q (q (q (w 0x71c2a286c30b46 0x10ec52d83a7022a 0x224443182731552 0x23ba619ce091c3e) (w 0x28cc48f4e278caa 0x38ae24788e49c53 0x38747144e2d91fa 0x123c4364e1d9c5a)) (q (w 0x38747074e2d90f2 0x30ce7048c331c5a 0x387670f8df31121 0x38ac0ce8e191465) (w 0x38747168e1d0ac2 0x38246198e1d1c1e 0xafc2e8899e9467 0x26b464b895f1446))) (q (q (w 0x67436e86db0dca 0xda4106870703e2 0x274418e83291b0e 0x2022106c273033a) (w 0x1ffc106899f8ca2 0x274424787f893a3 0x1fbc3f687fb1006 0x27467048a33100a)) (q (w 0x192467084331bd9 0x1af44af88cd1806 0x192608a86c70eca 0x1afc4d68d47152e) (w 0x188c461890f022a 0x296a519cc610b46 0x30ce1398aa91bae 0x2d7a519c6651466))))))) (q (q (q (q (q (q (w 0x2b5c2918b5f874e 0x1b0c0e381930e52 0x141c08a8a5b17c2 0x199471482730a96) (w 0x300a519c9d11466 0x37a44938649016a 0x141c2a4858b0ca6 0x247a05ac8c71226)) (q (w 0x351c05a86499be6 0x2d608a86bf135a 0xb8c37580e9109d 0xde41bb831d0496) (w 0x6540cd89450e2a 0x2f8435e86c5038e 0x231c489811514b6 0x23bc335891f04e6))) (q (q (w 0xdbc5198307016a 0x199471240b593a2 0x2d605a88791c5a 0x19944438c331121) (w 0x2d44498863091e 0x2dac2ed40b593a2 0x9cc21d85a31467 0x1fe44018c3398c2)) (q (w 0x20143f6848f0cca 0x1b0205ac9d1016a 0x199445449d18c2e 0x21fa6c3cdf30cd2) (w 0x2d46c34dd78cd2 0x37a6247889e9b0f 0x361e05a8d8712d5 0x13c46f6c933021d)))) (q (q (q (w 0x383e33487f09c13 0x12526c3c0b51b0e 0x387e2758e1d88e6 0x19bc4554e259b0e) (w 0x361c71288ef1c57 0x60c27840b5816a 0xe141c384748307 0x361e15382e4870f)) (q (w 0x522712c1dd043d 0x56a716c06901c2 0x135e26b8e2f811a 0x2340ad841f014d) (w 0x16541ce8524883f 0x24bc6c382bc9c63 0x361e0eb8daf1156 0x18c607486310c72))) (q (q (w 0x129c3188935021d 0x36d4025883c8c63 0x17f416e46398aa6 0xbdc6d78639126b) (w 0x38ce0eb84731b6b 0x2c0c3278a9b1b59 0x36b62cd85930d02 0x162c7188d9f0d01)) (q (w 0x35bc34981a511fa 0x209c6d6821f0486 0xafc15e81930656 0x17f42ff82b30c7e) (w 0x244c1728dcd054e 0x3b44558859118e 0x367e0eb80e901d6 0x11dc2e7845913d1))))) (q (q (q (q (w 0x36b645589270d02 0x38d63298a39123d 0x38d271bc26706d9 0x36b408786c70eca) (w 0x43c35e86c7128a 0x14a43188e331b3e 0x12f452b4631816a 0x17c470982e494af)) (q (w 0x75c6cfc2bd054e 0x2d4318831b1b5b 0x12545338dae8c63 0x11cc31886ff0d8a) (w 0x36d44774631816a 0x2d40eb84730c62 0x3a421d8e088c63 0x199417b889105c6))) (q (q (w 0x75c3188893110e 0x168c4c54631816a 0x1d642a2894512be 0x3a457a84f1074e) (w 0x372a704c43b1b6b 0x1a4c6e5ce231bf2 0x30362538c0c9c27 0x13c422c843b13d1)) (q (w 0x1b1c4a2876508ee 0x15ac6d64e358d7a 0xde44da8d829b5b 0xaf413383690bd6) (w 0x367a71cc56b0e06 0x367e08786bf135a 0x36344d0c1d71341 0x2c326c6c1d7000e)))) (q (q (q (w 0x15cc0d28ad50732 0x37346fc892f0d26 0x1b0a586c8c71226 0x45413b843f1b8e) (w 0x2c6c2b98b770fc2 0x21642fa85fd125e 0x349a58dc32b104e 0xef457c8cbd041e)) (q (w 0x2c6c2a0883d1646 0x209c37c8d8d1192 0x224c0eb832b0126 0x36b4049c667123e) (w 0x1954335847301d2 0x24ba58dc6671126 0x3842fa850708aa 0x40c6c781651342))) (q (q (w 0x224c1958093104e 0x367a049c4c50cce 0x11cc58d809303ae 0x199c33586551126) (w 0x18ec2b58d868127 0x24c44986338c66 0x367a31dc6671156 0xc6c31d8b1b81d2)) (q (w 0x224c45581d70126 0x36ac36140938cce 0x2dde08a843f0c77 0x75c07580ed1619) (w 0x19ac48f8655124e 0x2c36333854d11fa 0x38422a8dcd0c7d 0x202c4ac86929a4f)))))) (q (q (q (q (q (w 0x23f446382e5054e 0x1b144d687151c46 0x247c489810f0d7e 0x349c46480370652) (w 0x209c0b286f9161a 0x19ac26281d70656 0x199c2a68655124e 0x367c0768e38961b)) (q (w 0x231c48981d7161a 0x19ac48f8655124e 0x2c36333854d11fa 0x52431f802f1945) (w 0x13140b280e108aa 0x209c1958d9e9a4f 0x2c340748d8f1a4e 0x199c2a6866b03ae))) (q (q (w 0x199c4558633161b 0x24c586831b1636 0x199c44988ab03ae 0x3872049c0b50c62) (w 0x24e049866f0cd2 0x133c25e84cb0031 0x18ce1378d228c63 0x168c2a2895507d5)) (q (w 0x251470285e90c86 0xe3441e43eb92be 0xcbc3774b0d8722 0x18cc1bc4b1b863e) (w 0xcd4377463386ea 0x15dc54243238646 0xcd623b884f08b2 0xe922bbc945054a)))) (q (q (q (w 0xacc1724d8787fa 0x367e15482bc9b1b 0xe9c2d189350a8d 0x25144af847b1316) (w 0x1fe47048808926b 0x199c32888031b5e 0x75c40285530cca 0x1e7a049c0b50126)) (q (w 0x34457140b581a2 0x36ae32a892695c7 0xca4160822306f1 0xf340038d5c8447) (w 0x15041d38427159a 0x2394283854b15ae 0x144c2808c4a9abb 0x26840258c789b5b))) (q (q (w 0x26862a685071982 0xfb400980170715 0x11c263cc3a3073a 0x345da8017071e) (w 0xfaa5dac3ed0026 0x384a6e3c55103ae 0x37e605e80c501da 0xf441e783951b65)) (q (w 0x322c1d28ca29b67 0x349c22a814900f6 0x1ee0b283491afe 0x262c427841517d5) (w 0x12c171445588f6 0x363c0938c2697d7 0x22c1408ab502b2 0x13dc107816510b2))))) (q (q (q (q (w 0x11641ca8c629917 0x2b4c4ad89f9128a 0x1aac041809a92b7 0x37e434487130d4a) (w 0x10fc583895b01da 0x90c64587e104ee 0x31405c88fd00f6 0x231c48984c5017a)) (q (w 0x247c061882710b2 0x256c27b89a092b7 0x209c320847302ca 0x24f419a495b8186) (w 0x2686386870f128a 0x22aa645c3af1285 0x1904340809312b6 0x40c6fd854292b7))) (q (q (w 0x2c645a285fd12aa 0x40c0274d2783ba 0x18c1de809103be 0x1d40378c790716) (w 0x185c0a48ae308e2 0x6141a48d7f0bee 0x11c41d1838a8123 0x2d142ff82b50206)) (q (w 0x1ea048c0911632 0x59404885611a4e 0x131405c847309ee 0xc1c061882710b2) (w 0x24c320868112b6 0xda43c5407b9c22 0x318c22c88cd137a 0x387c03d40918866)))) (q (q (q (w 0x11c421c8b2880f7 0x213c22b8459150a 0x1a246a2418588ee 0x27435687648f17) (w 0x1ec337849492b7 0x3b4089407b88e6 0x2ca60768c8a937b 0x262c23b82511275)) (q (w 0x1ec449445588aa 0x26841d78e1280f7 0xf9e1f38df89343 0x7c25a2ce3300f5) (w 0x341c0f84c8b957a 0x1b1455d87151a0f 0x349e13981130d86 0x35726a2c48f11da))) (q (q (w 0x7bc0f881c7033a 0x1c444fa8a0910da 0x1ec04984731bf2 0x21b413988e9116a) (w 0x23b444f886d1a8a 0x2d1403d8093091e 0x21ba6a2c07b0cca 0xe1443288771342)) (q (w 0x1b1c69389e89343 0x251423b84590226 0x61454f83349a4f 0x204c45488a1099e) (w 0x30c05c89a11a4e 0xe145dd80bd018a 0x11ec4af898b082a 0x262c2d18c61128a)))))))))) (q (q (q (q (q (w 0x6164af89450a52 0x219c43283e710ed 0x1d9438b8df8866b 0x10ec4fb84f10706) (w 0x13c21f3c95f1776 0x29344c1873d0122 0x65471040919776 0x1c543718d310572)) (q (w 0x1b4c3498bbb0122 0x230c06280bd0d12 0x257c4a2852907ce 0x152c45043e781da) (w 0x17ec698819d158a 0x27dc3b283930dca 0x133c21d86d309e2 0x226440988a90d12))) (q (q (w 0x2e4294833507ce 0x2eec05e80c50186 0x6160c280ed12be 0x181c6f1433595a6) (w 0x35ec1078bd50f46 0x215441287df02c2 0x13c4253843d0876 0x1d6419a80e909de)) (q (w 0x190405c8473030a 0x1ec04984eb0186 0x1ec3328d45168a 0x288c3638112830b) (w 0x6121f3c43b066b 0x11520c2c07b0cd2 0x2b4c22ac94512be 0x116c6cb80048c0f)))) (q (q (q (w 0x220457a8477075e 0x1d744fa8759128a 0xf4239ec43b09e2 0x1cf40768bd1003e) (w 0x10ec278875d13ea 0x1cf624788871102 0x22342bb8def1315 0x26864af89451102)) (q (w 0x9cc197831f0a65 0x218c6eb85338c66 0x3a40768daf08a6 0x1d6438b893d1342) (w 0x10ec27887650eb6 0x1cf40608881111a 0x24c6d4848f110e 0x2fda03dc18500f6))) (q (q (w 0x6161bc837506ce 0x18ce03d8dab11dd 0x18ca39ec5c118f1 0xa465646339c3e) (w 0x40c3ab85fb0066 0xbdc6d780fd0c72 0x1b9468349a18aa6 0x9cc5118a9f8e2e)) (q (w 0x21f44ba8a238876 0x23cc31184731342 0x30c41584cf091e 0x18cc3118a970172) (w 0x18cc328807b0126 0x18cc32888969343 0x11da03dc07b1342 0x624357463388b2))))) (q (q (q (w 0x176c2bf8d208d5f 0x2a146a784390bba 0x176e0b08d7a8aff 0x33842788b651765) (w 0x2d1603d880495a7 0x154c6d781d71b69 0x2ece24787f90876 0xebc23d803914a1)) (q (w 0x28d422d847698c3 0x7c6a04cad8d5e 0x32b419589189a0f 0x341c21d894518c2) (w 0x200c21d86bb04e6 0x1fe45d987ed1c1e 0x20243f78803091e 0x199403d8093168a))) (q (w 0x9cc48c407b968a 0x19445a240938876 0x1244477407b80f6 0x9cc13b87cc8d77) (w 0xf9b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8412530502476195242009),(2,19949194611137382822494212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,981897982155915292),(17,515044718053547161499015979150),(36,51177427936563469212387987540404125700),(49,92369178460297),(50,1080969475564830864),(61,1139537711398584407),(62,108313439240333),(64,122056529330191),(72,4784029853368546820984289395746400884322615300),(73,508960088569380905),(74,113260906021007),(89,1121523314164293729),(90,6641535013599545688116),(100,2398355985746165415956),(106,66497856775238581711151237),(120,292768063861104678),(143,22079021078),(155,1040437078246555688),(165,8117414155483945795724),(167,8228238752157111845004),(183,106113677393948),(192,2515281262251981717995589676318748),(193,115465403821325875768123471),(194,122113314269300151913250857),(195,1148554810352263394),(196,548888),(211,51177306242105847302383458256748167174),(212,10773348927599370608644),(222,810742502202318980),(223,1026919682631073957),(224,1026915284316102788),(225,1026919682362613892),(226,1026919682631049348),(230,108209708004949294739423255),(231,1324114368627269638),(240,1035923583082487942),(242,8539926918379562255679575762018345),(243,1000345016164241254168213635108),(244,122060220711062),(245,732918840864546050615185580068),(251,774712055513161878),(255,8560118009301034123397),(257,1044928033289609351),(260,1324114368560160774),(262,2576145826152901538758892114485268),(266,572025879736934497),(269,188023401308247),(271,102266259734690),(273,11807303351597028188180),(277,13577312588992682000429),(287,8744747577974843482260),(299,1044962122512343215),(302,1040455773099253903),(318,277330607695589446404865884176),(329,1085473625552068770),(335,21104030009139818081447655068085469228),(337,131956429430928),(338,1860056472676393039),(342,32038858743756181790359570),(385,101715093749800),(386,436899747228958742),(394,124258908332187),(401,14905446626656480772125),(410,53331682861078),(414,307041168638452088749129302044),(417,1139516821281816738),(420,1139514621251829917),(421,869298644079460514),(422,12953493661),(423,623994625845600194305648066696),(432,1135012671898681500),(434,4686036006805302992944),(438,4649056922773817245740),(446,869292046204321954),(448,80273342496835),(451,22951944259),(452,213861857525859),(453,887298196832829572),(454,896305396087570564),(455,950348591616016516),(456,124804368744580),(461,1459221259950268420),(466,125358017388676),(477,8191322758109539254407),(480,126458200178887),(481,436899747497435206),(482,126457663250566),(484,1477231810236170308),(492,15053020595190753755202),(494,923326993851793540),(496,572019281996030039),(497,932334193106534532),(499,62128916733974),(500,986377388634980484),(501,15238055567002373709911),(502,119860593524899),(508,59152694578462176571797440854736879652),(512,594278926303732231058777817224),(523,13134545706772720951337),(524,1842030525603495980),(525,572019281995948114),(527,7637744768021169315976),(528,1144046262788169902),(530,14966907031),(535,1085494518219399313),(545,2271892347914856037619194541916176),(553,14942159953224739758086),(554,1022576859977026959049090056196),(562,118209647976595),(577,563017030879158301),(582,15089914069593136472110),(589,15827855904980976943130),(594,9224371956933029675195),(608,1139547059999326365),(612,122113314269300151913152556),(616,76473265944715673285705885),(618,136354543165644),(619,1013423726350483601),(621,53332488618054),(642,138554573168781),(644,15436906723),(646,292768064666279956),(648,3984951637365066612804),(662,1612349146651181143),(664,1612345298024448007),(665,1000352270494138392211066527773),(669,9408961004756541432034),(693,20736843796),(694,572025879535607895),(695,436899745752383536),(696,292766964349345812),(699,68628616134686107977385322828968148996),(703,65804250032558405567460275649184743465),(707,13429734148748914294828),(708,2515296122367639840116399866781742),(718,5132068672287477190466749028606100),(719,1135039063399170220),(720,26296719413551618670665748),(730,13503521126143398363182),(731,13503584177088541343790),(732,13503584176538181550126),(735,72846340961457692071968918),(739,140204511453359),(740,1080995317645164718),(741,1144046262788145326),(742,1144045712428351662),(748,111232096386003657017385001),(749,76472675441733133644497041),(761,1909593318791725106),(765,124809335308436),(771,314470623664963439931160707076),(777,210015244230715),(782,77078282130749907755303060),(784,1144052860663316666),(791,1080962873125552180),(792,139103053660188),(793,188022595969046),(795,1130533811484336284),(796,9187519004480455909527),(797,18858246214),(798,1139526167600537748),(804,1117024655492980756),(813,572024230469492823),(834,1751936540138848260),(835,999887088743792787),(836,1769950938648330244),(837,3210048756537062826009),(838,508960090381033492),(839,1787965337157812228),(840,1751958533056086060),(841,1823994134176776196),(842,3318039),(843,1842008532686258180),(844,7748447747163028619411),(845,563003285842878534),(846,23690649625),(847,3514653),(848,1445717610041311280),(849,1286291),(851,3318031),(853,3481873),(854,3547409),(855,1033125766064871882756),(857,63473212927219888730776961222961381420),(859,3252503),(860,3173137230899041058820),(861,16644251744),(864,16779067539),(866,3514649),(867,3547417),(868,3219739),(869,3416349),(870,4612235516962065317968),(872,1008926177124515936),(874,3252519),(876,3350823),(879,2398346971949840908308),(880,1441220604597764125),(882,3547433),(883,1769972931565568044),(884,262472305979671133941301526556),(885,1783483730447679532),(886,14499618272979467206722),(887,1819512527466643500),(888,12953395335),(890,14794766178158820032578),(892,10537320595),(893,3449141),(896,4868332964280174423327107244474504),(897,51177428023221085793878941840464576518),(901,70124486754712069675851909),(907,3547457),(908,3252549),(910,3318085),(911,3318109),(915,3023177),(916,3481929),(917,69826169839652),(919,14942340130748496445506),(920,15237560094622271291418),(921,188573828259910),(922,222108194734179),(923,15385134050510213890067),(924,80273342496875),(925,756685010740740136),(926,9408915964911775596741),(927,2941225),(929,13134536697924198506501),(931,3514711),(933,1026900988382969956),(934,864771401797632064),(935,108099036648620036),(936,12876304794493026664514),(937,1134987379439861884),(939,1143994578694602878),(944,8117553784115428565140),(945,1080944183911415920),(947,963850593599782998),(948,1035908187637710950),(950,2398355985748044693540),(951,3449189),(952,3481957),(955,14020088513050473963580),(957,3449191),(958,3481959),(959,197369250111570),(961,277331515939669825596911108140),(962,2271899778577775274351287710793772),(965,732891333300500180891036860420),(966,684627416702812184),(971,3481969),(972,1008886589873487968),(975,810728206269186100),(976,657604719426961424),(977,127005942448278),(978,1071984270167023814),(979,39881464569980092012655502988820029460),(980,13134568224770857803817),(982,14020088513050473963612),(983,15385039458423552778281),(988,4686036006805437022256),(989,2150175605558518084890695901233196),(996,88520953921552),(997,51177427936563469212387987541813526534),(998,756683909819277361),(1001,8412530541513825001620),(1006,1860043276791988246),(1012,107602515458931721138618404),(1017,4237626170582651432904893260144566382616428548),(1018,136354073264332),(1024,70124486732194071404748933),(1029,11363649242107861958661),(1030,887298197302730884),(1035,136349710737540),(1041,71335183677961894102401192),(1046,1333122117302255623),(1048,1121495819930492953),(1050,1540287703248216083),(1052,4612194980714644938793),(1054,1044962122311188649),(1055,1148545463832322223),(1057,30528992813381748808515604),(1059,4612194980717128286268),(1060,1035926876180766772),(1061,1612349146651205719),(1063,14648255073431129866244),(1064,1337631218984419376),(1065,1026940575633997924),(1067,1148557008368713906),(1069,1540278906819649555),(1070,4169450602747180384273),(1071,4612194980717128286244),(1076,572024227247931452),(1082,508963389251969046),(1089,2398346974700297912356),(1095,62129319977047),(1101,846777897163571333),(1107,30830043577577798159613956),(1113,564567155771003225575670390932),(1115,15385147566807594008612),(1117,180327491051588),(1119,53332488618052),(1120,2150190453584585897409895756611588),(1122,869296994543485073),(1124,136349240836228),(1126,210015244632155),(1128,1139540462862303411),(1133,11363649245956354228265),(1141,176474837819428),(1148,7261357683376656222098046144528388),(1154,292766964349476900),(1160,235852828254300),(1162,1612356293946564646),(1164,436893148682616880),(1166,126457663250575),(1173,188023401275474),(1174,1540287703248683087),(1175,76473782579684604398510133),(1176,2892073),(1177,2892057),(1178,124830114099726115526074390),(1179,12349513878),(1180,210015244755006),(1181,210015244410942),(1182,3416421),(1183,3023205),(1184,391851652166107156),(1185,47833453633558),(1186,3383639),(1187,2810185),(1188,56630687858710),(1189,3416445),(1190,3121505),(1191,4612235516962065219661),(1192,563017030879158364),(1193,563017030409396301),(1194,1071984270166614182),(1195,62128917102660),(1196,47830433693715),(1197,1589814652148260876),(1198,188022327238678),(1199,3383679),(1200,3121521),(1201,37783433377478385121067088),(1202,11363464594523139842073),(1203,11363568183911840456729),(1204,119858781192347),(1205,139104931807296),(1206,136897519943744),(1207,1612349146651205702),(1208,136350247157824),(1209,3121473),(1210,136897654390848),(1211,2271904730338006202848682145497134),(1212,309519165997544756919495245870),(1213,25703489616),(1214,8456732736),(1215,495452590638293074),(1216,436899747228958790),(1217,3514721),(1218,2892097),(1219,107599010140683813456879657),(1220,1445688469291941924),(1221,14094852773213029195798),(1222,12349259923),(1223,869279400746729614),(1224,2892085),(1225,1860056472005304382),(1226,864795044384989340),(1227,707149814161391758),(1228,950360688592978068),(1229,70124818818631641123307656),(1230,8892267488468502978700),(1231,1139547605123973144),(1232,76473081297118850762317849),(1233,3023207),(1234,262470492037476332793191841836),(1235,103366442524819),(1236,896315842521899142),(1237,153933574250501),(1238,3416373),(1239,1265544484197122068),(1240,139100570427549),(1241,101166815191190),(1242,3137857),(1243,1441214007528095785),(1244,631419546256495266526410383522),(1245,3383655),(1246,153937466564615),(1247,116010826121366),(1248,9335052421375286984858),(1249,3137895),(1250,828761849185148989),(1251,12349366422),(1252,3121461),(1253,14020088513050473570349),(1254,3121509),(1255,37783433282875301464260644),(1256,139103389311123),(1257,14020097521897922011165),(1258,136901613223960),(1259,226503757905980),(1260,2531625),(1261,1603340847750209572),(1262,2629929),(1263,163281839292464),(1264,9371954918370892693659),(1265,76775054650753706875863182),(1266,37783433305389451108974621),(1267,1603349094557589540),(1268,1069618581469871414994426028097),(1269,139654687866966),(1270,101167217803412),(1271,3449175),(1272,3137879),(1273,210562315862086),(1274,3449161),(1275,6510215236),(1276,43985028718614),(1277,6510215238),(1278,7584096326),(1279,139102919516317),(1280,76171182117838041390874820),(1281,1139514621721690274),(1282,193520556802125),(1283,9334881263145949913236),(1284,3449129),(1285,3023145),(1286,1044961022799282309),(1287,115461875015701),(1288,93095405623582556569378866),(1289,19932127312),(1290,4169428084752466501714),(1291,108208269694868490568876102),(1292,1878069772278267964),(1293,9298023808193998979227),(1294,563017030140919868),(1295,4612235510914415722556),(1296,1116998822943662096),(1297,4169401045559898611733),(1298,76171182117838041390874757),(1299,828761849185075261),(1300,1540287703248683030),(1301,572024229395660862),(1302,4686022496006420422697),(1303,137454121795771),(1304,3121495),(1305,508967237542608944),(1306,108099036849946628),(1307,1711437685778513980),(1308,23623245921),(1309,4612172460519632535612),(1310,436899745752399932),(1311,1441187618913329169),(1312,2398355985748044693524),(1313,193521630584924),(1314,23019135068),(1315,1148555905367113890),(1316,4612235516959917514800),(1317,138555176222816),(1318,3514697),(1319,2695465),(1320,4169401048309482987558),(1321,114852565098909483380736049),(1322,139654687866976),(1323,139104865722574),(1324,193521630584849),(1325,216195324652494868),(1326,27917492244),(1327,53332488167444),(1328,999901932352151702),(1329,945824577910313307722951958572),(1330,202863116886054),(1331,153941761531924),(1332,14020088513049064480837),(1333,828761849184362517),(1334,4868370109736605133493845147959442),(1335,6789203482401191436310),(1336,125906699329705),(1337,1445691217265590289),(1338,180327491051590),(1339,8117414171977224265868),(1340,3547445),(1341,136901345706132),(1342,14429913266),(1343,1612349146651058246),(1344,1477242806694625348),(1345,114861087508179586625601596),(1346,14610298737421724516418),(1347,15237506057473788264470),(1348,851279847053607069),(1349,4612172457769041362992),(1350,508967237542707248),(1351,4169450602750603296816),(1352,62128917282886),(1353,436899746759098436),(1354,1121521659997552740),(1355,136897654390896),(1356,9224371956933029675165),(1357,1148538865957093533),(1358,169876224393236),(1359,15975173130948530479125),(1360,8117414155483744444556),(1361,136901815607429),(1362,828761849185280148),(1363,563012082338414621),(1364,508960088904638484),(1365,4685765762786892619796),(1366,136901815607460),(1367,292768063860973590),(1368,436899746758729748),(1369,16711590038),(1370,67101729398244386383511697),(1371,15680241428790008881193),(1372,228702781145136),(1373,3481897),(1374,19931537430),(1375,279808000370424893023302664236),(1376,180327490830353),(1377,16711589911),(1378,574472489769213077312093102117),(1379,3449113),(1380,2629913),(1381,1148531716178313370),(1382,117661570228358),(1383,7748497031952146794153035915075636),(1384,1044962122512515238),(1385,14611406631727425667101),(1386,153935184863237),(1387,1121523316177813670),(1388,12953493654),(1389,1333121018595975206),(1390,21542150166),(1391,1607853794636169276),(1392,1445681871416770596),(1393,990895282853224595),(1394,62870636653085369849487502),(1395,1711436584052031539),(1396,15385147558008749203476),(1397,869298643609600157),(1398,136902083264576),(1399,1062975421307985957),(1400,12349489175),(1401,9187519006127710158983),(1402,436896997980028950),(1403,680100175360483366),(1404,1144046262788087982),(1405,486444291670458436),(1406,66497856833789775383339156),(1407,7748194942240954521428800699899948),(1408,227056064061478),(1409,140204377366732),(1410,1720444884831576111),(1411,572019280922140720),(1412,1612356293946564678),(1413,12148048025),(1414,70126220694607953212260484),(1415,812178135063551577742605942825),(1416,101167015452695),(1417,846777897163571353),(1418,508966136084504593),(1419,132506654728337),(1420,127005942497455),(1421,14905446628856040898589),(1422,1720444885033427047),(1423,8117414171977224265876),(1424,1080981565830127687),(1425,1044962122310688903),(1426,38388006967749041380261936),(1427,8560320698771720708229),(1428,5838675975),(1429,180327490813969),(1430,1022418282630906004),(1431,8449626707038779580580),(1432,1040432680938946695),(1433,999919524538196118),(1434,9298023808193663434908),(1435,8449437547608159715461),(1436,131403989008559),(1437,180326685523973),(1438,24763826246),(1439,1062975421308764293),(1440,13577375657532561612848),(1441,1080943079768596521),(1443,66497856797758229383905413),(1444,1612345298226176038),(1445,1139540462862303355),(1446,1139531664621265005),(1447,8855301943827497287845),(1448,8855464055267173736489),(1449,101167016370311),(1450,12349513881),(1451,1130533264211607716),(1452,125355601207437),(1453,1482905),(1454,9408956492909435797708),(1455,22013337797),(1456,999887088273989767),(1457,13208440776058035019863),(1458,193520556793885),(1459,108313439338637),(1460,88514981232656),(1461,24763965520),(1462,136354408882380),(1463,981897982156210240),(1464,111225344823614089892069413),(1465,8892407130847169839230),(1466,869298094323663008),(1467,508945242477723665),(1468,1950091627557437476),(1469,1135032458006888515),(1470,14020097521898996146236),(1471,68916889231285583149793437),(1472,1720444884026376251),(1473,1711436584052031547),(1474,1711436584052023325),(1475,210015244132399),(1476,12953493527),(1477,508966138031079472),(1478,136353871487108),(1479,990910122031710233),(1480,103366241058964),(1481,103374078441400680801665031),(1482,6789217068525882196125),(1483,307042983687519092713074475057),(1484,572025878663102524),(1485,106115490029716),(1486,180326417072145),(1487,2687043),(1488,195720251220004),(1489,15385134053259932745778),(1490,74961813094416702725914684),(1491,14020966716625669070893),(1492,1711436584052072507),(1493,103366240927781),(1494,14020088505352482988085),(1495,139101174407316),(1496,1603340847884836932),(1498,8412706209390170570900),(1499,184668477859242006),(1500,14429864102),(1501,25636626539),(1502,17614096554156082120614521895129235460),(1503,13135667103081949831245),(1504,1612345298225651719),(1505,120960709066900),(1506,120960708673605),(1507,1148555359436914863),(1508,14094897809210108289103),(1509,14020088513049668231213),(1510,1441221708136063035),(1511,180326417162310),(1512,19949194611138482535448580),(1513,108312969494662),(1514,127005539819670),(1515,216195324652494870),(1516,940942028867029695485570416676),(1517,1333121018260430853),(1518,6789217032784438435865),(1519,9297974246605583335548),(1520,216195324518277140),(1521,14094897809208564785231),(1522,13577366650332836921392),(1523,990910128676315293),(1524,193522435891229),(1525,109413756354695),(1526,8892262985418631422092),(1527,11946606631),(1528,11945697303),(1529,15053047628335000698926),(1530,53332488167446),(1531,14905446628855839596585),(1532,1085495069049110703),(1533,981902380337037398),(1534,103366442524835),(1535,1950128466028929083),(1536,176480140083262),(1537,53331682861076),(1538,99515802632220),(1539,72845455265533976401526924),(1540,1711436585126035547),(1541,209461327659056),(1542,20738449505),(1543,572024230268117084),(1544,210015244755054),(1545,66498484090639526938181777),(1546,6789203550571247902742),(1547,6493974569610130817159),(1548,1387177408666705956),(1549,1603350193599430733),(1550,508963389251969091),(1551,1612345298024800335),(1552,13209454080476299665487),(1553,7084310912915574169664),(1554,14462814868921438027822),(1555,68010120926460533521105029),(1556,1441187618913361937),(1557,14020088513050138124341),(1558,23623114769),(1559,12349390871),(1560,1914160141344555088),(1561,75264155698159163523211305),(1562,56631359103056),(1563,188024743452694),(1564,563003285909954620),(1565,131404995559591),(1566,1612350795918622799),(1567,4169459609949858037808),(1568,68915560935102388437680260),(1569,9335178527112722612397),(1570,9335178522162772713645),(1571,120960977502356),(1572,15033639008),(1573,9187550532977523703905),(1574,1085497268072390820),(1575,227054990278678),(1576,55616491367525793297211525),(1577,1121526065091354820),(1578,911199133069738041490151178309),(1579,1121523316177813639),(1580,16711590023),(1581,188023401275414),(1582,12349259815),(1583,6789203552227763978280),(1585,6936846554941240811728777253167108),(1586,1544791303614152742),(1587,7121289991448763318417),(1588,27649507398),(1589,1603340847884836900),(1590,563003285842878486),(1591,563012082338471996),(1592,1126026915805282482),(1593,4612194980714980483113),(1594,16710893635),(1595,1117016417277452433),(1596,125908712800453),(1597,1013423727357198486),(1598,1603336997177827369),(1599,1067452079008948356),(1600,9408879933364501004454),(1601,1031445275040972933),(1602,1139548160517439645),(1603,9187347846801680384133),(1604,9187347846801680384148),(1605,216195324518277142),(1606,1657386790648406055),(1607,1040453574143393927),(1608,9335137996365948010660),(1609,71637304344289428509073540),(1610,1139548157295960173),(1611,15385071001762416369684),(1612,1040457421158686884),(1613,1657386792661819409),(1614,1135039063399170237),(1615,2695489),(1616,13577312605486631624745),(1617,138003474841748),(1618,572017632325795902),(1619,72845344589573134576918664),(1620,70126147164355531113824388),(1621,70126147096801536703266948),(1622,103366367436633605014601732),(1623,238048629981232),(1624,127005741097110),(1625,32040297616812779986280454),(1626,98967322140813),(1627,4686022496006085288016),(1628,1441220604597878837),(1629,66498483964537087903039633),(1630,1144046262788145329),(1631,887308094182588581),(1632,127008962560169),(1633,136901345706141),(1634,99516138307731),(1635,14020088513049064284205),(1636,8449626711987856973988),(1637,77078245453459833968918678),(1638,1720444884832018511),(1639,13171484234765509861417),(1640,153943977402393),(1641,563017030140698653),(1642,127005942497449),(1643,1657386792662081584),(1644,1585335794821365789),(1645,193520556802065),(1646,131406002446470),(1647,8560329705974331129990),(1648,23623114829),(1649,136900472651816),(1650,704536),(1651,16710811672),(1652,1080990362929848399),(1653,136905304703000),(1654,123323420585954960200024130),(1655,2150098845719447346883892655210500),(1656,8781695141205238923414),(1657,8412679160296561352741),(1658,5152328797761643523430703074508974),(1659,262470492037476332790507159556),(1660,11363649242107862130708),(1661,13503521126143398363185),(1662,1121490876557967510),(1663,125906229338245),(1664,990907379897245829),(1665,117661570228361),(1666,1333121018596032553),(1667,4169401036213244305413),(1668,8117414157133615939717),(1669,20856405592772658254225414),(1670,2150190453584401461496005454520324),(1671,69826572378191),(1672,1612349146651090995),(1673,436893147541610532),(1674,1333121019401314345),(1675,1720444884026400827),(1676,12349489191),(1677,14647106653327127003140),(1678,15089828501747556081668),(1679,1711436585125765173),(1681,14905541226988472623148),(1682,1612345298024652847),(1684,1261055726097432583),(1685,115465033918169381509677135),(1686,76472970819332340091953300),(1687,14020088513049668362285),(1688,10921796606004346257414),(1689,1507491),(1690,13577884562641187070032),(1691,13577312604387119996945),(1692,93091014645392451370721300),(1693,106114013405334),(1694,106114818711702),(1695,1044962122311188615),(1697,7305658334849832984711),(1699,11363487112520941248532),(1700,123315119627687931564097602),(1701,1333125416105615396),(1702,7305658333200229924999),(1703,14610330271413866733609),(1704,32039855025575894637199399),(1705,1216014784571498502),(1706,9408965499558397477014),(1707,51177427936563469212387985891740778502),(1708,180325745983495),(1709,1085497268072390852),(1711,12349390983),(1712,13577312604387119996969),(1713,631425893006340754539971584148),(1714,1135026966690889852),(1715,1035947774888738918),(1716,1080952428771672092),(1717,1085493419445690537),(1718,1387176309222187044),(1719,14905446628856040955950),(1720,114859316620739711664037924),(1721,1603338098971279396),(1722,15053110678729783885870),(1723,13134644792563807584292),(1724,6494042131851214160008),(1726,13577312601638340788271),(1728,123155436830816),(1729,14093884496544566591535),(1730,11363685274753373192237),(1731,125358352932996),(1732,115464222261428487545389103),(1733,115465993148859566883962927),(1734,12550717590),(1735,16644235396),(1736,3800484190580791099414),(1737,75264155684703894810968198),(1738,76775645027646455489609894),(1740,136354811256985),(1741,8855513642150262997146),(1742,11363433067675876753413),(1743,1387141674538803220),(1744,623994323909329235073576566948),(1745,1121522759509000256),(1746,202867479183377),(1747,4169401047208830509092),(1749,139104865755262),(1750,7221154384979205387013652677926948),(1751,136904701190294),(1752,2150158273491163044391430960373764),(1753,54500498012690629842802972247218864132),(1755,3579082725450198777904),(1756,7342632901535245418628),(1757,138548599619708),(1758,4169256927621164466193),(1759,828760199112368275),(1760,8117553768722064375948),(1761,9335183032362221281449),(1762,626473226892744839257891913916),(1763,15238096099399221370967),(1764,837764099563724943),(1765,122113314269304002955452469),(1766,16845684886),(1767,38387564232380473133367375),(1768,508967238280945744),(1769,117661570228367),(1770,1914091971422199856),(1772,732894659322518378691472687110),(1773,131403988983958),(1774,12349390899),(1775,851279296895164548),(1776,837764099563708551),(1778,614084758006532751171349880980),(1779,1148554809681158351),(1780,136902083346496),(1781,1333157305701015593),(1782,194065480204308),(1784,2150158270771006118239079124811820),(1785,62128916733972),(1786,13577871053489693007913),(1787,8781695141208057888974),(1790,77078245453459833968918681),(1791,11363464594523139973161),(1792,9150274191577006022788),(1793,15235219606),(1795,1143997328278978686),(1797,17047494782),(1798,136901278040116),(1800,139104865886304),(1802,3209972179398599802899),(1803,7748752016770491292439080270831660),(1804,4169256917176542240788),(1805,1540278906819649543),(1806,136354475475031),(1808,122113314269300151913250860),(1810,1040433780048060578),(1811,140204713115744),(1812,16107044960),(1813,139104865755200),(1814,8117414157133615865989),(1815,999912927468372113),(1816,1139536614974398628),(1818,84931724760342915893960726),(1819,311995045965322454789477769260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fca5a2c0850141 0x162c6264bb38832 0x31361c98b2a97e7 0xaf24d7c9af021d) (w 0x1af44d6894512ba 0xb72630c10f0d7e 0x17b423a4d218bfe 0x115c2f687e89a4f)) (q (w 0x5544f0815a8fd3 0x11d24f0c08b083e 0x251446d8d418be2 0x35163ba876b14f2) (w 0xb7416f81c715ed 0x18ee31d811495ef 0x2b6a2b5c56b0581 0x15aa6aecb490e7e))) (q (q (w 0xf3a6bdc32b0186 0x11ac2934d7f823e 0x67c1cc85149b2f 0x11ec5888b489b53) (w 0x2c461d689451376 0x26e26dac0af01cd 0x6746bd49b98a9a 0x378e24987f09baf)) (q (w 0x8121f6c3ed071d 0x11c0ad4def8536 0x83c14480229bf3 0x10dc25884f29bf7) (w 0x382613183769c0b 0x1f4e06e81670fa5 0x452707c0e917a9 0xda47044e1388a6)))) (q (q (q (w 0x29411d80229c13 0x387e144821e8047 0x106e32d85e90835 0x358a32dcbfd1065) (w 0x12e25fec4cf01c6 0x84c63347518ea2 0x388e028811c9ac7 0x1672719c3991175)) (q (w 0xecc4b7459d899e 0x25140c1496f8b4e 0x2d6c448418392be 0x37ee0458dfa9c73) (w 0x27ca71dcd1d0f1d 0x27ce2788bc9081e 0x2f26197826906f1 0x190e32182510b69))) (q (q (w 0x1e8a49dc5e91276 0x157a6b1c2f11ac6 0x64c29285270a0e 0x17740f883930ae6) (w 0x1c6a71ec27507a2 0xabc42b4e3f8d0a 0x390e14489e09c83 0x1492722c013071d)) (q (w 0x10dc1ec41b98372 0x39265e087029c8f 0x392e2b2884b1205 0x34d62b185651a69) (w 0x2d24376824d1849 0x1a5a126ce4b1096 0x1a4a612c0c5017a 0x34c3ab4e4b95aa))))) (q (q (q (q (w 0x381e07e8e069c9b 0x393e1ff83fd0a3d 0xeb41e64e5188a2 0xe6c68e87209ca7) (w 0x34b272ac9ab0226 0x114c58d4d2d81c6 0x2a6e22f8a9a9caf 0xf3272cc10305c9)) (q (w 0xedc23d4e5b803e 0x116c42d4e5d81da 0xeb441a88f890b7 0x270e4e1852c91f3) (w 0x7c272fce130dad 0x77c72c4e6184ea 0x384e70986ee9cb3 0x22aa59fc1bb167d))) (q (q (w 0x22a2731c6650cda 0x106c48f4e658836 0x398c311897d1212 0x19a473288a29ccf) (w 0x398c311897d1cce 0x21dc20d887c9ccb 0x333c6354e6790e2 0x15cc4978092999f)) (q (w 0x194c48f843b199e 0x21e4484819d0c2a 0x7c2734c89311fa 0x3514372899306e2) (w 0xeb40ce87750ed6 0x39ae62e8b009a8b 0x46405c8d390dee 0x2e5c657411988e2)))) (q (q (q (w 0x25fc25587490b5e 0x106c1d6898108ea 0xaec606811892ff 0x3dc4bf85f108ae) (w 0x67408581890656 0xaac0e586ae8233 0x1df446d82c11692 0x1d243a2892f14f2)) (q (w 0x1fa423884750bee 0x46441384cf01ae 0x31ac1c983950ae6 0x249c6a285151b52) (w 0x140c0ce83ad1cd2 0x23f443c89091126 0x124c085862311de 0x26ec47c41199cca))) (q (q (w 0x288c5544515928a 0x1fa65118df28d5f 0x9ec379c6910de5 0xddc2c48c6a84f7) (w 0x264c386876b06ea 0x10dc6ae81c9033a 0x200a2c4c3ad13f6 0x23e6404876b87c2)) (q (w 0x9cc5b1873f03e1 0x199447c497f9c52 0x125247cc8050ca2 0x247a5cbc4730cca) (w 0x3452606c8790d5e 0x348c6b78bf713be 0x3142c4869306ce 0x243c49187a7017a)))))) (q (q (q (q (q (w 0x35740e481cb1186 0x194473386af11f6 0xeb447c8b97181a 0x46608c8e650c46) (w 0x24344838a230419 0x23d443886510cca 0x399408c89091206 0x19944bf88f28233)) (q (w 0x21b4477819d0ca2 0x399408c88e711ca 0x116425589808233 0x8360608d1d07b2) (w 0x212431786651125 0x21e208cc119110e 0x19ac08c4589891e 0x1e9e20d89268c5f))) (q (q (w 0x123c48f897f8caa 0x2422317c1190c5e 0x46608c862f091e 0x1fb2317c48f1125) (w 0xbac57b49df8926 0x199424a82af11fa 0x35fa5cbc11908e6 0x2d6c4028a5117e2)) (q (w 0x21e448f843b055e 0x39941d6811911de 0x23e43fc4a51972e 0x2094106811491f3) (w 0x10ec35e88c3121e 0x250c5888433086e 0x23ea588c3ad13f6 0x26c44fd8b110876)))) (q (q (q (w 0x2c461d682ed055e 0x23b4606c41b11e5 0x194424988f91622 0x23e608c8b9714a2) (w 0x289a528c4330d65 0x24c05c82ed055e 0x124c21d87fd1806 0x21c47328665120e)) (q (w 0x46447c890911ce 0x23e61b389a48233 0x2d2a513c4911009 0x348c1b986450636) (w 0x10d42b985790e5e 0x32842eb88cd0872 0x1df438b87910f82 0x16945b187811376))) (q (q (w 0x22ac48f892704e6 0x244c47e88791212 0x19bc3358655118e 0x46608c84c50cce) (w 0xdce2f88b7913d1 0x16e2322ce350225 0x18fc3c78a57081a 0xc7c2b982510832)) (q (w 0x3584650831b065e 0x1c5c3cb837706f2 0x9cc48987650ebe 0x14a427889270c2a) (w 0x57c24a431f8876 0x209a197c47317fa 0x25f4493832f063e 0xc7e43c88ef0c46))))) (q (q (q (q (w 0x1d6449e8b890aed 0x27dc27883990eb6 0x231c18f86410d02 0x247c21d88fd1226) (w 0x5a40f5431f91de 0x38cc1a1857701d2 0x24f41f589f503ba 0x1d6c3ac875d0dca)) (q (w 0x216448988c70eca 0x1a0421d84f105e2 0x1ec48f88ef0c82 0xcbe47e8893033a) (w 0x2f522dcc32b0125 0xd242e181dd12aa 0x18540af80f70b3a 0x249c2dc882701ae))) (q (q (w 0x1ec449832f12fa 0x188c48f8561063e 0x21e442c88ef0232 0xcbe58b85da863f) (w 0x9c42dcc43d1a25 0x27a63728d04919b 0xea46a8861114c5 0x27dc4fd8adb072a)) (q (w 0x1c5c70489e904d2 0x1d644af87650dca 0x2c5e06b832e9623 0x1aca588cb1109e1) (w 0x9a45a5ca630c22 0x1c5c4f4895f1c12 0x2c5a5b1c7650eb2 0x2d8c27784a710b2)))) (q (q (q (w 0x173c5888433086e 0x1f8429488c71226 0x1ec47e819d119a 0xaa43b64b17856e) (w 0x1db61348bf71a46 0x1d243d783c708e9 0x1db41bc89e90e1e 0xcac5b283730e5e)) (q (w 0x10dc5b18b17104e 0x231c2948b110866 0x23f40ce85cf1226 0x23321b9c8790232) (w 0x22cc0b087e11756 0x21e426780e306b2 0x257c7048b4a878f 0xe541d488b38e2e))) (q (q (w 0x6644f4c7650eb2 0x233427889f713f6 0x27a44fd48cd887a 0x1d624f4c4f113ee) (w 0xdd2459c7651166 0x1f82588ce091636 0x23f443c88cd0fa6 0x29423e9c8c71226)) (q (w 0x38142788b6504c6 0x28244c181f11a2a 0x1c34388871512be 0x1cbc6918b10919b) (w 0x10cc21b88b316ca 0x1f4a459cbc913d2 0x2423e9c9270a52 0x23344a2895f033e))))))) (q (q (q (q (q (q (w 0x3ac459870d0e2a 0x209c3e988050c8a 0x231c08c8529078e 0x249c43c88fd1226) (w 0x398c49383731126 0x23bc18f85cf0ca6 0x358428781f08123 0x2aec21d82731176)) (q (w 0x1ea18fc7970e52 0xc6c04943738926 0x143e2498090878f 0x36040ee8a031545) (w 0xbb415782df05ba 0x464422850f00f6 0x19143c647d38122 0x281c55180d30eae))) (q (q (w 0xb7407481dd1406 0xabc16f8c591a66 0x46403d852905da 0x2443e984930ca2) (w 0x24f456185768c8b 0x27dc3ad87590732 0x10ec287807b09e2 0x226445088a51152)) (q (w 0x464311866912ea 0x19944b586450122 0x123c048c0910c8a 0x181e00d86068a1f) (w 0x1c445638e0f0225 0xc6c50183790c8b 0x2e423e9c2af10b2 0x7c40c98d8f01ca)))) (q (q (q (w 0x3a408986c31576 0x7ba459c80510f2 0x9cc3618abb17de 0x2aec3898532919b) (w 0x2e44229819303e2 0x45408980b901da 0x231c3e988b3119a 0x9cc40282af1226)) (q (w 0x14ce03d88791156 0x247c2998d2d104d 0x19bc32a89270cd6 0x46403d80910a1e) (w 0x172208cc0910922 0x10ec69a4533884e 0x122446c45c9921e 0x22ce0728b368fa7))) (q (q (w 0x4523e9c7d31225 0x30aa4b5c6c7153e 0x30ac45249e99296 0x16f43d24a07911a) (w 0x294617982de8f4b 0x2b0e25983391439 0x307a588c5731855 0x12cc4234b179a4e)) (q (w 0xc0430182049697 0x63c0c88600840b 0x2de602682e496c7 0x21625c4c48f11bd) (w 0x121c46f4b97891e 0x2b6c12281f09757 0x6347124bef833a 0x2a6a5fec5070a8e))))) (q (q (q (q (w 0xcc44824a9b897e 0x363c172490584d2 0x18543404c1f855e 0x7943df4caf8c7e) (w 0x2c742d283650f7a 0x37fa0f2c5750a06 0x2cb45064365866e 0x4a41b14b1d8376)) (q (w 0x2cb625483d88253 0x148a689c43f1c79 0x83c3d14d278a96 0x34e655f85d49a5b) (w 0x3a46a2c3ad1285 0xf6c1fe8cf49b53 0x25144b38a2887fb 0x43c35f86bd135a))) (q (q (w 0x15546544a298186 0x1fac24988589953 0x6340088cde8fd7 0xfdc1e44cdf8322) (w 0x6440c585208793 0x383e2ca85249bff 0x232220ec41d0789 0x389600880150016)) (q (w 0x196c16880e306c5 0x38a624487668cb7 0x389271ac48919bd 0x3b40024e3d8912) (w 0x4cc5118d07015a 0xde408a81131486 0xc7c38986c30ebe 0x152c39d874b04e6)))) (q (q (q (w 0x38f44208cdf1b26 0x440058015109a 0x1fac41d8191031a 0xbb432d41919c4a) (w 0x62c0c782111066 0x21361b7883b843a 0x1abc41782f71a65 0xeb44308651109a)) (q (w 0x64471287eb07c2 0x4400a800b1c52 0xbcc71241919c4a 0x6460c888371a66) (w 0x9e23f5c3391071 0x122446442798de6 0x20be2548c088de7 0x26b449e89db1015))) (q (q (w 0x123c42241a5834a 0x84432d41918322 0x20cc10e818b031e 0x84613b8378831f) (w 0x5400581911191 0x116470d41918022 0x30c05e84b70d26 0x2ad210ec71f018a)) (q (w 0x154c586465b820e 0x14fc12d85ca9017 0xd2c644425b8a86 0x68c6b6484d855e) (w 0x11c24edc9cb066e 0x2c3625384b3180a 0x1b42604c1911015 0x2c345484c89891e)))))) (q (q (q (q (q (w 0xf843ab88570ea6 0x30243b483ad0722 0x1bcc5fd838b071e 0x6441f483dd07c6) (w 0xf741f18c89055e 0x702604c19107d2 0x2a9410c8b3917fa 0x646028cc3172a)) (q (w 0x11c2602c2af05da 0x2c342698a430d3a 0x96a34ec1310c46 0x322608c8e410a96) (w 0x3014644869d0ea5 0x30241c683910b9e 0xe2c1c784930f1a 0x123c36886f317f6))) (q (q (w 0x6441f483dd07c6 0x1d4c5868a428d3b 0x1d5c39486510ebe 0x1da41d683e1079e) (w 0x123c368843b0d3a 0x1bcc5fd838f0716 0x6441f483dd07c6 0x15d462988528d3b)) (q (w 0x8d457e4c058ae6 0x2cba57ec23f0a4a 0x30d45fd4b2f845a 0x123c368843b0de6) (w 0x6441f483dd07c6 0x302440587689813 0x37cc3c6480b8322 0x129c23884930172)))) (q (q (q (w 0x1d4c3058c050d9a 0x1da412d854b0232 0xe442e7875707c2 0x202c1c7838d0716) (w 0x1b4421d86f317f6 0xfa41ee83e3091e 0x14ac6ec4c058322 0x34a456d8a750baa)) (q (w 0x1afc36e87250f26 0x2e406b8c970f1a 0x10ec3798bfb0e72 0xf741f1848f0da2) (w 0x1e7c0ce819107d2 0x3026405873b0d3a 0x10641d483ad1ae9 0x1e4c2ec8a750baa))) (q (q (w 0x129c45b86dd0e4a 0xc9400c8c0908e2 0x1ce441c8339066e 0x1bcc5fd838f0716) (w 0xf8c24786d10876 0x19040c883e907ba 0x1a743cf819d180a 0x17662ba880b0e76)) (q (w 0x1e34357865d16dd 0x152c3b483ad0926 0x188c2ec88531402 0x1b441c583910b9e) (w 0x30143798bfb091e 0x1a743cf880b0e76 0x6441f483e307ba 0x176432887528bb3))))) (q (q (q (q (w 0x131c23845d9980a 0x17662ec88c88d3b 0x151c29f81d70ac1 0x11e62f484788ac3) (w 0x1cee0898d0b0229 0x2e4429185491939 0x141c1d181bb167e 0xb1c31b85249017)) (q (w 0x17dc22f8dc48c6f 0xb2c1638a5708e2 0x118418a42cb80f6 0x31e41654853998a) (w 0x185c10f8bfd0b8a 0x1a025c8c8590c32 0xb2c31f85c1098a 0x150c2a4851d0a36))) (q (q (w 0x1b0446481df0a8e 0x6dc0dd85071722 0x77c60f42cb858e 0x6a228dc1bb1192) (w 0x1a4c36786d70412 0xe400e80eb0d0a 0x7bc0f881150226 0x2d4c56c41a984e6)) (q (w 0x1d9a104c2af05ce 0x1a22367c0f301f2 0x25cc4db4b53817a 0x236a5c8c3330c5a) (w 0x2b9e4d6894b15ce 0x2fee4d6894b1ae1 0x301605e819d1c29 0x35fc39180ed0a29)))) (q (q (q (w 0x243428183ad079e 0x238c21d89a1018a 0x233c24984891012 0x199c4798623152e) (w 0x156c6f74515912e 0x21847038cfc8ccf 0x322621e83349813 0x225c0d881ab1811)) (q (w 0xb1c60a41ab924e 0x2024074887d0586 0x1d5a60ac2c7126e 0xbb455189a718b2) (w 0x35b61d489429a17 0x342a6b8c3b90f49 0x225c24981ab182a 0x14740e141ab924e))) (q (q (w 0xcb45fd451d8066 0x35ec41584cf1252 0x288c70c4c15894e 0x35d6196856a9a17) (w 0x364e70186030a3d 0x35d454b4dc585e6 0x381c6e288af1552 0x8e4629890d075a)) (q (w 0xc423781c3037a 0x23cc15b81930172 0x202424488e3091e 0x381c3028d929b8b) (w 0x1c5c51f4d938472 0x394c0b0872d0fca 0x312c0938b729bdf 0xcb433f8def121a)))))))) (q (q (q (q (q (q (q (w 0x2dce45788f30c46 0x23cc5b98d0b152d 0x20244578d7b1056 0x14641ce8149028e) (w 0x364c1c9846b0a3a 0xadc0de8235046e 0x371424488e3091e 0x64c4578d7b1056)) (q (w 0x28fa0a3c87d1012 0x111c050451d94e6 0x14743f28161011a 0x117c28f858d001a) (w 0x15541d184710bf6 0x28fc1a787e494e7 0x12fc266870f001a 0x288c4918a73182a))) (q (q (w 0x23cc3118d75065a 0x288e4048d7b1056 0x24a43328d0b1245 0x51c013802d1446) (w 0x22bc6e2848f11e6 0x51e43e88090326 0x12fc266834f0019 0x14743f28aa11447)) (q (w 0x9c639832d1246 0x6fc0e18929046a 0x51c4808b590122 0x64c4578d7b1056) (w 0x1224471848f056e 0x51e6e2887d1012 0x108e0548423013d 0x19cc491451d82ea)))) (q (q (q (w 0x129c0c9885f14e7 0x23cc48080911252 0x51c24488e3091e 0xb0419c89748123) (w 0x30c08a86bf135a 0x29ca550c36f1012 0x29ce36387651486 0x380c33986031401)) (q (w 0x29cc08980e905e6 0x2a8441584cf099a 0x64c253846b0122 0x51c404848f11e6) (w 0x19cc3018a248123 0x17ec2ff8a511c0e 0x58c0a4446b88e2 0x32fc11a823714e7))) (q (q (w 0x163428f446b88d6 0xa145754b738aaa 0x1f940ba8e2d0152 0x9c016857310ba) (w 0x2184655851f1ca2 0x21f449188f30326 0x11c42fd8b730c06 0x11ae23583db073a)) (q (w 0x2d640df823514e5 0x64c550882b08d6 0x51c6e2848f056e 0x249c0a386690122) (w 0x249a048c9270926 0x10cc57a41478926 0x21840f9837c88d7 0xc041bf41f3915e))))) (q (q (q (q (w 0x9c102437d82c6 0x8d45758c0903a2 0x22bc43081f306fa 0x6d442f890083e7) (w 0x19cc49181931812 0x2942102c67511e6 0x6b47038757056a 0x20ac25986f1040a)) (q (w 0x22bc33a88f303e6 0x7ce493809112fa 0x243463585d31095 0x1bdc4dd82b700f6) (w 0x27ac102c6fd0ee2 0x26b4387819306f2 0x13ac1b785cf0cfe 0x6ac0a381f314aa))) (q (q (w 0x34941b6437d924e 0x81448683770a06 0xca424488e300f6 0x173c33f837d063a) (w 0xdbc15b81931236 0x51c0f98a5509d6 0x26ec0d58901124e 0x8164d6870f0dee)) (q (w 0x30842db8e3b1a89 0x26ec467884b15aa 0x7fc703437d8a06 0x243417b81d71b5e) (w 0x248c2ad88e306fa 0x91c13089010912 0x2a5c1968cb906f2 0x1b144c1870f040a)))) (q (q (q (w 0x202437b86ff135a 0x2440a381f314aa 0x1d5a0ffc9270356 0xb8441581d50df2) (w 0xafc16082a70656 0xaec0ea8ddc840b 0x24a437c832d0eae 0x81406185151056)) (q (w 0x78c15b819305ee 0x52a102c9011c0e 0xcac494882b099e 0x24320a5c31b065a) (w 0xb740e381d71b22 0x52c15d82a70be2 0xc417b8cfd01d2 0x238c102802d035a))) (q (q (w 0x218448081ff0912 0x51c0f988090326 0x51e49381ab0122 0x51c0da81af1811) (w 0x2460d58091124e 0x51e16f82b3043d 0x2b6a0a5c0390225 0x147400641ab957a)) (q (w 0x320f9c4cd097e 0xb020ffc4cd097e 0xdb2102c0c30672 0x286c0a4437d848e) (w 0xfc41cd45158282 0x14762838d2687e3 0x26fa2dbc4dd18f1 0xf9426946f1838e)))))) (q (q (q (q (q (w 0xdcc44544d387b6 0x1be6328889486e7 0x199444883e106e5 0xdce44a86f9112e) (w 0xdcc37cc4891109 0x217e226899c86e7 0x33c244ac43d1561 0x27ae2408d2d15f2)) (q (w 0x1cea50dc00701cd 0x1fbc1e881ef0296 0x218c139843b1102 0x27d43ce86e50d8e) (w 0xdcc7064a738f2a 0x1eb4567888886e7 0x1d6c3ac894b12be 0x2a861b9860b1486))) (q (q (w 0x318c444839907a1 0x257c15289f5159e 0x22043ac875d128a 0x12bc21d860b111a) (w 0x2a861b98aa10952 0x124c44287ef09e2 0x224a558c43b0912 0x19744494abd8912)) (q (w 0x2d663398892959f 0x224a5b9c26b0bb9 0x224456788971562 0x40c66e4ab196b2) (w 0x2cc16e82e312aa 0x224c5588e0c8167 0x31e42c68d5a9563 0x2d666f684f2959f)))) (q (q (q (w 0x55a604c1070909 0x193a60ac10702c6 0x1cec1e84c6b9b36 0x24b44d2473b937a) (w 0x32ae1b98892925b 0x121265fc5df0c7d 0x35c216dc5ff05b6 0x190c3234cdd8a92)) (q (w 0x196e0b0865a8c87 0xb82678c43309d9 0x2a12685c2b50202 0x346e2d7892b1a36) (w 0xdaa05ac0e10169 0x94430989a50662 0x1c2430586471822 0x12fc54c46478e5e))) (q (q (w 0x286e0078a1a8e13 0x2f0a54cc4bf1b81 0x2140524d25873e 0x23145758a76814b) (w 0xa45e14285850a 0x349e1d18bc294ef 0xeea696c2a30815 0x182c56143bb820a)) (q (w 0x24f44a58a829ae3 0x2d4e0628b529507 0x29ea207c40f162d 0x75c17485530e16) (w 0x2540aa470b8362 0x2c5e159812505ca 0x36463fb80c31031 0x14a41264d93910a))))) (q (q (q (q (w 0x116459d8d1a849b 0x212c23d8c1b0072 0x24f41d68b491256 0x1dec4fa89ef0f7a) (w 0x7323bdc5030f7e 0x251423d84750bda 0x1b4205484b9376 0xb6434c406d873e)) (q (w 0x2b3216cc2af059e 0xb9421386998202 0xabc00785430a82 0x34c16c4b498a0e) (w 0x180418a83131692 0xb66157850708c2 0x148411e80d305a5 0x141c0ee821f036e))) (q (q (w 0x2d2616c8015055e 0x2d2415780af05c9 0x148411e82d29837 0x1a645ea4d9b836e) (w 0x109c60d8d9b043e 0xb645a485430a82 0xabc283800f002a 0x1a6602582e485b3)) (q (w 0x16f4157853d159a 0x148c506838a8b7b 0x2f4c2ef851e9693 0x16f42a181df1692) (w 0x16f666f82d90a0e 0x77c1c681bb1691 0xb6428385410a7e 0x17643b14c1b99be)))) (q (q (q (w 0x366e5a481bb0ec7 0x366c0ef86990a85 0x337c16c82af0a0e 0x14fa2decc1b0b7a) (w 0x2f4c1c6851f0bbe 0xb645a48d9b0376 0x177c2a042d98a0e 0x6340c888551bfe)) (q (w 0x34fa0c6c50705b2 0x16f40c682d9877e 0x64442a418d8a0e 0x341d08e0e8323) (w 0x327429245bd8376 0x215656e89b68d33 0xabc56ec2e705b9 0xbac6df8db89693))) (q (q (w 0x1a6260dc2af19fe 0xe3234cc2c706b2 0xb940258d3f81fa 0x247a6cdc2af0376) (w 0x36e60c685490a96 0x4bc0ac816d0929 0x3f41c683a30d32 0xf94214825f00ca)) (q (w 0x10940258acd07b6 0x141c10c82dd05ca 0x14d42a6854b055e 0x64429c8c1b1692) (w 0x34fa032c18d0a92 0x12c56683db1016 0xabc16e82e50592 0x6440328a030a72))))))) (q (q (q (q (q (q (w 0x366a032c18d0a92 0x6342a481910a72 0x363c46681148593 0xb2416980b901ca) (w 0xabc032880510f2 0x14e460d854d0a96 0x36e40c685490322 0x14e42a58b491156)) (q (w 0x101c0064065831a 0xb266938b3f093e 0xb241c6810105c9 0xee422e89a90c02) (w 0x141c29c8065077e 0x6342a48191055e 0x132c272862080cb 0x128c22e839d08e2))) (q (q (w 0xb2427180168593 0x331442984850946 0x117430080650202 0x3272164c507055e) (w 0x2cfc1698635080e 0xb921c6cd270376 0x1096084840783be 0xb221c6c0e50719)) (q (w 0x10941c686f301a6 0xabc283845d0c02 0xb4a164c18d0a92 0x87a1abc1b706ae) (w 0x15240c882af17aa 0x2774370438d831a 0x21e4492882703de 0x2a4455891f0f9a)))) (q (q (q (w 0x71c34184fb09fe 0x8bc11d806105ca 0xb4c17382eb06aa 0xe340db8aa506ae) (w 0x152c2a482af10a6 0x3c004818d0a9a 0x2ff2004c50701a6 0xcfc1a5822f9672)) (q (w 0xabc1738b9b154a 0x1940c685490322 0xc4c117821e867f 0x2607e8008845f) (w 0x109631083e50b95 0x151c212861b0e79 0x18dc59f838b03be 0x6dc1698355047a))) (q (q (w 0xabc283820f0426 0x1940c685490322 0x17143fa423d8012 0xb2c5fe821f1c62) (w 0x141c30b861906ae 0x1942a48191055e 0x152c16488df05d6 0x202c60f449f831a)) (q (w 0x14dc2e1862107be 0x1940c88bfd043e 0x128e0c6854b0a92 0x128c189851b05a5) (w 0x6342a5849f047a 0x141c15786010012 0x2a9411782ce847b 0xabc2838601047a))))) (q (q (q (q (w 0x1940c685490322 0x16f47188e44845f 0x117c0c882c70cf6 0xb1e265863e847b) (w 0xb4c0dd8103071d 0x170c59c85c5047a 0x141c5fe838d043e 0x15240c8854b055e)) (q (w 0x8bc0048065031a 0x282456381a8847b 0xd1441386e10e22 0x14a4285851b05a6) (w 0x9cc46382af056e 0x152c48f854d10f2 0x38c20d4c18d0a92 0x22ac0d489250596))) (q (q (w 0x152c28388df100a 0x241648065031a 0x9bc1b64065847a 0x6dc66441a984ce) (w 0xb2e1578e588593 0xe3c67f8065166d 0xabc19f822f0596 0x240c685490322)) (q (w 0x196283839d0592 0x19407282cb07b9 0x240c685490322 0x8be07c8b3080cb) (w 0xb4c2cb83470479 0x6ec59f880b067e 0x194165876301ca 0x6342a482af0a0e)))) (q (q (q (w 0x37c3b140098012 0x141c7184065819e 0x63630a82c6819f 0x6346ef82351371) (w 0x16540048507019e 0x33e00984070566 0x42456b86550929 0x77c067804b01f2)) (q (w 0x130c27d840a819f 0x11743268484831b 0x151c56b818d092a 0x141c2928cb503be) (w 0xb8a0c6ccc10012 0xdfa08dc1df0236 0x9cc546423585e2 0x21e448f88ab11de))) (q (q (w 0x168c253811b046a 0x8d624881df0a8e 0x8d42058d430545 0x6f4597818d0922) (w 0x31e42928ddf196a 0x2b5c66080130012 0x1d8c08181df0a0e 0x87c1598e58831b)) (q (w 0x151c2e1818d0b32 0x1d8c00981df0a0e 0x31e428f418d8322 0x6bc6c6821e846b) (w 0x8f62a68c99107e 0x31e411e830705c5 0x77c02586630012 0x1d8c0c68191091e)))))) (q (q (q (q (q (w 0x147463f8c52847b 0x8f424a8daf18f2 0x63402583bf0012 0x46c0aa423d8ec6) (w 0x1c04696411b825e 0x84c2cc811b099a 0x2465a81bd045a 0x11c02580430026)) (q (w 0x124463c8763031a 0xbc4341411b847a 0x46c29285990f46 0x141c63c84930922) (w 0x12c0c880cf0026 0x33e11e8763031a 0x15340fb81af0405 0x634025823d019e))) (q (q (w 0x3202067c7630322 0x147208dc1df077a 0x141c63c82351926 0x1014629412f8a96) (w 0x9c4370418d8812 0xf6c1ef84e883ef 0x26ac4de868e8407 0x3d607a8e22847b)) (q (w 0x225c6808e4d08e1 0x13c425487ba8547 0x3042163cce109de 0x1fd2164c93904a2) (w 0x1b3a165c4bb0986 0x38c05a40fb81f6 0x3560b880d4816b 0x2c7219fc16d09ad)))) (q (q (q (w 0x15243d2434581ca 0xe3622f8708868f 0x2ad21dec5651765 0x3dc6b1440782c2) (w 0xff620183fc8813 0xa12201c3a908d5 0xe1c427428582ea 0x127e1388be088d7)) (q (w 0x3852251c271155d 0xfcc0c044bb817a 0x135e1c18e548303 0x344a274cbbb0c8d) (w 0x8fc28a44fb83c6 0x158c503451b8a0a 0x14de1988c288a6b 0x190a29cc00d0ec5))) (q (q (w 0x2cd22decd490f1e 0x182c3d64619841e 0x18de19c89648c6b 0x148a323c44f180d) (w 0x19360da83a30bf6 0x380c4d98d6b043d 0x1b3e1a48c848d33 0x1a6616f82b30d31)) (q (w 0xfc61e783f10799 0x137e26f815f1665 0x2cc2380c39f0069 0x38fc1f847098206) (w 0x1e96566825a8e7b 0x1bba3d6c0e914a1 0x1646dd47bb84a2 0x109c4f58d029017))))) (q (q (q (q (w 0xacc4aa883d1336 0x75c32e82f70bfa 0x1b1c3b28182907f 0x49c635484f8d7a) (w 0x9c407848538c36 0x23361f0890a81e3 0x3d24b2c4931249 0xabc17040f582ce)) (q (w 0x266e2678be685c3 0x9a419885831515 0x17742498a729373 0x15d40f184b30876) (w 0x224c70682731956 0x18bc5c5888693d7 0x9cc655857513d6 0x18bc558887e8c5f))) (q (q (w 0x16a40e4852e8c5f 0x16a61d48bce8a5f 0x14724f5c62f1111 0x71c0c98ad716be) (w 0x27d450481ef03e2 0x29ce14a8e1e940f 0x454089820d17a1 0x221c440888d137a)) (q (w 0x12bc397420d891e 0xef41568ba29517 0xda4075875b082a 0xc1427789810642) (w 0x303c4dc8b991456 0x34ac35942ad8c16 0x25144af8e091a5e 0x1d6c3ac87171296)))) (q (q (q (w 0x1f12182c60b0eca 0x26e635989a517fe 0xcc41348c0b1a5d 0x24e44da8e08951b) (w 0x27cc3978d231372 0x223415684a9060a 0x182c54689531102 0x2ac443f848f110e)) (q (w 0x26d416442ad86e6 0x260c0c14aaf9c12 0x241255ac70d0e2a 0x269468d8197832e) (w 0x116472e89fb086e 0xccc5a54b1d88ea 0xccc2598db69667 0x1d6c2f48a18966b))) (q (q (w 0x18e631c8dae9433 0x18e44318c3313d5 0x21fc44381871122 0x28e24f5c48f1562) (w 0x28e624788871542 0x2f3400e81cf03cd 0x436c8115155e 0x431c88628003)) (q (w 0x10cc1ec872f18c6 0x1b944f7898309e2 0x12a425787170d8e 0x303c3e287bf0f86) (w 0x153c62585a31822 0x225c3058a391122 0x2204446888513d6 0x123c44387ef06e6))))))))) (q (q (q (q (q (q (q (q (w 0x62948ab110fe 0x73e6d784811981 0x3352000c4890001 0x18bc43181e785ee) (w 0x428388890bfa 0xea44fd462f8926 0x26e64dc89eb8866 0x2abc546895308b2)) (q (w 0x2204446860b055a 0x21fc247888706e6 0x196444b42ad9562 0x1fbc0f38863055a) (w 0x122444288911112 0x42fe85070c5e 0x2bdc44240018926 0x2224000888b157a))) (q (q (w 0xeac54941e78c0a 0x290c12642ad8866 0x1c8c39489bb0ebe 0x221c1568881079a) (w 0x160428842ad891e 0x140c1568511886e 0x123c44383730786 0x18be21984da855b)) (q (w 0x18bc1ec8d1d1a89 0xf0c15683950732 0x123c4438881111a 0x2a8659486969527) (w 0x20d43a486c70419 0x223425783d91542 0x221c54984a91102 0x93255ec373091e)))) (q (q (q (w 0x2bec39185751376 0x220455e8b3b0732 0x2a4c25784a90a06 0x936247888706e6) (w 0x212412684331869 0x124c3f78489110a 0x222c444848f110e 0x1dec274424d8002)) (q (w 0xf0c1568abd9732 0x1444440888d0c5e 0xdcc24788870a06 0x34bc4e68bb0855b) (w 0x182c3bd8aff0b06 0x144415684a9049a 0x221c1b98881111a 0x140c558887f091e))) (q (q (w 0x122444288491112 0x34ba156c0011116 0x15b457f8d1b1462 0xdc126860b0ef6) (w 0x12cc2388811016a 0x220444684a70952 0xdcc558887f110e 0x79c2ff80011116)) (q (w 0xe4c2478489110a 0x22241568399072a 0xf0c55e8a92816b 0x220444680b50c5e) (w 0x221c24987ef06e6 0x12244428849091e 0xab41ca80011116 0x27f444340b59112))))) (q (q (q (q (w 0x196444841e7891e 0x7c72941e783ce 0x1af4391820d022a 0x264c1b38b1c803f) (w 0x10dc219801f128a 0x218c55789fb0ada 0x1fbc1b98881111a 0x123c4438ab110fe)) (q (w 0xbdc4198698803f 0x1f3c14d8800841b 0x2bd43cf843d036a 0x834074810301fa) (w 0xbdc2aa848f110e 0x225c51c8891003e 0x124c3f7884903ce 0x1be405a80011116))) (q (q (w 0x7e2e1825e8003 0x2d610f8a47145d 0x79e242853d0c9d 0x189a106c43309e1) (w 0x93625784ed07ea 0x1bb2156c57d16e5 0x370c31f4373895e 0xfd625489768787)) (q (w 0x44494511849a 0x14f6214891c8003 0x2317c60b13c9 0xfdc53446998696) (w 0x1dee0698bde8df3 0x26723cfc48911c1 0x22c0b08159027a 0x2bac1428d78827b)))) (q (q (q (w 0x1d8625f876082b3 0x102a3e7c4930ff5 0x2d723f7c44d0b22 0x187400044e189c2) (w 0x200607489428c3b 0x204607281030ec5 0x20ce07080d10ec5 0x3022424c48911b9)) (q (w 0x10ac0aa486389c6 0xb9c000442b82ae 0x1cde155873685cf 0x21fe08481010ec5) (w 0xb8a440c0fd0ec5 0x201fc041007e 0xd34000404196b6 0x2216382836a869b))) (q (q (w 0xa1c1498aeb163d 0x2594403428782c6 0xa7e257829e910f 0x172a442c6e71109) (w 0x1472444c6730cba 0x6f42a585071b42 0x172c2168ae49117 0x56a210c20f0842)) (q (w 0x3145de442d8096 0x27bc6a082ba8b97 0x30443e287bf14f2 0x10ec62a88ba911b) (w 0x152c2838c4b0b46 0x345c70484189123 0x257c38a85bd1a8e 0x1b144278437135a)))))) (q (q (q (q (q (w 0x45460186bf0d7a 0x38246b781849127 0x260c67085bc830b 0x1c3438a8ab512be) (w 0x2f43498697030a 0x23845948893018a 0x224e48b88cb0912 0x225e0ef8beb18ad)) (q (w 0xb7a48ec2b517a6 0x2474579838b01fa 0x181428f85210066 0x152c2838c4b0bbe) (w 0x21aa2efc54b1c6a 0x2f40d3491d9866 0x124c40341a7857a 0x379c097801692cb))) (q (q (w 0x141c36084250c36 0x244458213041e 0x12c30282e2825f 0x1d8c0ef8c57084b) (w 0x141c6258639025e 0x208a445c5df0a96 0x1224445459f8b3e 0x222e619887a9047)) (q (w 0x29241bc85eb1311 0x15cc3e6888b065a 0x428e81b50326 0x208c1d08c530012) (w 0x2d0c5708a3e8f9b 0x248443b87df065a 0x14740da81930f9a 0xe840e380090002)))) (q (q (q (w 0x1c1ed8acd0a86 0x12242ef85070a96 0x181416f47cd9046 0x1f3405480a302a2) (w 0x77405a8b4f0bfe 0x1224566854304b6 0x14742cc81b5004e 0x6341d08e5118a6)) (q (w 0x13ac2a5850707b6 0x1c2ef819106de 0x152c2838a251046 0x18e20a8c8230bbe) (w 0x24740c6c507039e 0x240a8807b11ba 0x54433284930912 0x7b450585d482a3))) (q (q (w 0x71c6298ac50ae6 0x2b343a685430746 0x192c30286c1112e 0x24000854b0a0e) (w 0x6344328de70b46 0x141c62588a90876 0x22420e7c4730a96 0x1efc3e089f50f2e)) (q (w 0x30440e788ae84b7 0x141c62585a304b6 0x1ec45688a90a96 0x2bb46f180090216) (w 0xf8a0a8c5df02a2 0xf6c62b8a25025e 0x152c283888915f2 0x73e32e86690322))))) (q (q (q (q (w 0x171456b88971599 0xbcc24481cf03ba 0x152c41f8cd4839f 0x1c3d2425b85e6) (w 0x280411c81bd07b6 0x152c2838c530a3a 0x54412d81ce8743 0x152c2838c4b0bbe)) (q (w 0x84c31086c082a3 0x2b342cf876307ca 0x14fc1ce83a303be 0x141c0e783a10a82) (w 0x19a433980090a96 0x30aa0e7c4890cba 0x123c33f425b8bd6 0x4bc3b143a1839e))) (q (q (w 0x152c283839d144a 0x281c3ca85d6825f 0x315c0978c530ae6 0x23b443682730b46) (w 0x2b3229fc1cf113e 0x147411c81bd000e 0x167e6f3800918a6 0x30ec2cf8425025d)) (q (w 0x141c1d0853b0a7e 0x544244848f0a96 0xe8624788d2825f 0x644406898d0ec5) (w 0x124c03d83a0884b 0x5440048489025e 0x77c05b838a825f 0x87c2df82b3062a)))) (q (q (q (w 0x225c3cc453b97f2 0x18146bd881b0d46 0x14ec2c785210326 0x11bc23383a31b02) (w 0x227c3fc8507108a 0x40e7854b0926 0x145229dc48f0012 0x28fc3eb81611446)) (q (w 0x35ec3db881b0e2e 0x32d401880271856 0x32a42b9858f0326 0x182c29d8c530a3a) (w 0x227c3fc88f3065a 0x4249848f10da 0x141c0c381cf0012 0x54409786651496))) (q (q (w 0x120431c4027831a 0xb7417185fd107a 0x4be2a981d705ee 0x17620a8ca4508f5) (w 0x211a0c3ce2d15c6 0x2f4550418d865a 0x1c9445d41cf818a 0x6961cc80c5034a)) (q (w 0x1b0c3ca89f50e75 0x10ec599831f1ac2 0x120615b85750006 0x147613a88511cc1) (w 0x2b6c6ec803d14e9 0x14ee0ce86dd0e4a 0x8f229fca2d1349 0x18344a8454b90b6))))))) (q (q (q (q (q (q (w 0xc9c13289a48aa7 0x2a3c1ca83a90676 0x22fc5488a3b0aa6 0x154e2ba843b0966) (w 0xea43ac894518c5 0x163e21d89fb09e2 0x32c07d8b310bb1 0x1062065c2af01b2)) (q (w 0x64c53d40d98662 0x96e12d82bc81f7 0xcc615782ed0e11 0x200a2cfc2730ae1) (w 0x20922efc2ed16aa 0x12cc5fa4639972a 0xb3a325c8ed1242 0x192c41280651512))) (q (q (w 0x2bc40c88b1918b2 0x177c32882ed055e 0x21dc00188ec80cb 0x204459845df8bbe) (w 0x213406980e50ec6 0xabc17681911632 0x182c66986388c97 0xabc17688ed0322)) (q (w 0x248458c88a91246 0x1942ef864b0a1e 0x26e2032c2ed055e 0x2e6455789530952) (w 0x34640d545df8c16 0x19400088fb15e2 0x9c0978877091e 0x73c08a463999d6)))) (q (q (q (w 0x10cc325c3d9039f 0x13bc2788ce10952 0x1b144c184931006 0x22a419682bb0dfe) (w 0x1c26490890f1186 0xb242d485110c55 0x1ca44c187b71822 0x1bf437f8a7912be)) (q (w 0x144630582bb0dee 0xdfc3ef82610b71 0x35a4288831b18ce 0x64432e89230c5e) (w 0x21dc1b7890f1186 0x14a43848877033a 0x248443b88fb033a 0x18e415982a70a1e))) (q (q (w 0x123c032800111da 0x14464248027025e 0x2fbc0f885ef07f1 0x306446d84a90b52) (w 0x24f457389f51412 0x6743878711135a 0x1bec60c836c87f3 0x16a432545b9921e)) (q (w 0x12a425787290d8a 0x30645d486fd0dfe 0x98c2dc87b106da 0x177c1fc83791972) (w 0x2684490832d120a 0x200c454848911ba 0x67428882f905e6 0x243c43b80650002))))) (q (q (q (q (w 0x9c47d88ed1186 0x24a032c48f025e 0x1d7c2784511865a 0x144447f843b063e) (w 0xc6c2fb8c948a23 0x133c4db84710bba 0x364c38983930f3a 0xc7c6d38a9f0172)) (q (w 0x33cc46a843b1c32 0x4139851100f6 0x16e62d48db28a23 0x30645be89db1c6d) (w 0x29e44a583791972 0x16e439687250e2e 0x694196843b0976 0x17760c684a90aea))) (q (q (w 0x32e45be8d1f1c6d 0x1c9438b894b06f2 0x17de2ba832d0e5a 0x3ac15580bd135d) (w 0x17740d185f70b72 0x15d40d2832d0876 0x12120c6c18d0952 0x11cc67245dd89c6)) (q (w 0x18be19585708bef 0x231ccb33101d 0x2c641a5464b8006 0x32ca1a5c2af1546) (w 0x6ac6458245007a 0x6ae0ce843b1afe 0x7ba1f3c3e700c9 0x1f645a88a591262)))) (q (q (q (w 0x2b0c40e835118ce 0x84c48081c70c16 0x3a43d1865d05c6 0x23544d088ff07ce) (w 0x144430281911142 0x19415b84890216 0x16e2109c027025e 0x252c5268ba1105e)) (q (w 0x34c436e86e3127a 0x3ac07686930dae 0x10843018dac87cf 0x19741488175127a) (w 0x1f5440c853b0f46 0x3a41f387d3113a 0x2dec24486050a52 0x69421d80270c46))) (q (q (w 0xc940ce857510ba 0x5d603288390672 0x20e419283370355 0x34d449f8ba08357) (w 0x67429481750356 0x229a0bac0650876 0x38cc53a80bd007a 0x29340888bef15b6)) (q (w 0x1dd43b986c70dca 0x1b6c2bb897c807b 0xebc5a986d31a62 0xf448b819d14ea) (w 0x346201ec11f018a 0x2aec15f8adb054e 0x44435f86c3135a 0x14a44d08b7b007a)))))) (q (q (q (q (q (w 0x10ec0ce810b056e 0x227433488e0807b 0x5d4302803d023f 0x122408585110426) (w 0x9c0978065056e 0xd4450981ea807b 0x22b441487a302c6 0xadc061811f1342)) (q (w 0x2b6a0d5c0e90216 0x33e40e386fd1576 0x22b43d682a705c6 0x3a408582b71342) (w 0x181401e81ab023e 0x84c0ba843b033a 0xadc244810b0a22 0xf6013812f00ca))) (q (q (w 0x238208fc11919cd 0x25920bac89d18e6 0x4bc08f8de318e6 0x1f3c01e8065004e) (w 0x373a08fc027007a 0x12bc254872f0b56 0x182c51686cd0dde 0x197440441ab8876)) (q (w 0x1cac0d541eb8926 0x20e419b832503d6 0x25940ce81890aea 0xa820d5cce70232) (w 0xdfc71681490462 0x7ae070819115d6 0x9c097803d0355 0xf43e7811f00ca)))) (q (q (q (w 0x464435403d804e 0x13c44a68b7c823f 0x318a0d5c43b10fa 0x254c2548945054a) (w 0x13c430587590d9a 0x15d4433887310fa 0x219432e886b0876 0x124c3f681a5031a)) (q (w 0x15d4435886710e6 0x194244811f10f6 0x4bc013803d10de 0x6ac4e2880e807b) (w 0x21bc08c887b1666 0x2e5431c411f90d6 0x47c3288b1910f6 0x310208fc86f055e))) (q (q (w 0x47c432834b18be 0x176208fc2af0322 0xd2c62080d318b2 0x12a42c7418d855e) (w 0x27dc4a889530732 0x22b421d85750c16 0x226445088a5115e 0x300c5358092834b)) (q (w 0x6440c681a50876 0x1fc20d2c119055e 0x13c40c6875f156e 0x1fec443843b0aea) (w 0x63608c8191034a 0x310406983310bb1 0x124c0c641a5855e 0xc672418d823e))))) (q (q (q (q (w 0x17640ef8d5e8357 0x6340d5421381a6 0x2cd20c6c001023e 0x228440e82730876) (w 0xa462598b908357 0x15d414888150901 0xf9e59987e68523 0x154c40942918522)) (q (w 0x6ac1488899114a 0xabc58c8b9516b6 0x6ae08f81910cba 0x6ac4438bdd1159) (w 0x6ae328865d023e 0x358425988b70f25 0x64c544843b1032 0x1fdc0658a7b059e))) (q (q (w 0x235447080030aea 0x2c6432e81ab113a 0xabc08f818d0ca2 0x1814244803d0002) (w 0x1940978191004e 0x24f44a58bd88007 0x2e5440d403d8aea 0x7c436e803d0666)) (q (w 0x39407d8273055e 0xabc47281a51632 0x124c3fc40cb90da 0x32e0c880ca81f7) (w 0x2c64426834b0425 0x32c44f8191055e 0x32c28788f08197 0x3762065c48911a6)))) (q (q (q (w 0x67435f86dd137a 0x29440f58d80823f 0x11c42ff8b1902de 0xce440d8c73113e) (w 0x6746bb83931072 0x325c25380b910da 0x234c08f893d116e 0x14a441c83250912)) (q (w 0x124c3fc819d11d2 0x4bc065800110da 0xc47280650aea 0x234a08fc48f004e) (w 0x5be478807b0912 0x1940658493023e 0x4bc2478003004e 0x4639816e8197))) (q (q (w 0xbe417682f3113e 0xc472886d0196 0x9c097848f00ca 0x292c1968a3e8007) (w 0x2aec38981e30232 0x23940ce827103e2 0x14045a9884280cb 0x32cc2a186d30552)) (q (w 0xf346ac83a71a62 0x7b40e38bef0a52 0x3ac3c540cb833a 0x150a08fc1111a52) (w 0x2fb456681ff0bf6 0x1e2c01b879900d2 0xe6408f80b9017a 0x58435180cb0726)))))))) (q (q (q (q (q (q (w 0x7b468a8261038e 0x1afc36e872503e2 0x67447488b50a52 0x23457240cb91a6) (w 0x1b428a86d1052a 0x29a08fc16100d2 0x2c8c5a285bf0462 0x1e646c081df010a)) (q (w 0x117c2b98161023e 0x17ec2388c2b08c2 0x129c1c985eb0172 0x2fec3d788db0582) (w 0x211406589ad1296 0x1f5c1b7819d056e 0x153c24987f900ca 0x239408c8a4b065a))) (q (q (w 0x9c24488d30006 0x2e4623411f83c6 0xb0425383930da2 0x2fec3d78447089a) (w 0x206c065811f135a 0x1fe4525832d1af6 0x1943eb84930232 0xc2a7848911a6)) (q (w 0x9c472819d03c6 0x194339889e80cb 0x4bc43640658006 0x3604658406580ca) (w 0x3a45db40cb8e16 0x21b416e81c701f6 0x64c15782ed0196 0x46c080e514f6)))) (q (q (q (w 0x1940008ab300ca 0xc144f94065891e 0x27ac0628cf68197 0x1c0c4c882c6823f) (w 0xcb4555836906ce 0x348c55a8cb882df 0x2f434b869307b2 0x182c4a9816f018a)) (q (w 0xcb45cc84a91652 0x13bc4a983f482df 0x182c60882c90306 0x1ed44c187ab12be) (w 0x5be0b78d2f0307 0x6364828e09058d 0x260c34b8bbf0b79 0x1b8c062893d12be))) (q (q (w 0x7c45f086dd0db6 0x27ac594819d0976 0x32e40c6836c834b 0x1c543b28c1917de) (w 0x1b1436389ad1576 0x6ae48286bf0d86 0x7ae56d814b0f15 0x84e3ad87bd1c2d)) (q (w 0x269406283b50d25 0x306416085350dde 0x12a410989ad1296 0x28745468aaf12a6) (w 0x674305832d180a 0x32a148c3850002 0x236c1de85f107aa 0x159410989ad1832))))) (q (q (q (q (w 0xa444468a8d12a6 0x28742548aaf033a 0x32e000860b065a 0x25dc0c289b51821) (w 0x612148caaf0e5e 0x300c05682cf9c96 0x10cc6b68ab5109e 0x23dc25784a90522)) (q (w 0x32c50e8b291172 0x2b63058001065a 0x1c8c3728deb07d5 0x347422a40cb8e5a) (w 0x77c3c7874d0036 0x14a44af83eb0c86 0x2f2c13e42919132 0x2fbc0f88c19185a))) (q (q (w 0x1eac36d86f70eb2 0x1a8c06585a90522 0x26b460c40cb833a 0x7ac123836d0dba) (w 0xfe456a8cb906f2 0x67460281ab120a 0xa4658c8b9484fb 0x2e1419d84530f75)) (q (w 0x303c5948a5f1456 0x204c2598183143a 0xbce30588a51132 0x2148c2af0521) (w 0x227417982910196 0x153c2e785290912 0x22b430588a5106e 0x19cc45080650cca)))) (q (q (q (w 0x32e30280270006 0x1f4433380fd1845 0x22746e38759185a 0x4dc03284891b5e) (w 0x19cc065886505ee 0xc3398de30006 0x1c945cf81ea8197 0x4de0ce86bf0dba)) (q (w 0x2aec4c187130319 0x31f40d581eb0dc6 0x4dc4d6893d1832 0x6742b580bd018a) (w 0x1fdc435864b065a 0x9c294848911aa 0x124c3e980cb00ca 0xc332879f025e))) (q (q (w 0x1f8c4058666826f 0x371c6d78759185a 0x199409b82f703ae 0x181a0c6c0650006) (w 0x1dec49b8c4101d2 0x9c29482af0662 0x25940c688cb0b9e 0x7ae0018665026e)) (q (w 0xc741b38b531481 0x33ec1de87890552 0x14040d2826904c6 0x444985a31896) (w 0x232c2e7852903d6 0x23fc4f58b29122e 0x63443d80cb004e 0x199409b854f12ca)))))) (q (q (q (q (w 0x63630280650006 0x182c439816f10dd 0x14a4056812f10ce 0xc33985cf004e) (w 0x4dc15b818d0196 0x2e4c65640ad80ca 0x236c16083990be2 0x1b9453c87af13de)) (q (w 0x6743e287bd0f7e 0x1d6469782c682df 0x1e3400d84550f56 0x151470181df01d2) (w 0x11cc2e785290166 0x1f9c35187ff0312 0x312c49c83670592 0x1fec0b78c110b46))) (q (q (w 0x4bc4ef80270926 0xcb43058cd3015a 0x19409b818d0196 0x2b630280030a9e) (w 0x153c1768cdf0521 0x1d0c08640b38006 0x11dc23585ed0732 0x1f143df86c713de)) (q (w 0x100c6368a8514c6 0x84c49e893701d2 0x20844a981831a5e 0x14a43f38815103a) (w 0x124c0598cd30c16 0x182c056800105da 0x9c09b8473031a 0x32c00180650b9e)))) (q (q (w 0x32e44da8938815b 0x11b423482a28167 0xadc53d833108de 0xc32c80ad0122) (w 0x4196827c8197 0x14a424488e30196 0x173c54b891b119e 0x124c40480271202)) (w 0x19cc32c80ad115e 0x13c0650006 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(1,16712073447),(2,19949194611137382822494212),(4,15504023733),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,981897982155915292),(15,9408879905874562564238),(17,515044718533180521813973803150),(19,16711999529),(30,15385147569556372815908),(31,12349153415),(32,1253428),(36,51177427936563469212387987540404125700),(49,92369178460297),(54,8707854109071897665669),(61,1139537711398584407),(62,108313439240333),(64,122056529330191),(72,17047003262),(73,508960088569380905),(74,113260906021007),(82,7674638256168252833927),(86,16711999615),(89,572025876515373109),(90,9408857406568056324258),(100,2398355985746165415956),(103,631421964108148024178109464708),(106,8117414155484079988869),(108,123617277219031559224901678),(120,292768063391318033),(122,828746454008995975),(125,136904230830104),(140,139103523110999),(141,1148544913740783751),(143,144295842289559089480941568134970219839494),(148,76169411036720840517574803),(151,16711999657),(158,72845971923002772904190097),(163,828758000491839638),(165,153934245339143),(167,8228238752157111845004),(168,436899747228860438),(172,4462608014786254092587878518456456),(186,623986464415239727803475075113),(192,307041169708493862060008423452),(194,122113314269300151913193513),(195,66497856775238581174190193),(196,548888),(199,1135012671562997812),(200,1966243),(203,562985690569449477),(211,51177306242105847302383458256748224518),(212,38085332759438776219418673),(213,46691668915619443778960727676777996324),(220,8707894651363544899717),(222,810742502202318980),(223,1026919682631073957),(224,1026915284316102788),(225,1026919682362613892),(226,1026919682631049348),(230,108209708004949294739423255),(231,15090697708023262388249),(240,1035923583082487942),(242,4686036006804967432233),(243,631424986422665533904655802518),(244,122060220711062),(249,547227834528895546174341185669),(251,11806479192864413949969),(255,121509860581509),(257,1144037465621446861),(258,11363757328497979400217),(260,12953493639),(262,23623114831),(264,1441214007528095761),(266,572025879736934497),(269,188023401308247),(270,67299104108408413215215053980158861333),(271,102266259734690),(273,11807303351597028188180),(277,13577312588992682000429),(279,1040432680938971271),(282,8707908163813708087502),(286,119996218165282676349804562),(287,8744747577974843482260),(294,14021110831815758454861),(299,1044962122512343215),(301,940927521757171778295085572116),(302,1040455773099253903),(316,262462633281657466569179332624),(317,277330607474187983474303238160),(322,66498041319243261519470732),(323,72845898068465885713244308),(329,1085473625552068770),(335,2576175538225075449395465035399212),(338,1860056472676393039),(342,13577366650331427348521),(355,871547570499917299768749309996),(356,210015244754991),(357,136354543149262),(359,435607955214782188190436114303638191620102),(364,1044962122311327879),(365,999917328065257639),(368,101167217819798),(371,12953526324),(385,101715093749800),(394,124258908332187),(399,15680241424942859034665),(401,14905446626656480772125),(407,626470506182420843549546414225),(410,53331682861078),(414,307041168638452088749129302044),(415,123708950888593),(417,1139516821281816738),(418,1044961019980849285),(419,1085494519158923462),(420,1139514621251829917),(422,12953296948),(423,623994625845600194305648066696),(427,9335083925129450070164),(432,1135012671898681500),(434,11363757328498919055401),(438,4649056922773817245740),(441,973058653721318497156032217154),(446,4649056922773817270316),(448,80273342496835),(451,22951944259),(452,213861857525859),(453,887298196832829572),(454,137453853434013),(455,950348591616016516),(456,124804368744580),(461,1459221259950268420),(464,136903559741526),(466,125358017388676),(477,999917328870793351),(478,33854018585804027250196524),(480,126458200178887),(481,626468995062080377695061254313),(482,126457663250566),(483,851242458490085417),(484,180326148710470),(492,15053020595190753755202),(494,923326993851793540),(496,572019281996030039),(497,932334193106534532),(499,386283236050378982394293657624),(500,986377388634980484),(502,65894242622850078675615876),(504,1477358805372682244),(510,628946386297930151885222052014),(512,594278926303732231058777817224),(513,53332153065494),(515,8191129076933927813265),(516,8523265060146861252753),(519,13209409044479287631951),(523,13134545706772720951337),(524,1842030525603495980),(525,69826572509271),(526,126457864577158),(527,7637744768021169315976),(529,7637744768020833730696),(530,8855324465672515272836),(533,113810192154774),(534,999908529421795463),(535,1085494518219399313),(545,2271892347914856037619194541916176),(553,14942159953224739758086),(554,1022576859977026959049090056196),(562,118209647976595),(572,1540298698364862486),(577,563017030879158301),(582,15089914069593136472110),(589,15827855904980976943130),(591,2398261396959851085841),(593,2398355975300804952081),(594,9224371956933029675195),(605,391842307055493139),(608,1139547059999326365),(612,122113314269300151913152556),(616,76473265944715673285705885),(617,1135030266232430748),(618,136354543165644),(619,84628497113693737793593369),(621,53332488618054),(623,1148538312040063126),(624,1148554259388358860),(628,945824578020894679779133374525),(637,7464738912279247243005853398540305),(642,138554573168781),(644,15436906723),(646,292768064666279956),(650,5111711971772587458231506138464396),(653,5111761502976050173715964948095124),(654,4169450593401331548177),(662,1612349146651181143),(663,13208377720165357707305),(664,1612345298024448007),(665,1080995317645107374),(666,14020390286112150470763),(667,1441220604597739537),(668,8855419053362740609158),(670,15436669071),(671,1416263396679288190627311359769991481307529257),(677,119998506430754091771863065),(681,2535581006945598197923093112234013),(688,74962256325246109626417350),(693,270245117116489748),(694,572025879535607895),(695,436899745752383536),(696,292766964349345812),(703,65804250032558405567460275649184743465),(707,13429734148748914294828),(708,15100870696),(718,626473226597592412882832957588),(719,4169256927622238248980),(720,26296719413551618670665748),(724,180326417227855),(730,13503521126143398363182),(731,1031446924644434117),(735,72846340961457692071968918),(739,140204511453359),(740,202326246514785),(741,2150158270771006118239077379776518),(742,1144045712428351662),(749,76472675441733133644497041),(750,968389382498730134),(751,172884213733456389944582290711489901068329),(761,1909593318791725106),(763,1761304),(765,124809335308436),(777,210015244230715),(780,1135012671898640540),(782,77078282130749906077515828),(784,1144052860663316666),(791,2398315446752717774868),(792,139103053660188),(793,188022595969046),(794,14020097521898996146268),(795,11363757328498918924313),(797,43985162936340),(798,1139526167600537748),(801,115465919361883271978598478),(802,1445782485925748761),(803,72846082454832482526281868),(804,1117024655492980756),(805,8412152194057900466201),(806,8560320695473521459333),(813,8191322737215798485137),(834,1751936540138848260),(835,999887088743792787),(836,1769950938648330244),(837,3210048756537062826009),(838,508960090381033492),(839,1787965337157812228),(840,1751958533056086060),(841,1823994134176776196),(842,3318039),(843,1842008532686258180),(844,869298643609600052),(845,563003285842878534),(846,1013425378033901716),(847,3514653),(848,1445717610041311280),(849,1286291),(851,3318031),(853,3481873),(854,3547409),(855,34155733387751285439406105),(857,63473212927219888730776961222961381420),(859,3252503),(860,3173137230899041058820),(861,16644251744),(864,16779067539),(866,3514649),(867,3547417),(868,3219739),(869,3416349),(871,9335178530957926088861),(874,3252519),(876,3350823),(879,2398346971949840908308),(880,1441220604597764125),(882,3547433),(883,1769972931565568044),(884,262472305979671133941301526556),(885,1783483730447679532),(886,14499618272979467206722),(887,1819512527466643500),(888,116010825990183),(889,118207298977924),(890,14794766178158820032578),(892,1711436586065436741),(896,7563903741933061734533),(897,51177428023221085793878941840464576518),(907,3547457),(908,3252549),(910,3318085),(911,3318109),(915,3023177),(916,3481929),(919,14942340130748496445506),(920,15237560094622271291418),(921,188573828259910),(922,222108194734179),(923,15385134050510213914643),(924,80273342496875),(926,99135606872502593243889668),(927,2941225),(931,3514711),(933,1026900988382969956),(934,864771401797632064),(935,108099036648620036),(936,307041169708493860410606764060),(937,1134987379439861884),(939,1143994578694602878),(944,986391683225854100),(945,131951194325124),(947,963850593599782998),(948,1035908187637710950),(949,72541157559089942221217816),(950,8194407948684185904626887257563172),(951,3449189),(952,3481957),(955,14020088513050473963580),(958,3481959),(959,197369250111570),(961,277331515939669825596911108140),(962,2271899778577775274351287710793772),(966,684627416702812184),(971,3481969),(972,1008886589873487968),(976,657604719426961424),(977,127005942448278),(979,1144050652378095703),(980,13134568224770857803817),(983,15385039458423552778281),(988,4686036006805437022256),(996,88520953921552),(997,51177427936563469212387987541813526534),(1006,1860043276791988246),(1012,4169401045559898611737),(1013,4612194980714175078429),(1015,76473450412173454421926028),(1017,4237626170582651432904893260144566382616428548),(1018,136354073264332),(1024,83018966941721),(1035,136349710737540),(1046,1333122117302255623),(1048,1121495819930492953),(1049,131951932645510),(1050,1540287703248216083),(1052,4612194980714644938793),(1053,1135044008181260340),(1061,15238334719805224435752),(1062,9187347842952919793812),(1063,1265581320789745743),(1065,77077876473537965256343709),(1066,4169256927622238248982),(1067,1148557008368713906),(1069,188022327025683),(1071,8892253977669620867212),(1073,118211594543302),(1076,572024227247931452),(1082,508963389251969046),(1087,131955824976004),(1088,131951529869444),(1089,2398346974700297912356),(1090,3910998008641085620268),(1091,16912449560),(1095,62129319977047),(1098,436899743067701265),(1101,846777897163571333),(1113,1031425481885761669),(1117,180327491051588),(1119,53332488618052),(1120,2150190453584585897409895756611588),(1122,869296994543485073),(1124,136349240836228),(1126,76170812710020874381303895),(1128,1139540462862303411),(1133,11363649245956354228265),(1141,176474837819428),(1148,21103644591356310488466182758950354988),(1154,562985690569449508),(1160,235852828254300),(1162,1612356293946564646),(1164,436893148682616880),(1173,188023401275474),(1174,465523892308099012833568045482388725547052),(1175,76473782579684604398510133),(1177,2892057),(1178,124830114099726115526074390),(1179,12349513878),(1180,210015244755006),(1181,115465919361877773749215310),(1182,3416421),(1184,391851652166107156),(1185,47833453633558),(1186,3383639),(1187,2810185),(1188,56630687858710),(1189,3416445),(1191,4612235516962065219661),(1194,1071984270166614182),(1195,62128917102660),(1196,47830433693715),(1197,1589814652148260876),(1198,188022327238678),(1199,3383679),(1200,3121521),(1201,37783433377478385121067088),(1202,138555176222744),(1203,11363568183911840456729),(1204,119858781192347),(1205,15975173130948530479129),(1206,136897519943744),(1207,13208377720165559361615),(1208,136350247157824),(1209,3121473),(1210,136897654390848),(1211,2271904730338006202848682145497134),(1212,309519165997544756919495245870),(1213,25703489616),(1214,8456732736),(1215,9335169517707263270999),(1216,436899747228958790),(1217,3514721),(1218,2892097),(1219,107599010140683813456879657),(1221,14094852773213029195798),(1222,12349259923),(1223,869279400746729614),(1225,1860056472005304382),(1226,864795044384989340),(1227,707149814161391758),(1228,950360688592978068),(1229,1139528916379541661),(1230,8892267488468502978700),(1231,1139547605123973144),(1232,76473081297118850762317849),(1233,3023207),(1234,262470492037476332793191841836),(1235,103366442524819),(1236,896315842521899142),(1237,153933574250501),(1238,3416373),(1239,2213848007114865426452),(1240,139100570427549),(1241,101166815191190),(1243,1441214007528095785),(1245,3383655),(1246,153937466564615),(1247,116010826121366),(1248,9335052421375286984858),(1249,1724939137335443543),(1251,12349366422),(1252,3121461),(1253,14020088513050473570349),(1255,37783433282875301464260644),(1256,139103389311123),(1257,14020097521897922011165),(1258,136901613223960),(1259,226503757905980),(1260,2531625),(1262,2629929),(1264,5152286701149149529560269030826120),(1265,76775054650753706875863182),(1267,1603349094557589540),(1268,15385147574504644943925),(1269,6510272591),(1270,101167217803412),(1271,3449175),(1272,3137879),(1274,3449161),(1275,6510215236),(1276,43985028718614),(1277,6510215238),(1279,139102919516317),(1280,76171182117838041390874820),(1281,1139514621721690274),(1282,193520556802125),(1284,3449129),(1285,3023145),(1286,1044961022799282309),(1287,115461875015701),(1288,93095405623582556569378866),(1290,4169428084752466501714),(1291,108208269694868490568876102),(1292,1589839394113216572),(1293,810733705035423879),(1294,563017030140919868),(1295,4612235510914415722556),(1296,1116998822943662096),(1299,16644841496),(1300,31133049881308641494245398),(1301,572024229395660862),(1303,137454121795771),(1304,3121495),(1305,508967237542608944),(1306,108099036849946628),(1307,1711437685778513980),(1309,4612172460519632535612),(1310,436899745752399932),(1311,1441187618913329169),(1313,193521630584924),(1316,4612235516959917514800),(1317,138555176222816),(1318,3514697),(1319,2695465),(1320,136902151127190),(1321,114852565098909483380736049),(1322,139654687866976),(1323,139104865722574),(1324,193521630584849),(1325,216195324652494868),(1326,27917492244),(1327,53332488167444),(1328,999901932352151702),(1329,945824577910313307722951958572),(1330,202863116886054),(1331,153941761531924),(1334,4868370109736605133493845147959442),(1335,6789203482401191436310),(1336,125906699329705),(1337,1085469776657268881),(1338,180327491051590),(1339,990910125454729349),(1340,3547445),(1341,136901345706132),(1342,14429913266),(1343,1612349146651058246),(1344,1477242806694625348),(1345,15385147566807593812028),(1346,14610298737421724516418),(1347,15237506057473788264470),(1348,851279847053607069),(1349,1002769214664167623753611198530),(1350,4612235513111626752041),(1352,62128917282886),(1354,1121521659997552740),(1355,136897654390896),(1356,986376289861664908),(1357,17114554525),(1358,169876224393236),(1361,136901815607429),(1362,828761849185280148),(1363,563012082338414621),(1364,508960088904638484),(1366,136901815607460),(1367,572025876515250217),(1369,16711590038),(1370,1445725305884565583),(1372,228702781145136),(1373,3481897),(1375,279808000370424893023302664236),(1376,180327490830353),(1377,563017030140600349),(1379,3449113),(1380,2629913),(1381,1148531716178313370),(1382,117661570228358),(1383,8892371100950639263949),(1384,1044962122512515238),(1385,14611406631727425667101),(1386,153935184863237),(1388,12953493654),(1389,1333121018595975206),(1390,106115020243110),(1391,1607853794636169276),(1393,990895282853224595),(1394,62870636653085369849487502),(1395,126035128835757662777286697),(1396,15385147558008749203476),(1397,869298643609600157),(1399,1062975421307985957),(1402,436896997980028950),(1403,828760194884083799),(1406,567044850418962585529831628948),(1407,7748194942240954521428800699899948),(1408,227056064061478),(1409,140204377366732),(1410,1720444884831576111),(1411,572019280922140720),(1412,1612356293946564678),(1413,12148048025),(1414,63475837468670134038831197),(1415,812178135063551577742605942825),(1416,14020592917858610585653),(1417,846777897163571353),(1418,508966136084504593),(1419,7600900819470121091216),(1420,127005942497455),(1421,14905446628856040898589),(1424,1080981565830127687),(1426,38388006967749041380261936),(1427,8560320698771720708229),(1428,5838675975),(1429,180327490813969),(1430,1010196854899879905402200621122),(1431,1031448572636569773),(1438,24763826246),(1440,13577375657532561612848),(1443,66497856797758229383905413),(1446,1139531664621265005),(1449,14499438108649850052614),(1451,1130533264211607716),(1452,3579082725447514112020),(1456,999887088273989767),(1457,16778936483),(1458,193520556793885),(1459,108313439338637),(1460,88514981232656),(1461,24763965520),(1462,136354408882380),(1463,981897982156210240),(1464,111225344823614089892069413),(1465,13577312604387119833129),(1466,869298094323663008),(1467,508945242477723665),(1468,109413353570439),(1470,14020097521898996146236),(1471,68916889231285583149793437),(1472,1720444884026376251),(1473,1711436584052031547),(1475,210015244132399),(1476,15101247574),(1478,136353871487108),(1479,990910122031710233),(1480,37783101313557161721536541),(1482,6789217068525882196125),(1483,1843363),(1484,572025878663102524),(1486,180326417072145),(1490,74961813094416702725914684),(1491,14020966716625669070893),(1493,16644841558),(1494,14020088505352482988085),(1495,139101174407316),(1496,1603340847884836932),(1498,8412706209390170570900),(1500,14429864102),(1501,25636626539),(1504,1612345298225651719),(1505,120960709066900),(1506,120960708673605),(1507,1148555359436914863),(1508,1441187617906696221),(1510,1441221708136063035),(1512,19949194611138482535448580),(1513,108312969494662),(1515,216195324652494870),(1517,1333121018260430853),(1520,216195324518277140),(1521,14094897809208564785231),(1522,13577366650332836921392),(1524,193522435891229),(1526,8892262985418631422092),(1527,1333121018596024361),(1528,11945697303),(1529,1139543212379906212),(1531,14905446628855839596585),(1533,15385147558008749203492),(1534,8781690636507039613100),(1536,176480140083262),(1537,53331682861076),(1540,122060220809414),(1542,9371954857890303180887),(1543,572024230268117084),(1544,210015244755054),(1545,66498484090639526938181777),(1546,999917327729533082),(1547,6493974569610130817159),(1548,1387177408666705956),(1550,508963389251969091),(1552,13209454080476299665487),(1554,15089733919008555704326),(1555,68010120926460533521105029),(1557,14020088513050138124341),(1558,23623114769),(1559,12349390871),(1560,1914160141344555088),(1562,56631359103056),(1563,188024743452694),(1564,563003285909954620),(1566,1612350795918622799),(1567,4169459609949858037808),(1569,9335178527112722612397),(1570,9335178522162772713645),(1572,15033639008),(1574,180333128327185),(1575,227054990278678),(1576,55616491367525793297211525),(1580,16711590023),(1581,188023401275414),(1582,12349259815),(1584,3210003713941840248852),(1585,6936846554941240811728777253167108),(1586,1544791303614152742),(1588,27649507398),(1591,563012082338471996),(1592,1126026915805282482),(1593,4612194980714980483113),(1594,16710893635),(1595,1117016417277452433),(1596,125908712800453),(1597,1013423727357198486),(1601,1031445275040972933),(1603,9187347846801680384133),(1604,53327991848977),(1605,216195324518277142),(1606,1657386790648406055),(1607,1040453574143393927),(1608,9335137996365948010660),(1613,1657386792661819409),(1615,2695489),(1616,13577312605486631624745),(1617,138003474841748),(1618,572017632325795902),(1619,72845344589573134576918664),(1622,103366367436633605014601732),(1623,626472622134718654160500687036),(1625,32040297616812779986280454),(1627,4686022496006085288016),(1628,1441220604597878837),(1629,66498483964537087903039633),(1630,1144046262788145329),(1631,9335178533711067709628),(1633,136901345706141),(1634,99516138307731),(1635,14020088513049064284205),(1637,77078245453459833968918678),(1638,1720444884832018511),(1639,279807093676109723846278717476),(1640,153943977402393),(1641,563017030140698653),(1643,1657386792662081584),(1644,1585335794821365789),(1645,193520556802065),(1646,1085494519158989007),(1648,23623114829),(1649,136900472651816),(1650,704536),(1651,16710811672),(1652,1080990362929848399),(1653,136905304703000),(1654,123323420585954960200024130),(1655,2150098845719447346883892655210500),(1656,193520556802127),(1658,5152328797761643523430703074508974),(1662,1121490876557967510),(1664,990907379897245829),(1666,1333121018596032553),(1667,4169401036213244305413),(1668,8117414157133615939717),(1669,118209849376915),(1670,2150190453584401461496005454520324),(1671,69826572378191),(1672,1612349146651090995),(1674,1333121019401314345),(1678,15089828501747556081668),(1679,1711436585125765173),(1680,14161477798),(1681,14905541226988472623148),(1682,990910129280024709),(1683,1031445275376517253),(1687,14020088513049668362285),(1688,10921796606004346257414),(1689,1507491),(1691,13577312604387119996945),(1692,61146779985817524438604509915531132972),(1693,106114013405334),(1694,106114818711702),(1698,56630687506454),(1701,1333125416105615396),(1702,7305658333200229924999),(1703,14610330271413866733609),(1704,32039855025575894637199399),(1705,1216014784571498502),(1706,9408965499558397477014),(1707,51177427936563469212387985891740778502),(1708,180325745983495),(1709,1085497268072390852),(1710,3800484190578844966950),(1711,12349390983),(1712,13577312604387119996969),(1714,1135026966690889852),(1715,1035947774888738918),(1719,14905446628856040955950),(1720,572025878662783005),(1721,1603338098971279396),(1722,4611978781542641246228),(1724,6494042131851214160008),(1725,292763115253375001),(1726,13577312601638340788271),(1727,43985162936342),(1728,123155436830816),(1729,14093884496544566591535),(1730,11363685274753373192237),(1731,125358352932996),(1732,115464222261428487545389103),(1733,115465993148859566883962927),(1735,16644235396),(1736,7895909108658213396501),(1738,76775645027646455489609894),(1739,1062977070777999524),(1740,136354811256985),(1742,11363433067675876753413),(1743,1387141674538803220),(1745,1121522759509000256),(1746,202867479183377),(1747,4169401047208830509092),(1748,83020040822809),(1749,139104865755262),(1752,2150158273491163044391430960373764),(1754,6641530511650326749316),(1758,4169256927621164466193),(1764,837764099563724943),(1765,122113314269304002955452469),(1766,16845684886),(1768,508967238280945744),(1769,117661570228367),(1770,1914091971422199856),(1771,3726535066004918345753),(1773,131403988983958),(1776,837764099563708551),(1777,136902083084312),(1778,614084758006532751171349880980),(1780,136902083346496),(1784,2150158270771006118239079124811820),(1785,62128916733972),(1786,13577871053489693007913),(1787,8781695141208057888974),(1788,999908529421860999),(1789,72845455396146612939227281),(1790,77078245453459833968918681),(1792,9150274191577006022788),(1793,15235219606),(1794,193520556679197),(1796,1441221704109383721),(1797,17047494782),(1800,139104865886304),(1801,5679337152260212272467214726275078),(1806,136354475475031),(1808,122113314269300151913250860),(1811,140204713115744),(1813,139104865755200),(1814,8117414157133615865989),(1815,999912927468372113),(1820,131951663906868),(1822,1761443),(1825,5152328794134201734075790463737992),(1827,123314344747334449559617602),(1828,3992252636027388420945029496366954374639050772),(1829,122414069709929195430363142),(1831,1044961022799651021),(1833,180326819881028),(1835,2150098845719558013830939430526982),(1836,15503605895),(1837,180324604747781),(1839,10884840047670129270790),(1840,1333127614860394513),(1841,16980516928),(1845,1860087811240943703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b4013812f10f9 0x2152001c0030cb2 0x9dc48c40278666 0x12a43068a1e80cb) (w 0x32e24780fa815b 0x207dc983058d 0x374000410d998a 0x4be4f38c2a81bb)) (q (w 0x117c63882c30c7d 0x206209bc617097a 0x341f6416f899e 0x63613986e08307) (w 0x29c050823100fd 0x5c00985388143 0x7ae21f851c834b 0x666135819903e1))) (q (q (w 0x2dca109c43d0fbd 0x20ccc1991416 0x4c0c140e381c6 0x98e2d589788307) (w 0x692135c5b31949 0x4ba13ec4bd0996 0x1bf453c87710f6e 0x23a2097c32d0576)) (q (w 0x2a7431b4291891e 0x2e42fd42a38186 0xcdc6c286288587 0xbe617e800085e7) (w 0x129217ec60b1491 0x2182c46309ba 0xc4c31042fb85f6 0xc762598a1e8627)))) (q (q (q (w 0xc43883e119c5 0x19cc43b848f10da 0xcc432e887c8663 0xd2e1d68aa68663) (w 0x139407fc0ff0d0d 0x384692438582c6 0xf565868000876b 0x35521f5c89b0001)) (q (w 0x139c71743ed89ce 0x27c021841c87eb 0x27e29e806f15ca 0x349c1cf8a991769) (w 0x5840ff80691786 0x1086307873687f3 0x17c415482471259 0x88c2548cb906f2))) (q (q (w 0x2ba44a28715057a 0x1afc35e86c5135a 0x2acc000446b865a 0x57409d815a88db) (w 0x11ac2578ae88277 0xac400044818d7e 0x129661c89808563 0x1fb2176c2ed0001)) (q (w 0x21c400084931062 0x11ac08a450f8006 0x3ac594811f08d7 0x1a6c25284af1286) (w 0x124c3f6832d075a 0xc438887310ce 0xaf208fc33110ca 0xde412382231be2))))) (q (q (q (q (w 0x12a450e433186ea 0x47c28745118c1a 0x47e244886b10f6 0x2287c99313ad) (w 0xccc5b7451d9546 0x200cc0191aca 0xb34000435586aa 0xb461688000859b)) (q (w 0x229cc9370001 0xb5400042d385a6 0x39e15b80e685ab 0x206fc0df0001) (w 0x39400040d381a6 0x6c60d8800081cb 0x2174c2e90001 0xabc00042eb85d6))) (q (q (w 0xd7615b835c855f 0x2162c2c50001 0x6dc00041b38366 0x6ee0dd8000836f) (w 0x6f2183c2b7060d 0xadc0e141bd856e 0x71615b81c48387 0xd820dfc2b7037d)) (q (w 0xadc1af4361856e 0xd661ac800086bf 0x229dcaad0001 0x29ec00045459512) (w 0x15de56c80008a9f 0x22c7caa50001 0x119400045ab9406 0x16ce5d7800088cb)))) (q (q (q (w 0x22dccb7f0001 0x2e5400045bd96ea 0x17b662c80008bb3 0x2301cc870001) (w 0x330c000460593da 0x18e64d480008c0f 0x2652333cd010001 0x29c40004687856e)) (q (w 0x1b464d880008d9b 0x268236bcd990001 0x334400046dd856e 0xd161a280008df7) (w 0x36d203dc2b700f5 0x2c4c0004709856e 0x145615b85148e17 0x2395c84d0001))) (q (q (w 0x8240004737934e 0x2600480008413 0x229ac2b70a69 0xadc50d435786ae) (w 0x1d0e45980008e77 0x215bc2b70a35 0xb84000451b95ba 0x1dc64cd800085c3)) (q (w 0x23b9c9990001 0x4dc00047759616 0x40c07e87668003 0x12fc26681a4826f) (w 0x1e2e0628d9c8ef7 0xf7201ec31b0079 0x55c3fa80850246 0x363c42983f502b6)))))) (q (q (q (q (q (w 0xc8406c41918322 0x206040809a81b3 0x1c444a28ac70a95 0x2f24691409b8e1a) (w 0x1cbc542809b06ea 0x256204dc4b10956 0x1bac4de868f08a6 0x38244d583671a46)) (q (w 0x2ad442783751792 0x2ec4ac409b8136 0x1e3e2f48cd28a97 0x96e4d6894b04b5) (w 0x333425784a90f09 0x1e4e305862b0c52 0x3143478ce11509 0x1e7e0ca8d4a8f3b))) (q (q (w 0xcb4195816f11c1 0x20b452783f082df 0x1c7638e86930762 0x1c740c2876d11d5) (w 0x1c762b580c5017a 0x1c3c4af894b0f25 0xfec2c3476d8e1a 0x161e196862b1856)) (q (w 0x1e1c2c380fb0f69 0x1db47048bcd0832 0xcb4305871d032a 0x2f0439f882c81f7) (w 0x44c56a80bd0d72 0x3ec0ce81ab0ad6 0x22c446c8175065a 0x339a0bac62306de)))) (q (q (q (w 0x237a0d5c8df0216 0x2f2447c458799ce 0x199a38ec3751c12 0x14bc024473f8746) (w 0xaf40ca819b0bde 0x9946be40498582 0xce42598ae88a5f 0x118422f81828edb)) (q (w 0x117e0258b788307 0x1e1e4a2895f1315 0x26da3c9c87f0aed 0x174458447a58636) (w 0x20b23d6c62d0c56 0x73c34b86c31576 0x26ec53f84748f77 0xece2d383b3128a))) (q (q (w 0x304a3dec1b705a5 0x122443c47bf899a 0x1f3e64f83ce8f9b 0x21c433283e110ed) (w 0x21f43e6886b0006 0x1624436811f0ca2 0x10d42ea411f90f2 0x1f3664689148b13)) (q (w 0x91658282451229 0x47a3e9cc5b11bd 0xc6b342ff85fe 0x106c48447d98fea) (w 0x202e247891e8fdb 0x232208cc05d0231 0x203608f805900a6 0x2bfa1fcc0e107f1))))) (q (q (q (q (w 0xf3a407c60b1a5e 0x1b3408f44438886 0x12446085308d9b 0x17bc15482ab0336) (w 0x265a024c2bd0582 0x14c60af842b012a 0x15aa408c03b0d71 0x19cc44e4815818a)) (q (w 0x9cc21d8a329043 0x235c08f88238b4a 0x2374334889d0006 0x1944471482d8cca) (w 0x3754361482d905a 0x2aa452d81150a56 0x20b41d0452b84e6 0x17b4440846c905b))) (q (q (w 0x20c6332851d105f 0x6c417c81370a71 0xb140e882dc907b 0x20c42d5883d0a9e) (w 0xb16416884105f2 0x1fdc418c0c31be5 0x27e241ec8dd0356 0x133c07084710726)) (q (w 0x348407481370876 0xd2417b81d11366 0x1fdc420883d1032 0x20b433288dd0356) (w 0xf0a41ec3a1058a 0x30c429343c38b2e 0x43c1d181b50d86 0x210467e80e9026e)))) (q (q (q (w 0x20fe2ac81ab0fee 0x2e46c884cf0c99 0x210467e883f026e 0x238c2d282c50876) (w 0x2374328800311ae 0x20b42ac81ab0cca 0x6bc6cb83c28c9b 0x20f42ac864d0b2e)) (q (w 0x392408743c3905a 0x99c3638a791376 0x290c61f87650eb2 0x2d3465b45978876) (w 0x193621d85a51ba2 0x5bc2678d910b2d 0xf0c46a864d094e 0x238c2d288b111b2))) (q (q (w 0x235c33288dd0ca2 0x19a444e883d0006 0xe840d587f7058a 0xb1621f8d3682df) (w 0x47a103c207023d 0x10ec10941b38366 0xf0e22387f48427 0x23ca02ac055023d)) (q (w 0x1d6a2cbc6750cba 0xc2c5c0464d8eda 0xd9c13484188ceb 0x3824246837506f2) (w 0x1db61dc81a48833 0x20b665782950481 0x22c323807109a9 0x38c0a4413d827a))))))) (q (q (q (q (q (q (w 0x20f62808aee8c8f 0x232241fcb970715 0x38f41c54841891e 0x124c46448438ece) (w 0x105c1768d32908b 0x1da47298725127a 0x1d2c1c583930006 0x218220bc8c91086)) (q (w 0xe2c42c87630cb2 0x21263af8c2c908f 0xf3414d87290f42 0xe4c1d283ad07fa) (w 0x47c3b1855b042e 0x21640018769082e 0x20fc3cc86410716 0x1c9210bc8471086))) (q (q (w 0x2d8c729860913d2 0x20dc24484670ece 0xc3b483930ce6 0x14842b98c910ea6) (w 0x2f4c1c887630aaa 0x19cc41d82170716 0x15541c88bd31922 0x23243b1838b042e)) (q (w 0x1d8c3328858842f 0x19943fa438b8ea6 0xe2c1ee83e307d2 0x11c21c5c7530ec6) (w 0xf3605c80c30c62 0x1b721fec0031b45 0x187c18244178216 0x4de0838136860b)))) (q (q (q (w 0x3142290c5690a69 0xf6c567417182e2 0x146e157851a8a6b 0x1e0a0a3c9c7028d) (w 0xc2b045698ac6 0x18262b289768ac3 0x61a2b1c5630f09 0x1a40f9418782c2)) (q (w 0x916124824483e7 0x96a124c5ad04c5 0x182c6c4425b865a 0x5660b5815884c7) (w 0x662032c44100c9 0x156c08f416b8af2 0xa2e145811e8333 0x47a146c28d023d))) (q (q (w 0x6b408f428f851e 0x9fe13f811e835b 0x47a14bc297023d 0x156408f42998532) (w 0x155e2ab811e8883 0x47a2a6c54d023d 0xbdc08f45518aa2 0xc06180811e85ef)) (q (w 0x47a177c2ef023d 0xa0c08f429b8536 0xa06140811e8507 0x47a02ec05d023d) (w 0x16408f405b80b6 0x14e029811e80b3 0x47a0d8c1b1023d 0xba408f42f585ea))))) (q (q (q (q (w 0x7e60fc811e85d3 0x47a0e8c1d1023d 0x76408f41d383a6 0x75e0eb811e83b3) (w 0x47a0d7c1af023d 0x7ec08f41b5836a 0x7d60fa811e83f7 0x47a0eac1d5023d)) (q (w 0x7f408f42f985f2 0x47e100811e83fb 0x7020f0c1e303c1 0x78c0de41c183c6) (w 0x70e0f181c2837b 0x18a0dfc1e3037d 0x78c150406383c6 0xa860f1855e8403))) (q (q (w 0x18202fc1e300bd 0x78c183406183c6 0xc1e196848083c7 0x7a2240c5cf09f5) (w 0x6cc29144fb89ca 0x148c11c81bc8ab3 0x75c2a1451f8a3e 0xf5400c8b988a87)) (q (w 0x188c10b82af0bb2 0xfa41ee838f0716 0x11aa00cc18b07c6 0x129c25784710172) (w 0x74400c832d1732 0x19643cc874d0eae 0x12243b386710ce6 0xe2c39c838103ea)))) (q (q (q (w 0xfa43ec838f042e 0x23240c583dd07c6 0x283c16040198ec6 0x17ac508418b97f6) (w 0x15cc3168629094e 0x252c0c581930a4a 0xabc175870a8317 0xf762aa851e83eb)) (q (w 0x341460c80390fe5 0xf8e0ce8adb17de 0xb8c1bf81d115d5 0x147e1778107138e) (w 0x23222aac5371c41 0x156e3b1874d0ce6 0xf646868581025d 0x1a6c4828d5d13d6))) (q (q (w 0x205425d87bb075a 0xf743a5832d033a 0x85c3b187390702 0x1e6437987670722) (w 0x156c422878d1082 0x85e00187690716 0x212c2f287ab1621 0xf643d086d90536)) (q (w 0x10c4219843d0b46 0x2e642578c350ada 0x1a6c32c87570c16 0xe0410b8199075a) (w 0x156c19687630e72 0x1da41c588410f32 0x232437987670006 0x14ec0f08018842f)))))) (q (q (q (q (q (w 0x188418982dd0432 0x63c1c783e90c02 0xabc17686730cb2 0xe2c31183910ec6) (w 0x232400188450f1a 0x2c1413d4019842e 0x866230869c831f 0x6be14781af023d)) (q (w 0x2a20e6ce5f0399 0x9ee035828d00b2 0x1b04189c1d50031 0xe0617b8e0305c6) (w 0x1ff21c5c5570bc9 0xf7600183918926 0xa0e1478283043d 0x37d21f4c1d105c5))) (q (q (w 0x23bc48f8caf0876 0x13041da44bb86de 0x3400c44c187b6 0x1e8a006c0170026) (w 0x150c1778acd0096 0x20146ba88aa8027 0x198c3d340178172 0x2b043f0453b9212)) (q (w 0x121c29d88de8ab7 0x14ee2478677123e 0x3982142c2850149 0x1cb429386e50326) (w 0x1f842e7855b0542 0x8d41618be08abf 0xf6c48f82a104e6 0x110a161c39d07be)))) (q (q (q (w 0x4e41e784ad081e 0x25144dd87290666 0x1af436189250d96 0x2e408a866b0d7e) (w 0x231c48984eb07de 0x24aa09cc5cf075a 0x45435e8579928a 0x44c5f881ec8bcb)) (q (w 0xfc439686c70dca 0x30405d86970e42 0x11841c780370bca 0xb0c09c847108ae) (w 0x142c0c981bd055e 0x22ac1d688c710b2 0x242424888050a76 0x130c1ce848711be))) (q (q (w 0x10442214139891e 0x1ca422c852d079e 0x1af436185e51376 0x17ec2e780b9022a) (w 0x149c29282a10a02 0x1c403988270272 0xfbc036840b00ce 0xeb4463891309d6)) (q (w 0xe7424388df1212 0x123c24888050986 0x394a04bc44b012e 0x1c444fa8ac709ae) (w 0x8439e41398dc2 0x20d40f781f10396 0x394c1d689ef1412 0x6440708ca2837b))))) (q (q (q (q (w 0x168c49384d90c9e 0x247c48485d71682 0x27d40de42a182ee 0x6f43ca82a0837b) (w 0x24941398139104e 0x15cc2c68595123e 0x231c28583ef012e 0x1244402853b1156)) (q (w 0xe7424388df1212 0xb1204bc48f0986 0x24241d6855f0ae6 0x4e63f088ab11be) (w 0x86400c80370105 0x1bbc07180770d4e 0x7dc29b832d104e 0xc2c127866b124a))) (q (q (w 0x9c44898a3f06ee 0x19c04c809d0826 0x247c224858d0816 0x1c4435487950272) (w 0x25c3f08271037a 0x124440288c70a16 0xe7424388df1212 0x123c29d88ab0986)) (q (w 0x19ac00b89248107 0x149c2fd81930366 0xf6c2c68557046a 0x130c1ce849107be) (w 0x5e041853b091e 0x9bc133830f1c25 0x4d41bc837501da 0x1a7c3878827021e)))) (q (q (q (w 0x1bfc4d680710d8a 0x244c5bb82c10fc2 0x19c1d68805118e 0x156c64f8210812f) (w 0x209c03881358fc2 0x6cc19680970186 0x25e1d688050326 0x26ec56381cd021d)) (q (w 0x4e61d6870d0e22 0x17f407482e905bd 0x2a1c23c8a52839b 0x1afc35e894b128a) (w 0x4e41bc81cd021e 0x231c0698019006e 0xccc05c8501075a 0x55418c8dc8821f))) (q (q (w 0x1c241b080b102da 0x1cc413810f01ce 0xac5bb87e100e2 0x2d5c2fe85fb0172) (w 0x201442c80970a4a 0x237c48483ad0922 0x5c48f80831156 0x14ec261839d090e)) (q (w 0x202015c48f124a 0x35fc39680e90d5a 0x31dc3f0855b04ee 0x1ce21884fd09ea) (w 0x1cc205897f0055 0x14ec4558017123e 0x12444028909075a 0x130c1ce848711be)))))))) (q (q (q (q (q (q (q (w 0x1b32015c3df091e 0xc2418683630c6e 0x9bc133841b06da 0x1c5c53c86e106ea) (w 0x209c19989130f6e 0x1b32039c9251156 0x24941848d1f06c6 0x10d459e85d48103)) (q (w 0x99c04089a5157e 0x231c48986e104de 0x20649288ab104e 0xfc204bc5a70b11) (w 0x2a1438c81150182 0x27d45638797012e 0x142c04087110e26 0x209c1d688c71226))) (q (q (w 0xccc039862d095a 0x1ce49288ab104e 0x38c23882e90ee5 0x2063068c2b0366) (w 0x116404085790f55 0x206247848711be 0x1c6408a8e5b07e1 0x27d43cb8097150a)) (q (w 0x1edc3d887b30d8e 0xc6c32340b1875a 0x1ba4073c62d175a 0x156c0bb83cf086a) (w 0x4c4463891309d6 0x1ba40bb80e6821f 0x13ac16280970fc2 0x39e09888c71226)))) (q (q (q (w 0x39c3ca89f5021d 0x142c03980810162 0x124440288c71226 0x22ac24388df075a) (w 0x14142cc848f124a 0xfbc01585730b2a 0x5c48f80831212 0x14ec261839d091e)) (q (w 0xae6c782e2802f 0x9dc17e407383aa 0x28c06787e1124e 0x2b340218047001e) (w 0x141c1ef83db0a86 0x2d2007c54d123e 0x95c0fd8cbd137e 0x3c6fb8acd0096))) (q (q (w 0x6d449281d70a86 0x15cc2ca85050b32 0x8d472785590a46 0x141c42c83db0a9a) (w 0x5c1ef8535090e 0x7ba007c39d091e 0x26b4504818b0de2 0x2154387871101d2)) (q (w 0x105c492832d136e 0x20141b7850703c6 0x237c007800904e6 0x247c248839d090e) (w 0x123c1ef80170a6a 0x11e0048016801f 0x123c00786631155 0xc5c27b81568097))))) (q (q (q (q (w 0x32ec58b40818c42 0x296c0618827024a 0xc245178d4f08d2 0x6e2041c91307b6) (w 0x1a3c041821f0b32 0x77c0ee80190036 0x231c42c839d038e 0x1b041ef8535123e)) (q (w 0xa140c340838a0e 0x209c3f080710896 0x62c31b84810636 0x26b455d87290f2e) (w 0x2e408a86bf0d86 0xb9415385ff08e2 0x3ac4b880810106 0x216427580e901da))) (q (q (w 0x249400788ab0a0e 0x12444028047082e 0x130c1ce848711be 0xf7c00b8535123e) (w 0x1e2c6314081891e 0x2c64a289ad0107 0x360c123824b17ad 0x1cbc05882a90dde)) (q (w 0x25144af89cb0c66 0x44c35f86bd1296 0x249c3058d0f0102 0x231c48983ef0096) (w 0x24941ef8535123e 0x237c2488805082e 0x11c2478017090e 0x8d42cc8012808f)))) (q (q (q (w 0x3c45580470a9a 0xf7c247848707b6 0x62007c0170a0e 0x24d200bc6a3050a) (w 0xb8a023c1d7185e 0xf2025c1d50212 0x6c43ba403d8326 0x141c0da8a0c8103)) (q (w 0x74410f40b18a9a 0xb7c15982e3016b 0xb8c15a8312819f 0x378400c40e785be) (w 0x55c0ad8123024a 0x3e40798018821f 0x4e60d9860481f3 0x367a0c5c2b51a79))) (q (q (w 0x3cc0c541b9864a 0x62e1fd856881e7 0x7360eb854d15a1 0x23ca0fdc0d30031) (w 0x194460642118ca2 0x23b410cc00311ce 0x14c60b424b8cca 0x64146806f049f)) (q (w 0x99e0b086a3080e 0x144a150ca9d0581 0x160c56f85830346 0x411a41a3866e) (w 0x2fcc283854919ba 0x74428d40018b16 0xbbc02542c38d32 0x31e42668bc28097)))))) (q (q (q (q (q (w 0x17c422c80828617 0x16c10b40839256 0x8e4103405580aa 0x6b418942338466) (w 0x424170423985c6 0x8aa084c2e903aa 0x2240d24225844a 0x22605280a700e2)) (q (w 0x22422584450349 0x296046800c8113 0x5400580110031 0x12bc3128d388017) (w 0xfd400640118952 0x114200ac16709be 0x2a4211824107fe 0x31243fc422b80de))) (q (q (w 0x14c0828d4c8483 0xf62082c3bf03b2 0xa0412f41d9886a 0x22e2e181d30116) (w 0xb6a12fcddb0c9d 0xb8c16f864f0a66 0x231461342db84be 0x9640f042e182fa)) (q (w 0xb8c2ff81e6861b 0x79e53e81070bf2 0x37e06f8b4705a5 0x1d8a18bc3550f79) (w 0xc94056431983be 0x10ec6468cb31aa2 0x1a121aac3af075a 0x1c6c34883890842)))) (q (q (q (w 0x7b4132819b0736 0xab41aa8adb03de 0x7b61d783ad0876 0x3734022c0450619) (w 0xc3607b815b1bfa 0x273a1aac3251705 0x3dc00a4361865a 0xd8e2d48082802b)) (q (w 0x171c1a483bb030d 0xe26267861508ba 0xe3e02980590ec5 0x321cec13b0e75) (w 0x48c10b43bf897a 0x1c402980590282 0xf7e14d8ca7099a 0x3400c8071049d))) (q (q (w 0x108a1f8c16107f2 0x10b41e243f580d2 0xe3c1fa43ff8a7a 0x9ec0a680a287eb) (w 0x102e0708d26829b 0x82e10585631a3d 0x104e0eb89551771 0x78204fc09f1811)) (q (w 0x17e4026825f03ce 0x41c6048a7d05c6 0x79e06d8844809b 0x85a12fcc791785) (w 0x12210bc87f131a 0x6e421d82ad0022 0x329c05280a68023 0x111c006404982c2))))) (q (q (q (q (w 0x12614d8ca70092 0xdfa052c1250a61 0x3112053c17305fe 0x56a17fc37f0bf2) (w 0x584083808d09c6 0x9461288884882f 0xd961b288db0ad1 0x10862d6826519ad)) (q (w 0x32bc16d859b09c1 0x185417181d70ca2 0x33c1ad800b019e 0xacc05a42db8016) (w 0x2d616f82e30442 0xcc2024c1610091 0x1afc36289ad0e2a 0x10cc2d78ca48663))) (q (q (w 0x1f145f18c20885b 0xf3a218c7650f02 0x8842df44478756 0x244c1ba8d23020e) (w 0x348c13544498016 0x75c2248329091a 0x27d422389090aa2 0x13c43b2875d0e2e)) (q (w 0x12e421987550e3e 0x9ae46389130ea2 0x1a8c14d841707e1 0x1f8421e8b8e8653) (w 0x201424b832907e3 0x1ca442444478916 0xca43f08b9d0893 0x111c13583f713fe)))) (q (q (q (w 0x194c49381310c46 0x1c9c64d426b894e 0xe9c13387e10ab6 0x193c0838c090b46) (w 0x1304272861508ba 0x103448f8a9b034a 0x4c431187510016 0x99e13588c71226)) (q (w 0xe243f08da50589 0x138448f8a9b034a 0xfbc1fb83fb0016 0x99e135892704ce) (w 0x215c16b838f023d 0x142406781c50d82 0x9842ca859b0aba 0x18541ba8377125e))) (q (q (w 0x95408f41c58016 0x15cc0c9804f0d9e 0x2a045d88d73074e 0xdc45b842558016) (w 0xe4c1e682bd057e 0x6415382d704aa 0x14243608857071e 0x10ec30a88fd0aba)) (q (w 0x100212ac909123e 0x4fc140808700a6 0x97c65786cf1066 0x71416d82550b2a) (w 0xdbc1ed84c110fe 0x122c402845d09d6 0x692043c00b0c2a 0x1c5c04384e10712))))))) (q (q (q (q (q (q (w 0x1d6c49e876514f2 0x1d7c3cb875d13ea 0xfc448f843b09e2 0x21e005848b100a) (w 0x22c64788330bb5 0x21c005845d09ca 0x249c245880507e2 0x9ac2538267092e)) (q (w 0x1c7c38b8dca810f 0x22e3a884b90862 0x1e541d389f50791 0xfec5b685d51812) (w 0x24242d2808b07de 0x117446389130262 0x1db4604413f8876 0x6408283f0834b))) (q (q (w 0x122c40284a70982 0x7145b681a4838b 0x188c09f89ff0d46 0x21c135891f08ba) (w 0x2f0c0828832827f 0x24244fa83d10726 0x13c41f88cb70eba 0x129c21d813f0c22)) (q (w 0x9ac48f848b100a 0x32da043c489010e 0x22e21d808b0c22 0xb7c0e881f919e9) (w 0xad428486c11b9a 0x17343438cbe820b 0x155c11a838b0bea 0x14c0ea8d4c827f)))) (q (q (q (w 0xdbc09f8104834b 0x4140eb8bb8820b 0x1b40d28019056a 0xfc42c8844d0536) (w 0x1374271847d08fe 0x194c2398ce516da 0x87c0e882e4820b 0x5741108969062a)) (q (w 0xcac284850d1a46 0xf9441381070186 0x244c463840d0e5e 0x5fc0ad413f8016) (w 0x162c1c541a58536 0xf1420e8427027e 0xffa09fcc090a7a 0xe9420280a302fe))) (q (q (w 0x14f4275836f1b0e 0xc141ae863e838b 0x162c12f81af0c2e 0x10c5e181c50aae) (w 0x1c39d83bb03aa 0x13ac29e81a5027e 0x11741b78c09020e 0x2ee2003c653124e)) (q (w 0x11340368019056a 0x1640a6404387e2 0x234400c85e30476 0x2ee44e082b512aa) (w 0x164c1f880430fea 0x323c1dc85bf051e 0x3024003855103ae 0x33942458105020e))))) (q (q (q (q (w 0x1e005845d08e6 0x247c239883119c9 0x12c42558827000e 0x122404384a7104e) (w 0xe4c22483ca800f 0x5843f0843d1786 0xe9c29e815b0276 0x117427281071812)) (q (w 0x24942598827124e 0x104a021c4a7000e 0x249c02185510b76 0x1b6320867c8087) (w 0x1c275836f0086 0x21e1da87f48087 0x13ac1b780430d05 0x348a003c489000e))) (q (q (w 0x132021c00b016a 0x14d43fa404d89ca 0x117402640b599ba 0x4161b7810b03c6) (w 0x6456d8d2711f9 0x2f435c80370296 0x2b5408981150172 0x231c2398a09158e)) (q (w 0x382413482c68277 0x1c443ae8bcd06f2 0x41449386a30276 0x17dc4638913065a) (w 0x1c2598489104e 0x138c2db4105894e 0x194c3f4891e827f 0x2e44ce85da8297)))) (q (q (q (w 0x15ac0b08071089a 0x2d447e819d07e2 0x2c4ff8093123e 0x37cc3f7891e816b) (w 0x1c43df80b908de 0xc6c1f8814d82c2 0x24244138b6d016a 0x129c0038105124a)) (q (w 0xf444b5872c834b 0x9cc21d8bc30726 0x5320d7c91f1066 0x10bc00680b50636) (w 0x323c4ff81af07e2 0x129c48481a508ba 0x209c0828925000e 0x1c5c36382ce816b))) (q (q (w 0x13440e1882c829b 0x1fbc4ce813f0692 0x22c48f8591089a 0x5841fc83ef00e2) (w 0x249c1f884e316da 0x13ac1b784a70296 0x41449288c71226 0x2c05a8007104e)) (q (w 0x64042839c8117 0x42c07080d1171a 0x176c107865a816b 0x129c1f880b50016) (w 0x4140458827124a 0x1c544db891e8117 0x64c47e86c517e6 0xcac2b58dd7022a)))))) (q (q (q (q (q (w 0x10c438e40b58186 0x1b1c3298715124e 0x14ac08a891f0d8a 0x2d448488c71226) (w 0x12c4255832b0186 0x41449280070116 0x1e5c25d40078bee 0x24c278831b0ebe)) (q (w 0x22e48f843b09d6 0x8aa003c489000d 0x48c1c780190062 0x5842ed8145049e) (w 0x1bc146835b041e 0x2b2451f40318016 0x27c32d40b5822a 0x2c0b0846309ba))) (q (q (w 0x1114225800c813f 0x51624388ee820b 0x47a003c489000e 0x6412b81b5164e) (w 0x153428382d91b2a 0x1a400c411f83ae 0xe3c0bb84230112 0x2a4038800c8113)) (q (w 0xe3c0bb8c770112 0x14e02980188113 0xf8a0a5c43d1805 0x1b9453c893d1296) (w 0x1d943ad80c5017a 0x10f46168c03066a 0x6961408d7882ef 0x6be1d583b10b95)))) (q (q (q (w 0x4fc12f83bb0031 0x2f0c69389ff0d46 0x117425386490172 0xcf42e986748387) (w 0x24f43d7895f0a2e 0x369c392872304ca 0x2e45e183931176 0x23f40ce816b0c92)) (q (w 0x1c253843b0386 0x4c448f86231226 0x1c731880511de 0x20c441341c38912) (w 0x1c731891f0386 0x70e244880511de 0x47e08f81d71a15 0x310a010c0210735))) (q (q (w 0xacc0e8821f0686 0x41c53e82e30bf2 0x22ac0e2c00b05de 0x29da0fcc4a7000e) (w 0x51c4688233004a 0x75c0e8855d0686 0x29f402582e3042e 0x2c1778025820e)) (q (w 0x7e400388ab094e 0x920e1c4890386 0x19b40e140258016 0x25f400384891156) (w 0x3fa0e1c623000e 0x190433c40ff82c6 0x8ae24481c303f3 0x8ce219897b1999))))) (q (q (q (q (w 0x38b4034805902b1 0x147a0acc00b02c6 0x22ac14c823582c6 0x24942598827000e) (w 0x37e4604424f91de 0x1134038828484ab 0xfc412bc00b02c6 0x58c22e825516da)) (q (w 0x2f0a12fc40b171a 0x6406880ff027e 0x21a068c40b04be 0x30540ad81270852) (w 0x58c22e81071812 0x2e3412a8018810f 0x209c0b1845d010e 0x129c00388ab0966))) (q (q (w 0xd442f8062810f 0x53c5758351037e 0x58c0708077073e 0x5dc3f040ff8016) (w 0x2db407f801904ae 0x23f44638913010e 0x209c115824f01a2 0x20140e189250966)) (q (w 0x129c47780071156 0x12cc41386a30912 0x122447781c3124a 0xe4c651864e810f) (w 0x13946e889f70b46 0x247c21d80e1124e 0x247c47e8575010e 0x249425988270816)))) (q (q (q (w 0x129c24488ef0386 0x646fc81e881a3 0x13941c28163171a 0xbbc025821681ff) (w 0x249c06880fe8097 0x24942598827010e 0x1c45588ef0386 0x21c49386610912)) (q (w 0x121c24480071156 0x2aec3948b0e800f 0x34608585f6810f 0x1d6c5214007800e) (w 0x195c08f802481ff 0x24443da411f85de 0x2c45d2412793a6 0x249419c804b000e))) (q (q (w 0x209c477891f023e 0xbbc0e280248097 0x2afc3e689a4804b 0x15f44dd8797187a) (w 0x1d7c2f3860d0c1e 0x31bc50f8a3b0eb2 0x231c489843b1486 0x247c19c8909000e)) (q (w 0x23bc0258025124a 0x14f40ae4025904e 0x29f4271848512d2 0x12f413e82ef020e) (w 0x1772025c02508ba 0x1c21d8b5901d2 0x9f41dc845d0186 0x209c477804b123e))))))))) (q (q (q (q (q (q (q (q (w 0x3fa012c025100a 0x249419c80c315d2 0x20140038827004a 0x51a012c91f11de) (w 0x8d4083828b04fe 0x96012804b85de 0x249a07fc36f1cc5 0x3fc4928d710cc2)) (q (w 0x96012882711de 0x47e26684bf0019 0x1baa0a7c8950fc1 0x1fd20aec325066e) (w 0x12c012417797da 0x23bc346891e804b 0xec548404b800e 0x1ae4089403b8226))) (q (q (w 0x2f401d88c708e6 0x1d94363804b018a 0x1c477891f1486 0x30c52f403b900a) (w 0x23bc4028827000e 0x6fe00384ee8097 0x2e620e1c9ff0651 0x7a649281c5865a)) (q (w 0x53e003814f0386 0x27d408988110795 0x10f43b2875d0d8e 0x11cc0e187e119b6) (w 0x7a42678bc5118e 0x53c05c80c5017a 0x53e47788ab000e 0xde41aa8ba706f9)))) (q (q (q (w 0x1d6c38b894b1972 0x244c00381bf0eca 0x249c3298925065a 0x12c47788ab029e) (w 0x9640280250076 0x9545b684cd04ad 0x105c08383f90032 0x53e0b1845d0d46)) (q (w 0x1c4028a5f11dd 0x56c2148484837f 0x1d842668b6d001a 0x287c3ae831b0276) (w 0x1a8c22e800709e6 0x53c3f041c3820e 0x58c05c81c3087a 0x249c33689250c16))) (q (q (w 0x53e47788ab0cc2 0x1a8c09d875d09dd 0x3209dc007099e 0x13449341c38616) (w 0x1c09d8925038a 0x53c1b781e308ba 0x23bc402804b037e 0x1e243803b004a)) (q (w 0x30242ff804505c9 0x2c10f40258a7a 0x11600585448077 0x2baa025c00b0d31) (w 0x2c1a1404d8016 0x53e00585aa8277 0xa4a0dfc00b0bb1 0x2c31c41e98016))))) (q (q (q (q (w 0x87e00585be842f 0x176a115c00b080d 0x2c20442358016 0x956005832e849f) (w 0x29ca12bc00b0e55 0x2c143425f8016 0x43e005810e84cf 0x5a135c00b0505)) (q (w 0x2c16140178016 0x33e00580ce84fb 0x1a005c00b05c1 0x940ad400781a2) (w 0x3d40b888c88503 0x5c619c831c81eb 0x14bc13281c914c9 0xa06083828084cb))) (q (q (w 0x7260e4824503dd 0x242a003c489000d 0x8aa0e2c90d038a 0x27e26e809f052a) (w 0x1c0f7c4eb0929 0x9163f688de8457 0xa164938283800e 0xa1405881d70055)) (q (w 0x1714009402b85de 0x75c6ca8541041e 0x247a009c5070a9a 0x27245be402b8056) (w 0x7f2058c3390c6e 0xbc014814906f6 0x209c41984710066 0xb8c1538d8f0162)))) (q (q (q (w 0x247c6af82dd1a42 0x2014177866f124a 0xce0eb88fd124e 0x25c4015841b1212) (w 0x249c48f822b11de 0x1c45584a711be 0x24241f088ee8057 0x1c46f807b0cde)) (q (w 0x1a3c3948d588163 0xaac361819b0042 0x30c15181110542 0x34c2010c7190672) (w 0x34740cd820513b2 0xf6436a802101da 0x8625684b5150a 0x13540c38d8f16c1))) (q (q (w 0x18a418d81119c5a 0x2c5439287e11296 0xfec1fb83f307a2 0x249c30584a707de) (w 0x17cc10e873483fb 0x24e444282a90372 0x1d143e086fd1396 0x168c2d680870f66)) (q (w 0x182c13a843f0f72 0x2c6c740878a52 0x444046833f0682 0x21c3f0800f0fea) (w 0x1ba424c8497094e 0x141c4b8882703fa 0x14a401088ab11de 0x247c4938d0f0a16)))))) (q (q (q (q (q (w 0x231c489800711be 0x2c449282830456 0xac48f89271156 0x12bc29f400b900a) (w 0x5a010c60b0952 0x5e4716811100e2 0x7ac3f0801798ee 0x5e40fe86e9092e)) (q (w 0xcdc413802111de 0x20e43f5831b064a 0x2c47e819d0aea 0xac05889251a1e) (w 0x249c48f8913118e 0x22ac253800711be 0x8620d88de8017 0x237c492807b0489))) (q (q (w 0x1fd2015c927000e 0x188c33d4087801e 0xb428a40b186de 0xadc1d1852515fa) (w 0xaa016c8330ec6 0x2e48f800b0162 0x9cc65081bd0f29 0x249403d87ec8057)) (q (w 0x1c46f891f124e 0x3140dc836a80f7 0x1c1c164893918c6 0x25143db8a790dea) (w 0xa9448988c712be 0x23401141118f56 0xb2c27c84c3098e 0xa5c177803306fe)))) (q (q (q (w 0x2c088862a8067 0x237c40289270c16 0x44603d891f000e 0x2cac2a683931401) (w 0x27d43db86e50902 0x141c3d987970f62 0x2bf41848bfc8373 0x1a4c41386ef098e)) (q (w 0xe4c1cb80b90186 0xf441d383af0f96 0x5f400983cf055a 0x168c42d81b90fc2) (w 0x244c4638d8b0baa 0x1edc53c88ab0c46 0x27d43d5895f128a 0x23bc3d987970f62))) (q (q (w 0x18ac3da89831486 0x1c46f89270c16 0x247c21c857b07de 0xca0bec8fd0a0e) (w 0x1ea459587e112e2 0x15ec0be850b072a 0x201448488ab0222 0x23bc3d8876f13ea)) (q (w 0x18ac3da89831486 0x2c493807b0c16 0x1b1c0e74033923e 0x26941ec82c90f8a) (w 0x237c48988c71a1e 0xc94003891f124e 0xcc03d8805066e 0x242400380128223))))) (q (q (q (q (w 0x151c055831882fb 0x1f842d1868f1c5a 0x258c1d383af072e 0x15fc1e783d10902) (w 0xc6c48988c702fa 0x1b9421c83d3064a 0x1e5c3d889f50f6e 0x23bc26381790f66)) (q (w 0x189c3da89831486 0x247c493860b0af6 0xce4413800711be 0x1ec00589090a0e) (w 0x2cac3d482788157 0x23f41ca8b251b16 0x27d43b787970156 0x1eac3d887b312be))) (q (q (w 0x4442bd84390c4e 0x182c48f800b1226 0xcdc19288ab124e 0x812019c07b0066) (w 0x1b2434481210342 0x3b41b588850e0a 0x216c49c82c9061e 0x25144af87310c66)) (q (w 0x231c3db87ab14f2 0x237c22c860b1226 0xb2444240ab800e 0x5a088c95f1272) (w 0x125c24087e1098e 0x1d643c88a4311de 0x4c08886db0e46 0x23f418d8339104e)))) (q (q (q (w 0x18d41aa862b198e 0x2c40289130156 0x22ac03d860b123e 0x1c01989271212) (w 0x2c00380208017 0x1ea005c91f124e 0x25f2005c00b0162 0x198c47740138c82)) (q (w 0x5e455800b0456 0x3182010c0070929 0x2ca420183d9184a 0x10ec061863a8067) (w 0x8ac713407b875a 0xaa40d440ab8016 0x2c64d780c90dbe 0x3c016811b0fe9))) (q (q (w 0x1f82016c4c70a0e 0x247c13082770112 0x17a4627870c8113 0x15d40448a4906f2) (w 0x2a6c01688fd18e6 0x30c41386a302ca 0x247c46f89130162 0xdbc402800b0c82)) (q (w 0xcb411588ef000e 0x242400b80ab124a 0x78c62e8a5a8163 0x21456681cd04e6) (w 0x1f840b6833f02b6 0xdbc402891f1b7a 0x2ac492832d000e 0x23bc00584d9002e))))))) (q (q (q (q (q (q (w 0x2a6c01640c98456 0x30c41386a302ca 0xdbc00588050192 0x2ac11588ef002e) (w 0x15d412d8a5c805b 0x2a0c0448ab88193 0x11c441383931536 0xb2c06480b90186)) (q (w 0x17fc15a864f0b82 0x15d40eb82e51b9a 0x136401688fd18e6 0x2c48f80b101d2) (w 0xcb411588ef100a 0x242400b80ab124a 0x1c344a287d2805b 0x26dc04483788163))) (q (q (w 0x247c19688ef0162 0x1c46f8a29104e 0x28a441386a31536 0x226492800711be) (w 0xcfc665861b010d 0x22407484d902da 0x237c1d681350016 0x2494196802d0a52)) (q (w 0x247c00b80070156 0x21e11588ef100a 0x384034827b0a29 0x131c54d8191020a) (w 0x285a044c16d09b2 0x28a412d80e90ef2 0x15d404488270186 0x21c47e850318e6)))) (q (q (q (w 0xdbc40283ad026a 0x5c0558925065a 0xb4294800711be 0x23bc00584d9123e) (w 0x1a841bc400b8456 0x8ac33b88ee802f 0x1eaa016c8ab0016 0x1341bf4087950e)) (q (w 0x9341b1408982c6 0x252c4a287290eca 0x1af436186c7135a 0x17f412e40ab8d7e) (w 0x3260748c8a8163 0x26b44a289671255 0x30c08a86bf0d7a 0x30941838ad4820b))) (q (q (w 0x12bc1ec80331a3a 0x182c5cc82331652 0x2034024411b865a 0x58e25780328243) (w 0x6041ec8c2514bd 0x5343a44179886e 0x27ec07581790436 0x27ac1d68b291286)) (q (w 0x30c2598a5e829b 0x5f6345882682f3 0x2494005866b0041 0x1c0be88de8303) (w 0xd7a0bec805005a 0x2a643b0861f0476 0x2e43518121071a 0x486016836f0016))))) (q (q (q (q (w 0x87c493822114c5 0x15440eb865f0752 0x24ac2f5890902fa 0x25144af89670c6e) (w 0x3a435f86bd135a 0x209c0618c61022a 0x1c00585cf11be 0x6041968021100a)) (q (w 0x1c0c0c5417d805a 0x2ba412d87150446 0x45435f86c5135a 0x10446a9418b865a) (w 0x1aac6088099013a 0x9b4386871312be 0xd9c1b486ef0aaa 0x135204cc60b10d2))) (q (q (w 0x2643f0812107be 0x1bbc110851500ce 0x2d4c34986a5098e 0x62c05c80c5017a) (w 0x2ca4434836906ce 0x2c2e78913118e 0x594196862306de 0x604305802102fa)) (q (w 0x1c46f802d100a 0x27632f89268133 0x266010800b0132 0x66c090c36719dd) (w 0x152c59488690c5e 0x231c41380c31af6 0x26419688051226 0xb4305800711be)))) (q (q (q (w 0xf5c2da417d8302 0x2fec25b8c111ca6 0x16144af89f50736 0x1c3c3888a8d032a) (w 0x61469182fd0e1a 0x1e24390875517ee 0x2f45a98c250d26 0xda41b3818b018a)) (q (w 0x182c1968b2910d2 0x231c0be81310323 0x2c2e788df1226 0x842758805000e) (w 0x27401680990302 0xcc2005c0210016 0x18cc6764021865a 0xedc4a28765184a))) (q (q (w 0x250c35e86c7109e 0x11c3ac402d8226 0x2661f0890909e2 0x10ec00388df124e) (w 0x22ac00583030cae 0x4ec1bf417d924a 0xc240ee817b1442 0x1bac17889350fc2)) (q (w 0x740ca868f0902 0xaf415d845b11fa 0x257423b85ad11b6 0x25143c389f50f2e) (w 0x1d743af86e514f2 0x13c41d787650eb2 0x249c1f0890915ea 0x24940058913118e)))))) (q (q (q (q (q (w 0x195c21d800711be 0x7649288ab02fa 0x1f842b08c4d165d 0x93c3d18e0306fe) (w 0x4ec48f80f702d2 0x1e1c49a85a303ba 0x247a09dc925124e 0x10a46e9401d803a)) (q (w 0x19b400e417b93c6 0x49a00ec8ab124a 0x188c0fc41278966 0x74c00f417d89d6) (w 0xa2c01d401f84fe 0x54c092801f0112 0x2f1c2fa825c803f 0x247c43a890882a7))) (q (q (w 0x18aa0c0c00711be 0x1d644a58945186e 0x1fd20caca430eb6 0x50402680771596) (w 0x5a400f88171a12 0x263c05880b6803f 0x11845718123009a 0x2a6c00f811d00aa)) (q (w 0x2c06b800702d2 0x65425384b3104e 0x1c46f891f0302 0x74455817d124e) (w 0x182200fc00b0606 0x18cc1648415140a 0x1e1c4c187d308f6 0x1eac3da894512be)))) (q (q (q (w 0x249c46384b313a6 0x47203bc00711be 0x209c058c0d701ee 0x5a42e7866100ee) (w 0xd4403e417d8016 0x118457184710282 0x129c50f407d8246 0x1743f0843d00fa)) (q (w 0x5a406b817d00aa 0x1dc41389270c16 0x7c2e7800b0cc2 0x74455800b0606) (w 0x272c4b082ac803f 0x1f6178800a80ab 0x13ac091c6230cf1 0x5f6186800a8283))) (q (q (w 0x2c0b4807d0161 0xec11881488303 0x29840a9804d0112 0x35c0b4811702b6) (w 0x17e408b8d3c809b 0x1343bd85c10c9e 0x5a403e800702fa 0x1f4a026c1410016)) (q (w 0x45e46f83ad0e66 0x3dc3d183511bc9 0x13427381171212 0x12cc41380d70302) (w 0x2c0b48195094e 0x1f448f800711be 0x22ac00e801f0282 0x18a41268364803f))))) (q (q (q (q (w 0x1363d586f70eb2 0x45e1d68b0118d1 0x7a404481dd1212 0x14c43f08125087a) (w 0x1a8c17180f5038e 0x1dc41380d701ee 0x237c03e85cf0016 0x7400f8661000e)) (q (w 0x286450a401d9156 0x242400fc43b09da 0x2c17888aa80ef 0x5a417f82de80fb) (w 0x242400587a306a6 0x1c46f892707c2 0x10aa0a9c0e9123e 0x5f60b482df12d2))) (q (q (w 0x54c52b84bd099e 0x249432b800b01d2 0x60603e801d1156 0x109203bc077123d) (w 0x474238803f0052 0x12cc413817301ae 0xfe69e85ff094e 0x56c24e81ff12d1)) (q (w 0xa404a8471131e 0x1d8c06d811d00ae 0x5a41f6807703be 0x17fc2fc8d3b01e6) (w 0x6040a0803f1a7a 0x22ac005800711be 0x1de03e801d01d2 0x256455866d1249)))) (q (q (q (w 0x1f84484843d022d 0x22407a81c703ba 0x35c351826705c6 0x25425384b3104e) (w 0x3a403e80771156 0x1c46f800b003a 0x88418786e68113 0x1e8c22c849b0f12)) (q (w 0x2c0448486090b6a 0x33c421b82e3038e 0x24e460882c909da 0x1eac3da895f1306) (w 0x25430580890c56 0x3a448988c7124e 0x1dc2e7800711be 0x1dc330801d00fa))) (q (q (w 0xa943ac401d9156 0x12c425584f10e5e 0x303a03bc43b0646 0x10ec04c4089877a) (w 0x26646f8927123e 0x25419c80a7104d 0x22ac00580990532 0x1f4003801d0636)) (q (w 0x1dc2d687868133 0x5cc27888270eb2 0x22ac0058913118e 0x10ec00388df003a) (w 0x16b43c38758814f 0x1de21d807709e2 0x1bc02f88d1045d 0x1e8c08e823f00ea)))))))) (q (q (q (q (q (q (w 0x2c64100405f8292 0xbc238837f0bfe 0x17c40b80d500ea 0x1dc41380d70292) (w 0x231c2538153014e 0xc6c455800b1226 0x242404c807d003a 0x2494493891f07c2)) (q (w 0x4ea017c00711be 0x17e4a2847b074e 0x54c52b84bd02f9 0xcf4098805f01d2) (w 0x1e5c3098421044a 0x1d743af895f13ea 0x24940178a430eb2 0x74455800b1226))) (q (q (w 0x242404c843b00fa 0x1c46f891f07c2 0xbe2758123124e 0xdfc14e80a503d1) (w 0x209c0b980f705c6 0x1f401780950672 0x7418d88ab0016 0x11c2009c013005f)) (q (w 0xe4c1f680d70ef6 0x34f445f85f90bfe 0x10ec0b980f7007e 0x209c017807d123e) (w 0x22ac00e80130672 0x22ac01786610016 0x7617a80468027 0xcac27887590126)))) (q (q (q (w 0x174058402f8876 0x1d6452c87e10f92 0xf8448482f5003a 0x22a00ec82711be) (w 0x30041bb403f899e 0x253a023c60b04e6 0x11c1b389a50492 0x1543dc80ad0b5a)) (q (w 0x9cc21d832d0c16 0x11c01f8924808f 0x209c00e8273160e 0x247c1f08909005e) (w 0x4c0058913118e 0x7600388df124e 0xbe17a81d705c5 0x39aa023c0cd03cd))) (q (q (w 0x47202ac0f705ea 0x1f840b3805d008e 0x75402a8759185a 0x3dc017890905c6) (w 0x2c17a800711be 0x11e21e8c34805f 0x80c25083c30141 0x2324042815b02aa)) (q (w 0x1560b380cd01b6 0x1a540cd8bf71105 0x17c422d80ef0e9e 0x2c043e9892b0396) (w 0x2c0858913128a 0xbc195850f06ce 0x249c009800711be 0x2d9410683d880bb))))) (q (q (q (q (w 0x1c343ac84191c0a 0x30b44c28a3e80bf 0xaf405f80ee80eb 0x11d423b85eb075e) (w 0x1c3c49d8643135a 0x1bb435b871d0f12 0x38145698b65041a 0x17c4af89450656)) (q (w 0x1f651a8d5680ef 0x2b6c22b8c8311f9 0x1f41d7803908ea 0x29e4372801b08aa) (w 0x4c402a89451c12 0x98407b841f14ae 0x1dc3b2871706f2 0x742e7805f00ba))) (q (q (w 0x59c46389130216 0xbc19580750fc2 0x4c6b889250016 0x1c46f892709d6) (w 0x1f60ef8d4c8073 0x71c63c8adb11f9 0x2dc23882e50256 0x1f400c8461056a)) (q (w 0x15420f8a570072 0x24246b889250262 0x5ec1bc82610dca 0x17403b87650e2e) (w 0x42c00e85cf00be 0x59c07b88c71226 0xbc19580750fc2 0x2c493801311be)))) (q (q (q (w 0x6201cc00709d6 0x141c1a38c7913a2 0x15c028858b1ab6 0x59c0bd80390232) (w 0x17448480750fc2 0x35c449280f700be 0x2c48988c70656 0x13ac00388df124e)) (q (w 0xe6009802f003a 0x47a028c0571c01 0x329c0bb4055869e 0x35c54c8515052a) (w 0x133c11a40578016 0x13ac02a805680bb 0x265a02ac01306de 0x232401d8085024a))) (q (q (w 0x17402a806900de 0x35c35180511c86 0x1d43f087c901ee 0x7427580070016) (w 0xe44138013005e 0x30b4138895a80af 0x5243f08067087a 0xbc00e815f04aa)) (q (w 0x249406b84cf0636 0x209c0098057065a 0x278202fc00b0072 0x49402e805104be) (w 0x3dc0af8ae30286 0x11c3f080d7099e 0xcb4492805f1212 0xe441380570636)))))) (q (q (q (q (w 0x4c275800b003a 0x114200ec00711be 0x6b42118035073e 0xd6146827b00d6) (w 0x29b414785e1040d 0xacc2fc80cf0c9e 0x7440eb82df056a 0xe607b82f505c6)) (q (w 0x2c0c03c80db0e01 0x33c02d81ad0072 0xe607b82f501ce 0x183c123826906d9) (w 0x12cc6698a3d0ade 0x24c48f8653124a 0x190400589130072 0xe6009832b003a))) (q (q (w 0x15e259878f1301 0xd403481a50075 0xe401f882680b7 0xba01fc013005e) (w 0x2494196891f0126 0x15201fc013007e 0x1f8400a805100e2 0x2c0af86a300ea)) (q (w 0xfc3298925065a 0xbc00e8039104e 0x1aec00540138026 0x38ac492400b8026) (w 0x242c1f089288027 0x5600188e11242 0x209440f83e11055 0x1f941f087d6803b)))) (q (q (w 0xbe3ea87df0fb6 0x237447181271031 0xfe20d88e68073 0x241a028c76b0ff9) (w 0x14408280031062 0x243403d892280a3 0x7c49140559012 0xce42598d71121a)) (w 0xc0038039003a 0x5d8016 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9335137995816192106548),(1,2040039),(2,19949194611137382822494212),(3,1761333),(4,15504023604),(5,2031669),(6,14631420108),(7,15369773261),(8,33618529911249951626432171977823152672423033511956),(9,136354542354496),(10,76776087826070365180756065),(11,4169450593402942357552),(12,9798992004),(14,76775645018598015891071004),(15,37783101291041914176069692),(16,46691668915616118532025549192419516436),(17,515044718533180521813973803150),(18,8486502191231237480489),(19,37783101119874337782046742),(21,18777576760564212836885404366586322969),(22,21103644623548494313357602416897474581),(23,76775645018635407138619408),(24,626470203692711528907632943144),(25,17614238560737193540154003866645635094),(26,4868332954305946075159262550597672),(28,628946083402059151214782365749),(29,12483674284),(30,15385435828521437896805),(31,8486511150049497186391),(32,1253428),(33,1000311167864884772604549259304),(34,103915527053364),(35,56631359102993),(36,8892312514568165326888),(37,106115557081140),(38,560806112347872026631124188117534387847209),(40,41377089716608744883362916172969713693),(41,657605269384101928),(42,5152326320065224275761023857106973),(43,4612122915424696803357),(44,79723788017704),(45,39881383593860751601179475035531812904),(46,9372026939125317509173),(48,684622468900487209),(49,83572548509737),(50,508960088569380881),(54,1135043460573167743),(57,1116993871718416424),(61,34155954870289454520836121),(64,84121565429800),(65,465557455375871997211187723817059923337241),(67,14056914436756376961046),(68,21103969164386584973547737618183471148),(72,17047003262),(75,1657386792527913039),(77,172881056634404904272801227475779668123673),(78,136355616923774),(79,72846267120461840601235601),(85,382498152081285418310598388354923545042969),(89,572025876515373109),(90,2398346968101550194705),(100,680069934763769881),(101,16710893592),(103,101166613708840),(104,1761433),(105,10000425012),(108,15089999660526313381934),(110,10268876852),(111,66497856856305024539598900),(113,10537312308),(114,10000310324),(115,101165137166376),(120,292768063391318033),(124,10268893316),(125,1416267479901497170171933912579450063628345369),(127,16980517057),(130,3800421128089433776153),(132,118206560108584),(134,84672462872628),(135,8191129075834416185476),(136,124826276911213416347549740),(141,172884213733461341704850207273174021087257),(144,21103644531931259114162261711701196804),(148,76169411036720840517574803),(151,37782916814576383022219300),(154,9150233641033384075324),(155,10134519894),(156,1031425479670136872),(158,5030634336814301868565521526661265),(159,125909048418501),(162,16644759648),(163,101166748106902),(165,53327991832593),(166,1416266117775047627491371575350939588489347097),(167,139100905914420),(168,436899747228860438),(172,8117436673481679872040),(174,14610384314609596538926),(177,170158797699037397472563363081993637273622),(181,508962288599146537),(183,139104932773974),(184,4612235510913610194973),(186,291302810114312656897638604193703123034137),(188,563003283292266521),(193,14161658060),(194,122113314269300151913193513),(195,8117414155483543027825),(196,548888),(197,170159794802509066273355321915768444190726),(198,11806479219254303727645),(199,63473212966840620112853604467378290704),(200,1416267479901497152836843209967735902728060953),(203,562985690569449477),(204,136905372803112),(209,4612235513113841410093),(211,51177306242105847302383458256748224518),(213,14362550358),(214,95118829854760),(215,2150190460838805019495259122638869),(216,90718635196456),(217,125905154768936),(218,125905155432488),(219,125905692565556),(221,125905155432500),(222,1042376646607885932362908114969),(223,828760199649271860),(224,1026915284114505769),(225,8449590688689067106452),(226,628949710769570595687635623989),(228,115465624975089177826025513),(231,15090697708023262388249),(232,11745419304),(234,11208286248),(235,15503515688),(236,123314603042283878139658306),(240,1035923583015108649),(242,4686036006804967432233),(245,508966134272524305),(246,312070063415036156758766521521016099990243060146937897),(247,136353804386401),(249,66800272769640569601327237),(250,12617719860),(251,11806479192864413949969),(253,81922609938484),(259,8560118009300698333224),(260,12953116724),(261,63140865378312755687914631901024313397),(262,23623114831),(264,1139547609955811424),(265,131951059804241),(266,572025879736934497),(267,109411407282228),(268,9335174020757134770263),(269,188023401308247),(281,572024229798355023),(284,6789181032580426907688),(286,119996218165282676349804562),(288,15033171992),(293,1139547609955565655),(294,14021110831815758454861),(296,4095654601112622153772),(299,1121502421765488692),(305,115464222261430136812830767),(306,508963388110790697),(309,132503634845736),(318,106115556081704),(320,1035949974515613737),(328,16710983776),(331,106114751537192),(333,132503030603816),(335,2576175538225075449395465035399212),(343,1466420),(344,12013690932),(356,210015244754991),(357,136354543149262),(358,846777896962129972),(360,828760198978109492),(361,846774597487591476),(362,846777896022474804),(371,12953526324),(372,12415565864),(373,12416393268),(374,16711622708),(377,114859316620756203868667949),(378,12416393256),(379,16711622696),(380,136901613223976),(381,136902151184436),(384,136902151184424),(393,91819019894824),(395,8449410521610939695156),(399,15680241424942859034665),(415,123708950888593),(418,1044961019980455988),(421,4612194981816639873053),(422,12953296948),(426,1711436584052023349),(427,9335083923479846879284),(428,139100905775156),(432,37783433282878050243330084),(438,4649056922773817245740),(441,973058653721318497156032217154),(448,1126036806107693096),(451,22951944259),(455,1080944184649654312),(456,136904633532440),(461,1459221259950268420),(464,136903559741526),(473,1860048775423909967),(477,999917328870793351),(479,139103053660364),(480,126458200178887),(482,126457663250566),(483,851242458490085417),(490,63475837256996001871011892),(492,15053020595190753755202),(494,16710942744),(496,572019281996030039),(499,386283236050378982394293657624),(500,101166815035432),(501,846777896961876020),(506,4868290865251304777473834867531816),(510,136897654210624),(519,13209409044479287631951),(523,118211392807057),(525,69826572509271),(526,126457864577158),(534,572013784035090494),(536,1945624864925425743),(544,136904835899432),(545,54500619719529465645080196767239651344),(553,14942159953224739758086),(559,13356122247),(562,118208037281844),(565,170158797820741757707687475590031625887764),(566,16711335988),(577,563017030879158301),(591,2398261396959851085841),(593,2398355975300804952081),(594,4612122918174616764476),(612,122113314269300151913152556),(617,1135030266232430748),(618,136354543165644),(621,53332488618054),(628,945824578020894679779133374525),(637,140202162569366),(644,15436906723),(646,292768064666279956),(647,4685936913316963663932),(648,68725987041340),(650,5111711971772292256281481385705525),(654,136901815214132),(656,1711473419906539573),(661,34155954870277359087591444),(662,1612349146651181143),(668,12349259828),(677,47830702170131),(679,136900204724276),(681,2535581006945598197923093112234013),(682,1000352270494192435406595129361),(692,33853944789819433645621292),(694,572025879535607895),(696,292766964349345812),(699,12953239604),(707,14362001432),(711,828760199582089268),(715,136902150701152),(718,626473226597592412882832957588),(719,4169256927622238248980),(720,26296719413551618670665748),(729,139101174136884),(732,68916889231285581740482612),(734,869298093987987508),(740,202326246514785),(751,172884213733456389944582290711489901068329),(758,16711213108),(763,1761304),(769,9187347846801478688820),(771,136900204798004),(780,1135012671898640540),(782,77078282130749906077515828),(797,43985162936340),(798,1139526167600537748),(802,1445782485925748761),(805,8412152194057900466201),(806,13023964319322235707412),(819,990907379896852532),(839,1787965337157812228),(841,1823994134176776196),(845,563003285842878534),(849,1286291),(855,34155733387751285439406105),(857,63473212927219888730776961222961381420),(864,16779067539),(866,3514649),(867,3547417),(872,139100570230836),(874,3252519),(875,136354811027508),(882,3547433),(884,262472305979671133941301526556),(885,1783483730447679532),(890,14794766178158820032578),(892,1711436586065436741),(893,153943976345625),(907,3547457),(910,435582533303392589543607963695422059651101),(916,3481929),(919,14942340130748496445506),(923,103366442246196),(927,1031445275040849972),(929,1031425481684066356),(931,3514711),(935,108099036648620036),(944,986391683225854100),(947,963850593599782998),(949,72541157559089942221217816),(952,1139528916379344948),(954,11007107124),(955,14020088513050473963580),(958,3481959),(959,197369250111570),(969,1080982121021997108),(971,3481969),(974,479135186863242091029519513687367696400390),(975,1333125416642519081),(978,1441255792191217705),(982,7708202052238864384415947920293948),(991,7564011834922329342097),(998,911232072313303401007386591279),(999,21542600774),(1006,1860043276791988246),(1014,1117019159948828759),(1018,136354073264332),(1024,83018966941721),(1029,16107970672),(1031,63478344428853673276751626299618377793),(1034,270245117116489733),(1040,1121528812728401984),(1041,4685981958111477899305),(1047,136905304866868),(1054,1062975412785160229),(1067,1148557008368713906),(1069,188022327025683),(1073,118211594543302),(1076,572024227247931452),(1082,508963389251969046),(1090,3910998008641085620268),(1091,16912449560),(1095,62129319977047),(1124,136349240836228),(1126,76170812710020874381303895),(1133,11363649245956354228265),(1160,235852828254300),(1173,188023401275474),(1177,2892057),(1180,210015244755006),(1182,3416421),(1184,391851652166107156),(1185,47833453633558),(1186,3383639),(1187,2810185),(1188,56630687858710),(1189,3416445),(1195,62128917102660),(1199,3383679),(1202,138555176222744),(1206,136897519943744),(1207,13208377720165559361615),(1208,136350247157824),(1209,3121473),(1210,136897654390848),(1212,309519165997544756919495245870),(1219,107599010140683813456879657),(1222,12349259923),(1225,1860056472005304382),(1231,1139547605123973144),(1233,3023207),(1234,262470492037476332793191841836),(1243,1441214007528095785),(1245,3383655),(1246,153937466564615),(1249,1724939137335443543),(1253,14020088513050473570349),(1258,136901613223960),(1262,2629929),(1269,6510272591),(1272,3137879),(1275,6510215236),(1276,43985028718614),(1277,6510215238),(1284,3449129),(1294,563017030140919868),(1299,16644841496),(1301,572024229395660862),(1304,3121495),(1307,1711437685778513980),(1309,4612172460519632535612),(1311,1441187618913329169),(1313,193521630584924),(1317,138555176222816),(1318,3514697),(1320,136902151127190),(1322,139654687866976),(1324,193521630584849),(1327,53332488167444),(1331,153941761531924),(1335,6789203482401191436310),(1338,180327491051590),(1340,3547445),(1349,1002769214664167623753611198530),(1350,4612235513111626752041),(1352,62128917282886),(1354,1121521659997552740),(1355,136897654390896),(1356,986376289861664908),(1357,17114554525),(1367,572025876515250217),(1370,1445725305884565583),(1373,3481897),(1375,279808000370424893023302664236),(1377,563017030140600349),(1379,3449113),(1395,126035128835757662777286697),(1402,436896997980028950),(1403,828760194884083799),(1407,7748194942240954521428800699899948),(1408,227056064061478),(1420,127005942497455),(1421,14905446628856040898589),(1424,1080981565830127687),(1428,5838675975),(1429,180327490813969),(1430,1010196854899879905402200621122),(1449,14499438108649850052614),(1458,193520556793885),(1459,108313439338637),(1460,88514981232656),(1461,24763965520),(1462,136354408882380),(1470,14020097521898996146236),(1475,210015244132399),(1476,15101247574),(1478,136353871487108),(1480,37783101313557161721536541),(1484,572025878663102524),(1493,16644841558),(1494,14020088505352482988085),(1500,14429864102),(1501,25636626539),(1505,120960709066900),(1508,1441187617906696221),(1512,19949194611138482535448580),(1517,1333121018260430853),(1520,216195324518277140),(1522,13577366650332836921392),(1524,193522435891229),(1528,11945697303),(1531,14905446628855839596585),(1540,122060220809414),(1543,572024230268117084),(1550,508963389251969091),(1554,15089733919008555704326),(1557,14020088513050138124341),(1562,56631359103056),(1566,1612350795918622799),(1585,6936846554941240811728777253167108),(1586,1544791303614152742),(1591,563012082338471996),(1593,4612194980714980483113),(1594,16710893635),(1597,1013423727357198486),(1601,1031445275040972933),(1604,53327991848977),(1605,216195324518277142),(1617,138003474841748),(1622,103366367436633605014601732),(1628,1441220604597878837),(1638,1720444884832018511),(1639,279807093676109723846278717476),(1641,563017030140698653),(1644,1585335794821365789),(1650,704536),(1652,1080990362929848399),(1653,136905304703000),(1667,4169401036213244305413),(1672,1612349146651090995),(1674,1333121019401314345),(1678,15089828501747556081668),(1681,14905541226988472623148),(1688,10921796606004346257414),(1698,56630687506454),(1711,12349390983),(1712,13577312604387119996969),(1719,14905446628856040955950),(1721,1603338098971279396),(1728,123155436830816),(1735,16644235396),(1748,83020040822809),(1749,139104865755262),(1752,2150158273491163044391430960373764),(1765,122113314269304002955452469),(1777,136902083084312),(1780,136902083346496),(1785,62128916733972),(1789,72845455396146612939227281),(1793,15235219606),(1794,193520556679197),(1796,1441221704109383721),(1797,17047494782),(1800,139104865886304),(1806,136354475475031),(1820,131951663906868),(1825,5152328794134201734075790463737992),(1827,123314344747334449559617602),(1829,122414069709929195430363142),(1833,180326819881028),(1835,2150098845719558013830939430526982),(1836,15503605895)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2382028c00300a1 0x233449040398072 0xe4005800300ba 0x19a4451405d800e) (w 0xc1f0805100bf 0x146005800702de 0x200c08286691151 0x5bc0018051120e)) (q (w 0x5bc00e800b000e 0x1540058003000e 0x1c0b78003003a 0x92c0b740518016) (w 0x146028800b000e 0x54486834b1245 0x14401c801d00ba 0xe60058003000e))) (q (q (w 0x23cc4698003007d 0x2c003803911da 0xe4249800a8073 0xfe00586510073) (w 0x14621d864d19b1 0x201c19c84b3003d 0x25e455f87cc80ab 0x15f44dd8797187a)) (q (w 0x1d7c2f3860d0c1e 0x5c451d8c6f0eb2 0x10ec19c84b309e6 0x237445888d711c2) (w 0x1760058003000e 0x1ff448580c300a1 0x1ec02a40518006 0x5e4401405180a2)))) (q (q (q (w 0x17400580511242 0xfe0058493007e 0x2064001888f103d 0xfc412800b000e) (w 0x168432e889e807f 0xc47383ad0186 0x1c12088d31036 0xe601f800b0072)) (q (w 0x202201fc19b1029 0x123c00540518926 0x5bc47040398072 0xc02f890a80ab) (w 0x1541f0896c80bb 0x1c005805d12ea 0x17e334892080bb 0x176005805d1152))) (q (q (w 0x25146e5885b1c95 0x1d943ac87170d8e 0x19e21d8b2909e2 0x19c035c6511219) (w 0x19e0018903117a 0xc473890b0722 0x2c61a805480df 0x174037843b000e)) (q (w 0x92c005800700aa 0x1c6003800b00aa 0x38403480350a29 0x17443a806e80eb) (w 0x1c4525800700aa 0xe4c4ab40778016 0xb7c07085ff08e2 0xbdc03b80e901ce))))) (q (q (q (q (w 0x15402e806f075a 0x2c5258039000e 0x129c548407780e2 0x1c452583ad00ee) (w 0x1c005805500de 0xeb4357406f80ba 0x1c02a806700ef 0x19e02e806f0016)) (q (w 0xc03380771215 0x1bc003800b00aa 0x864525406780ba 0x2c003805500ce) (w 0x19c038896480cf 0xc406740678016 0x250c0748c350426 0xc48382f71642))) (q (q (w 0x23b44908039099e 0x2c033800700aa 0x230c098814c8063 0x2a5c0018907121e) (w 0x19c476805d0062 0xe4003800b00aa 0x123c005806719d6 0x197447140318016)) (q (w 0x2274018821500bb 0x1c005800311ae 0x357a033c00711a6 0x1c600c806f83aa) (w 0x12a41aa40778d46 0xb2449c888518c6 0x25144af89cb0df2 0x27dc3ad87591296)))) (q (q (q (w 0x10ec3058a5913d6 0x5641c781f280f3 0x1e4017407b852e 0x1a8c03b801b00f6) (w 0x240c47388a30602 0x2c0018007117a 0xc403386410072 0x1e60ac8076805f)) (q (w 0xbe033841b005d 0x19c017888f07f9 0x38401a40678016 0x19c2cb889e806b) (w 0x19fa017c00b005e 0xdbc01886230c82 0x1ee09b80e680cf 0xe3c18480e100b5))) (q (q (w 0xbdc351836d00f6 0x32e41bc824704de 0x1f543b2871702c2 0x10ec033806509e2) (w 0xcb401c800b11b2 0x16e003802f0062 0xd2033c1030031 0x33c0738161071e)) (q (w 0xcc07482f70d46 0xc45e89030fb6 0x31bc02d80390016 0xbc196851100ca) (w 0xe3c03a40358062 0xe40b086a300e2 0x2c17b80310c46 0x16c447803480eb)))))) (q (q (q (q (q (w 0x25bc4d18096806b 0x341fa807080b7 0x1f5c54d86a302c2 0x15ec00b826104ee) (w 0x380a03dc3ef0872 0x6d41d185231002 0x2eb203ec2f70882 0x16c3748c631462)) (q (w 0x6c03e88e50aea 0xe409886a300e2 0xeb417b88e9116a 0x1c469800311ce) (w 0x2c01a802f0062 0x174c68881a680b7 0xde461587771396 0x1c5c53c894b0efa))) (q (q (w 0x24ac3a487410e8a 0x2ca4196860d08b2 0x1c403d805a80e3 0x22d4196803905ee) (w 0xc473841b11e6 0x234c018802f0016 0x84a017c035000e 0xd62538af500f2)) (q (w 0xd468e801b00ed 0x1a6c305823307b2 0xd625788c3121e 0x303c192833704a1) (w 0x182c01a8a1d1456 0x241c487865d1246 0xd645483010006 0x129c03a821313f5)))) (q (q (q (w 0xd41b7832d094a 0x241c01880391642 0x1c46e800b0006 0xe6a017c02f11da) (w 0x1c840ae898718de 0x1d6c612868f127a 0x13c406280bd0762 0x22c46f989f713f6)) (q (w 0x235c21d826511b2 0xc4003800b0006 0x7b415c8c6e806b 0x1b4c37287971a62) (w 0x2d4c3b2875b0ebe 0x2ca44fd84f113ee 0xc48188bd1be6 0x16e00580310876))) (q (q (w 0x307452184af0105 0xecc3cd875f0b92 0x29343948a79128a 0xeb453a872d0e46) (w 0xbc01a803100b6 0x29e44a28082806b 0x1cb439185a70af6 0xeb41e7802b1ac2)) (q (w 0x31cc13981bd0f2a 0x394c41e852c8057 0x1b94394877d03e2 0x15cc2e887490e8a) (w 0x183422c8c2b1256 0x17a43bf405b84e6 0x16c374862b0f5a 0x1ec401584350872))))) (q (q (q (q (w 0x9cc63981bd11ca 0x106c2cb889f065a 0x23a445a8131075a 0xd4469800311ce) (w 0x2c0188039000e 0x10dc26d402b805e 0x73c7234035895e 0x33a402dcc350d36)) (q (w 0x230c305856d0156 0x1c60018907121e 0x1c6038865d1245 0x27ac4a184af1b61) (w 0xcb4288803f094a 0xc459080711152 0xc483890f1186 0x23b400388dd0016))) (q (q (w 0x1fc2015c02f0056 0x1ff41f088090cba 0xdbc03a402f8006 0x1f1c3fe801f094e) (w 0xc017832d00ca 0xc400382410b0e 0x196015800b0926 0x32b2038c3ad14e9)) (q (w 0x1e6c00881cb1a0e 0x29e44a289bb1602 0x1c43968723149a 0x9cc1968189003e) (w 0x124c3fe802f0ffe 0xe4098800b0006 0xac12080310b0e 0xac6758065000e)))) (q (q (q (w 0x21c29040118016 0x6f4388401f8aca 0x2c24780108057 0x4400388208023) (w 0x5e440c402f8016 0xc6003800b00aa 0x14340108a670085 0xcb425784a90e5e)) (q (w 0xcb450e860b0466 0x1f3c2aa40218c16 0x2a640244039887a 0x584024c05900d2) (w 0xdc3b380390faa 0x6bc39783d9184a 0xcb400884af0952 0x182c11980310d46))) (q (q (w 0xbc17b80210172 0x2c00188d700aa 0x287400388b111b2 0x154017860b065a) (w 0x2c1d0800b000e 0x19644714021800e 0x1c00880210063 0x173c07d40218016)) (q (w 0x235c46c88b10022 0x2c02a80210006 0x235c0ba802f000e 0x2c02a80210006) (w 0x44018802f000e 0x42010c0070016 0xe82017c00b0cb2 0x86003800b0042))))))) (q (q (q (q (q (q (w 0x4433286731159 0x8e40a340318016 0xde14d82071c86 0xde01b805900a5) (w 0xdc08180490031 0x204c35187d116d2 0x38403380368073 0x1a8c3e8803916d2)) (q (w 0x11c45140399026 0x1c17b80390006 0x2b0c00580110332 0x227c01088af0c16) (w 0x4400586590ce6 0xc6005848f0062 0xe661289eb07b1 0x11e1d6869b0235))) (q (q (w 0x1f8c0b086a3006d 0x20a44a0814b01d2 0x232c48b802c806f 0x2e1c4f8821a805b) (w 0x1d646b783770f3a 0x264c216850f0e1a 0x31434980e90086 0xdc0168b29017a)) (q (w 0x245c46583ad020a 0xc0038a4b1216 0x199432c80310332 0xbdc01080110ce2) (w 0x6c1c0402d8016 0x10c16f86930bf2 0x12bc01980e901d6 0x2e6405985111652)))) (q (q (q (w 0xc45e890311ce 0x2bfa01bc32d05ee 0x8844a2895f070e 0x74415e803b0dee) (w 0xb7c17182a70566 0x63a024c94101d2 0x1f0c1bc8c2b044e 0x1d1c00f87171296)) (q (w 0x11ec64487490e82 0xeb4305832d06de 0x81a00fc0b306ce 0x9ac01d81ad0052) (w 0xacc0e8838108e2 0xb7c17185f90bfe 0x12405c801f01d2 0x2e6434d84a7095e))) (q (q (w 0xcb417b81990b9e 0xb401b83ad0c16 0x2c01880110ce2 0xd9c0c5401f8042) (w 0xa6196850f06d2 0x31434980430a1d 0x3a407580ed0052 0x7c45a88e91a8a)) (q (w 0x4433885cf006e 0xcb400582f70042 0x6200fc02d0062 0x58c0a8401b8036) (w 0x1a6c196891b119e 0x23cc2e78a97075a 0x7c48680310ce2 0x2c00886590006))))) (q (q (q (q (w 0x233c23540298042 0xeb425284af1236 0x12942578039065a 0xeb434d802901da) (w 0x23cc486891b065a 0x19c400f8a97119e 0x2c00180310cb2 0x7e01080110b9e)) (q (w 0x42014c48f11cd 0x228c016c00b0ce6 0x297a018c00b0006 0xde061832b0136) (w 0xe600586650021 0xf643498ab50309 0xfc0198d1d01d6 0x71419684af0952))) (q (q (w 0x7c59480391216 0xc48188bd0c82 0xa401880210016 0x3192014c00b0006) (w 0x17c41728475038e 0x16a018c2a70bde 0x182c2b680ab0b5e 0xb444c88a5115a)) (q (w 0x841d6801f0072 0xb46f440338052 0x532019c00b0066 0x251c7294037806e) (w 0x2eea024c383070e 0x14e2b285671386 0x1240298047006d 0xfc090850c806f)))) (q (q (q (w 0x3ac061832b0ae2 0xeb459489430322 0xd9c2b44047806e 0x1be413189390f3e) (w 0x1b944a587c31856 0x1d243a087470e2e 0xcb41d6894908f6 0x11c52540598c16)) (q (w 0x442e7800b0072 0x7c0148033006e 0x31d400540478042 0x16c148804680b7) (w 0x2c00f8033006e 0x22ba014c0290042 0x2c008802d0cb2 0x1964486402d8052))) (q (q (w 0x2c00180110052 0x347401a83d88067 0xcb434d803f1286 0x246c4f580391252) (w 0xeb400f802d0052 0x12401780210066 0x295200fc0210066 0x7c00880290cb2)) (q (w 0x2c1ee801f8016 0x2c3398de28043 0x2592014c01f0022 0x440058665003e) (w 0x31c081801a805b 0x1ac402182c10556 0x1bd4397822905e6 0x24e4254820b134a)))))) (q (q (q (q (q (w 0x18a41268ccd04c6 0x252c3ac87c3146e 0x25143a3871714f2 0x442e787490e82) (w 0x2c17b832d0312 0x10a00dc60b003e 0x143c5cc82331516 0xeb410d847b01d2)) (q (w 0x12a440740338c16 0x1d643e18a37049a 0x25143a3801b1296 0x1f9c35180330e82) (w 0x1ffc404860b00ae 0xb4196849305ee 0x841d6800b0312 0x1c00f85870052))) (q (q (w 0x12a44af86b28037 0x236c1b085810dee 0xcb400f8189025e 0x1d02010c19d0c16) (w 0xaa423a829f15ce 0x140c0d180210be2 0x1c00f85870312 0x16bc2d8860b065a)) (q (w 0x442e780588043 0x161c1d6856d0042 0xd82016c007003e 0x3bc0cd86b506e6) (w 0x82a019c1890e9e 0x1eac3ac804d049a 0x116c01981cb1602 0x442e7821b08ea)))) (q (q (q (w 0x16c4305832d0312 0xeb42b680210b5e 0xb4003801f0b0e 0x1f0c1b389388043) (w 0x844a28747009a 0x182c19680110b9e 0x7c2c3856d0b62 0xb40748031000e)) (q (w 0x1ffc1d68039100e 0x6c00580030ffa 0x1c00f85870052 0x2c028800b0926) (w 0x136a003c02f003e 0x1c0654011887a 0xb72003c00b003e 0x834397400b83a2))) (q (q (w 0x263200dce0516ca 0x132c1df401f8202 0xa62578b2c8043 0x363b087bf0019) (w 0x6e00d8b1b0e39 0x124c016c0070dad 0x105c04f81c2805f 0xc600381070012)) (q (w 0x42409c874303f5 0xce00382af05d2 0x5fa000c0070001 0x11941298b670146) (w 0x107400c806103c2 0x3024140802508be 0x41c22e83a3027e 0xde00382af1772))))) (q (q (q (q (w 0xe62d980e50f25 0xda01fc4891249 0xbc0718771062e 0xcc01f800109d6) (w 0x28a021c007055e 0x1840f0817f0512 0xeec1408025083a 0x845b6807f10c6)) (q (w 0xdc5dc84710996 0xb4c1ab81bb171a 0x13ac019845d005e 0x10c157803f0002) (w 0x381400d4021800e 0x1d9421881c916ca 0x26ec4af8abb0e2a 0x1af436186c50d8e))) (q (q (w 0x8401b863c8037 0x6c08a80b906ae 0x24241578043104e 0xbc3298001124e) (w 0x231c489803f08ba 0x17dc45584eb0066 0x244844001800e 0x1c48f88ab1046)) (q (w 0x1b8c25389108043 0x64c28c81f108e2 0xf1c169402584e6 0x2e41578857004a) (w 0x1c22e89090a56 0x247c01089270012 0xcc455803f0002 0x12240a280070bee)))) (q (q (q (w 0x3fc00380388003 0x7ba000c03f0002 0x3844010c001005e 0x243f64025924a) (w 0x247c00088df000e 0x844778dab004a 0x3a429c4021924a 0x15417683ad1286)) (q (w 0x201c001890b0002 0x960038021005e 0x1daa019c3e10ff9 0x15400187fd0cca) (w 0x842478241005e 0xbc4cf8001004a 0x20ba017c0250042 0x11043328345000e))) (q (q (w 0x1c012802105f2 0x6c52888a88073 0x744a186fb01d2 0x14c15782ed0da2) (w 0x190420d83ad0092 0x1bea00dc0070006 0x10ec17684f11266 0x1c001801b120e)) (q (w 0x1d0c6c0846c8037 0x199400d82af05da 0x402a802f0072 0x1c0128021091e) (w 0x1cb436386fa8073 0x1c4918a7505da 0xe41d686650ca2 0x402a8025005e)))))))) (q (q (q (q (q (q (q (w 0xe424782110042 0xe40358021004a 0x60108003004a 0x8615880d305a1) (w 0x82012c10b1c39 0x42c0f74021800e 0x18c027402f88e6 0x76c04783c1001a)) (q (w 0x50c092803b18f6 0x40c0b284c701c6 0xb4402400d800e 0x1d0c03988c8805b) (w 0xabc0d982e90042 0x188c0364021800e 0x446f848706de 0x117c1ea80108073))) (q (q (w 0x13ec01b87e1074e 0x38c18b81070062 0x24010810b055e 0x23bc1b7802d08ba) (w 0x460038001090e 0x134c10780371785 0x117c1e2821703c2 0x188c0838bb909f6)) (q (w 0x42c15780090002 0x440038487005a 0x8448f8039124e 0x1a0a008c36f11be) (w 0x188c1b780110b9e 0x4646f84870002 0xb9c16f87431719 0xabc46f80111156)))) (q (q (q (w 0xbc0164011800e 0x37c464402f8022 0x1a8c26382af001a 0x1cfa006c00702ca) (w 0x131c63d810f0306 0xc6003800f02ca 0x199c35e84570fb9 0x3a46c781130746)) (q (w 0x135400680450062 0x38c18b84c7001e 0x42c0048909055e 0xb400884730042) (w 0x36003802f11de 0x7da018c12d0fe9 0xc2015c2710056 0x13540b68157067e))) (q (q (w 0x320c03040318076 0x23405482cb0306 0xb4c011823b010a 0x37ec01881b7052a) (w 0xb408582af001e 0x3e003816d089e 0x103c22183971ca5 0x26ec39486930436)) (q (w 0x1b0c1b38bf7128a 0x14342b8863b0d7a 0x3b400780b9022a 0x1f844a180e901d6) (w 0x3441383330056 0x231c48980010a16 0x441d6802d0042 0xbc47780091212))))) (q (q (q (q (w 0x23bc04e80070b9e 0x34413400f805e 0x9cc0de8711031a 0x4285800f123e) (w 0x244848021118e 0x6003802d0022 0xb9c3a18d8f0aed 0x1c15780011156)) (q (w 0x28744af84e88003 0x1a6c01a8be90eb2 0x12cc1d6860b0466 0x21a40cb8d228013) (w 0x1cbc1ec8d1d01b2 0x1a6c01a89430b62 0x182c1d6856d0466 0x1c09b8538801b))) (q (q (w 0x462f68018801f 0x8629c81930191 0xabc16f80fd0021 0x1d0c008c00705da) (w 0x1c00082ed055e 0xbb401086068003 0x1c1664021800e 0xae00382d08047)) (q (w 0xb9a016c00705f5 0x1c169402f800e 0xd600382d48063 0x34a01bc00701c5) (w 0x1c0724039800e 0x10e00382ae807f 0x11b2023c00706b1 0x1c29c4049800e)))) (q (q (q (w 0x13e00389d4809b 0x153a022c0070089 0x1c28e4051800e 0x12e003804a80a7) (w 0x10202ac0070aed 0x1c2c74041800e 0x16e003814e80b3 0x16e2030c0070c39)) (q (w 0x1c2de4063800e 0x16003800480cb 0x192a033c00717a1 0x1c0df4069800e) (w 0x1b600385ec80d7 0x180a038c00707d5 0x1c0864073800e 0x1de003860680eb))) (q (q (w 0x1bea03cc0071c71 0x1c12b407b800e 0x1fe003873680fb 0x1dd2041c0070411) (w 0x1c1a64085800e 0x22e00380dc810f 0xbb2046c00705d5 0x1c0d8408f800e)) (q (w 0x25600382e88127 0x42204bc00703e9 0x1c13e4099800e 0x20600380808137) (w 0x2492003c00701bd 0x18640f0409d9496 0x11c2678062813f 0x1c400c40638002)))))) (q (q (q (q (q (w 0xfc00c40a180fe 0x24c01540398072 0x16c050402b807e 0x10c17181d103aa) (w 0x7c00c40a3812a 0x10c04a80990056 0x23bc0348804803f 0x237c000801f01a2)) (q (w 0xfc0498034803f 0x7a01ac07f0032 0xac007403f8912 0x3e00f82f70086) (w 0x1fda00fc22d0381 0x234c00781ab00d2 0x23f2007c001007e 0xbd41f4403f8002))) (q (q (w 0xb8c03a831280ff 0x3e403f803b0622 0x22c040809700b2 0xee402804305ea) (w 0xd2037c09500dd 0x2540e881d500b6 0xac6c780a280ff 0x22e04a80818086)) (q (w 0x24e0858e1d001d 0x10c57b403b8076 0xc47f890b0133 0x3c332800105ee) (w 0x10c03f82dc8147 0xbdc051892100ff 0x2c03540a38076 0x29e17b80a58086)))) (q (q (q (w 0x23d440e83ad00ad 0x2bdc40f40578002 0x29c021805719a6 0x15e30582f70006) (w 0x15c45080991145 0x417b8003001e 0x26201dc0a30076 0x15e00088fd011a)) (q (w 0x16c02b8b191211 0x2014021808d012e 0x15e049800f110e 0x222046c0411009) (w 0x27ac19080d90052 0x2a34557800d0bbe 0x182c463891311fa 0x2344558001001e))) (q (q (w 0x262006c0570076 0x124c3fd87fd009e 0x40068003001e 0x64c0748a6e8053) (w 0x23c0218051009a 0x15e0368038809f 0x3401d8029009e 0x3c0208e1c801b)) (q (w 0xa4339805e8053 0x2440e403b801a 0x445c88f5010e 0x10c0168af68013) (w 0xcec1938110805b 0x12cc5f48b990eb2 0x21c0168903103e 0xec001800906de))))) (q (q (q (q (w 0x26007800d0052 0x190400485cf0d01 0xc1f088f4801b 0x124c019402d8002) (w 0xbdc03f40338006 0x173c3208473002a 0x6c0078009001a 0x11cc3208033002a)) (q (w 0x3400485cf001e 0x34311867e801b 0x3600485cf0c82 0x173c23986410029) (w 0x2400780290cd2 0x21c00e4015801a 0x190401685750906 0xa4001860b0b9e))) (q (q (w 0x34004800f002a 0x11ec07480488013 0x239c00783ad128a 0x1ea006c0090006) (w 0x23bc047800d0d7a 0x121c004c0090482 0x24247803e801b 0x562488008801f)) (q (w 0x2200dc48f0011 0x345c4401d8cee 0x54402400d8012 0x13ac040809c805b) (w 0x4a403a40338012 0xd401c801900b2 0x2946c7806f0056 0xdbc31180430056)))) (q (q (q (w 0x22aa019c0950066 0x70200ec033003a 0x5240038031046e 0x21a2003c001006e) (w 0x128a019c3330c16 0xd602180f117e2 0x1a3c229819f093d 0xee1b386eb1a46)) (q (w 0x12668a89dd1791 0x19a027c66b0011 0x2b1c5ed8113137a 0x28fc05a87111412) (w 0x113c09e405984e2 0xc6c02280590fc2 0x209c0b284c7000e 0x19dc4558043118e))) (q (q (w 0x2aec6b98d3080b3 0x1b0c0cf8399127a 0x2ca411e868f0d7e 0xd9c37586d50a96) (w 0x2a3402c803306d2 0x3c02789250c16 0x231c489801d001a 0x2433b88ab005a)) (q (w 0x123c48f8009091e 0x27c050400f8012 0x10c001806d05ba 0x7c032401d811e) (w 0xbc02180710046 0x22c04e401f8002 0x3a011c00909d6 0x3962016c00d0836))))))) (q (q (q (q (q (q (w 0x395c08a40338086 0x1c5c36389b71c12 0x18c39680ed104e 0xe4c2338b2b13f2) (w 0x201400988c71226 0x24275809d002a 0x3c21f8023001a 0x4023859c809f)) (q (w 0x64c2b981ea808f 0x10c00780310c7e 0xea02cc009098a 0x90c01a80bb075e) (w 0xc6c02d859f026a 0x328c023882700b2 0xe44638913009e 0x173c01689090066))) (q (q (w 0x1f8421f816b0026 0x5440288fd001e 0x34275809d098a 0x13fc00080090046) (w 0x19144db40358012 0x3c18d805b0077 0x1c4c26440478086 0x2f840768abb08a6)) (q (w 0x64c0248c8b03e2 0x11c0c38031104e 0x24240198039006a 0x20140118273005a) (w 0x27400984c5002a 0x34007800909d6 0x23f446389130086 0x363c026400d8002)))) (q (q (q (w 0x4e04a80430056 0x4c47e81e50019 0x2df2011c001001e 0x23f4199818d12e6) (w 0x4009800f001a 0x2c64025801e801b 0x13ac4558971005e 0x242400980430012)) (q (w 0xec022401f8046 0x131c0b280070636 0x242400f800d104e 0x3c00a88050046) (w 0x6c00480130086 0x6403086c08013 0x254021800a801b 0x3601c800c8017))) (q (q (w 0x1ac00681d505b9 0x2c04a80430056 0x14a42848927001b 0x3e000800906de) (w 0x25448481d705b9 0x142007c00f0086 0x3c048801580ae 0x14241b7800d0012)) (q (w 0x3e000800f0006 0x22bc00185090019 0x4004800f0026 0x1f40578018801b) (w 0x154041809b00e6 0x4c00680430016 0x2c00080688017 0x2400a8926801b))))) (q (q (q (q (w 0x2012007c0090122 0x4e00780410cb2 0x4005802500d1 0x196447740158cb2) (w 0x4e0078013002a 0xb7a00ac0791005 0xc04789071b52 0x540218069123e)) (q (w 0x4005801311da 0x24404288088027 0x382c00940158012 0x202c009865f0012) (w 0x1e9401840138026 0x322c36281930e2a 0x6600582730226 0x221c00a86510119))) (q (q (w 0x403488ee802b 0x231c002401b8016 0x290c0758d070266 0x26dc4de8113022a) (w 0xc7c38986c30ebe 0x23bc005801304e6 0x1ea002c01b007e 0x6e005831f0d86)) (q (w 0x6c479865111e1 0x54002808f152a 0x1600080090026 0x9cc47e8b6b17c9) (w 0x4c477843b000a 0xf9a00ac0010016 0x10ec667819300ee 0x1fec3fc87fd0aea)))) (q (q (q (w 0x1400a80030926 0x6e000800b0026 0x6c00a80210039 0x9cc1b780050c46) (w 0x289c002c00b0026 0x6e5d58004802b 0x2449386551249 0x1c12c8044803b)) (q (w 0x13640b282e502b6 0xdc263801901d2 0x2400589270086 0xfcc68e81d8800f) (w 0x167c0608017095a 0x209c1998b91004e 0x23f44638575000e 0x5400d801d1226))) (q (q (w 0x2c002801304e6 0x123c00240078002 0x198c4934005800e 0x2400280291156) (w 0x140068de8800f 0x172006cce5000e 0x2400680070912 0x1c9401e8076801b)) (q (w 0x4453a881300a6 0x194445683ad0aa6 0x22bc0068013113e 0x228c45288a11132) (w 0x2c00280070006 0x1a000c0090002 0x1c32e8001091e 0x1e)))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h4 h16 h28 h36 h44 h47 h52 h58 h59 h64 h79 h91 h95 h106 h108 h122 h123 h128 h188
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3935,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1038,(R u101 Z1935 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z300,Z4036,Z300,Z300⟩,Z1214,(R u108 Z2205 108),(R u128 Z3315 128)⟩,⟨⟨(R u91 Z554 91),Z4147,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1438,Z2488,Z3570⟩,⟨Z830,Z1659,Z2770,Z3792⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3955,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1076,(R u101 Z1987 101),Z3155⟩,⟨⟨Z401,Z4071,Z401,Z401⟩,Z1231,(R u101 Z2317 101),Z3339⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4163,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1504,(R Z2589 u122 122),Z3641⟩,⟨Z900,Z1757,Z2804,Z3839⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3998,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1128,Z2031,Z3211⟩,⟨⟨Z470,Z4093,Z470,Z470⟩,(R (R Z1314 u28 28) u58 58),Z2365,Z3434⟩,⟨Z719,Z1529,(R Z2642 u123 123),Z3718⟩,⟨Z932,(R Z1812 u100 100),Z2849,Z3884⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4016,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1182,(R u121 (R u106 Z2100 106) 121),(R u128 Z3299 128)⟩,⟨⟨(R u106 Z503 106),Z4131,(R u106 Z503 106),(R u106 Z503 106)⟩,(R (R u91 Z1391 91) u123 123),Z2425,Z3512⟩,⟨(R u79 Z805 79),Z1549,(R Z2699 u100 100),Z3762⟩,⟨Z985,(R u101 Z1892 101),(R u128 Z2890 128),(R Z3915 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3939,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1044 21),(R u101 Z1941 101),Z3105⟩,⟨⟨Z333,Z4042,Z333,Z333⟩,Z1218,(R u108 (R u106 Z2252 106) 108),Z3319⟩,⟨⟨(R u91 Z558 91),(R Z4151 u60 60),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1447,Z2537,Z3611⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1678 1) 37),Z2777,Z3820⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3959,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1083 21),(R u101 Z1997 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z405,Z4075,Z405,Z405⟩,(R u57 Z1242 57),Z2332,Z3394⟩,⟨⟨(R u79 Z656 79),Z4167,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1511,Z2594,Z3656⟩,⟨Z908,(R u36 Z1770 36),Z2813,Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4002,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1133 21),Z2051,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R Z484 u42 42),(R Z4098 u60 60),(R Z484 u42 42),(R Z484 u42 42)⟩,Z1326,Z2371,Z3443⟩,⟨Z723,Z1536,Z2674,Z3724⟩,⟨Z943,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2855,Z3896⟩⟩,⟨⟨⟨Z284,Z4021,Z284,Z284⟩,Z1193,(R u108 (R u106 Z2147 106) 108),(R u128 Z3303 128)⟩,⟨⟨Z512,Z4135,Z512,Z512⟩,(R u91 Z1422 91),Z2429,Z3519⟩,⟨(R u79 Z809 79),Z1562,(R u37 (R u21 Z2720 21) 37),Z3773⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1898 101),(R u57 Z2924 57),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3944,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1061 85),(R u37 Z1961 37),(R u57 Z3117 57)⟩,⟨⟨(R u79 Z344 79),Z4046,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1222,(R u108 (R u106 Z2262 106) 108),Z3323⟩,⟨⟨(R (R (R Z589 u4 4) u28 28) u44 44),Z4155,(R (R (R Z589 u4 4) u28 28) u44 44),(R (R (R Z589 u4 4) u28 28) u44 44)⟩,(R u85 Z1481 85),(R (R Z2562 u52 52) u58 58),Z3616⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1704 65) 101),Z2793,Z3826⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3983,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1105 85),Z2011,(R u128 Z3187 128)⟩,⟨⟨(R u65 Z437 65),Z4083,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1271 121),Z2344,Z3417⟩,⟨Z671,Z1515,(R (R Z2618 u52 52) u59 59),Z3663⟩,⟨Z923,(R u36 Z1775 36),Z2824,Z3876⟩⟩,⟨⟨⟨Z172,Z4008,Z172,Z172⟩,(R u21 Z1144 21),(R Z2058 u100 100),(R u128 Z3291 128)⟩,⟨⟨(R u106 Z492 106),Z4102,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1338 u122 122),Z2375,Z3495⟩,⟨(R u79 Z755 79),Z1540,Z2680,Z3746⟩,⟨(R u91 Z967 91),(R (R (R u36 (R Z1844 u4 4) 36) u44 44) u52 52),Z2862,Z3903⟩⟩,⟨⟨⟨Z288,Z4027,Z288,Z288⟩,Z1199,(R (R u106 Z2168 106) u122 122),(R u128 Z3307 128)⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z4139,(R (R Z538 u15 15) u27 27),(R (R Z538 u15 15) u27 27)⟩,(R u91 Z1426 91),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3525⟩,⟨Z814,Z1608,(R u101 (R u85 Z2746 85) 101),Z3780⟩,⟨(R (R (R Z1015 u4 4) u28 28) u52 52),(R u37 Z1906 37),(R u57 Z2928 57),Z3925⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3951,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1066 85),(R u37 Z1974 37),(R u121 Z3138 121)⟩,⟨⟨(R (R Z374 u4 4) u16 16),Z4065,(R (R Z374 u4 4) u16 16),(R (R Z374 u4 4) u16 16)⟩,Z1226,(R u37 Z2281 37),Z3328⟩,⟨⟨(R u108 Z607 108),Z4159,(R u108 Z607 108),(R u108 Z607 108)⟩,(R Z1496 u95 95),Z2577,Z3620⟩,⟨Z896,(R u36 Z1728 36),Z2798,Z3830⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3990,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1109 85),(R u36 Z2023 36),(R u128 Z3198 128)⟩,⟨⟨Z459,Z4087,Z459,Z459⟩,Z1305,(R Z2354 u42 42),Z3427⟩,⟨(R Z697 u16 16),Z1519,Z2630,Z3670⟩,⟨Z928,Z1808,Z2832,Z3880⟩⟩,⟨⟨⟨Z179,(R Z4012 u60 60),Z179,Z179⟩,(R u85 Z1167 85),(R u57 Z2076 57),(R u128 Z3295 128)⟩,⟨⟨Z499,Z4127,Z499,Z499⟩,(R u91 Z1375 91),(R u79 Z2418 79),Z3506⟩,⟨(R (R u79 Z774 79) u95 95),Z1545,Z2688,Z3758⟩,⟨Z972,(R u37 (R Z1888 u5 5) 37),(R Z2882 u52 52),Z3910⟩⟩,⟨⟨⟨Z292,(R Z4031 u60 60),Z292,Z292⟩,Z1203,(R (R Z2194 u44 44) u59 59),(R u128 Z3311 128)⟩,⟨⟨(R u91 Z546 91),Z4143,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1430 91),(R u128 Z2475 128),Z3564⟩,⟨Z819,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2766,Z3786⟩,⟨Z1024,(R u37 Z1911 37),(R u121 Z2941 121),Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3936,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1039,(R u101 Z1937 101),(R u128 (R u108 Z3095 108) 128)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4037,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1215,Z2214,(R u128 Z3316 128)⟩,⟨⟨(R u91 (R u79 Z555 79) 91),Z4148,(R u91 (R u79 Z555 79) 91),(R u91 (R u79 Z555 79) 91)⟩,Z1439,(R u57 Z2490 57),Z3602⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1666 1) 37),Z2771,Z3810⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3956,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1077 21),(R u101 Z1988 101),Z3158⟩,⟨⟨Z402,Z4072,Z402,Z402⟩,Z1233,(R u101 Z2322 101),Z3341⟩,⟨⟨(R u79 Z645 79),Z4164,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1506,(R Z2591 u122 122),Z3652⟩,⟨Z901,(R u106 Z1758 106),Z2806,Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3999,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1129,Z2035,(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨Z471,Z4095,Z471,Z471⟩,Z1319,(R u106 Z2366 106),Z3436⟩,⟨Z720,Z1530,(R Z2644 u123 123),Z3719⟩,⟨Z933,(R Z1813 u100 100),Z2850,Z3885⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4017,(R Z192 u100 100),(R Z192 u100 100)⟩,Z1187,(R u121 Z2102 121),(R u128 Z3300 128)⟩,⟨⟨(R u106 Z504 106),Z4132,(R u106 Z504 106),(R u106 Z504 106)⟩,(R (R (R u91 Z1392 91) u95 95) u123 123),(R u79 Z2426 79),Z3514⟩,⟨(R u79 Z806 79),Z1550,(R u37 (R u21 Z2710 21) 37),Z3763⟩,⟨Z989,(R u101 Z1894 101),(R u128 Z2893 128),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3941,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1046 21),Z1957,(R u57 Z3106 57)⟩,⟨⟨(R u79 Z334 79),Z4043,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1219,(R u108 (R u106 Z2253 106) 108),Z3320⟩,⟨⟨Z565,Z4152,Z565,Z565⟩,(R u21 Z1449 21),Z2541,Z3613⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1692 65) 101),Z2790,Z3821⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3960,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1085 21),(R u101 Z1999 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z406,(R Z4076 u60 60),Z406,Z406⟩,(R u57 Z1245 57),Z2333,Z3395⟩,⟨(R u79 Z657 79),Z1512,Z2613,Z3658⟩,⟨Z920,(R u36 Z1771 36),Z2814,Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4003,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1140 21),Z2052,(R u128 Z3239 128)⟩,⟨⟨Z488,Z4099,Z488,Z488⟩,Z1328,(R u106 Z2372 106),Z3452⟩,⟨(R u79 Z751 79),Z1537,Z2675,Z3733⟩,⟨Z946,(R (R u36 (R Z1840 u4 4) 36) u44 44),Z2856,Z3899⟩⟩,⟨⟨⟨Z285,Z4024,Z285,Z285⟩,Z1195,(R u108 (R u106 Z2154 106) 108),(R u128 Z3304 128)⟩,⟨⟨Z516,Z4136,Z516,Z516⟩,(R u91 Z1423 91),Z2435,Z3521⟩,⟨(R u79 Z811 79),(R (R Z1574 u15 15) u27 27),(R u101 (R u85 Z2736 85) 101),Z3775⟩,⟨(R (R Z1012 u4 4) u52 52),(R u101 Z1901 101),(R u57 Z2925 57),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3946,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1062 85),(R u37 Z1962 37),(R u57 Z3118 57)⟩,⟨⟨(R u79 Z346 79),(R Z4047 u60 60),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1223,(R u108 (R u106 Z2265 106) 108),Z3325⟩,⟨⟨(R (R (R (R Z590 u4 4) u16 16) u28 28) u44 44),(R Z4156 u60 60),(R (R (R (R Z590 u4 4) u16 16) u28 28) u44 44),(R (R (R (R Z590 u4 4) u16 16) u28 28) u44 44)⟩,(R u85 Z1482 85),(R (R Z2563 u52 52) u58 58),Z3617⟩,⟨Z883,Z1712,Z2794,Z3827⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3984,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1106 85),(R u36 Z2016 36),(R u128 Z3188 128)⟩,⟨⟨(R u65 Z443 65),Z4084,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 (R u91 Z1274 91) 121),Z2345,Z3418⟩,⟨Z690,Z1516,Z2624,Z3665⟩,⟨Z924,Z1782,Z2826,Z3877⟩⟩,⟨⟨⟨Z173,Z4009,Z173,Z173⟩,(R u85 Z1156 85),(R Z2062 u100 100),(R u128 Z3292 128)⟩,⟨⟨(R u106 Z495 106),Z4124,(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1339 u122 122),Z2379,Z3500⟩,⟨(R u79 Z761 79),Z1541,Z2682,Z3747⟩,⟨Z969,(R u37 Z1873 37),Z2863,Z3905⟩⟩,⟨⟨⟨Z289,Z4028,Z289,Z289⟩,Z1200,Z2170,(R u128 Z3308 128)⟩,⟨⟨(R u91 Z541 91),Z4140,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u91 Z1427 91),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3545⟩,⟨Z815,(R (R Z1628 u28 28) u64 64),Z2753,Z3782⟩,⟨Z1016,(R u37 Z1907 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3926⟩⟩⟩,⟨⟨⟨⟨Z35,Z3952,Z35,Z35⟩,(R u85 Z1068 85),(R Z1983 u47 47),(R u121 Z3143 121)⟩,⟨⟨(R (R Z378 u4 4) u16 16),Z4066,(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,Z1227,(R Z2299 u47 47),Z3331⟩,⟨⟨(R u108 Z610 108),Z4160,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1500,Z2580,Z3632⟩,⟨Z897,(R Z1737 u42 42),Z2799,Z3831⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3991,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1110 85),(R u36 Z2028 36),(R u128 Z3199 128)⟩,⟨⟨Z460,Z4088,Z460,Z460⟩,(R (R Z1310 u28 28) u58 58),(R u106 Z2356 106),Z3428⟩,⟨Z698,Z1520,Z2636,Z3680⟩,⟨Z929,Z1809,Z2837,Z3881⟩⟩,⟨⟨⟨Z181,Z4013,Z181,Z181⟩,(R u85 Z1168 85),(R u57 Z2080 57),(R u128 Z3296 128)⟩,⟨⟨(R u106 Z500 106),Z4128,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u91 Z1381 91),Z2420,Z3508⟩,⟨(R (R u79 Z775 79) u95 95),Z1546,Z2691,Z3759⟩,⟨(R u91 Z979 91),(R u101 Z1889 101),(R (R Z2884 u52 52) u64 64),Z3911⟩⟩,⟨⟨⟨Z293,Z4032,Z293,Z293⟩,Z1205,(R (R (R Z2195 u44 44) u47 47) u59 59),(R u128 Z3312 128)⟩,⟨⟨(R u91 Z548 91),Z4144,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1433,(R u128 (R u108 Z2478 108) 128),Z3566⟩,⟨Z820,(R u128 Z1647 128),Z2767,Z3787⟩,⟨Z1026,(R u37 Z1913 37),(R u121 Z2942 121),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3937 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1040,(R u101 Z1938 101),(R u128 (R u108 Z3097 108) 128)⟩,⟨⟨(R u79 Z331 79),Z4040,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1216,(R Z2222 u123 123),Z3317⟩,⟨⟨(R u79 Z556 79),Z4149,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1440,Z2511,Z3608⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1672 1) 37),Z2773,Z3816⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3957,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1078 21),(R u101 Z1995 101),Z3178⟩,⟨⟨Z403,Z4073,Z403,Z403⟩,Z1234,Z2325,Z3384⟩,⟨⟨(R u79 Z647 79),(R Z4165 u60 60),(R u79 Z647 79),(R u79 Z647 79)⟩,Z1507,(R Z2592 u122 122),Z3653⟩,⟨Z903,(R Z1761 u100 100),Z2811,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4000,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1130 21),Z2046,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z473,Z4096,Z473,Z473⟩,Z1320,(R u106 Z2367 106),Z3437⟩,⟨Z721,Z1532,(R Z2645 u123 123),Z3721⟩,⟨Z934,(R Z1814 u100 100),Z2851,Z3886⟩⟩,⟨⟨⟨(R Z193 u100 100),Z4019,(R Z193 u100 100),(R Z193 u100 100)⟩,Z1189,(R u121 Z2106 121),(R u128 Z3301 128)⟩,⟨⟨(R u106 Z505 106),Z4133,(R u106 Z505 106),(R u106 Z505 106)⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),(R u79 Z2427 79),Z3515⟩,⟨(R u79 Z807 79),Z1552,(R u37 (R u21 Z2716 21) 37),Z3764⟩,⟨Z990,(R u101 Z1895 101),Z2908,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3942,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1958,(R u57 Z3111 57)⟩,⟨⟨(R u79 Z335 79),Z4044,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1220,(R u108 Z2255 108),Z3321⟩,⟨⟨(R (R (R Z587 u4 4) u16 16) u44 44),Z4153,(R (R (R Z587 u4 4) u16 16) u44 44),(R (R (R Z587 u4 4) u16 16) u44 44)⟩,(R u21 Z1458 21),Z2551,Z3614⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1698 65) 101),Z2791,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3981,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1103 85),(R u101 Z2000 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4077,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1256 u27 27),Z2339,Z3399⟩,⟨(R u79 Z660 79),Z1513,(R (R Z2615 u52 52) u59 59),Z3660⟩,⟨Z921,(R u36 Z1773 36),Z2815,Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4004,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1142 21),Z2053,(R u128 Z3245 128)⟩,⟨⟨(R u106 Z489 106),Z4100,(R u106 Z489 106),(R u106 Z489 106)⟩,(R Z1336 u122 122),(R u106 Z2373 106),Z3456⟩,⟨(R u79 Z752 79),Z1538,Z2677,Z3739⟩,⟨(R Z957 u27 27),(R (R (R u36 (R Z1842 u4 4) 36) u44 44) u52 52),Z2858,Z3900⟩⟩,⟨⟨⟨Z286,Z4025,Z286,Z286⟩,Z1196,(R u108 (R u106 Z2156 106) 108),(R u128 Z3305 128)⟩,⟨⟨Z521,Z4137,Z521,Z521⟩,(R u91 Z1424 91),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3522⟩,⟨(R u79 Z812 79),(R (R Z1579 u15 15) u27 27),(R u101 (R u85 Z2742 85) 101),Z3776⟩,⟨(R (R (R Z1013 u4 4) u28 28) u52 52),(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3947,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1064 85),(R u37 Z1970 37),(R u121 Z3132 121)⟩,⟨⟨(R Z349 u69 69),Z4048,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1224,(R u108 (R Z2274 u100 100) 108),Z3326⟩,⟨⟨(R (R (R (R Z591 u4 4) u16 16) u28 28) u44 44),(R Z4157 u60 60),(R (R (R (R Z591 u4 4) u16 16) u28 28) u44 44),(R (R (R (R Z591 u4 4) u16 16) u28 28) u44 44)⟩,(R u85 Z1490 85),(R (R Z2565 u52 52) u58 58),Z3618⟩,⟨Z894,(R u36 Z1724 36),Z2796,Z3828⟩⟩,⟨⟨⟨Z87,Z3987,Z87,Z87⟩,(R u85 Z1107 85),(R u36 Z2017 36),Z3192⟩,⟨⟨(R u65 Z447 65),Z4085,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 (R u91 Z1277 91) 121),Z2349,Z3424⟩,⟨(R Z692 u16 16),Z1517,Z2626,Z3666⟩,⟨Z925,Z1783,Z2829,Z3878⟩⟩,⟨⟨⟨Z175,Z4010,Z175,Z175⟩,(R u85 Z1158 85),(R Z2063 u100 100),(R u128 Z3293 128)⟩,⟨⟨Z496,Z4125,Z496,Z496⟩,(R Z1340 u122 122),(R u79 Z2412 79),Z3501⟩,⟨(R (R u79 Z771 79) u95 95),Z1543,Z2684,Z3749⟩,⟨(R u91 Z970 91),(R u37 Z1878 37),(R (R Z2880 u52 52) u64 64),Z3908⟩⟩,⟨⟨⟨Z290,Z4029,Z290,Z290⟩,Z1201,(R (R (R Z2191 u44 44) u47 47) u59 59),(R u128 Z3309 128)⟩,⟨⟨(R u79 Z543 79),Z4141,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u91 Z1428 91),(R u108 Z2466 108),Z3557⟩,⟨Z817,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2764,Z3783⟩,⟨Z1017,(R u37 Z1908 37),(R u121 Z2939 121),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3953,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1069 85),(R u101 Z1985 101),(R u121 Z3144 121)⟩,⟨⟨(R (R Z379 u4 4) u16 16),Z4069,(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,Z1228,(R u101 Z2304 101),Z3333⟩,⟨⟨Z612,Z4161,Z612,Z612⟩,Z1501,Z2583,Z3635⟩,⟨Z898,(R u106 Z1755 106),Z2802,Z3832⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3992,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1111 85),(R u36 Z2029 36),(R u128 Z3200 128)⟩,⟨⟨Z462,Z4089,Z462,Z462⟩,(R (R Z1311 u28 28) u58 58),(R u106 Z2361 106),Z3432⟩,⟨Z705,Z1524,Z2639,Z3689⟩,⟨Z930,Z1810,Z2838,Z3882⟩⟩,⟨⟨⟨Z184,Z4014,Z184,Z184⟩,(R u85 Z1171 85),(R u121 (R u106 Z2093 106) 121),(R u128 Z3297 128)⟩,⟨⟨(R u106 Z501 106),Z4129,(R u106 Z501 106),(R u106 Z501 106)⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),(R u79 Z2421 79),Z3509⟩,⟨(R (R u79 Z776 79) u95 95),Z1547,(R Z2694 u100 100),Z3760⟩,⟨(R u91 Z980 91),(R u101 Z1890 101),(R (R Z2885 u52 52) u64 64),Z3913⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4033,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1206,(R u108 Z2201 108),(R u128 Z3313 128)⟩,⟨⟨(R u91 (R u79 Z550 79) 91),(R Z4145 u60 60),(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,Z1435,(R u108 Z2479 108),Z3568⟩,⟨Z823,(R u128 Z1650 128),Z2768,Z3789⟩,⟨Z1036,(R u101 Z1932 101),(R u121 Z2943 121),Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3938,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1041,(R u101 Z1939 101),(R u108 Z3098 108)⟩,⟨⟨Z332,Z4041,Z332,Z332⟩,Z1217,(R u108 (R u106 Z2250 106) 108),Z3318⟩,⟨⟨(R u91 (R u79 Z557 79) 91),Z4150,(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z557 79) 91)⟩,Z1446,(R u121 Z2516 121),Z3610⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1677 1) 37),Z2776,Z3817⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3958 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1080 21),(R u101 Z1996 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z404,Z4074,Z404,Z404⟩,Z1235,Z2329,Z3388⟩,⟨⟨(R u79 Z648 79),(R Z4166 u60 60),(R u79 Z648 79),(R u79 Z648 79)⟩,Z1510,(R Z2593 u122 122),Z3654⟩,⟨Z906,Z1765,Z2812,Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4001,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1131 21),Z2047,(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨(R Z481 u42 42),(R Z4097 u60 60),(R Z481 u42 42),(R Z481 u42 42)⟩,Z1325,(R u106 Z2368 106),Z3439⟩,⟨Z722,Z1533,(R Z2646 u123 123),Z3722⟩,⟨Z936,(R u36 Z1819 36),Z2852,Z3895⟩⟩,⟨⟨⟨Z247,Z4020,Z247,Z247⟩,Z1191,(R u108 (R u106 Z2145 106) 108),(R u128 Z3302 128)⟩,⟨⟨Z506,Z4134,Z506,Z506⟩,(R u91 Z1421 91),(R u79 Z2428 79),Z3517⟩,⟨(R u79 Z808 79),Z1557,(R u37 (R u21 Z2719 21) 37),Z3765⟩,⟨(R (R Z1010 u4 4) u28 28),(R u101 Z1896 101),(R u57 Z2923 57),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3943,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1060 85),(R u37 Z1959 37),(R u57 Z3112 57)⟩,⟨⟨(R u79 Z343 79),Z4045,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1221,(R u108 (R u106 Z2261 106) 108),Z3322⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4154,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R u21 Z1461 21),Z2560,Z3615⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1703 65) 101),Z2792,Z3825⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3982,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1104 85),Z2009,(R u128 Z3186 128)⟩,⟨⟨(R u65 Z434 65),Z4078,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 (R u91 Z1265 91) 121),Z2343,Z3412⟩,⟨(R Z669 u69 69),Z1514,(R (R Z2616 u52 52) u59 59),Z3661⟩,⟨Z922,(R u36 Z1774 36),Z2823,Z3875⟩⟩,⟨⟨⟨Z139,Z4007,Z139,Z139⟩,(R u21 Z1143 21),Z2057,(R (R Z3263 u95 95) u123 123)⟩,⟨⟨Z491,Z4101,Z491,Z491⟩,(R Z1337 u122 122),(R u106 Z2374 106),Z3488⟩,⟨(R u79 Z754 79),Z1539,Z2678,Z3742⟩,⟨(R Z962 u27 27),(R (R (R u36 (R Z1843 u4 4) 36) u44 44) u52 52),Z2859,Z3901⟩⟩,⟨⟨⟨Z287,Z4026,Z287,Z287⟩,Z1197,(R u108 (R u106 Z2158 106) 108),(R u128 Z3306 128)⟩,⟨⟨(R (R Z533 u15 15) u27 27),(R Z4138 u60 60),(R (R Z533 u15 15) u27 27),(R (R Z533 u15 15) u27 27)⟩,(R u91 Z1425 91),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3524⟩,⟨(R u79 Z813 79),Z1606,(R u101 (R u85 Z2745 85) 101),Z3778⟩,⟨(R (R (R Z1014 u4 4) u28 28) u52 52),Z1905,(R u57 Z2927 57),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3948,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1065 85),(R u37 Z1971 37),(R u121 Z3137 121)⟩,⟨⟨Z353,Z4049,Z353,Z353⟩,Z1225,Z2276,Z3327⟩,⟨⟨(R u108 Z600 108),Z4158,(R u108 Z600 108),(R u108 Z600 108)⟩,(R u85 Z1493 85),(R (R Z2567 u52 52) u58 58),Z3619⟩,⟨Z895,(R u36 Z1725 36),Z2797,Z3829⟩⟩,⟨⟨⟨Z88,Z3988,Z88,Z88⟩,(R u85 Z1108 85),(R u36 Z2022 36),Z3193⟩,⟨⟨Z455,Z4086,Z455,Z455⟩,Z1288,(R Z2351 u42 42),Z3425⟩,⟨(R Z694 u16 16),Z1518,Z2627,Z3668⟩,⟨Z927,Z1785,Z2830,Z3879⟩⟩,⟨⟨⟨Z178,(R Z4011 u60 60),Z178,Z178⟩,(R u85 Z1159 85),Z2064,(R u128 Z3294 128)⟩,⟨⟨(R u106 Z498 106),Z4126,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u91 Z1369 91),(R u79 Z2417 79),Z3505⟩,⟨(R (R u79 Z773 79) u95 95),Z1544,Z2686,Z3756⟩,⟨(R u91 Z971 91),(R u37 Z1879 37),(R (R Z2881 u52 52) u64 64),Z3909⟩⟩,⟨⟨⟨Z291,Z4030,Z291,Z291⟩,Z1202,(R (R (R Z2193 u44 44) u47 47) u59 59),(R u128 Z3310 128)⟩,⟨⟨(R u91 (R u79 Z544 79) 91),Z4142,(R u91 (R u79 Z544 79) 91),(R u91 (R u79 Z544 79) 91)⟩,(R u91 Z1429 91),(R u128 (R u108 Z2467 108) 128),Z3563⟩,⟨Z818,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2765,Z3784⟩,⟨Z1022,(R u37 Z1910 37),(R u121 Z2940 121),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3954,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1986 101),(R u121 Z3150 121)⟩,⟨⟨Z400,Z4070,Z400,Z400⟩,Z1230,(R u101 Z2310 101),Z3337⟩,⟨⟨Z618,(R Z4162 u60 60),Z618,Z618⟩,Z1503,(R Z2588 u122 122),Z3639⟩,⟨Z899,(R u106 Z1756 106),Z2803,Z3835⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3997,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1112 85),(R u36 Z2030 36),(R Z3209 u122 122)⟩,⟨⟨Z465,Z4090,Z465,Z465⟩,(R (R Z1312 u28 28) u58 58),(R u106 Z2362 106),Z3433⟩,⟨Z709,Z1527,(R Z2641 u123 123),Z3716⟩,⟨Z931,Z1811,Z2839,Z3883⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4015,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1180 u95 95),(R u121 (R u106 Z2096 106) 121),(R u128 Z3298 128)⟩,⟨⟨Z502,(R Z4130 u60 60),Z502,Z502⟩,(R (R (R u91 Z1390 91) u95 95) u123 123),(R u79 Z2424 79),Z3510⟩,⟨(R u79 Z804 79),Z1548,(R Z2698 u100 100),Z3761⟩,⟨(R u91 Z982 91),(R u101 Z1891 101),(R u128 Z2887 128),Z3914⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4035,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1213,(R u108 Z2203 108),(R u128 Z3314 128)⟩,⟨⟨(R u79 Z551 79),Z4146,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1437,(R u128 (R u108 Z2480 108) 128),Z3569⟩,⟨Z829,(R Z1653 u95 95),Z2769,Z3791⟩,⟨Z1037,(R u101 Z1934 101),(R u121 Z2944 121),Z3934⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
