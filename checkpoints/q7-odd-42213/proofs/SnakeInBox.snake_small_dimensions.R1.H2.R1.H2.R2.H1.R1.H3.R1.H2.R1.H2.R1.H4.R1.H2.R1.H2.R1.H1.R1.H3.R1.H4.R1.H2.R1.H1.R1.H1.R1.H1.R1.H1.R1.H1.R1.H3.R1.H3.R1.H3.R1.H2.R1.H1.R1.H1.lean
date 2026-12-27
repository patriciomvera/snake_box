import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2693847 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131951596797976) (lf 57349) (lf 57349)) (lf 8560118009301034107016) (lf 14966972559) (lf 1085498367919390896)) (node (node (lf 92919001325701) (lf 15772057652) (lf 92919001325701) (lf 92919001325701)) (lf 97318390276241) (lf 1108003719927611542) (lf 3195139)) (node (node (lf 117110136283269) (lf 138554572243056) (lf 117110136283269) (lf 117110136283269)) (lf 68723570860085) (lf 12986944728738600452128) (lf 3178813)) (node (lf 158336117121040) (lf 15503909063) (lf 16712016041) (lf 3244397))) (node (node (node (lf 4630585349) (lf 2031774) (lf 4630585349) (lf 4630585349)) (lf 7315267629) (lf 123709085573265) (lf 2056371)) (node (node (lf 113809185431687) (lf 16107044931) (lf 113809185431687) (lf 113809185431687)) (lf 837768498751226002) (lf 68725718605909) (lf 3522833)) (node (lf 118208171532435) (lf 12685058221) (lf 1876069) (lf 3260747)) (node (lf 55528894341157) (lf 127556637982856) (lf 68726792429645) (lf 3506547))) (node (node (node (lf 1105927) (lf 15435874339) (lf 1105927) (lf 1105927)) (lf 4228259887) (lf 5839151123) (lf 8389615707)) (node (node (lf 1204243) (lf 125358687682646) (lf 1204243) (lf 1204243)) (lf 4228276263) (lf 139103322218701) (lf 3227941)) (node (lf 828746454143238280) (lf 12752191664) (lf 61029808136231) (lf 3539287)) (node (lf 1368103) (lf 1053962173398220994) (lf 9298226494919463764140) (lf 3441023))) (node (node (node (lf 7305658333200028598407) (lf 123156577386536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040583343) (lf 120960574963860) (lf 139105000063196)) (node (node (lf 46732801122309) (lf 15772450916) (lf 46732801122309) (lf 46732801122309)) (lf 16711622809) (lf 12913153249393756520526) (lf 3178801)) (node (lf 103364428988556) (lf 14295867589) (lf 128108608659625) (lf 3228003)) (node (lf 26940786663461) (lf 15906480269) (lf 1076488969238724782) (lf 16644177936)))) (node (node (node (node (lf 1204357) (lf 1335454) (lf 1204357) (lf 1204357)) (lf 1433773) (lf 62128917192783) (lf 1007699)) (node (node (lf 11342585993) (lf 14227767363) (lf 11342585993) (lf 11342585993)) (lf 16174686377) (lf 6376104027) (lf 3293443)) (node (lf 47830433718291) (lf 1423205656064065580) (lf 1585320401323032608) (lf 3547567)) (node (lf 417827) (lf 127008023044231) (lf 876643) (lf 3285391))) (node (node (node (lf 4630814725) (lf 12080021539) (lf 4630814725) (lf 4630814725)) (lf 11879686309) (lf 14027432081) (lf 1126035161941164210)) (node (node (lf 96217938911367) (lf 16912449603) (lf 96217938911367) (lf 96217938911367)) (lf 1387141674136125476) (lf 68725718556749) (lf 3424537)) (node (lf 1253401) (lf 1564735) (lf 1603336999258325028) (lf 3342673)) (node (lf 99517413531813) (lf 745549) (lf 110016824868412175078228012) (lf 3187075))) (node (node (node (lf 2617434119) (lf 1925283) (lf 2617434119) (lf 2617434119)) (lf 7449468967) (lf 14295916691) (lf 8255135803)) (node (node (lf 10403094675) (lf 131955757547606) (lf 10403094675) (lf 10403094675)) (lf 170428463464470) (lf 14832804045) (lf 3375401)) (node (lf 101165338640520) (lf 581699) (lf 1612349146650951718) (lf 3178845)) (node (lf 6912548903) (lf 7315529805) (lf 62129856897071) (lf 10939924496))) (node (node (node (lf 22541666164741) (lf 15771959336) (lf 22541666164741) (lf 22541666164741)) (lf 26941189333009) (lf 1761367) (lf 139104060407996)) (node (node (lf 12147925139) (lf 15435915366) (lf 12147925139) (lf 12147925139)) (lf 4094124083) (lf 123710025162911) (lf 3391797)) (node (lf 120958896734348) (lf 15369543813) (lf 16712016103) (lf 3391845)) (node (lf 10920688686960707141640) (lf 6376005711) (lf 62129856716849) (lf 10939990040)))) (node (node (node (node (lf 1335431) (lf 1597598) (lf 1335431) (lf 1335431)) (lf 1433763) (lf 53331750395921) (lf 679987)) (node (node (lf 9731940485) (lf 15033172035) (lf 9731940485) (lf 9731940485)) (lf 434227) (lf 14967087323) (lf 3449251)) (node (lf 5838659603) (lf 12685107381) (lf 123709958095056) (lf 3342661)) (node (lf 1466531) (lf 15638077639) (lf 1925347) (lf 3441009))) (node (node (node (lf 13221568645) (lf 1597603) (lf 13221568645) (lf 13221568645)) (lf 11611185293) (lf 16175079633) (lf 136905775456441)) (node (node (lf 82209907429036952849072136) (lf 125358553464916) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1387141674136010772) (lf 139103322218715) (lf 3244315)) (node (lf 18143619751945) (lf 12819226783) (lf 128108474179749) (lf 3473749)) (node (lf 125906229469349) (lf 1679555) (lf 139104396091597) (lf 3416479))) (node (node (node (lf 10134560903) (lf 2031779) (lf 10134560903) (lf 10134560903)) (lf 11879702695) (lf 51132995625029) (lf 68726792364093)) (node (node (lf 7748434236364146507923) (lf 126458870415456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416622761) (lf 1826911) (lf 3522857)) (node (lf 10671579283) (lf 1630403) (lf 9076870068535266394278) (lf 3318163)) (node (lf 88859811084653856798556166) (lf 14027432133) (lf 7449927727) (lf 13087408144))) (node (node (node (lf 92918464454791) (lf 12080144436) (lf 92918464454791) (lf 92918464454791)) (lf 62125695639569) (lf 1540282755446358086) (lf 210014909087838)) (node (node (lf 12147957909) (lf 138553901154406) (lf 12147957909) (lf 12147957909)) (lf 8254906427) (lf 1008928926708908190) (lf 3522869)) (node (lf 122608365592719) (lf 1630279) (lf 16175145189) (lf 3539301)) (node (lf 1333091880732491784) (lf 7449862223) (lf 13577312605488510795824) (lf 13087473688)))) (node (node (node (node (lf 873787397950718084) (lf 15302115428) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053944579064430754) (lf 15101206735) (lf 2023635)) (node (node (lf 13758734477) (lf 15435874371) (lf 13758734477) (lf 13758734477)) (lf 417811) (lf 9224371956933029675162) (lf 3178761)) (node (lf 118207768879251) (lf 16980091061) (lf 6913040483) (lf 3342663)) (node (lf 55528357437477) (lf 15638077577) (lf 62129722662989) (lf 3539313))) (node (node (node (lf 11074183301) (lf 14362632278) (lf 11074183301) (lf 11074183301)) (lf 15906218125) (lf 5839167571) (lf 136905708339384)) (node (node (lf 936828446616682632) (lf 131955623329876) (lf 936828446616682632) (lf 936828446616682632)) (lf 846777897163571348) (lf 16980353243) (lf 3244321)) (node (lf 1261025489527685128) (lf 104466222612656) (lf 1044961022799544484) (lf 3408215)) (node (lf 125906229436549) (lf 1794255) (lf 139104127590573) (lf 3539325))) (node (node (node (lf 11208351879) (lf 11274838056) (lf 11208351879) (lf 11208351879)) (lf 12819226791) (lf 1531270608053633044) (lf 14020088513050138345532)) (node (node (lf 46732801122323) (lf 16644833376) (lf 46732801122323) (lf 46732801122323)) (lf 136901614280873) (lf 6510338135) (lf 3260715)) (node (lf 981886983952621714) (lf 55531042086981) (lf 9076870067985174806694) (lf 3473761)) (node (lf 783718705347707014) (lf 15906480325) (lf 132507191861423) (lf 125353990062096))) (node (node (node (lf 11342520455) (lf 123157382692916) (lf 11342520455) (lf 11342520455)) (lf 11879702673) (lf 12617996332616565440534) (lf 210014103650366)) (node (node (lf 117110136316053) (lf 2031851) (lf 117110136316053) (lf 117110136316053)) (lf 12550824091) (lf 53332690051105) (lf 3473719)) (node (lf 999903581552459918) (lf 12027736546106338197510) (lf 15638241449) (lf 3457383)) (node (lf 8560118009301034123428) (lf 14966972615) (lf 132507057856721) (lf 125354526933016))))) (node (node (node (node (node (lf 155653) (lf 16644243480) (lf 155653) (lf 155653)) (lf 385069) (lf 16040714383) (lf 1085498367650955440)) (node (node (lf 10268778629) (lf 131953475846196) (lf 10268778629) (lf 10268778629)) (lf 11879686289) (lf 1108007568553853078) (lf 3227907)) (node (node (lf 7822230218758660702340) (lf 16913465468) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 68723570810925) (lf 1585320401457348640) (lf 3309885)) (node (lf 1335331) (lf 14430036103) (lf 1925227) (lf 3309933))) (node (node (node (lf 1409392645) (lf 16912728188) (lf 1409392645) (lf 1409392645)) (lf 4094009381) (lf 132505178595473) (lf 1859795)) (node (node (lf 96217938927759) (lf 16107724912) (lf 96217938927759) (lf 96217938927759)) (lf 1482805) (lf 53332555767885) (lf 3211543)) (node (lf 118208171532423) (lf 139100905971885) (lf 55531981545509) (lf 3293515)) (node (lf 55528894275589) (lf 127557309087880) (lf 68726792429613) (lf 3539315))) (node (node (node (lf 1543577607) (lf 15436374118) (lf 1543577607) (lf 1543577607)) (lf 7449485359) (lf 6107586579) (lf 8389615675)) (node (node (lf 1543675923) (lf 126458199326806) (lf 1543675923) (lf 1543675923)) (lf 3422871575) (lf 15101305037) (lf 3309861)) (node (lf 84122707067016) (lf 12617973936) (lf 1612349146651181126) (lf 3391835)) (node (lf 3154452519) (lf 1679437) (lf 1957999) (lf 3473791))) (node (node (node (lf 1122313) (lf 125355600674856) (lf 1122313) (lf 1122313)) (lf 16040452239) (lf 117112082825364) (lf 139105000063164)) (node (node (lf 10268876947) (lf 131956697071716) (lf 10268876947) (lf 10268876947)) (lf 136901614182553) (lf 123710025195735) (lf 3211569)) (node (lf 120956615032972) (lf 15369609413) (lf 136905372803303) (lf 3309923)) (node (lf 22542605918217) (lf 8707854109071898083468) (lf 1974385) (lf 138548129792016)))) (node (node (node (node (lf 1335429) (lf 11275583528) (lf 1335429) (lf 1335429)) (lf 1417379) (lf 53331750412305) (lf 1007667)) (node (node (lf 11342651529) (lf 14228676692) (lf 11342651529) (lf 11342651529)) (lf 132503030800529) (lf 6241869907) (lf 3326211)) (node (lf 1677910023) (lf 12685107381) (lf 123709958095056) (lf 3178821)) (node (lf 811043) (lf 8486466157489704943750) (lf 1007723) (lf 3342703))) (node (node (node (lf 9463472261) (lf 12080930868) (lf 9463472261) (lf 9463472261)) (lf 12685025453) (lf 132506252353741) (lf 16712130791)) (node (node (lf 113810124955783) (lf 16913031292) (lf 113810124955783) (lf 113810124955783)) (lf 1387141674136125460) (lf 12839366271999406669900) (lf 3473689)) (node (lf 18143619768341) (lf 516155) (lf 1603340847750348836) (lf 3375445)) (node (lf 95119098552453) (lf 745551) (lf 139104396091621) (lf 3219847))) (node (node (node (lf 4764917767) (lf 16107044899) (lf 4764917767) (lf 4764917767)) (lf 4228243471) (lf 14698602707) (lf 16980599003)) (node (node (lf 12013707411) (lf 16644751446) (lf 12013707411) (lf 12013707411)) (lf 170427658059798) (lf 16980353237) (lf 3408169)) (node (lf 101165338624136) (lf 680003) (lf 13208364209366475784230) (lf 3277149)) (node (lf 56627600613383) (lf 6241755205) (lf 7584211023) (lf 92368640737296))) (node (node (node (lf 22541666230281) (lf 131952670539816) (lf 22541666230281) (lf 22541666230281)) (lf 62125695688745) (lf 52232641470535) (lf 8255299679)) (node (node (lf 14295408787) (lf 15772467302) (lf 14295408787) (lf 14295408787)) (lf 4094124059) (lf 123710025097375) (lf 3424565)) (node (lf 122606218076311) (lf 125908377247941) (lf 136904835915945) (lf 3424613)) (node (lf 1333091880732508196) (lf 7449747535) (lf 1657386792662171728) (lf 92369177608216)))) (node (node (node (node (lf 1597575) (lf 14228373588) (lf 1597575) (lf 1597575)) (lf 1532079) (lf 62127843418129) (lf 1666398938913718322)) (node (node (lf 11611021453) (lf 15033983072) (lf 11611021453) (lf 11611021453)) (lf 3959857203) (lf 14832853147) (lf 3514795)) (node (lf 5838659591) (lf 16980091067) (lf 15101313232) (lf 3211591)) (node (lf 1859747) (lf 15638077637) (lf 2056427) (lf 3457393))) (node (node (node (lf 10000375941) (lf 14227767331) (lf 10000375941) (lf 10000375941)) (lf 15906218149) (lf 15101206673) (lf 16712122600)) (node (node (lf 82209907429036952849055752) (lf 126458065109076) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 101716973740197) (lf 15101305051) (lf 3277083)) (node (lf 10330320810210796666888) (lf 105015844126878) (lf 130307497435301) (lf 3490133)) (node (lf 125905424130181) (lf 1794253) (lf 139104396091565) (lf 3441021))) (node (node (node (lf 11208302727) (lf 16912449571) (lf 11208302727) (lf 11208302727)) (lf 12819243183) (lf 51132995510293) (lf 1711436586065690716)) (node (node (lf 1220629) (lf 15033262176) (lf 1220629) (lf 1220629)) (lf 12416622745) (lf 53332690034775) (lf 3162411)) (node (lf 12550660251) (lf 1728707) (lf 8781695141208057757862) (lf 3375457)) (node (lf 96218610196615) (lf 14832771277) (lf 110620845065368920025317422) (lf 116557896908816))) (node (node (node (lf 9731907719) (lf 13087703092) (lf 9731907719) (lf 9731907719)) (lf 11215841098488869093392) (lf 1540282755446358038) (lf 210014909087806)) (node (node (lf 14295441557) (lf 16107044971) (lf 14295441557) (lf 14295441557)) (lf 94905178124558541550665754) (lf 1004422578034032798) (lf 3359031)) (node (lf 855771350710796430) (lf 56630687948871) (lf 132506789388457) (lf 3359079)) (node (lf 101716168335497) (lf 14027448519) (lf 1657386792661942320) (lf 116558433779736)))) (node (node (node (node (lf 1089541) (lf 15436333158) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 16174948559) (lf 2023603)) (node (node (lf 918828891648401540) (lf 15436636262) (lf 918828891648401540) (lf 918828891648401540)) (lf 12550840499) (lf 1810525) (lf 3211535)) (node (lf 87421443301511) (lf 1548461) (lf 106993846205060452603936802) (lf 3162443)) (node (lf 29139809902597) (lf 127557309087940) (lf 62129722662957) (lf 3359091))) (node (node (node (lf 13221666949) (lf 15033720928) (lf 13221666949) (lf 13221666949)) (lf 8707709976289488437388) (lf 6107603027) (lf 16712007864)) (node (node (lf 936845489248256140) (lf 16644735060) (lf 936845489248256140) (lf 936845489248256140)) (lf 828761849185206420) (lf 123709890928845) (lf 3293473)) (node (lf 1261025489527668744) (lf 104466222612656) (lf 1062975421309026468) (lf 3424599)) (node (lf 6641602578041397330052) (lf 1925327) (lf 139104127393965) (lf 3359103))) (node (node (node (lf 11208417415) (lf 13087604776) (lf 11208417415) (lf 11208417415)) (lf 11745419407) (lf 1531274456545656852) (lf 14020088513050138345532)) (node (node (lf 29138736029701) (lf 138553498501216) (lf 29138736029701) (lf 29138736029701)) (lf 136901614280857) (lf 6510338127) (lf 3309867)) (node (lf 14832328853) (lf 55531042021381) (lf 132506789404901) (lf 3490145)) (node (lf 1035923583082487970) (lf 13758931085) (lf 1080995317913796814) (lf 126453501706256))) (node (node (node (lf 84122371432581) (lf 125356405981236) (lf 84122371432581) (lf 84122371432581)) (lf 16174686383) (lf 1108007568553951430) (lf 1720442135247568958)) (node (node (lf 12147925125) (lf 16912449643) (lf 12147925125) (lf 12147925125)) (lf 16845856923) (lf 53332689952801) (lf 3506487)) (node (lf 999903581552427150) (lf 14430101703) (lf 16712081641) (lf 3506535)) (node (lf 8560081976655523119240) (lf 16040714439) (lf 1085498367919587536) (lf 126454038577176))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138548666662936) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483373) (lf 8781650092566125265038) (lf 1085497268139327664)) (node (node (lf 11342520453) (lf 16644472884) (lf 11342520453) (lf 11342520453)) (lf 16174686381) (lf 9076798001593970114710) (lf 3252619)) (node (lf 1237015) (lf 1423171021246464044) (lf 12986944728738600452128) (lf 3326269)) (node (lf 303139) (lf 15503777927) (lf 893035) (lf 3342701))) (node (node (node (lf 2483200005) (lf 11274616867) (lf 2483200005) (lf 2483200005)) (lf 7315234853) (lf 15101206733) (lf 1859763)) (node (node (lf 113810124972175) (lf 2031683) (lf 113810124972175) (lf 113810124972175)) (lf 33538661834789) (lf 68725987057749) (lf 3375385)) (node (lf 711652314142883974) (lf 16980091061) (lf 1603340847750594628) (lf 3342667)) (node (lf 88255274378863047984037892) (lf 127557309071496) (lf 110016382146554406048989228) (lf 3252619))) (node (node (node (lf 2617319431) (lf 1925155) (lf 2617319431) (lf 2617319431)) (lf 4228243495) (lf 14430150867) (lf 1007707)) (node (node (lf 1812111379) (lf 14362173526) (lf 1812111379) (lf 1812111379)) (lf 4228177943) (lf 16980386013) (lf 3309863)) (node (lf 101165338640532) (lf 1597507) (lf 1612349146651181094) (lf 3440987)) (node (lf 56628003282983) (lf 5436448837) (lf 7584211047) (lf 3506559))) (node (node (node (lf 13745036271623) (lf 126455112319016) (lf 13745036271623) (lf 13745036271623)) (lf 8781505959783715618958) (lf 990909030104334484) (lf 139104999932092)) (node (node (lf 99516071190675) (lf 16644866148) (lf 99516071190675) (lf 99516071190675)) (lf 1116994424494424216) (lf 123710025195679) (lf 3326257)) (node (lf 120958896783508) (lf 15369674949) (lf 16175145191) (lf 3342691)) (node (lf 26940786663433) (lf 1695823) (lf 62129856946257) (lf 10604445720)))) (node (node (node (node (lf 1597573) (lf 12080889908) (lf 1597573) (lf 1597573)) (lf 1532077) (lf 62127843434513) (lf 811091)) (node (node (lf 6198790635083801870468) (lf 14362001475) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16174686353) (lf 6376087635) (lf 3350935)) (node (lf 47830433718279) (lf 1548475) (lf 123709958095056) (lf 3227973)) (node (lf 1351843) (lf 14027382981) (lf 1941739) (lf 3375473))) (node (node (node (lf 10000343173) (lf 1597475) (lf 10000343173) (lf 10000343173)) (lf 15906250925) (lf 123709085556881) (lf 16712130775)) (node (node (lf 113811198828687) (lf 117661971955796) (lf 113811198828687) (lf 113811198828687)) (lf 1387137825643986964) (lf 12839492372788973043788) (lf 3490073)) (node (lf 13745439023113) (lf 516143) (lf 130307766132933) (lf 3391829)) (node (lf 125905692598437) (lf 12175328519692063703106) (lf 132507057823949) (lf 3375485))) (node (node (node (lf 4765048839) (lf 16107462768) (lf 4765048839) (lf 4765048839)) (lf 7449600047) (lf 14430134419) (lf 16980598971)) (node (node (lf 10403111059) (lf 138552827412566) (lf 10403111059) (lf 10403111059)) (lf 170428463366166) (lf 16980353229) (lf 3424553)) (node (lf 155035032051730) (lf 811075) (lf 128108608413863) (lf 3342685)) (node (lf 6912598055) (lf 7315497029) (lf 7584210991) (lf 98965710602256))) (node (node (node (lf 9739988966106397196292) (lf 16644374568) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 26941055115281) (lf 52232641470487) (lf 8255168575)) (node (node (lf 117110136283283) (lf 131956831289446) (lf 117110136283283) (lf 117110136283283)) (lf 8254890043) (lf 122610245099679) (lf 3473717)) (node (lf 105014032031887) (lf 125908377182341) (lf 15638257833) (lf 3457381)) (node (lf 1333088032240467976) (lf 6375989319) (lf 1657386792662171696) (lf 98966247473176)))) (node (node (node (node (lf 1335443) (lf 14362591318) (lf 1335443) (lf 1335443)) (lf 1925295) (lf 62128917192721) (lf 2056439)) (node (node (lf 13758505101) (lf 15301640259) (lf 13758505101) (lf 13758505101)) (lf 3557187603) (lf 14967070931) (lf 3547567)) (node (lf 10256777027746147745798) (lf 12685058221) (lf 15101296848) (lf 3227975)) (node (lf 1351717) (lf 14027366537) (lf 1941613) (lf 3482023))) (node (node (node (lf 11074117765) (lf 14228414548) (lf 11074117765) (lf 11074117765)) (lf 12684992653) (lf 16174948497) (lf 136905708339384)) (node (node (lf 97316511015053) (lf 14227955796) (lf 97316511015053) (lf 97316511015053)) (lf 101716973625493) (lf 139103053766869) (lf 3293467)) (node (lf 1261025489527685140) (lf 12819308721) (lf 1062977070778040516) (lf 3539285)) (node (lf 125906229502117) (lf 1925325) (lf 132507057627309) (lf 3473789))) (node (node (node (lf 13355786375) (lf 16912769148) (lf 13355786375) (lf 13355786375)) (lf 11879702671) (lf 1531274456545771588) (lf 1711436586065690684)) (node (node (lf 29138736029715) (lf 15772418144) (lf 29138736029715) (lf 29138736029715)) (lf 16711622837) (lf 6510338139) (lf 3195179)) (node (lf 14698143899) (lf 1859779) (lf 9076843046387410583718) (lf 3408225)) (node (lf 127005338443943) (lf 15906513101) (lf 132507192058063) (lf 117657408552976))) (node (node (node (lf 92919001325703) (lf 116560312827956) (lf 92919001325703) (lf 92919001325703)) (lf 11216124826914795126800) (lf 1540278906820018198) (lf 210014908956734)) (node (node (lf 99516071190661) (lf 16108052592) (lf 99516071190661) (lf 99516071190661)) (lf 12819341499) (lf 1843297) (lf 3408183)) (node (lf 999886538786652302) (lf 56630687883271) (lf 16712016101) (lf 3408231)) (node (lf 101716168319113) (lf 14966989007) (lf 1657386792527724592) (lf 117657945423896)))) (node (node (node (node (lf 1409359877) (lf 1294443) (lf 1409359877) (lf 1409359877)) (lf 3288703013) (lf 14027448465) (lf 2056419)) (node (node (lf 1216014783430647814) (lf 1925187) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12148170899) (lf 53332555817045) (lf 3440913)) (node (lf 118208171548823) (lf 16980091053) (lf 15504023779) (lf 3195211)) (node (lf 55528894308389) (lf 114362498449544) (lf 68727060930637) (lf 3391859))) (node (node (node (lf 13221798021) (lf 15301640227) (lf 13221798021) (lf 13221798021)) (lf 1433647) (lf 5704933395) (lf 2056315)) (node (node (lf 936845489248256136) (lf 138552693194836) (lf 936845489248256136) (lf 936845489248256136)) (lf 846776247694688404) (lf 139103322218709) (lf 3326241)) (node (lf 101715094462613) (lf 12752224440) (lf 1062977070777794724) (lf 3473751)) (node (lf 8412490009117514285188) (lf 1794243) (lf 8855504637150434525356) (lf 3383707))) (node (node (node (lf 13355901063) (lf 116559507521576) (lf 13355901063) (lf 13355901063)) (lf 16040452263) (lf 117112149942421) (lf 1711436585126035516)) (node (node (lf 46730922074117) (lf 126459138850916) (lf 46730922074117) (lf 46730922074117)) (lf 12416524441) (lf 6376087639) (lf 3326251)) (node (lf 14832607387) (lf 11953868503918561476612) (lf 136904835916005) (lf 3514795)) (node (lf 1035923583015338118) (lf 15906611405) (lf 1080995317913796782) (lf 9664552976))) (node (node (node (lf 92918464454789) (lf 126455917625396) (lf 92918464454789) (lf 92918464454789)) (lf 132503030849681) (lf 999917328870719638) (lf 3162371)) (node (node (lf 14295408773) (lf 16913358972) (lf 14295408773) (lf 14295408773)) (lf 9224227824150620029082) (lf 53332555735073) (lf 3522871)) (node (lf 53328528744465) (lf 15503843527) (lf 136905372803241) (lf 3539303)) (node (lf 8560118005452542083208) (lf 13893165199) (lf 1085498367919587504) (lf 10201423896))))) (node (node (node (node (node (lf 1106053) (lf 1294371) (lf 1106053) (lf 1106053)) (lf 10994736881380318609442) (lf 1712209) (lf 1007715)) (node (node (lf 10268844169) (lf 138550545711156) (lf 10268844169) (lf 10268844169)) (lf 11879653521) (lf 1794139) (lf 3260675)) (node (lf 1677910035) (lf 1423205656064114732) (lf 1585320401457250336) (lf 3350935)) (node (lf 319523) (lf 127008023109831) (lf 909419) (lf 3211631))) (node (node (node (lf 4630683653) (lf 11275624488) (lf 4630683653) (lf 4630683653)) (lf 7315365933) (lf 16174948557) (lf 1728691)) (node (node (lf 113811198713999) (lf 2031811) (lf 113811198713999) (lf 113811198713999)) (lf 33538661720085) (lf 68725987057741) (lf 3408153)) (node (lf 963857191810515078) (lf 16980091053) (lf 1603340847750594596) (lf 3178833)) (node (lf 88255274414894044026257412) (lf 647245) (lf 110016824881924623630434348) (lf 3449251))) (node (node (node (lf 4764803079) (lf 1335403) (lf 4764803079) (lf 4764803079)) (lf 3154436111) (lf 14698586323) (lf 1007675)) (node (node (lf 10134659219) (lf 15772336214) (lf 10134659219) (lf 10134659219)) (lf 170428463464486) (lf 139103053717709) (lf 3326247)) (node (lf 828746454143238280) (lf 565315) (lf 1612345298024710182) (lf 3490139)) (node (lf 2751782919) (lf 6241787981) (lf 62129856897103) (lf 3539327))) (node (node (node (lf 22541666164743) (lf 11275165736) (lf 22541666164743) (lf 22541666164743)) (lf 1450033) (lf 120960574849172) (lf 1139548160517701820)) (node (node (lf 117108257235091) (lf 138553766936676) (lf 117108257235091) (lf 117108257235091)) (lf 4228358203) (lf 123710025162959) (lf 3375413)) (node (lf 120958896783500) (lf 14295801989) (lf 132506789404841) (lf 3375461)) (node (lf 26940786647049) (lf 5436465223) (lf 62129856946225) (lf 10200834072)))) (node (node (node (node (lf 1204359) (lf 1294403) (lf 1204359) (lf 1204359)) (lf 1925293) (lf 62128917192781) (lf 811059)) (node (node (lf 1155085) (lf 14362894422) (lf 1155085) (lf 1155085)) (lf 1466419) (lf 104576584825608357357961242) (lf 3416479)) (node (lf 5838675991) (lf 16980091067) (lf 15101313244) (lf 3293509)) (node (lf 1368227) (lf 13356277897) (lf 1958123) (lf 3408241))) (node (node (node (lf 11074084997) (lf 1335363) (lf 11074084997) (lf 11074084997)) (lf 12684992677) (lf 132505178579089) (lf 16577781975)) (node (node (lf 927837190414786694) (lf 123159530176596) (lf 927837190414786694) (lf 927837190414786694)) (lf 11363464594523139899412) (lf 123709890978005) (lf 3522841)) (node (lf 18143619768329) (lf 12819325087) (lf 130307766132901) (lf 3424597)) (node (lf 99517145063557) (lf 1695949) (lf 132507057823917) (lf 3391869))) (node (node (node (lf 9597689991) (lf 2031651) (lf 9597689991) (lf 9597689991)) (lf 91277957943850287122137102) (lf 1744981) (lf 2072701)) (node (node (lf 12013756563) (lf 125359358771296) (lf 12013756563) (lf 12013756563)) (lf 1396149972701069334) (lf 9298167940976811344076) (lf 3457321)) (node (lf 155037179535378) (lf 1614019) (lf 9076870068535266394310) (lf 3211615)) (node (lf 6912532487) (lf 7315628109) (lf 7449927759) (lf 9664225296))) (node (node (node (lf 9740061023700435124228) (lf 138549740404776) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 62125695672361) (lf 52232641372183) (lf 7449862207)) (node (node (lf 10268876933) (lf 16644882534) (lf 10268876933) (lf 10268876933)) (lf 4228341787) (lf 122609976598687) (lf 3506485)) (node (lf 105014031999119) (lf 8412670172895966150788) (lf 136905372803301) (lf 3506533)) (node (lf 1333091880732508168) (lf 7449731143) (lf 13577312605488510795824) (lf 10201096216)))) (node (node (node (node (lf 1597587) (lf 15033679968) (lf 1597587) (lf 1597587)) (lf 1532067) (lf 12396716465226540220432) (lf 2023651)) (node (node (lf 112711552868493) (lf 15302418532) (lf 112711552868493) (lf 112711552868493)) (lf 483379) (lf 14967070875) (lf 3383707)) (node (lf 87421443301523) (lf 1548469) (lf 1859683) (lf 3293511)) (node (lf 29140078370853) (lf 15637979273) (lf 68727060930661) (lf 3506545))) (node (node (node (lf 13221601413) (lf 14362001443) (lf 13221601413) (lf 13221601413)) (lf 15906349229) (lf 1728595) (lf 16712122552)) (node (node (lf 792713258540826760) (lf 15772319828) (lf 792713258540826760) (lf 792713258540826760)) (lf 846777897163571364) (lf 14832853205) (lf 3211553)) (node (lf 1261021641035644936) (lf 12685090993) (lf 1062977070778040484) (lf 3359063)) (node (lf 125905692565637) (lf 1695939) (lf 139104127590605) (lf 3506557))) (node (node (node (lf 10134610055) (lf 98967321215016) (lf 10134610055) (lf 10134610055)) (lf 16040468655) (lf 1531274456545771540) (lf 1711436586065559612)) (node (node (lf 46730922074131) (lf 131956428636256) (lf 46730922074131) (lf 46730922074131)) (lf 101716973658265) (lf 53332690001999) (lf 3244331)) (node (lf 102815008776339) (lf 1613893) (lf 9076870068535266164902) (lf 3440993)) (node (lf 127004935774343) (lf 14832738501) (lf 132507192058031) (lf 123154966773776))) (node (node (node (lf 10268778631) (lf 117659824472116) (lf 10268778631) (lf 10268778631)) (lf 11879702697) (lf 1540282755446259734) (lf 1720442135247568958)) (node (node (lf 117108257235077) (lf 2031723) (lf 117108257235077) (lf 117108257235077)) (lf 12819325083) (lf 53332690051153) (lf 3424567)) (node (lf 999903581552459926) (lf 12027664488512300269574) (lf 136904835899561) (lf 3424615)) (node (lf 6789194545579406164104) (lf 16040730831) (lf 132507192107185) (lf 123155503644696)))) (node (node (node (node (lf 2483101701) (lf 16107421808) (lf 2483101701) (lf 2483101701)) (lf 4094042157) (lf 132506252353743) (lf 2056403)) (node (node (lf 87420906365063) (lf 1597547) (lf 87420906365063) (lf 87420906365063)) (lf 12550824083) (lf 68725987057755) (lf 3457297)) (node (lf 118207768879239) (lf 2072765) (lf 8634112179769926238370) (lf 3244363)) (node (lf 55528088969221) (lf 1044949476048404616) (lf 68727060930605) (lf 3473779))) (node (node (node (lf 7231862348606289805445) (lf 15302156388) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719399) (lf 6107619411) (lf 1024123)) (node (node (lf 936845489248239752) (lf 123159664394326) (lf 936845489248239752) (lf 936845489248239752)) (lf 846777897163456660) (lf 15101305045) (lf 3178789)) (node (lf 101715094446217) (lf 12752224432) (lf 1892455) (lf 3490135)) (node (lf 8412526037914533249156) (lf 1925339) (lf 9298240007368015970476) (lf 3408255))) (node (node (node (lf 13356032135) (lf 117659019165736) (lf 13356032135) (lf 13356032135)) (lf 12819226767) (lf 120960574963908) (lf 139104127525053)) (node (node (lf 46732801155093) (lf 15301697636) (lf 46732801155093) (lf 46732801155093)) (lf 16711622825) (lf 6376054863) (lf 3457327)) (node (lf 14832607373) (lf 11953940561512599404548) (lf 15638257893) (lf 3539297)) (node (lf 1384489) (lf 14832738445) (lf 1080995317913600174) (lf 15771762704))) (node (node (node (lf 9731907717) (lf 12080472116) (lf 9731907717) (lf 9731907717)) (lf 11879686313) (lf 1108007568553951382) (lf 3187075)) (node (node (lf 14295670933) (lf 16644964464) (lf 14295670933) (lf 14295670933)) (lf 1548349) (lf 1585320401457348688) (lf 3522875)) (node (lf 158331889188880) (lf 13893165191) (lf 16175145129) (lf 3178861)) (node (lf 8560118009301034123400) (lf 16040845519) (lf 8892402629997261095088) (lf 15771828248))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24161b984d708e1 0x1d5a483c4cb0ccd 0x242e35489098f4e 0x37c25281350a06) (w 0x3ec0d782be921b 0x244631f8674921f 0x19d2489c43908e5 0x1ec43b449158c12)) (q (w 0x11da48cc78f122f 0x4e435286970e6e 0xa4406f82aa9237 0xc5c16982b8923b) (w 0x24863de8736923f 0x1a94491c7bd0de5 0x249614881350592 0x1ec43d7492781be))) (q (q (w 0x194c495c7551253 0x129c497c503125b 0x70c16349318b42 0x1b5c0d28207065a) (w 0x1a0c33f86850d7e 0x2ba499c0050cfa 0x1714339426384c6 0x24de49086a4926b)) (q (w 0x182c164493988e6 0x1a4c3e086fb0cea 0x24ee39d873f0d22 0x24f627584e50781) (w 0x118249fc61108e5 0x250e33089418c3e 0x115a4a2c2910591 0x1ef43dd49478872)))) (q (q (q (w 0x5824a5c7ad1293 0x120a4a6c15101d2 0xdec23ec47d0c32 0xd9c231448389ce) (w 0x1e3a4a8c101129f 0x17ac32989539252 0xcbc198821892ab 0x256631e867a92af)) (q (w 0x256e39b87bd0e55 0x1c724aec2e10c75 0xb74436495f8f56 0x1ef43a9496185c2) (w 0x141c4b2c7bb12c7 0x9fc0d481f692cf 0x1a5c3cd861283ef 0xb5c16d886c8f37))) (q (q (w 0x25ae3d386ea92d3 0x1de44b6c7950e79 0x25c649186e692df 0x1cb24b9c5810c75) (w 0x25de3aa89758f62 0x25e63fc85751005 0x1cda4bdc5790a69 0x258e238873792c6)) (q (w 0x1d6a4bec3810aa9 0x1ba4156475b8eba 0xe04240497f8d1e 0x1fac16f88029303) (w 0x18fc338498392c2 0x261e00e82ac930b 0xab24c4c7a70e5d 0x262e39986930dde))))) (q (q (q (q (w 0x19c24c6c4e908fd 0x1a4c3e2498f8c12 0x264e1b0845e9323 0x22124cac63f0ce5) (w 0x25a64b4885705c6 0x25ca4cbc38308f9 0x1ef43d642d985b2 0x266e2bd863a9333)) (q (w 0x4524cec61b0571 0x9fc10c41158d46 0x92c12382c68d47 0x267e1b08466848f) (w 0x199a4d0c2890685 0x1bcc16349a387c2 0x269e2188514934b 0x1e324d4c2910559))) (q (q (w 0x26b63b989ab8f7a 0x16ac33449af8be6 0x26ce3d8878e9363 0xeb436d87510e45) (w 0x18b431b49b5840e 0x3b414e82b8936f 0x26ee2c086389373 0xafa4dec3830031)) (q (w 0xc6433249bf8352 0x81c34686dc9383 0x270e22284608dbb 0x8624e2c60f0a51) (w 0x171433c49c78c9a 0x272e26584609393 0x27361d083d10745 0x1ba24e7c2290431)))) (q (q (q (w 0x229c00c49d18f62 0x16c433448a790a2 0x1d7437749d3899a 0x262c22c49d58e66) (w 0x1db43ca87309317 0x12024ebc52908b2 0x3ac23349d98706 0x27761b084c913b7)) (q (w 0x18fc2cb85c512a9 0x27863ae873293bf 0x26f24f1c4a51009 0x63c0fe49bd86a2) (w 0x165433449e5831a 0xcbc116821893cf 0x1ef43b949e98662 0x19d24f6c76713d7))) (q (q (w 0x182c33a49ef8c8a 0x1b6e36d820693e3 0x1eea4f9c0e30285 0x26ae2f987bb9356) (w 0x7fa4fac7bb0ce5 0x27024fbc56d03ae 0xfec2f049f9898a 0x27f61ec85fa93f7)) (q (w 0xfe424883d70781 0x19924ffc5130a2a 0x280626286330c2a 0x52a501c91508e5) (w 0x204400c4a0581e2 0xa240ff48099012 0xc7c1a148118afe 0x28264b587b2940f)))))) (q (q (q (q (q (w 0x195a505c7a70f65 0x13244cf4a0d9412 0x28460438142941f 0x1b2a509c63f0cad) (w 0x52a50ac6e90f62 0xd9429c4a1781de 0x286e26c84709433 0x174c1d6895f0f0d)) (q (w 0x1cee3d3873a8f0f 0x1bda50ec4710f82 0xb1c37bc7c10f4e 0x1e943414a1f8cea) (w 0x288e00286d71443 0x14d429c82330b7d 0x289e3d386cc944b 0x28ae0f58a298f22))) (q (q (w 0xeb40028a210e3d 0x28b601481ec9443 0x129c496c92d09fd 0x1ebc32b4a2f8b3a) (w 0x24ac32b4a318d1e 0x28d614882a89467 0x126251bc7a50e3d 0x1a5c4d24a398972)) (q (w 0x28ee0aa8498934b 0x14d251cc1551471 0x183c1634a3d8b6e 0x290614882c6947f) (w 0xc4e18983270431 0x19d2521c19d0a51 0x1a343454a4592ca 0x115430685248d17)))) (q (q (q (w 0x1a36347872d0ed2 0x1f143b4c75b09fd 0x292649087ac948f 0x1bec525c75d0e7d) (w 0x293e0ce81ea949b 0x31622b80c50299 0x18ca528c63f0ca5 0x15362a68a538c56)) (q (w 0xab252ac2d50c69 0x6742954a57832a 0x194c495850894b3 0x258e4b185029257) (w 0x11c252dc2ff067d 0x28cc2814a5d8872 0x180c11685fa94bf 0xb2a2fdc5fb0b82))) (q (q (w 0xa4423b8a61949a 0x1a543574a63821e 0x255a532c13b0d5f 0x299e1a183410636) (w 0x8644ab830d0679 0x141a534ca6704fe 0x18ac31a4a6b882a 0x29be4c487b294db)) (q (w 0x16541ab865308b6 0x115a538c5370a72 0x1ecc39986570c12 0x1bac37786910d26) (w 0x1a1434180048d27 0x1a1617f891c8d07 0x1844348872f08ad 0x1a4c32b82ab0f66))))) (q (q (q (q (w 0x1bae30884568d23 0x1cbe12c8251067d 0x17f430183d50b81 0x29d60a9817694e7) (w 0x194a53bc06b0271 0x24243664a79879a 0x1b4634a86d08d9b 0x59a37ec6950df9)) (q (w 0x37c4d4490982a6 0x1a5634a86f094f7 0xaaa511ca23040d 0x81a349c60b0d26) (w 0x29bc22b46d78dae 0x18243294a7d8ca6 0x29fe39587ad08ae 0x86238fc71f0759))) (q (q (w 0x195a540c3210616 0x1ebc22a8a838c12 0x1e4a542c68f0e5a 0x17d43ac87938f2a) (w 0x1ec43534a878a12 0x245c36546e98dd2 0x2a2e11782b89513 0xa82546c0df0559)) (q (w 0x16e429b40cf819e 0x2a464ba86a6951f 0x19f633f867d0009 0x19fe347872d08ad) (w 0x1aac347c7950d9d 0x1cfc4c886708d9f 0x1cfe21c8a1a8e5b 0xa444c8ca6108e9)))) (q (q (q (w 0x2a4409a4a93821e 0x6245464a9588ae 0x42c09c4a97830a 0x1aa63d386a89533) (w 0xab254dc4d912c5 0x19a254ec13b0dd2 0xa441654a9f8996 0x34c24d84609543)) (q (w 0x2a961b685389547 0x4ea553c61108e9 0x6740f64aa981b6 0x1a5c37982ca9557) (w 0x2ab60a881648d2f 0x195a557c0930175 0xf7422f4ab18c16 0x11dc39b85069567))) (q (q (w 0x2ad61b684668e6f 0x1d7a55bc4d910bd 0x18fc32c4a6594ca 0x1d743b7852a8cb3) (w 0x1ee03d80b88edf 0x1bcc55cc7bd0d91 0x2aee0aa81648de7 0x194a55ec2e30c75)) (q (w 0x111423f4abf8b2e 0xbec17c86289583 0x167c181865485f7 0xeb44af874e9587) (w 0x257e048807a8e9f 0x11d2562c25b015d 0xb6c31c4a4d949a 0xc3418d8218958f))))))) (q (q (q (q (q (q (w 0x19c43dd85ec9593 0x2b362e6826b1597 0x14da567c4e90a19 0x119a568c53907b2) (w 0x29bc22a4ad386ae 0x2b5636881ea94df 0xab456bc60f0a4d 0x1e9c378876b15b3)) (q (w 0x1bc63dc87b30e12 0x14ac30784530559 0x1b9c3b386530a4e 0x2b6e2cb819d0f5a) (w 0x150a4fac9f50bd9 0x2b7e23a8add8c1a 0xd0419e82791501 0x198c29782b695c3))) (q (q (w 0x18ec31b86150c36 0x188411482b68a5f 0x2f2571c22d0cc6 0x17143384ae58146) (w 0x26ae4d5867095cf 0x1daa574c7a70f81 0x2bae32a8a0b9416 0x11ea576c4e708f5)) (q (w 0x1202577c44b09c6 0x181c3294af1889a 0x244c4ad845695e7 0xc6447e8a8092b7) (w 0x19544cc877295eb 0x266628c85970a8a 0x152457bc96f08e9 0xa6c0de82b695f3)))) (q (q (q (w 0xfec2ef4afb841a 0x173c2e889b487f7 0x2bfe306854695fb 0x1e42580c5690c71) (w 0x2c0e3bb85ed0f4e 0xcac19684dd1369 0x19c41f483c90b3e 0x1f042f985ed0ce6)) (q (w 0x1ddc3de87a70f1a 0x18fc0e485490ee6 0x2c0c2a247bd8b8a 0x2662582c5971607) (w 0x2c124ccc63f0b8a 0xaea582c5190b8a 0x2c1e07a814b005e 0x150a584c9190bd9))) (q (q (w 0x17142f64b0b8b8a 0x2c3e3038542961b 0x2c4626084250a29 0x23d23b5c7a70ed5) (w 0x16543314b138af6 0x2ba65748776962b 0x20324d5c63f1355 0x24f64398881127a)) (q (w 0xcf41a1828512ad 0x2c663ca8778962f 0x145258dc4e90a25 0x12cc2874b1d8986) (w 0x1dca590c4e3163f 0x20c50b47739572 0x2c8e2cb86549573 0x1db2399c76f0e65))))) (q (q (q (q (w 0xb40a2476d8f2a 0x157431c476f8292 0x9441a04b258c56 0x2c9e18a8a8112ae) (w 0xcf41a1828312ad 0x9e405182649653 0xc545408b2712ae 0x188415c4b279652)) (q (w 0x2bfc23a4b2b8cca 0x2cb6262866495ff 0xafa597c15305f9 0x592598c02d005e) (w 0x16c0ec4b3382a6 0x16ac3314b3584b2 0x22e42e288b2966f 0x2cee2e285449673))) (q (q (w 0x15524e7c253139d 0xa6c4e74b3d80aa 0x2cfe1a182b9057e 0x17d25a0c0f908c5) (w 0xada5a1c65312a6 0xf5428a4b458c4a 0x1a2e3458004968f 0x2d0a5a4c4e308f9)) (q (w 0xca419e4b438c7e 0x2f25a6c2ff1697 0x14642a24b4f813e 0x2d4e1c283a296a3) (w 0x17b2545ca8b0575 0x5a23d7c7af1366 0x18f433149b3806a 0x2942024b558b2a)))) (q (q (q (w 0x1de44b6891296af 0x1f4c13888b88ef3 0x2d66574867892db 0x153a3bbc7a70eed) (w 0x10e44ad47a78a3a 0x2d6e018846292b7 0xd7c1d68a370e19 0x2d7630e853a946f)) (q (w 0x2cfc310858d0cc5 0x2cfe18c833d0572 0x6f2093c29d024d 0x98a5afc0350462) (w 0x16456242638806 0x2b160c78b3480b3 0x76a59ac18d16bd 0x64415041db831e))) (q (q (w 0x17862c785e08543 0xe2a2edc58f0bb5 0x163c2ee438b86a2 0x147e1aa851e8bbb) (w 0x7621b7c34f06dd 0x63c0ee41d9831e 0x177e2c785de83bb 0x16fa2dec58d0b79)) (q (w 0x16342e045bf8b1a 0x6f60c681bc8b83 0x6fa0ddc18d0375 0x163c4fd41bf831a) (w 0x2d7e316863293f7 0x18e2067c2f9019d 0x6344e742f98c5a 0xfee2c783fa939f)))))) (q (q (q (q (q (w 0x16a248fc0f1123d 0x16142d345a98b0a 0x16962c285a48b4f 0xd7a0e8c18703a1) (w 0xd241bb435f868e 0xde61a4837886ef 0x174a1aec34706b9 0x162428d45d38b0e)) (q (w 0x6960c281a48a37 0x28120d3c185034d 0x1e44fb4a0585a6 0x2c063158b0093ef) (w 0x27fa191c32315c5 0x85c57d49ff869e 0x2b8e2c38afc842f 0x12499c1851265))) (q (q (w 0x1a0400246898d12 0x1634380048d03 0x81a343c6d3040d 0x1b6410346d38daa) (w 0x93e36f824e840f 0xeb2179c6ff05e5 0x1c741d646d58e36 0x1b7e39083ac8db3)) (q (w 0xeb237fc7230759 0x1d0c24743ad8e4a 0x1c763a3848e8e37 0x146a247c745091d) (w 0x1d9428d47218ec2 0x146e3b1851a8e47 0x184a392c79d0c25 0x1e8430947438f46)))) (q (q (q (w 0x184e3cf86128e8b 0x1c9238dc7b10e35 0x1e5434f47258f62 0x93e3ca824e8d3f) (w 0x1c72356c75d0d59 0x1c24350471d8eba 0xbce38482f28d43 0x1b52343c7a90d0d)) (q (w 0x1eac34046d58f52 0x1b4e3d586d28d03 0x1b0236cc7ab0db1 0x1e9438646c18f4a) (w 0x1c363d287148e13 0x1238ac7a50e41 0x1e2410340058f12 0x1b7e3c486de840f))) (q (q (w 0x1aea35ac7510d69 0x1d4438746bb8ea2 0x1c5e3a887168e1f 0x1bfa344c7510d11) (w 0x1c1c36346ff8ea2 0x1c1638387048d8f 0x1b9235ec7070d79 0xedc00c46e58e0e)) (q (w 0xd4e1a98018876f 0x621a7c34f0031 0x227c00c4707905a 0xd161a280188e43) (w 0x621a8c3510031 0xec400c435586aa 0xef61de80188763 0x623a3c85b0031))))) (q (q (q (q (w 0x222c00c4751912e 0x1d8645580188ebb 0x623b1c8a30031 0x226c00c4765911e) (w 0x1e563f880188f13 0x623cec8930031 0x1f4400c479f90e6 0x5e00b83c08033)) (q (w 0xf023d0c8310781 0x4c1e0400d801a 0xf0642487a08027 0x33a28fc1930a3d) (w 0x60c38340cf8322 0x1c8642387208e0f 0xd521a2c82f0689 0x62c39143558326))) (q (q (w 0x146e0c5851a8e47 0x1d1a38ac18b0e29 0x20fc3a84747904e 0x1d7641a875c8ea3) (w 0x1d8a3b0c8550ec1 0x20e43b24763909a 0x1e2642187888ecb 0x1e723cac7e90f29)) (q (w 0x20ac3cf479d9076 0x663e480188f3f 0x14ea3d0c19d15b1 0x271415447a38b2a) (w 0xd9c1a947a5833a 0x12f423084670892 0x2a2c01781bc8f53 0x245c3d242bb8576)))) (q (q (q (w 0x5c45347a593a2 0x1eae47c800d0026 0x1a543b58ad70551 0x165c32a87b90f66) (w 0x1bf416447b1833a 0x19923f8c7c70fa3 0x118a416c5bd046e 0xf344da483186ae)) (q (w 0x149c29485850442 0x220c2e2887c9093 0x20b6416866090b7 0x244a439c449069d) (w 0x28a42fa488b9276 0x1ac20a81f1111f 0x1db4293489384e2 0x181c44dc6ed112f))) (q (q (w 0x165c0ce87b10552 0xb223d8c7b10c16 0x414240489f851e 0x22ae01c82b69147) (w 0x86410bc2170536 0xd0c19e832304a6 0x1c2c1ae49c5967e 0x24a457985269453)) (q (w 0x10ec5104a8b922e 0x2a4422d4ad9887a 0x16f257dc13b15e7 0x2d861ee8afd8466) (w 0x186c3318665056e 0x13442424b638c2a 0x126c2ac84ff158a 0x198c334861d0c3e)))))))) (q (q (q (q (q (q (q (w 0x17d42f985950b86 0x199411689c6958b 0x1a4c34849c78cd2 0x1a4e18c89c48d23) (w 0x85e14d82170571 0x271614182790431 0xce25b2c1070d05 0xa5c4244b678652)) (q (w 0x7242a24b698c1e 0x27ba5b5c5190b8a 0x103c1d649ef89aa 0xb1409b4b6d8812) (w 0x19143384b6f83de 0x16f4310866696e3 0x2cd40498095057a 0x16642f54b3582d2))) (q (q (w 0x2dd630f848096e7 0x2dde27d85e90cf1 0x2de609b81e50599 0x17a45b684d516e1) (w 0x19cc32386dc96e3 0x17a64f785e916da 0x2cba5bdc1c916a1 0x2dfe3268b7d8536)) (q (w 0x7ba5c0c33f138a 0x288a5c1c139058a 0xb1c0cf8b85852e 0x2d543394b8783da) (w 0x19bc2834b558bd6 0x2b6422b4b898be6 0x2e2e27e8409081e 0x10ec32280c50e39)))) (q (q (q (w 0x81c36e86b316da 0x19c0988b8a818b 0x6140f54b8b80d2 0x35c5114b8d830e) (w 0x2dbc0cc819f038e 0xbf25c7c1f103de 0x8640a8829d0c96 0x29405188a70f56)) (q (w 0x24404a8093013e 0x23e442880bf017a 0x13b42258a389723 0x10a43d54a398c96) (w 0x18c5c88b93883a 0x2e5e3578798972b 0x2e66226812101a1 0x2e6e0748151053a))) (q (q (w 0x2e4403f8073114d 0x27143f04b91880e 0x2e0a5cec85111f2 0x2e425c1c6d10d5e) (w 0x2e4641083291736 0x2e263af87991711 0x2e0c5caca391729 0x20841948b911712)) (q (w 0x10545c18b889723 0xbc438e4b8380d6 0x1a2c5c78b6d05de 0x35c0e381c315b2) (w 0x2e2c5b781ef01ba 0x13f427d8409081e 0x115c09582c885df 0x13ec33a89150c16))))) (q (q (q (q (w 0x227c15e42f189fa 0x288244fc0d30256 0x16a2510c19f0b32 0x115a2d4c6ff0f06) (w 0xbcc0a7849d0876 0x1b6c35983090c8e 0xb0c34480050e06 0x70c44f8137020e)) (q (w 0x6540cc819f038e 0x193c15181f103de 0x288a002c6af0dfa 0xa5c14c81c30436) (w 0x2e5416482cd12ae 0x21440348067025e 0x229447c88f7109e 0x41c2e58a20829f))) (q (q (w 0x4dc4f785f50be6 0x1cc444f89490f26 0x140ca81c70e56 0x1abc0a781f103de) (w 0x229447b884f0dfa 0xb0e0be87e11042 0x37406b810b0d15 0x4d2179c13b0272)) (q (w 0x1a2a184c10701ae 0xbcc44fc06900ce 0x136c1d642f38612 0x2db428485070946) (w 0x140a5b7c2f31443 0x13544f78b8992ca 0x172c1d64b8f893a 0x1e4c2fa85f30b32)))) (q (q (q (w 0xbcc5b78b6d0eb2 0xa5c08382c896df 0x71c0e186dd0d16 0x7c40f7819f0332) (w 0x2e7e14c82c8972b 0x227c5ca4ba1820e 0x2884347889f9742 0x1aac35489230eae)) (q (w 0x2dbe5c78b6f0d4a 0x31406e819906bd 0x115c22a85cd0e12 0x19e438f81f10c8e) (w 0x103c5c58675122a 0x27bc27e84fb0812 0x127426a8502818b 0x1b440a7800489f7))) (q (q (w 0x229447b884f0dfa 0x160be87e11042 0x31617886f30189 0x23bc31783811589) (w 0xca40ef8b550b8a 0x53e3e387990ebe 0x53c17880c50df5 0x23dc42780050f8e)) (q (w 0xca44ab8283114a 0x5f43f088211702 0x2db2002c85111f2 0x2524161889f13de) (w 0x1cd439586fd0da2 0x255c1418329000a 0x5f441087e11702 0x23e447b884f10a2)))))) (q (q (q (q (q (w 0xf742de4005914a 0x19344e380c58cc6 0x2e445ce828304f2 0x21442f18b830fc2) (w 0x2dbc472800511f2 0x229447b884f000a 0x1844164400591ca 0x22ec00288ca829f)) (q (w 0x34c0ca82bc800b 0x288627d8a208587 0x1aa409d82c303e1 0x3fc2304a27944e) (w 0x11145aac4cb158b 0x1b543a484ac96df 0x2e2e0e485469707 0x264a5c7c37f0739))) (q (q (w 0x4042304b91898e 0x13bc27687aa972b 0x145b788ca9747 0xd4425a8b94800b) (w 0xe0c1bd81210f56 0x2e8c428847b08fe 0x2daa5b7c4451722 0x2c2a4d7c5c5135e)) (q (w 0xc940024b958a32 0x2e9630582c6800b 0x26d25b4c1e116d1 0x13fc2e586470946) (w 0x2e9e4f786790cea 0x2e125d4c1c70595 0xb3416480dd038e 0x2fa5bccba116f2)))) (q (q (q (w 0x2d3a5c2c09100fe 0x107405f4b4f80e6 0x24403f800d1757 0x2eb42668b34975b) (w 0x24c05b4b3581f6 0x2b625d8c09f175f 0x115c22d835906b6 0x103c2844bb38216)) (q (w 0x79e0f3813a976b 0x6140c585271079 0x2d960858b64976f 0x2dc42f4832b0db9) (w 0x27c5c980bc8bd3 0x23e459a88a700e6 0x77c4108a391736 0x9c43f082670bc6))) (q (q (w 0x48c4cb4b358632 0xd9c07688a7132f 0x2dc6222845f08c2 0x232a5c9c9490d49) (w 0x2eca002c005166a 0x2de427c84db0256 0x2ddc137826b174e 0x2dde2cb8524966b)) (q (w 0xd1c1a688951152 0x2e9e252850896f3 0x16142c5865511f5 0x2ee631f8b229767) (w 0x1a1c5ddc7010609 0x12945454bbd85da 0xbbc1784bbf8b2e 0xbcc51042ef971a))))) (q (q (q (q (w 0x194c2c58bbc85e3 0x11145624a218cba 0x2f062c58652977b 0x11f24ecc12313b1) (w 0x190c32b4bc389de 0x2f1e3138460978b 0x13fc2f5866f1669 0x1abc37e88a511ee)) (q (w 0x26243d689490f72 0x1d6c3da87930f66 0x9ac4278a210f6e 0x2394252859704de) (w 0x2cd615180051206 0x2f265c28b4f114d 0x99c5e484071669 0x20845cd82710fc2))) (q (q (w 0x2e6c5e44b359196 0x142420388211797 0x129413887e104ce 0x24a45104bcd9206) (w 0x129459a8bcd0eaa 0x165c465884f0546 0x9ac002890311ca 0x12dc3d54b3584de)) (q (w 0x2f245b8841d0852 0x99c27f84d11736 0x2cd445d82710fc2 0x1edc3ad88cb1042) (w 0x9bc135884f1442 0x1448188e50b2e 0x101c5e44b718546 0x2ef424d8b70979b)))) (q (q (q (w 0x232c4108b9b179a 0x22ec13887e104ce 0x165c5284b35966a 0x3b4418852494a3) (w 0xe0c47788a70a32 0x20c622289510702 0x26243c982ef0be9 0x1bf435786d11292)) (q (w 0x1eb43d987b50f6e 0x229447b8a510f72 0x1a9c17942ef8b2e 0x19045b6884f177e) (w 0xc125b8c8a511ee 0xbb41518b710332 0x19045b687050cba 0xbbc54388f70ca6))) (q (q (w 0xc1648188a50b2e 0x229447b884f05e1 0x1ee43db86af0eb6 0xbbe48182ef060a) (w 0xbc60908123114d 0x18bc182c4811042 0x20c42f685c511de 0x1ecc3da876b0f26)) (q (w 0x22ec222895114a2 0x23942cb88cb05de 0xbbe59a80051206 0x126c2528bbd1175) (w 0x232c48182ef0cbb 0x90c3394005800a 0xd1c22a42ef8482 0x170c30047058696))))))) (q (q (q (q (q (q (w 0x4e402481ec9063 0x2cd636886af00ce 0x161436a877f0b4d 0x8fc5d282ee96e3) (w 0x1a1c37042ef8482 0x1b54393427584ea 0xcac16346e1882e 0x18bc1c0847a8e4f)) (q (w 0x169e11085a6977b 0x149a393c2970e4d 0x8fc1664bcd8b12 0x16145e04bcf8482) (w 0x61c0c281ec9783 0x2f4e025854697a3 0x8fe121823f16a1 0x90e03480dd0275))) (q (q (w 0x115c22d835915b1 0xfc42a14bd58e0a 0x1245e943f187da 0x2f5e1e2835c97a7) (w 0x105a5ecc5190a49 0x12b21d4c3ab0752 0x1b7c341874b01ae 0x16cc4ab43ab8e3e)) (q (w 0x169c36e8784882f 0x161c3384bdb8b0a 0x191c33a4bdd8b16 0x2f8618b82be97bf) (w 0x153a5f1c3cf0a49 0xfac3384be58702 0x2f325f3c4db0a0e 0xf41a74bcd8b0a)))) (q (q (q (w 0x2fae2d981bc97d3 0x19c59a82c30275 0x19c54c42c38d5e 0x9601281ec9533) (w 0x3400b80130ea1 0x67c03481f0966b 0x2fbe222898097db 0x4d25f8c1e30595)) (q (w 0x1b3c0f84bf38d5a 0x2bd25fac13b0d9f 0x2fa257ac31910aa 0x134423e4be9831a) (w 0xf141e4868c97ef 0x4141b88bf68d1b 0x2fe617382c897ef 0x19ca5fdc4db0ce9))) (q (q (w 0x108c05d4bfd8c8e 0x255c5bf4423814a 0x9ec3ef87c90432 0xd423e4c285051a) (w 0x1e0c2d24b7f802e 0x1e2c2e94bff8dfe 0x194c2ca86049803 0xcfc20b86049807)) (q (w 0x340098764882f 0x19d2602c8c7002e 0x191c33b4c078f8e 0x302625c87aa8cef) (w 0x10d45e54c0b899a 0xbc45d1847c981b 0x149c303865a981f 0x245c110821d043e))))) (q (q (q (q (w 0x2a240f6465b9252 0x2a2628c81c90a52 0x168c195832d0db9 0x248c3478653113e) (w 0x1a9c35286ab1252 0x1dcc0f64c118c7e 0x2dec2ca88308ee7 0x198c32587aa9063)) (q (w 0xcfc4ab85b3012e 0xa3447c88511206 0x194c5058524812f 0xa346064a0b878a) (w 0x23fc0358c138fc2 0x303660688fe982b 0x2b041d682f31175 0x4e432981050b42))) (q (q (w 0x1d7c3aa86af1252 0x305e45288f7109e 0x22ec1ad80dd15f5 0x41c0858ac10d06) (w 0x3066452884f020a 0x1b6c19582970591 0x3044491865b179e 0x306409c86a70d4a)) (q (w 0x213c38f83ad0dfe 0x303260dc8a511ee 0x306c20887e1051a 0x18fc47f8c170a12) (w 0x16845054c0d8cba 0x67c3b985469417 0x41c085868b06ee 0x1b6a3b9c1c90a32)))) (q (q (q (w 0x196c5e782cd0656 0x1a9c3528c111246 0x1bfc38687730272 0x196e0e4871f075a) (w 0x196c2d08a0b1255 0x303431788ef0a32 0x23dc427863f0cba 0x101232dc8cb114a)) (q (w 0x1764056837b0836 0x193432582190f56 0x19a433285b10b66 0x1212495c8f910a2) (w 0x11543d5843706f6 0xeb41e183591472 0x25d409c82f3020a 0x213c3af87550d5e))) (q (q (w 0x2da25e7c8a511ee 0xb3444f82c90386 0x1aac48b89230d1e 0x306417986a70d4a) (w 0x23dc427871f075a 0x654399489f914a 0x198c15e84550b2a 0x1cce30f8627086e)) (q (w 0x25d4491814f08a9 0x41409c86a70d4a 0x1eac1bd8733090a 0xd6457d80d31472) (w 0x2dbc45d889f0786 0x9b40cc86ce829f 0x1b841d689b505e6 0x1f843e48bca8d9f)))))) (q (q (q (q (q (w 0x142420386cf0822 0x2f3c0a7832b065a 0x23dc4278b6f1176 0x126c26a84db114a) (w 0x134441083191256 0x19bc5bd414f91fe 0x1a9449189eb059a 0x1dca367c1c90272)) (q (w 0x1cce38f83ad0e1a 0xbbc10e866f170d 0x252451381ed16f6 0x1d5c37e86d113d6) (w 0x724284875f0ea6 0x1dce367810b020e 0x1f843e4c28d067d 0x1b3c39987730822))) (q (q (w 0x198c47785b312ae 0x53c30a861b0c5e 0x240c18c892b0936 0x23dc42788510cb6) (w 0x136c26888a511f2 0x208446588ff09aa 0x240c18c892a829f 0x105a32dc49b0cba)) (q (w 0x53a20bc28d086a 0x232c4728821182a 0xfbc2a3414f800a 0x1b3e0e4851916f6) (w 0x194a399c4451779 0x1d4c49489eb1062 0x18fc32e85030eaa 0x20c65aa89028ee7)))) (q (q (q (w 0x111439988ef0ee6 0x1f8421a828d11ca 0x1b6a44fc8ff00d6 0x1a242d1832b065a) (w 0x19c2495c6530cea 0x2524513c6030b86 0x140c47787530aca 0x1dce31f865d0ee6)) (q (w 0xa6c01d803d0579 0x16cc2d8821906de 0x180c302839f0bae 0x2f257dc5650702) (w 0x192c10c87ab014e 0x19942d985b10c9a 0x23e4428849b0cd2 0x1c641bb40a7851a))) (q (q (w 0x27ac17986cf0a8e 0x14643af87530d5e 0x1dd42a34b698392 0x146437083770d1a) (w 0xea639483a90e32 0xf944108097017d 0x25e4818319051a 0x35c353897517a9)) (q (w 0x25c1d4868b05e6 0x7240538b690a02 0x240c18c8afb11de 0x227c04bc8bb0ee6) (w 0x23e447b884f10a2 0x232c0a788e5114a 0xa34033806900c6 0x23fc03587e1086a))))) (q (q (q (q (w 0xdc423e40a7800a 0x27ac09c8547020a 0xbce3af87530d5e 0x1eaa1d4c65d0a05) (w 0x1854325847b06f6 0xdec60788208d1b 0x1a3433284b50f56 0xea448183191722)) (q (w 0x23bc28c81c905e6 0xbce22289510e66 0x2a6418482431255 0x1d4c35789291292) (w 0x19741d4875f0eaa 0x229447b884f0c7e 0x153c12e82188613 0x16cc30e864d0aaa))) (q (q (w 0x1eaa32ec6690cca 0x112c266854f0baa 0x4e408284850c46 0x1754604468d8c5e) (w 0x1b8630286030b62 0x19342ab85f70cc5 0x9ec0f782190382 0x14022fbc267050a)) (q (w 0x17dc3ab86e1080e 0x1a3435586a90d1e 0x15941c0865d0936 0xc6447c88510c5e) (w 0x2da43578a988a03 0x208432d85030ebe 0xc24481850111de 0x229442782f31176)))) (q (q (q (w 0x239405388ff1196 0xe8a053c14f000a 0x14062b282f38702 0x232c22287731061) (w 0x214404b8435051a 0x229447c88f7109e 0x18c465814f11ca 0x10d4146806700d2)) (q (w 0x1447f806b0fc2 0x11144a88304812f 0x1eaa182c3810c5e 0x20822fbc41b084e) (w 0x198c2d8865b9746 0xa1413d82190c9a 0x197424885f70dc2 0x22ec18489030632))) (q (q (w 0x18bc2b28381060a 0xea2182c8f910a2 0x118c48180d314ca 0xea622283611722) (w 0x140c3af82c316d1 0x198c33486210936 0xc2448183190b62 0x20845d183a91176)) (q (w 0x213c04b830511de 0x53c05388e5114a 0x25e465800511fe 0x2f22053c0910175) (w 0x304c410414f886a 0x232c47f809702fa 0x19343314005800a 0xb0e5c48910812f))))))))) (q (q (q (q (q (q (q (q (w 0x2fa2182c63f14bd 0x3fc23143098026 0x16c637e877c8753 0x197626d84d50dfd) (w 0x1a3626d84d50e3d 0x1b862ea837d0aad 0x17d2394c9a50d91 0x98454047578b2e)) (q (w 0x1dce5948b2715c2 0x1422418c4a50a05 0x9ec10c489f8822 0x63415b492b850a) (w 0x242c28349518322 0x1552532c13b134b 0x2542570c4850c46 0xe0c5bf4afb862e))) (q (q (w 0x4c3b14b2786f6 0xd425b4c8f5002e 0x19043294b6f81da 0x2e1e0aa816096ff) (w 0x2e261bd84ef08f5 0x2f2e4e6836f0741 0x15542a7825d03b1 0xe8c018839a979f)) (q (w 0x30361b7839a9813 0x115a608c0ed08c5 0xae2609c50312ee 0x7240f548ab9156) (w 0x2c5617f8b14982b 0x17b260bc5b10599 0x1e4c2938b5103c2 0x306e22683529833)))) (q (q (q (w 0x259628189650ce1 0x17aa60ec63f0b8a 0xb5431b45e98bd2 0x14610c62d183f) (w 0x9f405180ba9847 0x309e16a863a984b 0x30a6002857b000a 0x198c4558beb056d)) (q (w 0x7b25f5c6150c36 0x18642304c2b8de6 0x1294456863901fe 0x29b44614c2d8936) (w 0x194c3d689eb16d6 0x30b631f8597185a 0x9bc3c687c30bd1 0x2c144f58b1904d6))) (q (q (w 0x165c0e485c516d6 0xb542b48c2c8bd3 0x23242f488c3000a 0x223446288c11852) (w 0x177a2f4cc23106e 0x2d8c31b4c2d87ee 0x30a42f488cd0632 0x160028c2305aa)) (q (w 0xdda1f8c3f10a0d 0x1c3c3c145e9809a 0xb2a611c5a506be 0x1a245b28c29839e) (w 0x150a617c6db0dae 0xfc4618c3eb07ce 0xd6c06e845a87e3 0x33606681589867))))) (q (q (q (q (w 0x13ac61ac4190a25 0x171431f8954986f 0x5d412f80ae9873 0x1c943df40af82ee) (w 0x171431f8aca9877 0x30f61fc838a9597 0x27d62cb863f13e9 0x30fe04180f50295)) (q (w 0x310608b811b0e8d 0x143a621c52d1059 0x4744c64c458936 0x2cf60298b3c931b) (w 0x11ca623c0310e8d 0x312628187531242 0x5ca625ca310f7d 0x27a43314c4d8146))) (q (q (w 0x27a6533831f067a 0x18e2627c07706a5 0x46c0a44c518aea 0x315608b874698a7) (w 0x52a5f5cbeb16c5 0xd7a62bc14500a2 0x199a62cc67d0e16 0x6d429b4c5b8b72)) (q (w 0x15342a84c5d8b5e 0x147429b454d8a9e 0x1654203860098bf 0xc344e28a668c03) (w 0x29165228502861b 0x18ac2ae851d0a99 0x318e087847298c3 0x150a632c0df08ad)))) (q (q (q (w 0xd0a633c47712de 0x14645bb4c69938a 0x25be4b7854696ef 0x2b9c3ddc7bb0bd5) (w 0x111422f4c6b8b8a 0xc361868b2898db 0x117a594c9c50671 0x27ac56f4c6f86ca)) (q (w 0x10c43024adf9242 0x31ce574867298e3 0x312263ac5190a4d 0x31de24f84d3087e) (w 0x115a63cc4310a25 0xb1a246c489091a 0x11d263dc1870312 0xb444d04c7d821e))) (q (q (w 0xcf417b89ce9343 0xa441554c7f8686 0x320e0aa880e9903 0xaac5f9cbf30ddd) (w 0x321e31f8724990b 0x322622f803b08c1 0x322e37c8b190a8d 0x285a579caf30269)) (q (w 0x12943824c8d8102 0xbfc48e88708e0b 0x323e31b866505aa 0xafc15c829d17d1) (w 0x32461488c8697d3 0x31f2630c5c318c1 0xaaa649c34b0692 0x10c42854c9593aa)))))) (q (q (q (q (q (w 0x3f41b384668a17 0x32407e8344992f 0x326e1be854e9933 0x143264ec0ad02f5) (w 0x2f9264fc4e70832 0x13a44074ca18c5e 0x32960a883449947 0x329e00b800d0689)) (q (w 0x18fc3cd4ca9883e 0x32b60a8880e9957 0x50a657c0830295 0x18bc2404cb18106) (w 0xd341a38a429967 0x32d61b284629487 0x19a265bc2330375 0x32bc1a24cb9863e))) (q (q (w 0x26063178980995f 0x32ee1a683491715 0xafa654c42b1951 0x13ac64e4c7f98fe) (w 0x30366048c0c993b 0x1d0265ec31d0cc5 0xb8c4dd47d18fa2 0x33062b48898997f)) (q (w 0x1db452185751129 0xd1c1a584550e62 0x2b5656a87709987 0xd341a5863d0f35) (w 0x5a40158142998b 0x3ec63f402b81de 0x33e18f80cf05aa 0x18d263fc2d51155)))) (q (q (q (w 0x27a442c86151986 0xbdc129815914d2 0x132c4448343067a 0xc7c44e882f0936) (w 0xcf412989c685ef 0x1994326815914ce 0xc7c44e882f05ee 0x3314395845885ef)) (q (w 0xa441a3834b01be 0x5a401b846494d3 0x29a44444cc59932 0xd14332861f198a) (w 0xbdc17087ef063e 0x331e5af888c998b 0x116439589211926 0x132c44480df1986))) (q (q (w 0x1fbc42c8cc50936 0x21c417b82e105be 0x227418f80cf18fe 0xd1464183470696) (w 0x1a543b840cf914a 0x320e316847e85ef 0xaaa661c2db0571 0xae2662c79b0dce)) (q (w 0xb844db4cc985aa 0x333639286f49997 0x33a667c56914a5 0xb8465740cf995a) (w 0x2162657c8a51932 0x1ce2668c8991976 0x21c463e8291190e 0x11140ae888d18fe))))) (q (q (q (q (w 0xd2423184670c4e 0x22a41b3834d0696 0x32bc3f783451932 0x57665688a5019e) (w 0xd16392829110e1 0x21c465282ff18fd 0x1e6c32b828f0522 0x22a41a6834b0c7e)) (q (w 0x12944f087b70e56 0x222445488910e0a 0xb840a24705901e 0x57438288a498ff) (w 0x2274654415d819e 0x2b9c57485428e0b 0x18fc1a683490b8a 0x32661488724990f))) (q (q (w 0xd2c3ba82d50689 0x21621a2c63f069a 0xd1465d8ca585be 0x18ca1a2c57b0c76) (w 0x2264654c62b0ac6 0x26bc44a4345868a 0x15d442c840704ce 0x18ec4b985130682)) (q (w 0x2c643e186730652 0x2c0444c85c50a86 0x22a431f834d0692 0x32b62ae8a52935f) (w 0x1d9c65d8b791132 0xa44392879b0eea 0xb7c16a885910e2 0x22a431f834d0696)))) (q (q (q (w 0xd1445089af195f 0x229406788a902ba 0x26be087847882bb 0x11c439c891716f1) (w 0x26dc31a888d0aba 0x321c44c862b195e 0xd14450815d09a2 0x22a4452834b0692)) (q (w 0xd244d740cf819e 0x328c446415d8696 0xa443a28a4b02ba 0x134431f834d0696) (w 0x2de44f68cba82bb 0x17423f434590b2 0xbec0ac405d88f6 0x15d42b489d90a3e))) (q (q (w 0x18b402e8497001e 0x1dc0a442fb888a 0x16041a288a08a3f 0xd162ba8cc10af6) (w 0xbee44e82fb019d 0x199a2aec3d90b79 0x189c19282bd02b6 0x21c40ca85950c3e)) (q (w 0x290c294852500ba 0x18b41a68347112a 0x18da4d7c57510b2 0x29a44384b7985c2) (w 0x4c2668c8f05aa 0x18b444e880f09de 0x18b466587ef0c6e 0x1a5448b89af092e))))))) (q (q (q (q (q (q (w 0x216465d877d0eea 0x22242b488990b02 0xbee067834505f6 0x26be316844500b9) (w 0x4a17dc2fb16bd 0x120423e83f50896 0x16c31683a3139a 0x48c242405380a6)) (q (w 0x29a62d58536939b 0x17aa029c0530aa9 0x18ca48cc5251232 0x5743f74c878ad2) (w 0x15ec218895d0a26 0x57458588a082bb 0xd2414886131632 0x57631f834d0696))) (q (q (w 0x7241388b051129 0x21643e785751142 0xb643b9863b1336 0x20bc0ae887105aa) (w 0x124c287415d913a 0x30dc5888013092e 0x203c44e815d1152 0x33c66788991122)) (q (w 0x21640e48a92819f 0xb8416f88710fde 0x18ec1a5834905aa 0xd2c1a48a1a82bb) (w 0x292c17d888d019e 0x160442c8cbb0ef6 0x226417d888d02ba 0x43c09c40cf999e)))) (q (q (q (w 0x124e2228b9085f7 0x272a24bc17d14d5 0x106c1d2461381e6 0x2a4e1c283a0905f) (w 0x19a2585c0ab02f5 0x13a44cb4c8f968e 0x32be212850c9947 0x592067c0cf1149)) (q (w 0x4c3824cc1862e 0x334e1b284668e0b 0x329a66ac44908c1 0x16ac04b4ca78026) (w 0x107c44e8704812f 0x335e275880e8e0b 0x16fa44ec89d194d 0x13944074ca78472))) (q (q (w 0x33662248cb4901f 0x116266dc4eb0a19 0x187c3304c95992a 0x33761e883d508be) (w 0x337e31783810aad 0x3292670ccbb1131 0x22642e2854b0392 0x32961a683490c56)) (q (w 0xd2c31f87250eea 0x2272671c291069a 0x2c74289880f19ae 0x339611b85be99af) (w 0x18ca673c4b30931 0x33a632788a5068a 0x339a675c4191139 0x33a406786150c32))))) (q (q (q (q (w 0x33aa674ccd719d6 0x15d42de4ced8962 0x199433082370bf2 0x18cc6768ceb0c96) (w 0x229467488a919ae 0x32ec4d685ee8bf3 0x22843e782710b8a 0x165444e87050842)) (q (w 0x101c06786610932 0x1864315889919da 0x33a445485f90c2a 0x22722f7ccd7114a) (w 0x17bc2fcc3f5101e 0xb7c45245ef99ae 0x229431b85ef10b2 0x126425888a88f9f))) (q (q (w 0x25cc438889d19c6 0x335c06782d90832 0x186430a85ef10b2 0x1c1224cc8a50f9e) (w 0x33c24c88a119ce 0x1f3c30c861519ae 0x335c2128cd70bf2 0x16042b48cd0819f)) (q (w 0x324c00244999632 0x33c44882db0fde 0x17be18c8bea819f 0x290c43880cf0c6e) (w 0x32ec1a28775122e 0x15d442c8899112a 0x126439e85810ad2 0x2c646528972819f)))) (q (q (q (w 0x33c3198c930e7a 0xd1455e87ee868b 0x32943194345819e 0x18ac6704499819e) (w 0x1cf458c84990c6a 0x33c4ae87ef1926 0x33c663834510b2 0xd163c985f0819f)) (q (w 0x2f3a24cc44d1301 0x15a41c0862d00a6 0x17e64b3867880a7 0x18ca382c51d00a5) (w 0x33c45087cf8af6 0x22c15d47ef8c5a 0x57431588988577 0x1fbc446857b0c66))) (q (q (w 0x270a067c0cf1142 0x25405f415d81e6 0x4da407c42f0fdf 0xfdc2fe48959522) (w 0x132c22f489d8c0a 0x33e06788a49143 0xe72521c3650735 0x47c23e807707ea)) (q (w 0x2af60f182cc9523 0x31b2649c3850a9d 0x112c23f4ca586ca 0x331e12b85e09977) (w 0x32de29c8cb70a69 0x10c41d24cd18c46 0x295e0698a5699af 0x117a670c0e719b1)))))) (q (q (q (q (q (w 0xecc2784ce3897a 0xaee15d814699d3 0xbf2675c2310375 0x1fc1ce4ced82ae) (w 0x30241ec836e99df 0x24fc1654cf18736 0x3400b875c99e7 0x306a45bc8b70026)) (q (w 0x18bc23e847f0712 0x38c077875c9837 0x33de12b85de99eb 0x33e60d8829b056d) (w 0x2fba351c2770d45 0xcb44da4bef8c5e 0x18fc4974cfb8656 0xf40dd4cfd894a))) (q (q (w 0x14dc29a822f19ff 0x26c4330861d1a03 0x10745ab4d038b56 0x129431f896496af) (w 0x364070868a9a0b 0x2a162528a849a0f 0x3400980170f29 0x109400947ff8ffe)) (q (w 0x24fc1644d098832 0x342e4908923021e 0x2da217ac2f50431 0x195a5b4c8f5001a) (w 0x2cbc3514d0d8606 0x343e312861d067e 0x692688c4bb1325 0x1a2436081131752)))) (q (q (q (w 0xde2689c6db0dae 0x13645014d1587ce 0x292c26c89129a2f 0x151a68cc2cb0df6) (w 0x165c2934af795ee 0x34762bd884a9a37 0x20f24c7c98f08e5 0x1ac09d4d1f8a52)) (q (w 0x2cfe0788b3e9a43 0x3472691cb190a89 0x62c0c385450b8a 0x13042de86629a3b) (w 0x4c00b87069a4b 0x43c1654707801a 0x34a637e82ca9a4f 0x1364530ca6108e5))) (q (q (w 0x2a3e0da8a8e9a57 0x15a4696cd1d1081 0xb2c37c8b191a5f 0x309c0c48187021e) (w 0x34ce18c83429a63 0x1be43478b8d04ce 0x1f9c16d82d9104a 0xc6419e42d99a62)) (q (w 0xb6c16c8c7b0652 0x20da16ccd310fce 0xb6616a82d9136e 0x2862698c4451969) (w 0xb644274d358c46 0x2f9628e8be485b3 0x19ca5accb590a89 0x34c5384d378dee))))) (q (q (q (q (w 0x34ee2688ae69a73 0x18ac696cd2d0c75 0x149a69ec9eb0c6e 0x6142cb8d3d0ece) (w 0x15d431d4d3d8316 0x34fc69e883c9a7f 0x212a16cc2d910a6 0xb6616a82d91336)) (q (w 0x34f631f84d915cd 0x349e0c481871a4d 0x2cee0c581871675 0x350631f84d90ce1) (w 0x213a6a1c4a5128d 0x41424242d985b2 0x20f42cb8bb69a8b 0xb441858cf89a8f))) (q (q (w 0x18c61582ca8617 0x61c0a2814b020a 0x212a615c1850312 0x15f441e8bb70b2e) (w 0x12dc3834cf98aee 0x3502383c8450992 0xd942324d498b86 0x32d41ab8d1e9a97)) (q (w 0x34c0c5818508c6 0x6243928437055a 0xb64414818b030a 0x18fc48b89d11066) (w 0x347c37a8d269a3f 0x1f9c170884e9a9b 0xf5429a4d4d9a9a 0x18ac59d88409a9f)))) (q (q (q (w 0x2cec69786389677 0x213c6a68d1f0eea 0x18ac2b186389677 0x1dd459d884b1a5a) (w 0x2cee4278d4d1a3e 0xab406982e11855 0x351c41287710d2a 0x6140c485750b02)) (q (w 0x20a44ae857b1096 0x349a615c84f05b2 0x20a40c28a7b12e2 0x1b9c54b497185b2) (w 0x62465582d91052 0x30ac3f384390316 0xbfc4f34b3b9676 0xf8411c85bc93cf))) (q (q (w 0x32ae04581409857 0xcea5dac4a31769 0x136427f4d1f85fe 0xca41338d1e9a5b) (w 0x31ec5c682a91a3f 0x62437e86d10d2a 0x34be16c8829030a 0x2104697877d1a39)) (q (w 0x213c2c08569104a 0x18544f488069a3b 0x21140c18d1d0c6a 0xb8459d8853109e) (w 0x60e42789710fce 0xbfc422c4cb0cc9 0x6140c486150552 0x60c41982d91052)))))))) (q (q (q (q (q (q (q (w 0x27443198b3b10a6 0xb843f38d270dea 0x187c23249718c76 0x2b4e0698ad293d3) (w 0x25c268ec6950ef9 0xbfc54f4d2f8b02 0x351e29382a90b2a 0x41403180d30285)) (q (w 0x1a541658bd1055a 0x6240c386fd0da2 0x209416c8829030a 0x18645bc4bd19a5e) (w 0x99c17083409a9b 0x1a3c63d8b8d0652 0xab437386ed1246 0xd5c6a6846301a6))) (q (q (w 0x6245e887710a52 0x60c419818b030a 0xb644148d2f104a 0x274448b8d4697a3) (w 0x2f443f38d270dea 0x20a40c581850312 0x214c0c1883305b2 0x15d441e41839676)) (q (w 0xcf20c1c9710306 0x60c427497185ba 0x2cee1fa85148307 0x286a256c3c70959) (w 0x2f465f383e70c12 0x2d7a5f3c9d508ad 0xb7c31d4c7b8af6 0xe82697c57d1a4f)))) (q (q (q (w 0x2d7c41b4d4786e2 0x2a5c4144d4d8306 0x15ec6a64a9785b2 0x11845c487069aa3) (w 0x624156880701a6 0x20dc222862d030a 0x62616c88290306 0x210463a85e716f5)) (q (w 0x2d7c2ba8569107a 0x212c0c18837030a 0x1b9c4f58b8d1aa2 0x624376876d0d1e) (w 0x20dc16f82f88313 0xb660c488250306 0x14a442983571141 0x15143ba891719f2))) (q (q (w 0x15ac41e88410b8a 0x62441282d90aee 0x212c0c58185030e 0x60c41b84451aa2) (w 0xb6625286908313 0x18b4383c2df1375 0x1512403c183106e 0x15a45db88410bce)) (q (w 0x6140c381eb0aea 0x27ac6a8884b0316 0x1bb43b6868f0dce 0x6166a68807104a) (w 0x60e0c18ccb106d 0x20cc0c18a970fcd 0x12620c1c1850312 0xfdc2f041858232))))) (q (q (q (q (w 0x281a0c3c5fd0c0a 0x1304647418984ce 0x1a5417f82a88317 0x1f9e18f89d28933) (w 0x2b9a403c2ff0685 0x60c427482595d2 0x146e1a6851a8307 0x1c8a38ac34d0e29)) (q (w 0xf84653434d869a 0x20a62228c828e47 0x33722a6c62b0a99 0x16142d4483387a6) (w 0x20de1e38a0a8b53 0x155a41ec1931a1d 0x340a2a9c5530c2e 0x164441e45578ade))) (q (q (w 0x210618f8b80907b 0x212e43680890fc1 0x213e4368079114d 0xeb2429c0c715e1) (w 0xc22450c49d0946 0x25044e04309802e 0x5a24ddc4cb01fe 0x282e33489d39856)) (q (w 0xb9c0618bd31445 0x7ac15682a90482 0x1b4434a8a410596 0x60c0e482910dfa) (w 0x7ac10f82a88483 0xa4436886950482 0x1ca40f542418392 0x2dec0e4823f049a)))) (q (q (q (w 0x2f4c0618688847f 0xab429482cb004e 0x1b244e889171246 0x146406782910d96) (w 0x30e0c181c9033a 0xa4434a89870481 0x10f43a14241819e 0x169c344835d0c82)) (q (w 0x212401083cd0bce 0x9043b885290a4e 0x30c0f681eb008e 0x1b6c343870f0efe) (w 0x7242a386cf019e 0x674148823f0a32 0x1ca60c18b7b0b0e 0x110e32484430e85))) (q (q (w 0x190c1ae8ad90e85 0xf3438f8b710e12 0x10ec51448498306 0x192422187430cfa) (w 0x179c11087291092 0x1dc42948527079a 0x161c36780cf0482 0x7b402381eb16f6)) (q (w 0x60c28c81c90a8e 0x110e1a6879a8483 0x7b22f3c1a30559 0x31620e5c1cb00ce) (w 0x72416546498306 0x1d0e087895a8d9f 0x212632584b91381 0x19a24c3c6150c65)))))) (q (q (q (q (q (w 0x24846794a2387b2 0x10cc28a4a979246 0x1104084847495e3 0xab417b852896e3) (w 0x4d449b89129703 0xb9c17482c6971b 0x28fe51f8544976f 0x11ca59ac8e11669)) (q (w 0x12fc28a4bd38212 0x16c41654c598862 0x2dbe0808b6e9907 0x19241d684a108a9) (w 0xb2a647c1830d16 0x1152653c1110532 0x24a44ba84a914f2 0xb5e16b8caa99bb))) (q (q (w 0x32ae08c80e50289 0x143a67cc4d91195 0x130c2884b3b9676 0x245c3d04d038856) (w 0x17cc11085a89a1f 0x259c57345a98bd6 0x97c11a82f492cf 0x5dc0ba816302ca)) (q (w 0x14402a847c846b 0xf342cd89b484bf 0xbd60c185290a4e 0x2bbe317838115dd) (w 0x19c2677c36719dd 0xde26a6c64509ba 0x137c4da4d518e32 0x11926a9c18309ba)))) (q (q (q (w 0xf1c2814d558c46 0x60c3de4d578a0e 0x2b8e0c18ae28f7b 0x1a0233ec1830cf9) (w 0x60c56c46818306 0x1a2e0c1868a95b3 0x1a22341c1830d05 0x60c36d46898306)) (q (w 0x1b760c186dc8db7 0x1a1a36bc1830dad 0x60c36946878306 0x81e0c182068da7) (w 0x28825eac18317a9 0x60c4da4a218306 0x9d60c18274936b 0x2f6a1d5c1830755))) (q (q (w 0x60c5b24bdb8306 0x30be0c18c2e96cb 0x341a67dc18319f5 0x60c6894d078306) (w 0x38c07788a68307 0x1a2436281d09a27 0x12b436f874a8d8b 0x1b7e2af8be4895b)) (q (w 0x217a3a5c6890db5 0x17fa5f2c8c1033a 0x8a42ff4d598bc2 0x17145ac4d5b8466) (w 0x19f434c4b598a32 0x2e326afc06f1abb 0x4c3ce4b8d821e 0x235646a8017001a))))) (q (q (q (q (w 0xd0a6b0c68b0759 0x183c2a24d639592 0x1bf46b2c9eb0596 0xcb469b8a409acf) (w 0x288a69bc1cd0ba2 0x6741564a2387ae 0x5a26b5c2911ad3 0x12aa6b6c239046e)) (q (w 0xcfa3a4c6d50e92 0x119a6b7c237045a 0xe726b8c36701ee 0x35ce1b38467005a) (w 0x14da17ec62505f9 0x35de0ca8d758aea 0x35e6148810f0591 0x164e2c685930cc5))) (q (q (w 0x1f7e3ef828d11e9 0xae45f486271681 0x324a5a0c0f918ae 0xde25f4c5910b1e) (w 0x2732649c71f0e1a 0x186c4554d7b8712 0x35f607181449157 0x19ca6bfc1c91481)) (q (w 0x18fc49a4d8195c6 0x27d26c1c949126b 0x35dc0f54d858b8a 0x18ea6bbc5910b1a) (w 0x309c67f4d878ade 0x83c2b785350a6e 0x14d2613c5910b1a 0x309c47c4d898ae2)))) (q (q (q (w 0x362e3578136984f 0x164a6c6c62d18a1 0x364647e8d8f863e 0x19c26c9c59f1369) (w 0x2524165854917ee 0x35dc364892313d6 0xb5444081c90522 0x35da5fbc5c5136e)) (q (w 0x72414882cb0de6 0xb543ff8881021e 0xefc1dd83b505c2 0x18fc5fb88c71a7e) (w 0x23d447c886904ce 0x1e5a463c8e1184e 0x231c6c847698ed2 0x89c18086da8f2f))) (q (q (w 0xaa429380c3047e 0x1b244e8891713d6 0x23f40ce81eb0d96 0x164c44081c90522) (w 0x160c133833705aa 0x30e43487970a32 0xaa419582270e51 0x248c4e882911afe)) (q (w 0x245c29386c913d6 0x8fe28c819d0d96 0x67460a879710d2 0x160e434879704ce) (w 0x3012463cad50a4d 0xed41dd83bf136e 0x164a061c8f90186 0x2b5610a88fd15ea))))))) (q (q (q (q (q (q (w 0x2b545828b130c75 0x1e5c13388690392 0xb343378b5095ab 0x1b2449189eb152e) (w 0x724087806b03de 0x2b5656a88f895eb 0x6740e4823f03d5 0x99c56a888117ef)) (q (w 0x1f7a56ac8690f2e 0x23f457a81c9160a 0x220416985930ffe 0x30c56a83370b06) (w 0xed413388690f2e 0x23e2061c3bf0776 0x23e21dac0c305be 0x30e06183b512e6))) (q (q (w 0x30c1dacccf11d5 0xeee0878a968187 0x7ba1dfc10f08ed 0x1a2c6a8458380d6) (w 0x1f7e2cb85ec8f2f 0x23e256acbe903b1 0x33fc29a40c38186 0x16341078be98a6e)) (q (w 0x1104392420f8b22 0x309e38a8724982b 0x5126a8c11108e5 0x39c0a24d77822e) (w 0x2b5656a85509b2b 0x50c07780e306a1 0x88c11385269b2f 0x45634081149b33)))) (q (q (q (w 0x2bfa036cd5d00d9 0x1b5a57fc3750226 0x12843294d5d8d82 0x7241634d9b8c82) (w 0x367630d82b6858f 0x2b526cfc5c91369 0x27b43944ad58c56 0x2b524f6c19d18ea)) (q (w 0x8562c882150b1e 0x1ec4181830113d9 0x83c47085918b2e 0x2204434821511d6) (w 0x23d46c882d505be 0x16342c780c30bfa 0x1864309420f8c76 0x1636589820e842b))) (q (q (w 0x1ddc63a81e10a89 0x1dac60c41e1922e 0x1eb43d987b513d6 0x201c4cc458f8a32) (w 0x25cc43440c38186 0x23ac2c680c30392 0x363c47e86370c56 0x184e2ba88e08187)) (q (w 0x512061c20f0186 0x57c05d48e181e6 0x166c2cc89b482bf 0x23d64f58b6a91d7) (w 0x1fc649d893f0fe1 0xaa249fca1d15cd 0x8fc55549ed833a 0x1df424c8592943b))))) (q (q (q (q (w 0xa442c88b6b11fa 0x220416f8869033a 0x16341da80c305aa 0x346a061c20f0c26) (w 0x1b5a107c519033a 0x13641df43b596ca 0x126614982a8877f 0x163626d85cf0ce1)) (q (w 0x2b3a1aec0db06b9 0x1a1c3bf4593897e 0x1dfe06b81368c27 0x21a60cf835b0a51) (w 0x4d2440c4df0759 0x18bc36f48fd96ca 0x2aae0e3868a8dbf 0x143256ac1c90a91))) (q (q (w 0x71c3414b138866 0xc7c4834c198dae 0x363e24d8ca49a37 0x2db26c8c32b17f9) (w 0x36862818507093e 0x368e084810d0d15 0x190e32183010ca9 0x18fc5734da5936a)) (q (w 0x30e06188f89b4f 0x32e247cc43919b9 0x3f455a4da9898a 0xb5e07882d6956b) (w 0x2b9c6d5c6070a89 0x1c041834dad8b8a 0x129c44f4daf8d0e 0x36c60898682913f)))) (q (q (q (w 0x151257fc1cf15fd 0x1a0a6d9c245049a 0x44c3454db581c2 0x1a2c1ba84749b6f) (w 0x2f8c22a4db99b46 0x34542384be386b2 0x36f606787969b77 0x4da6dfc06b03e1)) (q (w 0x1340f64dc180ce 0x13142858a0a9b87 0x371e31e86709b8b 0x19226e4c3470c91) (w 0x843244dcb8796 0xfb40108a369b9b 0x5ca6e7c475026e 0x12346e74dd182a6))) (q (q (w 0x115c22c83cb1226 0xc7c6e2448d8872 0x10cc006809a9b8b 0x8e42db864b0832) (w 0xc7c332851102d2 0x373e06184c51b52 0x374e2b284310735 0x1b6a6eac42516d1)) (q (w 0x1dc3b04dd7852e 0x146a6edc0e51bb3 0x37761bc879b0e2e 0x37340e48a2d0c91) (w 0xbb6176879a945b 0x1e6a012c01d0049 0x17aa6e6c58b0b12 0x1b5a6efc3e707de)))))) (q (q (q (q (q (w 0x1c3c1af4de184d2 0x26a60cd89a89bc7 0x2f7a33bc32b0ced 0x65c4994bdf8656) (w 0x1826f2c19d0522 0x87c0f54de7813e 0x1e6a6f4c2c5060e 0x9ac36b4deb8a36)) (q (w 0x128438f4ded84de 0x9b46f04def8952 0x126618084989bc3 0x372e22b8dcb08b1) (w 0x2726f8c31f0679 0x182c329424b8496 0x37d616982be9be7 0x7b26fbc0471b85))) (q (q (w 0x37dc23a80490086 0x1e0634187808093 0x14ec675c03519d5 0x72433684429bef) (w 0x5fa221c2cb0592 0x17146f54df984e2 0x33c51b466b8cd6 0x14d26fdc0271bd7)) (q (w 0x19b43cd4dfd8c3a 0x37fe2ad85348cdb 0xa643368111173d 0x2e7e2dc81ba8cdb) (w 0x37fa700c1c906f1 0x30c10c4dff8a3a 0x27fe06189fe8433 0x299a4abc0c312ad)))) (q (q (q (w 0x30c5394a678186 0xc4e061831294e7 0x2892540c0c31501 0x30c5644a258186) (w 0x17ee06185fa9593 0x273a58bc0c3162d 0x30c00649cf8186 0x1a4e0618692801b)) (q (w 0x271a420c0c31081 0x30c4e249c78186 0x4e0618012938b 0x105a00bc0c3002d) (w 0x30c5d644178186 0x1dce0618772975b 0x2c9a495c0c31255 0x30c5944b278186))) (q (q (w 0xc36061830c9653 0x14a634c0c318d1 0x30c35140538186 0x1c1606187048d47) (w 0x8d2684c0c31a11 0x30c18442358186 0x30e0618d628613 0x1b40f287271bc1)) (q (w 0xbb20f2c0cf0d06 0xb043cd42ed852e 0x358e11281a68e4f 0x33ea6f0c2270b49) (w 0x45c3b04e03844e 0x381e18b8b169c0b 0x2eea704c00d0f3d 0x25443494bbb8d0e))))) (q (q (q (q (w 0x383600b87609c17 0x109420c8d09001a 0x5c00987889c1f 0x170c3014e11801a) (w 0x385618b89a09c27 0x5c704c0131c11 0x255c35183389c2f 0x3400b87469c33)) (q (w 0xc2c3268d249c37 0x9dc19186a3138e 0xc8e18c8d331342 0x3832692c60b0551) (w 0x21e2699c00d0026 0x195a706c7f701be 0x16e43314e1d9a4a 0x24c04a85bc9c3f))) (q (q (w 0x14aa710c1690cce 0x19409c4e238b2e 0x38c077879c80cb 0x38960a982188f3b) (w 0xc4c0b481650126 0x18840d88e209c4f 0x388619282b9057e 0x5fa714c41509fd)) (q (w 0x24844824e2b882a 0x8d60a882349c5b 0x1c6a717c3d5073d 0x4c70d471b8c82) (w 0x38c62e485f29c37 0x355c6d183e70759 0x4ac06e850709f6 0x268a1f3c34909b2)))) (q (q (q (w 0x38840d4809b0c42 0x243c15f81690572 0x388602b81769347 0x59470cc1531c31) (w 0xf7c143809a9c67 0x255c71981610672 0xc6459543df9c32 0x15e435182009657)) (q (w 0x8d2185c1b10616 0x9fc4ab4235822e 0x25c64b883430d47 0x1a2a0e8c6c703a1) (w 0x19ca363c0d701ba 0x5411a4e198b9a 0x25d428c8be2846b 0x13ac70b4e33922e))) (q (q (w 0x8941544e3589ca 0x38de6ef8796844b 0x69271cc41b0bc1 0x373c6e24e3b8446) (w 0xcfa6e7c0d31b8b 0x9dc5644e3d9256 0x39064cd88829c7f 0x21f2721c3fb0aa1)) (q (w 0xf9c2384e458ad6 0x10e4525875b1226 0x391e1138bba87cf 0x292c58c87c51b59) (w 0x15ac5364e498e7a 0x19c4630887c8ad7 0x254c5914a6d95ce 0x45c08d88a698c3)))))))))) (q (q (q (q (q (q (w 0x243c4df83de9c97 0x255c19e43df862e 0x393625987aa937f 0x171449a8ae916a1) (w 0x27dc0e0832911de 0x26fc13f81f70672 0x229c70a88ff109e 0xc5c48783df01d2)) (q (w 0x7de410885103be 0x31f24fbc2870fc1 0x28c540496f92de 0x1f841438339017a) (w 0x2a064288407082a 0xc9416b890f1c95 0x214419188d885af 0x268618c89a08647))) (q (q (w 0x268e18c80f11345 0x173416781d11141 0x19e44f889c90b96 0xb3e0be87e083a3) (w 0x2a0419c8507050e 0x10442781d10652 0x77c1ef80e9114e 0x200c410890f10a2)) (q (w 0x1bf43a987c51346 0x244c3a089211496 0x23fc18c849b09b2 0x2f43f041d19342) (w 0x34c1ef88209343 0x74426c885112b6 0x200a0e8c9030646 0x744087882105ae)))) (q (q (q (w 0x7de06781f71206 0x25d43568a4b0919 0xc2a16bc6f50df6 0x243c42881df109e) (w 0x6c418b82bf01d2 0xf7e0388bb08647 0x7de0fb832311c9 0x862191c5c5161d)) (q (w 0x15f431d490f8b72 0xeb457f868a8afb 0x360c3d649a3920a 0x2a065a3866093e3) (w 0xb0449a4aff905a 0x27ac4a4879b16a2 0x2d1e0268796961f 0x17b25d8cd8b0e81))) (q (q (w 0x30ec5fe4d83843a 0x7da61dc647052e 0x33ec6c041f792e6 0xf7e14083de9b03) (w 0x135c20483730e6d 0x2a562528a948e6f 0x15126c5c15102f1 0x364a70ac5c9039a)) (q (w 0x45c3cf4d938b3a 0x12cc26180169c9f 0x394e08281489ca3 0x7de0fb89731109) (w 0x225622c801f1129 0x23ba72ac2490ce5 0x8422c4e578aa6 0x396e16881f69cb3))))) (q (q (q (q (w 0x221272ec4c50a1d 0x7de0fb8e5b05be 0x14f2726c4c31c99 0x382272dc5ad06c6) (w 0x4a704c4b31ca2 0x130470b4e5f86fe 0x16e44ab4e618962 0x324a731c663067a)) (q (w 0x244c23a84df008e 0x10e43538739026e 0x5247258820808f 0x38da646c08b191a) (w 0x146402680d901c2 0x1e4c16582ab08ea 0x1bf434a89210f36 0x2c8c3dc87ad0f6a))) (q (q (w 0x38de14885970872 0x11c4898db91101 0x46c70248818872 0xfcc1c54e059046) (w 0x154a732c3a1074a 0xdcc6334e678b86 0xb5c6bc4c6789be 0xdf467b4e69821e)) (q (w 0x39ae21287aa99ef 0x12323c8c96b0f21 0x1bbc49086ad13c2 0x25ae48e848d8dce) (w 0x25aa736c6231449 0x185c29c496b821e 0xb2c1f68b469cdf 0x2d1e21c84751226)))) (q (q (q (w 0x13645098a491225 0x31cc5a84a13894a 0x39ce0ca8c749ce3 0x37c48e8e370919) (w 0x12a425089b49c6f 0x146453e8c671ceb 0x171431f84390b2e 0x18e273bc63f1a6e)) (q (w 0x148c22c4e798aee 0x25d43928e7b94f6 0x12a4250804713a2 0x10e42cb8e7714fa) (w 0xc0c180829101be 0x39de31f810f1c6e 0x1afc0d280291129 0x35e453d832d0d0e))) (q (q (w 0xc0c73b82d7091a 0x18fc0878e370602 0x184e30985a4912b 0x29f271bc0df0e85) (w 0x10e431f8d410bca 0x25243aa84ff094a 0x10e422b872b12ea 0x13643a14e77894a)) (q (w 0x39fe06f8e7d894a 0x142273bc4d91ced 0x13fa740c17d082a 0x25dc27f4dbb9b76) (w 0x260c646497788ae 0x1452646c80303be 0x170c3004e838856 0x13646a0865309fe)))))) (q (q (w 0x1d544f087b70c7e 0x115c395894912ea 0x2364252843901be 0x1c9473d88e48c03) (w 0x1ce42d6869512ea 0x13ac48987ab0e82 0x37c21c84d109ca 0x29f273dc10f0522)) (w 0x37c73d850b0936 0x208421c85950c7e 0x39ee2bf828918e2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8412530502476195242009),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(18,1333088032240345093),(21,990895282383405189),(35,566247472896414388415185939322684907372564),(36,103374078441400680801665031),(41,1121523315976626344),(44,113260906021007),(46,1108007568553951367),(50,10330320810210796642311),(54,19948161548430509430849540),(61,7674534665130284777605),(75,1139543212245352635),(83,936845489248256133),(87,67102983763327300746215558),(97,101166882341026),(98,76473782543651419803058348),(102,981886983952621719),(103,67),(138,25994340200031293565616132),(147,7896021713497137275014),(167,9150670524837828640913),(174,120960709206169),(175,8154397733217776050318),(193,3456759802112935745219127364654724322785640452),(194,127008022667411),(195,8892393620598848618670),(196,16980049969),(197,139103322087612),(210,10773348923201055662084),(211,10773348927599370608644),(221,810742502202318980),(222,1026915284316102788),(223,1026919682362613892),(229,10920936384940078211079),(232,41209800280884839879832362433972289558),(236,95668787273862),(237,126455515512999),(238,126455515504774),(240,8539926918379562255679575762018345),(242,6287809435231200363431465351954436),(243,84626615338611193600483348),(251,761166616981053492),(259,1806001728584532012),(263,107599010140683813456879657),(266,139104798548121),(267,8412562077158187901096),(268,102266259734690),(274,11363685274753373192237),(282,8191345248066505703571),(287,1337625720956297257),(288,7261835529744121292993717613133828),(289,10330559509787811454981),(291,170427658133519),(293,1216014784571498502),(295,128452426897000134244352014),(303,122060220211335),(305,131401304367238),(314,33853833920188962826453008),(336,102266662445202),(349,68915560935102387431063700),(353,4612122919274463871008),(355,1396172513494843433),(359,1116971878934913049),(363,6308091860250353609142682482032660),(364,4612122914324513988628),(374,1860040527677202491),(375,210027525054511),(376,1117010915759415428),(377,1044962121573073032),(378,484580867991042345405566264820243863289892),(379,2924853),(380,136904768676024),(381,1261055726567235592),(382,9224394458436411547802),(386,4612122919274463854624),(388,981897982156251301),(389,8449437547607555850376),(390,101165942694033),(393,139100905914530),(401,1612356294147891270),(418,15680241429891399680048),(422,224307217989731),(423,887298196832829572),(424,896305396087570564),(425,950348591616016516),(426,124804368744580),(430,97926090784100854744162325),(431,1459221259950268420),(439,1026937276964839556),(443,1468220762757849094),(444,1468229558850871302),(453,1035945575865442438),(468,117112082825397),(469,168797668150216573936684183442075429158916),(470,15053020595190753755202),(472,923326993851793540),(474,262463237744553761984097738756),(475,932334193106534532),(477,1860038328989302809),(478,986377388634980484),(479,1540284404713701401),(480,119860593524899),(495,779215654939140231),(499,1062184593820167800035664404501),(504,108211847827261846859669536),(509,131957435981998),(523,76473450466207301819949201),(529,8892262985418564313228),(545,8377645419075637552230083349258262),(574,122060220711062),(577,123709488226454),(582,6267527041043050268294787979460628),(583,126941712488478997090025498),(585,139102651064525),(587,12987016787982039588881),(588,1387177408666705956),(598,2515281262251981731508037960171586),(637,1585320401255964704),(640,1085494518219407496),(645,132506252460252),(653,222108194734179),(655,101165338640519),(663,9335174023510947725493),(678,1121527164670107874),(681,1071984270166769830),(683,76473745654667421699965096),(686,1080994217999245484),(693,136904701313193),(702,136905372401833),(705,10920688686960707051537),(710,1720442134777831503),(711,115154353777909426801123369),(712,4612194981816908029993),(713,1013428127954239647),(722,13429734148748914294828),(723,13429788193594314162225),(724,61147003104704680988997221355635703874),(728,2941239),(734,1080994217999302828),(735,1135039063399170220),(736,1135037413527748780),(745,13503521126143398363182),(749,131957436235982),(750,131957436235950),(751,131957436039342),(752,131407076245678),(755,11363649242107861958661),(756,1468220762757849127),(759,9335165015761668710568),(763,136355616866513),(764,4058720597062372016160),(765,76171219038349435975893196),(768,5030634336510889533762387124330521),(777,277331515939669825596911108140),(801,1711436585125765173),(804,30225949706249592599789572),(812,1711436585126035516),(813,136354408882380),(814,14942340134597927993410),(821,1022660578126969299812276125746),(822,124833028297941158334185491),(827,210014103650363),(830,1751936540138848260),(831,1878051627853299732),(832,1769950938648330244),(833,1787965337157812228),(834,1387212594783625241),(835,1751958533056086060),(836,1823994134176776196),(837,1842008532686258180),(838,14610298741271156064322),(839,3481897),(840,4612100396326377136148),(841,9335079423179291426978),(842,3547445),(843,227052506890262),(847,3481873),(848,3547409),(849,860284846949548191),(852,3449113),(854,3514649),(855,3547417),(858,3318043),(861,3318049),(862,3350817),(864,3252517),(866,252559716987521837668862312452),(867,15089819494548301324294),(870,2892073),(871,1396172512689463318),(872,3547433),(873,1769972931565568044),(874,14352044320389790793794),(875,1783483730447679532),(876,14499618272979467206722),(877,1819512527466643500),(878,1842030525603495980),(879,130857387729111),(880,9076883579334148350118),(882,3350833),(884,2531609),(885,1531274456545517588),(888,14056905428455328612372),(889,2548009),(891,3137847),(894,3547447),(895,14942340130748496445506),(898,1121523316177952936),(899,16712122537),(900,3252549),(902,3252551),(903,3318085),(906,218259904036963),(907,3318087),(909,126035128804232467466305562),(910,129661795582611912733114394),(911,14610298737421724516418),(912,80273342496875),(913,138554573168781),(914,1878068121400131634),(915,15237560097920202039335),(916,108202661339683947062591529),(918,188574432346206),(919,12617900199),(921,127008492937429),(923,34155954870289456265691158),(925,3449175),(927,1540284404713824326),(929,3468402264857574055956),(930,1927607717301207090),(931,756685010740740136),(932,262472305979671137239970709570),(933,262463237744553761983627837444),(935,12950091770787864870978),(936,1026900988382969956),(939,13577366650332836921392),(941,3514721),(942,954843394345042004),(944,1134987379439861884),(945,1080944183911415920),(946,963850593599782998),(948,1661881595122647120),(949,3449189),(950,3481957),(951,101165338640517),(953,828761848111423633),(955,3449191),(956,1616843949111681046),(959,10330559500991047294984),(960,1643850149081956356),(963,2271904730338006202848682145497134),(964,1035908187637710950),(968,3023157),(969,3481969),(970,684627416702812184),(971,30830486412040401280090116),(973,1860053722890649650),(974,1008890439170834528),(975,810728206269186100),(976,107605761626495690282967060),(977,1031448572636463213),(978,15385039458423552778281),(979,9076870068535266418886),(980,9335065928322052685958),(981,136354073264332),(983,1715933587817988144),(984,4612194980714644938793),(989,1724940787072729168),(990,2535581006945671939854045827956777),(996,132503903371409),(999,16712122609),(1000,188570405322774),(1007,13577366650333441073200),(1011,16980517069),(1015,936861434247258248),(1016,1724930340168384534),(1023,981897982155882520),(1027,12349472829),(1028,86871217586308),(1031,1085480221950484616),(1032,1085468676608802952),(1042,1616859344019447902),(1044,1121518367436087446),(1046,9335178533160573698252),(1047,1085495067438252168),(1048,12987070831177568526368),(1049,139102516814029),(1051,4612235513113841639501),(1054,1022421581635592351),(1056,9334908284742908764305),(1058,139104999874748),(1060,16980336821),(1061,136348636086288),(1063,1116972981131706408),(1065,1108003719121903763),(1069,1080990366486618164),(1076,13134536697925339521029),(1081,7859263343234412232836),(1088,38002856142327103764063605366888479789283992027140),(1093,423386199433396246),(1095,1337631218984419376),(1097,34156139337704901708029969),(1098,170159960956060538915004021202525127647252),(1099,1914089222039158820),(1101,1391671665264181284),(1102,1085497268139319472),(1103,12987070831176427241489),(1104,123314344747336099095494722),(1105,1108003719927611415),(1107,136349240836228),(1109,1112492474403037317),(1115,981901280825409620),(1123,32644723813277031559643172),(1130,1008926177124515936),(1136,117110337642646),(1141,2292182188181463838263381710028846),(1146,1860048775424024617),(1148,15385147574503235821645),(1150,119996218070688392208875524),(1154,12618036870511105556559),(1155,1139548160517644476),(1156,990895284665180300),(1157,2892057),(1158,309514329740841444447195701270),(1159,9335119980315284979874),(1160,210015110283326),(1161,1540282755446382614),(1162,210013029818430),(1163,3416421),(1164,34156213174253781957345348),(1165,28412966809682178847457288),(1166,1387155418501259289),(1167,12148162713),(1168,3383639),(1169,3383607),(1170,2287634973514098982932),(1171,3136225744846726570006),(1172,3416445),(1173,132503634845858),(1174,37783433354953239219109968),(1175,37783433354953239219109920),(1176,37783433323428041827393568),(1177,421967749281312230811522458248172875595780),(1178,1720443784716410942),(1179,2810137),(1180,1265563178176757782),(1181,188572552904726),(1182,1013432525396541492),(1183,36876406926329292692013126),(1184,138003474981012),(1185,1139540462862508180),(1186,170428463489046),(1187,1531274456680013844),(1188,3383679),(1189,3137917),(1190,846776246419480716),(1191,117112082432133),(1192,103366442524835),(1193,3121521),(1194,37783433377478385121067088),(1195,105014904504479),(1196,1720513053747560510),(1197,3468402264857574031380),(1198,16712007833),(1199,936832844864536709),(1200,12416393256),(1201,29319919527919614859722784),(1202,4501501003276764282912),(1203,36876406926330942429200416),(1204,101715093651496),(1205,2150183032292206961374667947057172),(1206,8855391997672062066729),(1207,31133455808773400576704537),(1208,6936804526965833064601),(1209,16711614633),(1210,3416405),(1211,29319919527918515348176916),(1212,128103306002456),(1213,1062975421309026473),(1214,9076843046387410722982),(1215,1878030185027371028),(1216,127008023134358),(1217,12415467544),(1218,210015110414430),(1219,16846364904),(1220,3449173),(1221,25692699239112873404039188),(1222,9076811512392851906713),(1223,14094852763866106617878),(1224,3210102802481169088534),(1225,120960574963917),(1226,210015110414398),(1227,122060220391559),(1228,4612194981816908087334),(1229,16712081592),(1230,1112492474403037332),(1231,120960574922900),(1232,9150521906048984481808),(1233,3992298914429289658679794567704041751719329796),(1234,1265564827913945120),(1235,16175079644),(1236,1387137825039876101),(1237,4612194985664729186352),(1238,3023207),(1239,1121518367436087431),(1240,1139543212245614780),(1241,990895283188695173),(1242,262470492037476332793191841836),(1243,16711868600),(1244,959370087072440467),(1245,16980287669),(1246,968383332164452484),(1247,846777896559460511),(1248,139104999932085),(1249,120960709206164),(1250,102266460979345),(1251,9335043396581027332258),(1252,1720437186975481918),(1253,139102516822164),(1254,74357129229057803179778183),(1255,105015844151461),(1256,3416373),(1257,8855504633851362640020),(1258,2793781),(1259,30528992889958886600376340),(1260,1108003719927292039),(1261,120960574849171),(1262,14295867539),(1263,4612194981816908349520),(1264,3514709),(1265,9297843613625530097688),(1266,1044936279962443912),(1267,139102985756733),(1268,1130524467044843668),(1269,3383655),(1270,11363649245956354228265),(1271,210013231210558),(1272,1715940185089040446),(1273,84122707058824),(1274,4612194985665198800944),(1275,136351321497616),(1276,139104999973045),(1277,131407076188334),(1278,8892402627796627202245),(1279,123709018398917),(1280,1139547610493493436),(1281,14094852755069543628822),(1282,12147957896),(1283,16980050096),(1284,3121461),(1285,9335133490566693093524),(1286,1391681012522254396),(1287,14295867540),(1288,84122707067025),(1289,4612122915425703395350),(1290,2531625),(1291,101165338525829),(1292,1044961022799683748),(1293,1540284404713799750),(1294,3800484171886341963784),(1295,549490835746865190),(1296,114852565035847539765919788),(1297,139101979844796),(1298,76171182117838041390874820),(1299,115461308148790088759722078),(1300,1747442840008957956),(1301,1661854653530554404),(1302,6003848288554936940074609743642630),(1303,37783433377471237355864141),(1304,1878069772278267964),(1305,1589839396126556220),(1306,169328817643556),(1307,262473514794756239832709087236),(1308,139102919516319),(1309,9224371956933029675167),(1310,9335097462319832735940),(1311,13209264933140576059430),(1312,170428463489062),(1313,1044961021927227590),(1314,4501442454832206561312),(1315,1724931989905834064),(1316,3121495),(1317,3514711),(1318,1400667318371532822),(1319,10920927384338698674214),(1320,1711436585461653596),(1321,16712007911),(1322,136905708339381),(1323,1387199404939059250),(1324,13134568224770857803817),(1325,12752126013),(1326,1540282755446382662),(1327,37783433305411993916112928),(1328,3468379744108309430294),(1329,3468379737511440990233),(1330,29319919473846178935898120),(1331,101166882242719),(1332,9335137996365948010660),(1333,12987016787982039646225),(1334,945861454095721041458751062068),(1335,1715922041267961924),(1336,4706086072895540145821421006397460),(1337,76171219038349435975631020),(1338,999903583431549078),(1339,10330361346455935041553),(1340,14020088513049064480837),(1341,1387155418031357977),(1342,37783433354950489835978772),(1343,15200680126069894455316),(1344,1139548159779504333),(1345,1711436584052219964),(1346,15385147560759206117436),(1347,34156139337732942207516704),(1348,3800484180132679155720),(1349,15385147566807594008612),(1350,11363577184513824161817),(1351,9335097462319832539309),(1352,7933032305682778628231),(1353,1044962120297414791),(1354,309514329408786528776199782420),(1355,1860038328989302806),(1356,1261030437799796743),(1357,3579082729299630407712),(1358,16020111946448387969286152),(1359,139104060350652),(1360,170427859386390),(1361,117112081981461),(1362,8560320698775009263749),(1363,1540278906014556182),(1364,10330415389651463372805),(1365,15089733912412425437188),(1366,990895282786042003),(1367,936845491127328910),(1368,1711436584052031539),(1369,1067470223769706692),(1370,125908847075461),(1371,963862685744357416),(1372,12349284485),(1373,990912327162519700),(1374,11437260571419290550281),(1375,14020088513050473963612),(1376,1108007568553975958),(1377,14020088513050473570349),(1378,120960574963893),(1379,1121531562716209305),(1380,12685000866),(1381,4612194984565821653040),(1382,4501514520122959978537),(1383,1013430876867526815),(1384,1044961022799618212),(1385,120960573808661),(1386,1612349146650951721),(1387,1603340847750209572),(1388,262468981064678267941168398340),(1389,1020100375804530819952653279273),(1390,1612349146651058246),(1391,15237506057473788264470),(1392,609136625549340423124380074134),(1393,33551491928950896100589612),(1394,7674638264415529607304),(1395,1720442135448969310),(1396,3137895),(1397,1607853794636169276),(1398,9076811512392852299974),(1399,127008694296791),(1400,15101296785),(1401,27808430103891370167156756),(1402,31133566489219149190078481),(1403,31133455808773400576704534),(1404,33249260460539738727956502),(1405,12349513891),(1406,1080994217999302821),(1407,9335178533160573739228),(1408,16711999672),(1409,34156213174254881468710950),(1410,4612194981816907989030),(1411,828761849185116293),(1412,1607847196761096240),(1413,8191286718314182787207),(1414,1657386792527913008),(1415,8376944688194368188018378387767378),(1416,16980385997),(1417,123709958094993),(1418,139104999022653),(1419,1085470876638658719),(1420,3481959),(1421,123709488234655),(1422,15101198541),(1423,15101313243),(1424,15101288663),(1425,14020088513050473963580),(1426,136904701681848),(1427,8043748802220791185540),(1428,7010609527006506008721),(1429,1139531664353304724),(1430,139104999973052),(1431,9224227824150620029087),(1432,846777897163235461),(1433,990895284665180308),(1434,1026940575633997924),(1435,1139548160853319868),(1436,1080990368634101844),(1437,15101296847),(1438,9076843046387410083975),(1439,1139511872942522521),(1440,959370087072440473),(1441,4612194984565083340848),(1442,1022420481855627428),(1443,56830784619348350871507127334152060932),(1444,1013430327111630998),(1445,12617973823),(1446,12348547133),(1447,936845490187804807),(1448,1612349146651205670),(1449,1044962121102721159),(1450,139102516822197),(1451,8781650092015765151889),(1452,4169428086951623770150),(1453,959382179284066437),(1454,1130533264211607716),(1455,16712007895),(1456,1080994217999442085),(1457,76473671863186975331123381),(1458,1787965337627713540),(1459,103366442483775),(1460,1080983771162443888),(1461,1612350795918647337),(1462,123314603042287727034376258),(1463,7859209291242790887558),(1464,1540278906014343187),(1465,13577312605488041033805),(1466,1130538760830238870),(1467,13134644792563942072388),(1468,16712122521),(1469,1612349146651205673),(1470,9224227824150620053663),(1471,1711436585126035547),(1472,30528992813381748808515604),(1473,307041169708493863709275947074),(1474,114361021636741),(1475,986391683158671500),(1476,1108003719927685279),(1477,1612345298024710185),(1478,3468379745756368805908),(1479,936862535100989575),(1480,139102516822221),(1481,3137817),(1482,1612350795918647366),(1483,3023129),(1484,7932901679850289528979),(1485,118209647992979),(1486,136351925542928),(1487,76473302878739515617616004),(1488,170428463259667),(1489,1117015317564457119),(1490,170432557203494),(1491,12987070831176964505632),(1492,1396143375027191815),(1493,932341889620869256),(1494,981896880765149317),(1495,792728651904958600),(1496,1544748417559986184),(1497,208924121587772),(1498,12987016787981436035104),(1499,170428396429350),(1500,1711436585461653564),(1501,3910984495093021786156),(1502,127008492937426),(1503,126035128889805808591347748),(1504,208915598762076),(1505,968387732626989206),(1506,1711436584052031547),(1507,120960574709908),(1508,9150521906050125414545),(1509,8560316187477793636484),(1510,195720251220004),(1511,74357498236005667501834374),(1512,945892588104166460805685567520),(1513,12617996332616565071891),(1514,6896281739058667973788143892611076),(1515,1459212464192790532),(1516,1603340847884836932),(1517,307042983687456031321362907180),(1518,25636462686),(1519,25636356155),(1520,101167217803412),(1521,107606942186589563183054925),(1522,8412679160296561352741),(1523,1391662868097286164),(1524,71335183677961894102401192),(1525,76473671809121789301661864),(1526,10920927381589449711621),(1527,127008023158934),(1528,11437206528223762104329),(1529,1391629878721429524),(1530,14508622630536774728974344),(1531,463926290513526825),(1532,1396149423549333526),(1533,1720442134375030846),(1534,210014103388219),(1535,2271899778577775274351287710793772),(1536,15053047628335000698926),(1537,940907276197746886020248322140),(1538,981902380337037398),(1539,237502699651134),(1540,127557309087877),(1541,139104865722574),(1542,8560316187478465282246),(1543,9150553446643297149060),(1544,959382182505652371),(1545,29319919527918515347783700),(1546,15385134050510213890067),(1547,197366498246678),(1548,2150098843603384418182525842767876),(1549,8523395679379461947524),(1550,37783101291041914310328352),(1551,16712122549),(1552,16711868597),(1553,33853944789819434383802372),(1554,8892267488468435869836),(1555,126045163959114853190877234),(1556,1396172512689307655),(1557,131957302001805),(1558,131957436063918),(1559,421967749342159459622477478531062644752388),(1560,1612345298024800335),(1561,12544240884268098854917),(1562,15101313231),(1563,15101190303),(1564,4612194984565821636688),(1565,495449840583950395),(1566,1035950524204638342),(1567,101167217713285),(1568,6198822165229935296552),(1569,626473226597632970022517833925),(1570,15101313117),(1571,7268773850052505419816),(1572,29319919527919614859411478),(1573,1724947384947671100),(1574,7010550965365929853073),(1575,7785255666367503343748),(1576,136905708314808),(1577,828749752879349895),(1578,50780751177563630084325416),(1579,101165338624135),(1580,16175079637),(1581,9335178527112722612397),(1582,8892375604550803300525),(1583,1062977070912282788),(1584,13614260143428863828028),(1585,1540282755446358041),(1586,12544200348022960726041),(1587,4058747620859629395990),(1588,846778996876394641),(1589,4501514520123564343376),(1590,120960709206212),(1591,125908847075538),(1592,1085497268139466928),(1593,197370525368382),(1594,1603340847884836900),(1595,4612122917624860639254),(1596,16175079646),(1597,16712081623),(1598,1540278906820018201),(1599,136899466543252),(1600,169328817643540),(1601,197365692940310),(1602,18135842874288826065534996),(1603,16712122599),(1604,120960574963845),(1605,1400676115538296870),(1606,16644382744),(1607,3791296842547965798877896812522907600360095748),(1608,1878069770667573301),(1609,262474119257666047147430658054),(1610,25692699239116721896177684),(1611,14765695109),(1612,1878068121400131637),(1613,9076870068535266394319),(1614,8301967182757513912470),(1615,123709823836367),(1616,1071984270166999255),(1617,123709487833223),(1618,125908847091925),(1619,170430141087763),(1620,16712081639),(1621,968375087102369939),(1622,16711999717),(1623,123709958095053),(1624,84122707067013),(1625,1040449725517054102),(1626,125908377288852),(1627,70126147164355531113824388),(1628,16980476124),(1629,1108007568822427798),(1630,139105000063149),(1631,136905707823257),(1632,120958427021460),(1633,9187325324955051303060),(1634,36875853429412795251048468),(1635,131407076245681),(1636,1121499673456427156),(1637,16711868569),(1638,1400686560898859058),(1639,2040039),(1640,70126147096801536703266948),(1641,125908847075476),(1642,120960574455955),(1643,1085495068646211720),(1644,125908376780947),(1645,1013430876397756575),(1646,15385147574503101579341),(1647,1071984270166909094),(1648,125908376821907),(1649,1139534415078768836),(1650,1135039063399170237),(1651,9224385468831423414426),(1652,1008928925903593630),(1653,98967322140813),(1654,75564874335441879278280851),(1655,959381083127947397),(1656,8744801651410431770822),(1657,12618969113984703447062),(1658,954847243642388564),(1659,1080995317712216241),(1660,136353803935839),(1661,32039854985043497655459884),(1662,4612172460519766794272),(1663,887308094182588581),(1664,71335183677961894706446504),(1665,132506252460237),(1666,4612181467719021535264),(1667,15089819494550180372486),(1668,123709689569415),(1669,1860038328989499417),(1670,14020088513049064284205),(1671,126041880375618785197236244),(1672,123709354033357),(1673,136349710721158),(1674,1468229559052197894),(1675,14094852756718811070486),(1676,3579060210199834181654),(1677,139105000063189),(1678,2941237),(1679,101159298113585),(1680,10330361346455935025169),(1681,1914090321685004326),(1682,1387176309222187044),(1683,16712007849),(1684,238047623168022),(1685,3579060208550566739990),(1686,1585320401323090000),(1687,16712081577),(1688,125908511531156),(1689,1135026966690889852),(1690,1044961021927252132),(1691,67077121941551),(1692,4706086072895540253909463344054357),(1693,1720497661390233703),(1694,14093875484396838723671),(1695,16711983288),(1696,1720443784515035223),(1697,12544348973408069525524),(1698,9076798001593970114583),(1699,127556503273543),(1700,1720506457684451415),(1701,1031445275242807444),(1702,210014103625815),(1703,8560320698774741164228),(1704,1540282755446358035),(1705,262472003526792244406432153644),(1706,1022438075987951764),(1707,1585320401457225760),(1708,596758434119235748101247860910),(1709,8892402627796626940069),(1710,1319612968828518444),(1711,19948751844240868136501252),(1712,262470492037476332790507159556),(1713,10773389486384832880644),(1714,15238406781248626540566),(1715,15976740414958627766294),(1716,11363649242107862130708),(1717,1387164214124421140),(1718,130306893258900),(1719,15906357421),(1720,120960574496901),(1721,990909029970133125),(1722,1121526064957112484),(1723,828749752879448211),(1724,1396163717401845785),(1725,74357461301979076927676551),(1726,101165338640531),(1727,1396172513494868009),(1728,63473111515175799924069459497432072236),(1729,13577312605488510509093),(1730,4612194981816908103728),(1731,136905372770488),(1732,1085497267938148548),(1733,999903581552402574),(1734,136904567349432),(1735,125908511531101),(1736,25636487227),(1737,2535581007852476998544656895000622),(1738,959367885968556179),(1739,7342533808598742532230),(1740,1603336999258267693),(1741,1711436585126027349),(1742,1112492474403037348),(1743,18777597050402363529304283675741339692),(1744,8276094665860639745236720700375072),(1745,15089828501747556081668),(1746,517249969098023311461261407400700556984364),(1747,1720443784716410974),(1748,16980476129),(1749,1612356293946564646),(1750,14094924823110016024614),(1751,4575269945379467411500),(1752,14647106643978392584196),(1753,1612345298024652847),(1754,119989023840511190087385094),(1755,15089828501747421822980),(1756,8296352310013454361379438493581316),(1757,58492969205788484080612352138458841094),(1758,3763487110841554223108),(1759,10920688686960572833809),(1760,10330361342607443001351),(1761,10920792269752002215943),(1762,139103322226836),(1763,210023566131294),(1764,3689691126247949647876),(1765,6896266878942124250284575321800708),(1766,227056332455986),(1767,139103322226709),(1768,855786744209129614),(1769,1085494518890414276),(1770,8855450585157538005104),(1771,1819512526996881452),(1772,9297848144166145523836),(1773,76169005046208986663125116),(1774,8376937254509023636203131195768838),(1775,1657386792527716423),(1776,13429734148748914294845),(1777,1824012829767278596),(1778,51509734935509093717681610144325091332),(1779,59847953106111429574983815),(1780,6409974332736209771648329365880855),(1781,32040223973969267557703684),(1782,14610330271413866733609),(1783,119688268305299409180672066),(1784,16980099256),(1785,1711436585126035507),(1786,846776246755074196),(1787,71335072983970160288530573),(1788,10625833520155381211160),(1789,32040223973969267557703701),(1790,1130533264413204676),(1791,1085497268072390852),(1792,12027628455864977121286),(1793,269902968419197943425664540733),(1794,1134991228871409788),(1795,1085468677414076575),(1796,8302030241950336450612),(1797,9335079425378516115624),(1798,8264952076524132671509),(1799,1135030815786934396),(1800,1035947774888738918),(1801,1085495067505197167),(1802,1612350795918622767),(1803,981897982156111924),(1804,1720442135448633391),(1805,981897982156013608),(1806,114859316620739711664037924),(1807,1139548160047677613),(1808,8191210140077751656583),(1809,13134644792563807584292),(1810,783720904035393691),(1811,76472675441733133778714769),(1812,12987016787982040137745),(1813,10625833546546344632344),(1814,15237474528977861886031),(1815,8744801638765108428936),(1816,13577312601638340788271),(1817,15385048483766427336781),(1818,8302039248048468779060),(1819,3468402264857574285337),(1820,1085498917272559790),(1821,10773348932546904498180),(1822,1085471976418918562),(1823,103915728478370),(1824,1121497474365521972),(1825,609139043437913678974176051366),(1826,9187527986387922763828),(1827,4021867623168180912174),(1828,1544796801508032550),(1829,1116980129031184516),(1830,136354543149262),(1831,54407528636407517608443956),(1832,123709890871443),(1833,101165338525719),(1834,1720442132025958439),(1835,9150657044827889516646),(1836,12544168821172140580869),(1837,1085495068914720932),(1838,16980386014),(1839,119860459266183),(1840,9335065932723052249140),(1841,76473782494089831186186399),(1842,8560325195776425787526),(1843,1044962120431878255),(1844,2150183032292206961375767458684948),(1845,1117016417277452494),(1846,76171182117838040384241860),(1847,1112516666678870180),(1848,4501501006575768682534),(1849,1603372184301789285),(1850,2535563671855448907461402672087084),(1851,4612194978517433884692),(1852,1121531562514907305),(1853,5030634336812862734249012484284441),(1854,4612122915425703108628),(1855,4612122915425703338009),(1856,12987016787981905371153),(1857,132506252443853)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693847,get4 s2693847 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693847 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1802742c4270c09 0x323414489031cf6 0x10e444a460183ee 0x7dc06f88a503be) (w 0x180447f8c8d1206 0x2256171857c8c03 0x58a646c4c30ffd 0x37c4b54e7b82aa)) (q (w 0xb8e171897292d7 0x25ca743c4d912b5 0x18063008e8985be 0x3a2e0c6818f03f1) (w 0x3582746c4d11225 0x399a6b0c37506e6 0x68417a4e6786e2 0x1bfc3238e150db6))) (q (q (w 0x127448b87251632 0x319c39c873d0946 0x136421c891312b6 0x319e2e285190522) (w 0x1ddc2f386451345 0x1a5471987250e76 0x27243e387bf0f82 0x146414884d90872)) (q (w 0x11624d1cc670222 0x25d41568dcb0052 0x29405e4e8f93a2 0x1f463e889129d23) (w 0xaba749c1a30e95 0x115a157c9d70c1e 0x275415749d7988a 0xabe1ad81a308b2)))) (q (q (q (w 0x27560e783751321 0x1eaa74acb1111b1 0x397474bcc3709ca 0x208474ac8d91d2a) (w 0xc7c4b888209d33 0x271a4b8c98310a2 0x25c44014e9b84ee 0x1ac24b8c60103be)) (q (w 0x37f433046b18d06 0x199274ec5b706c6 0x1eac74fc64b063e 0x134428884250832) (w 0xca452d4ea191b2 0x23642628ea094b7 0x3a8e1118dae9d43 0x29ec1228ea585ce))) (q (q (w 0x1bf434a82cb123a 0x3a8448987d10e82 0x18043278291021e 0xcfa750c1f712e2) (w 0x1f440be832913ee 0x43c18f84d9171a 0x25c406f8ea10522 0xd324b8c60103ee)) (q (w 0x26fc3f249f78d16 0xcf2750c7e9063e 0x371a351ca670d46 0xbfc111866515c6) (w 0x1a543e2891d14f6 0x127425187411496 0x256c239832b0936 0x37c21c84d90fa2))))) (q (q (q (q (w 0x1a543424ae38522 0x11cc24d87410cca 0x1a1606f843912b6 0x248c490866d1101) (w 0x1b9c4e8835906b6 0x37c21c891d192a 0x5ca336c4dd0522 0x1d1c064831304aa)) (q (w 0x51419e834100ee 0x41419481490ede 0x202c4138c671346 0x315c0418c5484ab) (w 0x954069814b028a 0x15d443588631016 0x33c3f5863b0af6 0x22064f5824084ab))) (q (q (w 0xab45c086e706b6 0xa440ce8519047e 0x278425184569347 0xaac64a86ef145a) (w 0x3792516c2910872 0x99c0f58c558336 0xcac51682ff0676 0x1bd43658d7f0652)) (q (w 0x10e408881131d1e 0xcee4d181c90522 0x7b412085b103c9 0xa440ce8bf7047e) (w 0x387c7504a2d8392 0x1fe44bc86350c2a 0x1bcc6bf4c67863e 0xcf4031832903de)))) (q (q (q (w 0x319c503814104ce 0x34c0708a2d063e 0x41408881130676 0x136412a81c914c2) (w 0x95614880cf0872 0x266c69f84c515fd 0x95431b861510c2 0x8740cd893284ab)) (q (w 0x35fc0f781ed0656 0x52437a86cb00c6 0x41408881131d1e 0x268c0e482910872) (w 0xc1e58a368677 0x25d4747845708b2 0x298437a837309ba 0xcec4ea82cb1322))) (q (q (w 0x33c21c89a312f2 0x275219dc1c90522 0x6240f749d58226 0x18c16586f90d1e) (w 0x25e40a2814b020a 0x38406c89d5145a 0x9540e4833b01a6 0xa4474484390c76)) (q (w 0xcf412989c68313 0x95618f8b2c84a7 0x315219dc6370c2a 0x1cd439586fd05da) (w 0x18ac19d88d085db 0x2c04432433b8c6e 0x66c4fb82ec946f 0x1cd434a82ab055a)))))) (q (q (q (q (q (w 0x99c0f842ed8522 0x116401080290686 0x1b2c18f82ed1b96 0x25624fbc2911d1e) (w 0xc7c19e86650652 0x12742518c9307de 0x278450d84570936 0x1b9c37789211292)) (q (w 0x10e44fb819d055a 0x44c08884d90522 0x27de58087fa92b3 0x25643e883291be1) (w 0x31fa4acc4d90522 0xca43e88aff820a 0x2564069831f067a 0xcec26c8a3713ee))) (q (q (w 0xa440678e890312 0xcee4ab81768313 0x1fea4acc37d0aa9 0x27de0c482e1199e) (w 0x153c0e083711321 0xd40b04a378aa2 0x31546f482a8965b 0x1b4434a8d7f0656)) (q (w 0x13fa633c2910dfa 0x126c22a8649078a 0x192626c80cf0872 0x19242ab8dad1001) (w 0x1cd43af877d0f8e 0x193c26c8a6118ce 0x28b43fc82a30392 0x33c070867d0e02)))) (q (q (q (w 0x36421c829113aa 0x19245008e0c8c93 0x364516831f12f2 0xa444ea82a301c2) (w 0x278472c46498872 0x7ac0f686ef03ca 0x35fc1958c55055a 0x33c74786f50d96)) (q (w 0x7964d181c90522 0x13644ba89d70fed 0x329c53086f509a2 0x275432481e50222) (w 0x27dc0e484390522 0x3a240c4898305c2 0x1d9c36888808313 0x14640ce85270ee2))) (q (q (w 0x15ec5b046498522 0x188452a86630aea 0x2cac15f8cc9133a 0x1fb4440c2d50632) (w 0x16f41168342933b 0x18ec2ba857b13af 0xb84332866307ba 0x26745bc8615063e)) (q (w 0x2faa4cec18901a6 0xb5418c8c1f0a5e 0x220a4fbc7ed0a5f 0x115c2bd872b11ea) (w 0x21ec42b887d0c76 0x199424d862b17d6 0xb8421c8d3f0c2a 0x26744fb831f16f2))))) (q (q (q (q (w 0x29da0c4c1891d12 0x3144e348f582fa 0x271413c82830c9a 0x148c43140c5867e) (w 0x4dc53d845903c6 0x1d14357869512ea 0x18f43a087391496 0xa44342891314c2)) (q (w 0x148e06f8439021e 0x210c18f89c5067d 0x2b8c32683290fb6 0x33c342888b02fa) (w 0x37c26c810f171a 0x26760be8d208e8b 0x27de0be8a6b1216 0x1d12500c957067d))) (q (q (w 0x2952535c189190e 0x10d47094a778af6 0x15ec3e68545051a 0x2984352860f11ea) (w 0x2b8e08781c9152e 0x244c39e8b1910ae 0x10e453b887d021e 0x183c691873c94ef)) (q (w 0x7240878a611226 0x2cae21c887d10b6 0xc6452a85751c15 0x136453b8b2b05aa) (w 0x43c5a5888a94ab 0x295442b82d50632 0x3a246438a6b09b2 0xd6422c4a558312)))) (q (q (q (w 0x1bbc4e889e1008e 0x29ea023c19d14f6 0x1bd416b89d1033a 0x29ae06f810f1af2) (w 0x43c06f8439008d 0x1abc0f18136808f 0x1234530874114f6 0x10e408782911226)) (q (w 0x2ec44894a7781be 0x4dc22186a496c3 0x29ec0cb81e30dba 0x1234195832d0596) (w 0x43c1488a6b05ae 0x29dc221c0df0872 0x29de2ba8522891b 0x37c023c9a3008d))) (q (q (w 0x13740238442971b 0x33c06f863314ee 0x110e2588e1a808f 0xbfc61b818b0a1e) (w 0x134428c866d1016 0x18cc2ba852310c6 0x11c4328861021e 0x3582023cc87019e)) (q (w 0x245c7198ca710d2 0x14643be87750dfa 0x43c5bd8af909ba 0x216c595887b0392) (w 0xb542bd857510fa 0x10e464386370c66 0x215a0c5c0cf008e 0x2954023818b183e))))))) (q (q (q (q (q (q (w 0x1d12023c1891d12 0x62e0c480470c56 0x2cac087877915c5 0x1d1626c843910fa) (w 0x332424d80d30e85 0x18543a283191382 0x62426c862b0c36 0x202a3a2c18b008e)) (q (w 0xb5418c8beb1cc6 0x62c3a28857104e 0x62e02386151d12 0x123429184dd1719) (w 0x14842464523819e 0x3a240c480cf0a46 0x30dc2218664891b 0x19b4221c2ff1622))) (q (q (w 0x43c342880b0a32 0x148c221896a8a47 0x123443088651016 0x18ac30a81891d12) (w 0x6260c58047019e 0x143a221c2d50bdd 0x2c4471a8c371cc2 0x21e2291c80d091b)) (q (w 0x110e30a844304aa 0xb5418c8e63102d 0x110c12a883b10f2 0x62c0238e890c2a) (w 0x1db43d040478312 0x62639a87310d2a 0x1a5448b85950f41 0x126c3a087390cd2)))) (q (q (q (w 0x62e21c895b08e6 0xeaa221c5750c65 0x2ed427d80670812 0x10e409c8c490a0e) (w 0x1d4c3a086af01ba 0x17be26c89131242 0x19b65bc810f0ff9 0x1bd409b8bf114f5)) (q (w 0x373439286a50dce 0x162c16f88670522 0x10e431b80df0b12 0x307c43f8b790ffa) (w 0x19ea336c0470cda 0x1efc2398545058a 0x2072342c7390eea 0x36741198847137e))) (q (q (w 0x21fc18c866305aa 0x10e426c86851932 0x18542c485870b16 0x234a2c5c62b11d2) (w 0x19b430a858b04aa 0x17542a94047808e 0x19b662a82ac8b17 0x3a4a342c6e9026d)) (q (w 0x8bc0dd47458342 0x1de62ea8602845f 0x19343d585f71256 0xbf240ec8510c96) (w 0x1754495854f02a6 0x255c3d5833f06fa 0x198c33285b30972 0xc7c3f38821103a))))) (q (q (q (q (w 0x2cbc49542fd90a2 0x25ae4ab8820908f 0xbf6023856505f9 0x70419f8cf70aa9) (w 0x13643e88a610652 0x26fe18f8439146e 0x24840bf87531c51 0x1a0452e89630d6e)) (q (w 0x136406784390f2e 0x3845f385e68d6f 0x3640e386b68f2f 0x13640c58a6112c7) (w 0x1eac1f2849b0f2e 0x10e414884b9099a 0x44435b418b808e 0xf940c586b78226))) (q (q (w 0x12e426687970f56 0x2214148831f0936 0x11c21c880305a6 0x20840b680608317) (w 0x59c1948a410382 0xf542de82391ade 0x11644918357073a 0x229c0c486e7070a)) (q (w 0x4f40718595055a 0x19a4069813f01de 0x10e418f818b1416 0x674290829111de) (w 0x23fc40182d3110a 0x23bc17e8e99008e 0x186023897110da 0x10e4530896312b5)))) (q (q (q (w 0xf9409fc6b70522 0x12e426687970f56 0x11c21c82910936 0x33c450813e8317) (w 0xbf606780e11a0e 0x32f2054c0a90431 0x14dc1b18cff103a 0x157c28e85ab0a6a)) (q (w 0xbf417684568d6f 0x12e426687ab07ca 0x21b406784390936 0xbb602384d912e2) (w 0x1eac19f825112b1 0x192c32689570432 0x3a7433486650b72 0x26fc089811105da))) (q (q (w 0x22141488851063e 0x23fc410855f0a3a 0xb4c03088e50d6e 0x11c401897111de) (w 0x192c59d87aa85fb 0x13146d486650b6e 0xbf43cbc8d9063e 0x186023806111ca)) (q (w 0x17544ab88470c05 0x23fc2b285b30bee 0x208447788510316 0x12e43d5831f09b2) (w 0x198c3328047099a 0x18430d8615063e 0x21b440182d3110a 0x236217ec04712e2)))))) (q (q (q (q (q (w 0x18430a82fd04aa 0x417642fd808e 0x21b426c813f0006 0xf9424d804712e2) (w 0x16dc001c4b90f56 0x2cdc331866511fe 0x22140308615063e 0xbf4472880305a6)) (q (w 0xbf44728797008e 0x13340014061808e 0x71c5304003808e 0x62c334413f8226) (w 0x2c5c4ab88ff045a 0x281c42884d91042 0x21b4023831f067a 0x62e030804712e2))) (q (q (w 0x25c40c586931109 0x1484030804710a2 0x281a0c5c0471d32 0xbb618f825384a6) (w 0x23fc03088510006 0x62c47282a30d6e 0xe023897111de 0xc0c5cb3f1109)) (q (w 0x11c03088511006 0x1864288b3e8007 0xe02380031d31 0xbf629a8b9f0a71) (w 0x14e2349c077114d 0xc2235bc3690372 0x192c4958363113a 0x25c30e85370a6a)))) (q (q (q (w 0x279204bc5ab166e 0xb763f482dd0116 0xa184c75509fd 0x28b2001c04711ee) (w 0x268c4ea802501b2 0x221411f82910392 0x21b4401843905a6 0x2fda3cbc8f712e2)) (q (w 0x25c44368a0704ce 0x2212423c79711ee 0x25c43cb88471c16 0x214404b88e511ee) (w 0x2c644348240913b 0x1bd437c89170d1e 0x2566148819d0a32 0x258e4ac8b4b1afd))) (q (q (w 0x22742b8879711c9 0x15c442388e48f2f 0x200c3cb818b113a 0x1f1c6d6418b90a2) (w 0x1c04633877d0f2f 0x4440f280e10cfa 0x208474a84d914c2 0x21b40e480cf0c9e)) (q (w 0xa444ea88f712e2 0x10e440182d3110a 0x287a0c5c18b11fe 0x398c26c83290c7a) (w 0x21444108e95067a 0x7244b188e50522 0x62c47b897110da 0x62c030880283cb))))) (q (q (q (q (w 0x11c00181e5110a 0x27ac4a48dac8007 0xe18f800280c3 0x15520c5c97110d9) (w 0xa8c17241e59c86 0xc094870183be 0xca45354847808e 0x227645288f7067a)) (q (w 0x211e0238003108e 0x21b402388f712e1 0x33c2423c047108e 0x20743d5866306fa) (w 0x21242b287e70bee 0x23640be85ee903b 0x282c06284c50fc2 0x214445288f70c9e))) (q (q (w 0x222a4b1c8ff01a6 0xca446c888b89b2 0x20745058963098a 0x258e087844f01a6) (w 0x11c290844f1039 0xd640e38c92903b 0x1a3c22c8c7d03de 0x1a9435589751242)) (q (w 0x4dc26f84dd0d4e 0x99c3f0806b16c2 0x23dc21c833f018a 0x14840878851114a) (w 0x1bf455e8526818b 0x1f443a087670c1e 0x13444898b611a16 0x3a44538d090a22)))) (q (q (q (w 0x13142ca8a0b01f6 0x148408788491b52 0x314194888b11b2 0x23bc2908963103a) (w 0x11c4238885021e 0x21043f040c58006 0x17bc410817d0fa3 0x214445288f70c9e)) (q (w 0x271404d45ef821e 0x131432685b702d2 0x17bc46c89f91b52 0x17be0698851067e) (w 0x5641be800f179d 0x330430a864d09e6 0x23644fc84c51b8a 0x17bc19489571116))) (q (q (w 0x77c23480d31092 0x214404b88ff021e 0x3e2af851d151e 0x13644fb87d11041) (w 0xdf42a945ef90a2 0x271c3d5872f04ae 0x21246d484c50b6e 0x1eaa397c55f10a2)) (q (w 0x1cbc46c47d18832 0x25c47f833f0bde 0x147435b800f10a2 0x1474547896b0abe) (w 0x214400188e50abe 0x221447780c5008e 0x742007c047108e 0x23dc001864f021e)))))))) (q (q (q (q (q (q (q (w 0x21b41688047114a 0x11c4238885001e 0xe40df400f863e 0x7461978b7c818b) (w 0x3a7c28885b70fa1 0x17be47284c51b52 0x4a40ef82e51139 0x1cbe0018047110a)) (q (w 0x1b6c3f0826d03d5 0xaf43448841032a 0x229447b80d301ba 0x9ec4e3426d90a2) (w 0x9b43a1833f0936 0xca419685c511fe 0xb342a283751042 0xa6437e8b190a8e))) (q (q (w 0x1b24147860f052e 0x2a5c53087410e7a 0x11c42884391226 0x9b60e48003021e) (w 0x27ac166866f0a89 0x151e39a872b0dfa 0x1f8447f827115e9 0x115c24d8b130a16)) (q (w 0x43c21c85190a8e 0x136446c84d10392 0x25e2b880968a8f 0x23646e785470bdd) (w 0xc13684d109b2 0xe72001c72f008e 0xc0c5426d80c6 0xc7c007804711ee)))) (q (q (q (w 0x3e4ab8e3c8007 0x2472023ce9b067d 0x1afc0c5ca7b1c76 0x162e1be858a8a8f) (w 0x1de22f7c3631479 0x12e433246bf8836 0x1d0e2d982188e5f 0x1eaa13ec27d15c9)) (q (w 0x5940b481550132 0x1a4e04186928133 0x18123bcc5d51935 0x340459b42298452) (w 0x15bc2d586150c2e 0x2fa411485368fa3 0x192c25c86668453 0x21060e08e66903b))) (q (q (w 0x17b2423c55b18bd 0x2c2463a48498f1e 0x102e20585069117 0x12636587390091) (w 0x198244ec64d121d 0x2722487c5b7099a 0x4e24b1cd7f0dee 0xf54416496b80ce)) (q (w 0x199444e866892e3 0x25c4330489d8626 0x26fe2e38d9e92e3 0x1334214809507c5) (w 0xaa24e0c5b706c6 0x3cc67a49e5832e 0x281e2b88e5a93f3 0x1de22c5c5650b15))))) (q (q (q (q (w 0xd2c56c47798aca 0x28f61108bda946f 0x1b252ac62f15c1 0xb44185406d819e) (w 0x29761a48c928617 0x23aa535c5851b25 0xd246b048eb8b0a 0x26fe2c389be94ef)) (q (w 0x902547c32b1875 0x2f3417a4241833a 0x2af651b8c8e85eb 0xae256cc0cf168d) (w 0xc9407f84cb178e 0x8dc4cd85bc95c3 0xf6431d852d0cca 0x12f4330861908be))) (q (q (w 0x8d211bc6370c2a 0x19343a1423581c6 0x16f618986650cd2 0x198620d85d90c05) (w 0x1d0e4f5868f0481 0x199a331c9d70cc5 0x17146de49d78c3a 0x10640064ae38b96)) (q (w 0x1a5c3524ae5884a 0x2bd60cd82ac8d2f 0x43c4b7860f1321 0xb2c37981ea92df) (w 0x72460b8b6a8de7 0x9b61b8826c95f3 0x2c2625884e50a1d 0x1992595c41919b5)))) (q (q (q (w 0xd5c6a34b3f8c3a 0x2d2e08d8e4e968f 0x4d254ec19d1539 0x2fcc15649399272) (w 0x24e25bec2950212 0x11c2084c4410212 0x274468749398916 0x20b2424c849171b)) (q (w 0x11244e54b9f8c96 0x1cc6f34bb181d6 0x2f364858134978f 0x119a5edc4cb1971) (w 0x3a5c2874be78072 0x2fa646c88211622 0x271e19f8279138d 0x23645f4c4bd17d1))) (q (q (w 0x16f413d833e97d7 0x2f4428345bd863e 0x24407e816897a3 0x12c426088b697e3) (w 0x14742af8a188983 0x1cb6396847097e7 0x305e25a84c70f55 0x123a61dc2df0ad5)) (q (w 0x123e26e843f0c8a 0xaaa294c0210a51 0x11043624c5f8526 0x2106420898e98cf) (w 0x2ab263fc3bf152e 0x3ac4534aad81d6 0x11cc1968c66990f 0x33c4908d0b152e)))))) (q (q (q (q (q (w 0x252463f4c67821e 0x31fe26c810f1242 0x22ea603c6fd180d 0xc27a8c3b17d2) (w 0x323e712817897d3 0x229c1ef8957008d 0xc7c2658bf1155a 0x4d40be87e11042)) (q (w 0xc45d8851021e 0x319a023cbe911b2 0x158402688e50bce 0x248463f8a97077e) (w 0x11c35386a513a2 0x43c29f88d909b2 0x30ec5f4829103be 0x11c61d8884808f))) (q (q (w 0x22ec25e82ec808f 0x19b21efc8510006 0x136419584730882 0xa4416581c7019e) (w 0x274449189211af2 0x23dc08786a70d4a 0x1f8418688208ac3 0xf7c46c856111ea)) (q (w 0x43c428886d05ca 0x2212023cccf008e 0x1ffa023c047199e 0x13423b43df9622) (w 0x333c02388028ac3 0x12f430f8c6e808f 0x4c00b834e97d3 0xdae1b6836b0782)))) (q (q (q (w 0xd261a4834b08e1 0xd2e3328be91415 0x60a4b5c10d12d5 0xd2a0c1c19d032e) (w 0xefa1a5c4cb063e 0x248454b8c67009a 0x345a026c4d9021e 0x35e449d86fd0f8e)) (q (w 0xb3a49dc4d9021e 0x114453813917e2 0x2b8a022c6c50082 0x119401b88a70082) (w 0x182421b87c70ce2 0xb2c5318a610dfa 0x20845568169008a 0x134352893b065a))) (q (q (w 0x136414880cf021e 0x14fc0ef834b11b2 0x22ec265831f11fe 0x132c17640378006) (w 0xb9400188511176 0x35406d80d3006e 0x1de43d54037808e 0x2cfc33286150c96)) (q (w 0x22ec18f84cb0fce 0x319a01bc003006e 0x24840878a970ac2 0xde01b8884808b) (w 0x112422383c106a1 0xdf41c2836706c2 0x15a41d183a508c2 0x2cf40c78352808f))))) (q (q (q (q (w 0xe3c31184490aaa 0x11c23084670062 0xbb2023c62b0ad2 0x333c01b404d898a) (w 0x33c1488182806f 0xdf420e84048307 0x131c70b42e5814a 0x10fc239434b896a)) (q (w 0x35421c7c4dd06cf 0xdc40145618882 0x70c52046c5999e 0x27c05c493b865a) (w 0xf441fb80128173 0x2cfe0898ba887a3 0xb2433a846d0cd5 0x1a24195864717fa))) (q (q (w 0xa4459f894918aa 0x191e25e89a688db 0x19ae3d28ad30561 0x3a3d2c6dd1801) (w 0x1994334864d0b66 0x2b4e14889ec801f 0x117a5d4c5950c91 0x32025f4c4b5088e)) (q (w 0x2f62374c1350dd2 0x132c0074c0186ae 0x43c47a400f863e 0x82410683329877) (w 0x119406582a08667 0x8545bc40cb8c52 0x1a540128d68842b 0x192463a87710da2)))) (q (q (q (w 0x960e48291033a 0x27b2150c31f1089 0x11961488025162a 0x2644165860d1915) (w 0x2962314c96f0c22 0x187c22f464986ae 0x18a60878628908b 0xf041a9496f8392)) (q (w 0x187c48780131323 0xdac6718bb1156a 0x9ec189436b897a 0x50c2248c4e8627) (w 0xd3a487cd7108c2 0x243c233811b022e 0x46e07984cb1ae2 0x199235fc5650d7d))) (q (q (w 0x7240304845908a 0x25464a8882a921f 0x1d1a58ac37f0741 0x2d02633cb85169e) (w 0x1a46d14b4185a6 0xd242b08db69917 0x324e0348aa88693 0x2f464a4892117a1)) (q (w 0x174e338824d0ba5 0x2ca264ac0f308cd 0x1ae40bf4c9b8536 0x107470d4cb98d06) (w 0x188c29d4cbd8852 0x336e26c890e9983 0xe92678c5c51a99 0x33d61b2808b0af2))))))) (q (q (q (q (q (q (w 0x1a2a67bc1111b61 0x3a4267fc0db01aa 0xd941cf4d01883a 0xa9463a4d0b8af2) (w 0x2aa40d18528854b 0x176405682648a53 0x17662bc8a18815b 0x14ae00f80210a55)) (q (w 0xe6a554c00d06a5 0x2112687c3a500aa 0x13444874d17863e 0x106c213800c9a43) (w 0x4341ba84769a47 0x2f4e2208bd2821b 0x27ac56f82c50a91 0x2b7e1388dbe8a93))) (q (q (w 0x2bf63338afd0579 0xaf26a3c63d1c31 0xdb429d45338a66 0xf6457e4d518372) (w 0x119c30f8627120e 0x132c07f832516aa 0x52c62b8c46864b 0x1e9e2ea87a695fb)) (q (w 0x153a5aac0df0269 0x17846ad4c478ad2 0x178610483af084e 0x14da60cc1c31831) (w 0x7ac2a281950a2e 0x16926adc68f1632 0x73473845a5879a 0x17c0ec4d61865a)))) (q (q (q (w 0x2cba6c9c5510a9e 0x2892597c6150c36 0x12c42874d9f8c2e 0x36a618e86688963) (w 0xc43b4db18b66 0xc41a4db790ea 0xdec23d4dbf9072 0x371e48b8bd89b8b)) (q (w 0x56244dc89b1ad1 0x3712064c1670192 0xcc04d415989ce 0x30d2019c16702ca) (w 0x2c9c6e94c3589ce 0x345b48e11069e 0x327a6e2c013002e 0xc45b4c9f898a))) (q (q (w 0x188c2ac4dcb980a 0x12c22acc62f08f6 0x332c3d544b189c6 0x373661a84b11622) (w 0x373e40484e91cb9 0x12c46e78c9f0025 0x2dd630a8b74993f 0x5c0068b11193d)) (q (w 0x12542784c9f8962 0x19e224ac47d0902 0x116a278c4db0b96 0x1abc06e813b0042) (w 0x19e63aa89750ebe 0x4e609c801d0269 0x18a60e783750c51 0x2b2c3df81e10f81))))) (q (q (q (q (w 0x165c28c8da70b8a 0x373e170888483c3 0x33b218ec31d12ad 0x2792187c64d061e) (w 0x189c23d49e58606 0xd4c23d4ced8c36 0x103c5b94dd386a2 0x26fe4df85ea96e7)) (q (w 0xe040c781930aa9 0x32da6f2c8390c5e 0x26dc6df4cb78ade 0x12fc22f4dbf846e) (w 0x13863a784e09bd3 0x36d23a7c4c3195d 0x10f422b4caf81b2 0x348669086c89b6b))) (q (q (w 0x543b28ccb10a1 0x37c63f4800b0022 0x64c0c685711431 0x51400889f89c17) (w 0x113c3f4885105c2 0x7246418b6a93f3 0x15d42c087510e8e 0xa44008800b002a)) (q (w 0x320c2bd87629907 0x229c008800b002a 0x414008800b002a 0x257442849f993f2) (w 0x21324fcc7e913f2 0x15d42bd87510b22 0x2c00a87470c76 0x20d400188550022)))) (q (q (q (w 0xb724fccdf113f2 0x214417089f90b02 0xb844cd42dd8fd2 0x20ac18c895093f3) (w 0x20ac1698afa92a3 0x2b4216ec7e905ba 0x14dc2df8193031a 0x82e0c9818d0416)) (q (w 0x9ca3f4c31f1445 0xcb453546e58dca 0x320e2ca8c3895a3 0x210c2b4862b03c9) (w 0x8440c9818f05ba 0x15142f4854283cb 0x2dfe24f8b7e8bd3 0x229a6f8c2910bcd))) (q (q (w 0x384e008800b002a 0x1a8409d80230165 0x5f42fa87990d5e 0x2241338019082a) (w 0x16040fe8e8b00c6 0x44005801505be 0x8e709818f031a 0x36c41583171991)) (q (w 0x82a0c7c19101a6 0x14c3b241fd8aea 0x4dc394810f1086 0x1a9c3ba83030602) (w 0x1d440c98b8d0f62 0x178c709864f03fa 0x54008800b0e8e 0x2bee16a8afa8417)))))) (q (q (q (q (q (w 0x1a40c7820b1056 0x2c00a80230e8e 0x225a0c7ce130022 0x1a546f8420b8c0e) (w 0x14ae06d852b0ee2 0x274448b8ad70bcd 0x2dac3c448978346 0x1d9401180530e8e)) (q (w 0x1dd42958137021e 0x2c00a88970d4e 0x36c70981930022 0xc5af87648047) (w 0x15d4295ca19106a 0x2c00a8023107e 0x21540c9818d0022 0x2542011ce13031e))) (q (q (w 0x8c415889785aa 0x8e709818f10aa 0x35d20c7c2a3112d 0x384a44bc193031a) (w 0x165c42a4951831e 0x5444b875112a2 0x165470980110016 0x165c3a849518046)) (q (w 0x542f1885503fa 0x2b5e70980110016 0x7240878de51085 0x1a3c35681ed026e) (w 0xa442f386ed0dde 0x35d603481a301b6 0x7242f38a1503d9 0x35d42b487890522)))) (q (q (q (w 0x68c744874700d2 0x1e7c06d88970ea2 0x54011859512a2 0x8e70980110016) (w 0xa4437387430dd9 0x29ec5ed875c8e87 0x225e008800b002a 0x25462b486c51bc9)) (q (w 0x2ea40ce8743112d 0x2c00a852a912f 0x15d40c9818d0022 0x1d1c44b883f0a57) (w 0x1e7c4a887891d12 0x440058015031e 0x15ac421418f8252 0x160474582671596))) (q (q (w 0x384c16f84d91c26 0x15341fd8bce907f 0x9442185690c56 0x4400580150e8e) (w 0x1d920c9c2110326 0x160416f883f05f2 0x1d4457d879f0326 0x63c42a81fd15ae)) (q (w 0x4400580150bc6 0x384c0f280231c26 0x14ac0fe40238bc6 0x1a411f81ec8327) (w 0x16440e48855031e 0x794529818f8f12 0xb543cf819d0bc6 0x440058e890e8e))))) (q (q (q (q (w 0x15a40c741fd802a 0xb543cf819d03fa 0x2c3a385e303ca 0x63e74480150022) (w 0x165c74480250e8d 0x15a43c48dbf10aa 0x8c41d818f0c76 0x796008800b002a)) (q (w 0xadc17f81c91331 0x15a43c481e51056 0x63c6df863b10aa 0x64400a8e890e8e) (w 0x20ec0c680110016 0x13446d340238046 0x64625f8466831f 0x2c00a80230ea1))) (q (q (w 0x8e2f181930022 0x171431f8c610bd9 0x12bc28741938b2e 0x2c01188a683cb) (w 0x229a011c011002a 0x37434441fd8c5a 0x29ac329421181ae 0x14ae26a84db07f7)) (q (w 0x15542a7825d0bbd 0x15342b488a68a9b 0xedc1aa81fd06a2 0x229a3b2c5e30046) (w 0x1c342f4483b9842 0x1c1a44bc71f107f 0xef41db87ab03fa 0x1e5a383c0230762)))) (q (q (q (w 0x1e5e37c86fd1632 0x228e14888a30595 0x228c6e984d10f2d 0xd4438387470392) (w 0x1d943c481fd06a6 0x7f6011883b0f3e 0x1c1e19e89cf0685 0x1d423b2c569179d)) (q (w 0x15a42ba87890b22 0x15d4512483b92ba 0xef441d87aa9147 0x20ee01183b1076e) (w 0xd542f188a3114d 0x254601183b1069e 0x2b7c28a84330031 0x62422b86cb0936))) (q (q (w 0x1d7421c80df171a 0x1d442cb819d1bd2 0x193c41d879512a2 0x7f46028353069e) (w 0x8c1de83b1076e 0x1d846718dca8f2b 0x7f41a9834f0f2a 0x8c1de83b1076e)) (q (w 0x29f410587308f2b 0x9c42fa420b88ae 0x52c0438019082a 0x34c06f87ff05c2) (w 0x6745df878f0416 0x228c25287510b2e 0x1d746e584390ec2 0x30141a783550bc6))))))))) (q (q (q (q (q (q (q (q (w 0xedc3ca88d503fa 0x6601183bd0762 0x2afc6f986071135 0x82e2cb819d0de2) (w 0x178c32788a30ea2 0x118c06983b106aa 0xd3c1a9845f0936 0x1d823cac0190046)) (q (w 0x6422f87950996 0x229c0118353069e 0xc0c0d08d248033 0x3a243d547959586) (w 0xedc1de80190e8e 0x1d7200cc0230762 0xd3c39081f70752 0xef40fe8c0506a6))) (q (q (w 0x1e7c01183b1076e 0x18ac3b2483b8032 0x1eb44f58b6b0f12 0x1d1c1a8863f157e) (w 0x1eac45187511076 0xec41db83bd0c9e 0x178c1aa8023069e 0x6460f879e8ecb)) (q (w 0x9bc5478bba91ab 0x2c144cc85c504d6 0x18ac3c485190392 0x1d1c00c872111aa) (w 0x193c45187511076 0x301421c85e306aa 0x126c22f875d03fa 0xd4c1d883b7077a)))) (q (q (q (w 0x229c3b28023069e 0x1d841d48dca8e43 0x7f41a9834f0e42 0x8c1d883b7077a) (w 0x17200cc0190f3e 0x138c02e43a989ce 0xef66a78a2480bb 0xbc1cf47218736)) (q (w 0x14d411983d50376 0x172c33b4751944a 0x1a0c45086db0d1a 0x19de251868b0d12) (w 0x17c23aec5cb1309 0x1d962cb8abf12a6 0x303205cc0730171 0x27b21bec56906fa))) (q (q (w 0x20ee4e889291562 0x23564e889291c39 0x18ca2b1c5630c05 0x186430f83d91886) (w 0x250e23084671286 0x1e9a4a8c4a70a11 0x14c40df47a7870e 0xd940df4531807a)) (q (w 0x28560e48aa092a7 0x32244a94a53821e 0x314233495388be 0x2f9a062c5310aea) (w 0xd946684531807a 0x6fc4a980c51543 0x16b429a40c58a62 0x2a8465a41bf8ade))))) (q (q (q (q (w 0x254e2768cba8a63 0x1a8e5338e3f0d45 0x1ed4154860b1645 0x31d43b8876d0d2a) (w 0x11142314aa18b2e 0x2b5e09089529563 0x3217ec03905f9 0x2bb257dc4c9096e)) (q (w 0x2e021c3c62f070e 0x12ec7414aed8a32 0x2ea62248c109647 0x32ea576c19d15d9) (w 0x12dc2304bbf89c6 0x6460798190979f 0x33925f3c4bf0a19 0x87415843198632))) (q (q (w 0xc4439421d843e 0x64462b814b08c2 0x21540798031897e 0x16d47424191846e) (w 0x21ce2ba8a428b6b 0x13641824a4390f6 0x2c9c1bd800c860b 0xebc1fb837c964f)) (q (w 0x18da1becc470a9a 0x2d346c24c119b9e 0x27c432a41938326 0xd0c1a082ff0652) (w 0x18fc2cb819304ce 0x18ac43e8e410327 0x27c643d8dcf1822 0x143c28a842b1279)))) (q (q (q (w 0x10ac20f8e08969b 0x130c49e441f969a 0x107e5a6841f0a26 0x15a443d81e110f9) (w 0x220c28984d10aea 0x18ec0fb8857083e 0x21dc001888710fe 0x9c43b2442b936e)) (q (w 0x15a443d87cd10b6 0x18fc20385750866 0x7dc42b841f1106 0xc443887f0c76) (w 0x10ae21589b710ee 0x21d40c88d3f13e1 0x385a215c2e10856 0x36da210c42d0842))) (q (q (w 0x64644389b70322 0x228a216c57512b9 0x186430b8d1106ca 0x27c60778cb08ecb) (w 0x2dea608c41f1105 0x35c46db4c1f98e6 0x187c4c6880c9887 0x385c540895d0c62)) (q (w 0x6446218b3b0962 0x64644384c5110e 0x143a215c49b0855 0x215c43e81e109a2) (w 0x15ec2c085691106 0x10b443d819112ba 0x10ac4d341918856 0x784023887c898b)))))) (q (q (q (q (q (w 0x111c4b4879f1a12 0x3cc23080310892 0x644216887b1056 0x39d2018c42b09a2) (w 0x15a44ae40478b96 0x21ec26881e110fa 0x64c7224191885a 0x25a6216887b12ba)) (q (w 0x21dc4c6c4e91019 0x64442b887f03ee 0xc6608803110ea 0x25c4419864b1c2d) (w 0x10ac21685151676 0x6462628031110e 0x221c0c8898d1b6d 0x64628780318062))) (q (q (w 0x2d0c4b4827110ad 0x10b443d85970f9a 0x220c24d8513080e 0x1082215c1910062) (w 0xc4289842b0966 0x108617088870322 0x10847308c351b6d 0x12fc28741918322)) (q (w 0xc620f81910062 0xa6465384411999 0x1a343228ae68323 0x107e389870d0db2) (w 0xfc65da83f1112d 0x307a210c83f0dad 0x1df437e81c9174a 0x166c581442b96f6)))) (q (q (q (w 0x41c5b28c2f1bda 0x1bf40e485190596 0xbd2262cb7b0efa 0x13544da82f58332) (w 0x1314305858d15ce 0x2dcc215832d0656 0x245c3c687c310d2 0x2dec3ba89eb1632)) (q (w 0x21ec43e885b0a32 0xb7c2ba856910ae 0x332c31b86330fda 0x220c316887f10e2) (w 0x221c2278db718f6 0x21e429188868857 0x2c9c240442b8856 0x11142498ac109da))) (q (q (w 0x7f41a58c88898b 0x13144ec8b890242 0x111463d8883101a 0x21d4443882b0c5a) (w 0x1e5c67941fd8856 0x220a262c1c91c92 0x21e426c84c5001e 0x333c43e882b091a)) (q (w 0x221c42b842b10ea 0x1fb40fe8877021e 0x33ea246c80d05c2 0x2dcc3e18d4d05ea) (w 0x2c64196832b07ca 0x2d641a587670f1a 0x20b4487851916d6 0x2e440e484d910f6))))) (q (q (q (q (w 0x21dc2ba888310b6 0x18ec4cd86150c32 0x21fc438863703fa 0x221c11b887910ae) (w 0x21d42468b0110fa 0x374a0fece890856 0x8de60d81230242 0xbd637e8777147d)) (q (w 0x163c2688c45157d 0x18fc1a5c59703c2 0x110c43d442b83fa 0x178c316885b0856) (w 0x220a215c85710fa 0x18cc16f842b0af6 0x2d32215c62d136e 0xdc41cd8c0d07ae))) (q (q (w 0xc43f6843112de 0xd2c43d448d90ae 0x15ec441885b0c7e 0x15d442b81fd10fa) (w 0x15dc0c9887a8697 0x15ec441834b05be 0x349c1a5c1fd10fa 0x24f41b181be8a47)) (q (w 0x6fe221861718f2 0x1cc42ca82711ab5 0x10cc22a8c390f9a 0x144c1ab849b080e) (w 0xdc426887210a1e 0x21d44b78439098a 0x6fc441885b0eca 0x7f432784430c2e)))) (q (q (q (w 0x215c1a581c9021e 0x21dc43e80310fda 0xcfa0dfc5230856 0x2c1419482ff04ce) (w 0x1cc60e48af91332 0x31e2246c48d10ed 0x220c2468d11127a 0x18cc43d86190e62)) (q (w 0x148c42b810f037e 0x1fb421588770696 0xc643e81fd0062 0x21ea0dfc3ed09c1) (w 0x24a44a48abf14da 0x621a5c7550ea6 0x1dbc0a2807701c6 0x18fc1a5442b8292))) (q (q (w 0x2ae45a5434b83fa 0x27e4441842b101a 0x101c55f8a428857 0x7f431f834b09fe) (w 0x129421c8c12891b 0xe045ca887c89c3 0x163c42b452386e2 0x18e443e885b0b02)) (q (w 0x220c2cb862d1602 0x1cc60fe8d8d10f6 0x1d962528a3309fd 0x5f447a84151349) (w 0x20ae564833e8edf 0x20ce3dc8d670f59 0x160a41fc2971831 0x1cec679458384e2))))))) (q (q (q (q (q (q (w 0x35043e387c10dfa 0xa3421a86030b86 0x1a942bd88f50f9a 0x72426283bb1106) (w 0x215c0fe8ccf10fa 0x1fb408784d905be 0x2eea44bc88505c2 0xb2249ec32b065a)) (q (w 0x1f1c37e82cd107e 0x195c2d1893d1222 0x18fc43f88710ca6 0x252449e8674907f) (w 0x33f452f87530b46 0x33ea4b4c63f1062 0x53422a871d06b2 0x1b6c16586b50c22))) (q (q (w 0x220a35ac32d1832 0x7c4133826f0ac6 0x6642d18c7510fa 0x170c20383eb0d6a) (w 0x261433a8bdf09fe 0x25244c4876b0eb6 0x1ecc3db86fd0da2 0x4ac41f87b90f5a)) (q (w 0x21fc43889690262 0x7f416f88570c7e 0xb843f680dd01ae 0x15bc31943eb910a) (w 0x24f409582cc8ac7 0x195c41881c90b3e 0xd2c37e887d0ca6 0x1f1c3df87051252)))) (q (q (q (w 0x21ec2b1888314da 0x7f431f887f07d6 0xb843f682df10ae 0x221444b88770c5a) (w 0x149428b80528697 0x7843d9887d0ed6 0x215c31f8597157e 0x1f3c44143eb83fa)) (q (w 0x34c443d83eb0a4b 0xd2c43a8ab106ae 0x21dc31682df01a6 0x21da1a5c885112e) (w 0x1ad6442889718f6 0x27ac29185690735 0x1eb41ab887d080e 0x2afc1f581e1125a))) (q (q (w 0x18fc35a88830b2e 0x221416f885703fa 0x21d21f5c89710ee 0xdc4306848d08ae) (w 0x216c0e48ad50a8a 0x24a43bb870510fa 0x29b43df87c112ea 0xfac43d85631106)) (q (w 0x215c0fe863f0696 0x225c43b862d05be 0x2764406434b910a 0x3224075879f088a) (w 0x129443a84451386 0xfae31681fd0936 0xe0423d862300a5 0xfac1a5862d09a2))))) (q (q (q (q (w 0x221416f889710ee 0x16845db8d8080a7 0x1f0c32986570b46 0x1dd458c86fd1252) (w 0x1492246c63f0efa 0x21fc438848d16d6 0x21f40e4862d03fa 0xd2c26a84db00a6)) (q (w 0x215c44b887707d6 0x1f02246c88505be 0xbd633987c705ea 0x33ec3c9826f0bd9) (w 0x30e4329840f0f6a 0xbd4195832d14d6 0x21ec2b1888310b6 0x14c43e81c9091a))) (q (q (w 0xfac1a584d509b6 0x215c44b88770c5a 0x18fc43f887105be 0x194a029c88503fa) (w 0x135426d8a6b0e62 0xbd4196832b10e2 0xd2e44181fd0c7e 0xd2c0f08d8d10f5)) (q (w 0xfac44181c903fa 0x78469f887a8697 0x220c1a5887709b2 0x266c029888503fa) (w 0x216a1a5c053110a 0x221429f834b1336 0x2c0443e434b80a6 0xd2e44280530696)))) (q (q (q (w 0x25241f5c41f0bd1 0x2245a3441f93d6 0x1cec3e68bd9077e 0x1f0420a87ed122e) (w 0x3504635842b0f7e 0x18fc17c887709b2 0x21f42f1885b0b2e 0x215c43d80530ad6)) (q (w 0x160444281fd0696 0xbe61a58857110a 0xd944bd8ab31b3d 0x18b443b81f710ea) (w 0x15dc31c86170c32 0x193c43f85e305f2 0x215c029888503fa 0x15f444141f78696))) (q (q (w 0x14c1a5885703ee 0x175c5394053910a 0x24420fbcac90636 0x5540bc41fd8fe2) (w 0x2c5c13d8ac885f3 0x43c0fe434b94ce 0x170c4c2442b89b2 0x21e46678030891b)) (q (w 0x1e9a018c88500a6 0x2f3428440538c5e 0xe561ca84668a47 0x1496316844508f5) (w 0x32d41b286231145 0x11ec1b885428ad7 0x155223dc4370c1a 0xe0428e855f04ba)))))) (q (q (q (q (q (w 0x9762ed85df0c5e 0xfc22a1c083189d 0xebc67443f189f6 0x14e2ad80528aab) (w 0x32ca2bec5d30ce9 0xdfc68545a18712 0xd944ed45d380f2 0x19d607b8b5a8bb7)) (q (w 0x17aa35acdc70f1d 0x31c1a84705935a 0x1c7629289af1052 0x28ea0abc1571731) (w 0x12dc73d4731896e 0x271456489088f3f 0x1c744e1427984f2 0x17b238ec4451912))) (q (q (w 0x4740a446b58d6a 0x1f3626c8bd08f4f 0x2e23f6c44d0249 0xcbc6e840b98852) (w 0x37dc1f147f1938a 0x20a625f8af0901b 0x116422b83cb1b91 0x215e3068b80907f)) (q (w 0x216e0118e0b1099 0x21c629c8aa5069d 0x6e43b1c0190ec5 0x8c426487190e2) (w 0x213626386668047 0x21d607480fb0ec5 0x21de42e800310bd 0x21e645d80031195)))) (q (q (q (w 0x21ee22384b708bd 0x21f607380f7076d 0xd84213c4270749 0x220e1738e4690ff) (w 0x622ddc5bb1b51 0xafc0dc82b9053a 0x24441268984910b 0x12bc25d87aa912f)) (q (w 0x43c52682cc9213 0x54c0bc49698872 0x263613c80be92e3 0x55a260c4bd0981) (w 0xcbc1874157853e 0x176225805c861f 0x8da398c4470e61 0x161444142378c5e))) (q (q (w 0x1e962c387a49107 0x3712120c2910481 0x3545be49998782 0x12b61e384ac934b) (w 0x221a1bec62b06f9 0xb2a315c80501be 0x37ea4d6c29105ae 0x276e22a84571782)) (q (w 0x17fc2a882511b25 0x12cc27285108aa3 0x276e47c89da9467 0x1d8a4fec9fd0bf5) (w 0xc4584a3b801a 0x1cec2394a3f9182 0x2b9c4b287c10256 0x2fe2095c4d90b8a))))) (q (q (q (q (w 0x157c4be42e985d2 0x2cda4bec62f0a3a 0x2e2521c5ab16ba 0x24c0b340b9812a) (w 0x8400e8b80949b 0x8fc51a81ed0e86 0x67428c82910392 0x297e0758cd4803b)) (q (w 0x153c0d8838d0aa1 0x37fc423851d0c5e 0xc5c19e438d8ab6 0x37409b454f85aa) (w 0x9842ee455180d2 0xdb46aa8538908f 0x13940f241b38366 0xdb62618d3283cb))) (q (q (w 0x29b670784e5163d 0x144c27284eb06d9 0xdb64118a6d0a2a 0xf5e1cd83d71819) (w 0x29b60e485c505e9 0x1be40348b190481 0x67411f82cb03da 0x35a406d824094e7)) (q (w 0x2c6434786f513a2 0x12fc64b4a818df2 0x2ac63a78b26954b 0x31ba559c15519cd) (w 0x1f8a257c447095e 0x15044c74af182fa 0x1abc3af87cc95f3 0x3943b047cd8d4a)))) (q (q (q (w 0x7244d640f581ea 0x1dcc3f149ad821e 0xb845924b039876 0x37e42f94b1f9206) (w 0x2c963a9878d0a0e 0xb14303859b118d 0x13c433886771bda 0x252449d8ad917be)) (q (w 0x1ae459289231242 0x4fc07080d90d06 0x674148843909b2 0x22842e5849d16da) (w 0x17cc67b8dec89e3 0x1e4c4898bdf0c0f 0x1bb41ad89211292 0x13c46b4898b0dce))) (q (q (w 0x10e45b688a10b96 0x12740ce84d90522 0x24841a4891289e3 0x35a44c586e706b6) (w 0xa4421c813f1a0e 0x21a43034349833a 0x172c48b87930a2e 0x34543aa875906fa)) (q (w 0x36ec5ef837106f2 0x24844a4873f1226 0x13642f18439089e 0x105465c437d8ad2) (w 0x34b428180e101b2 0xdf437387531ad2 0x239c1a4871909e2 0x22a447d8129163e)))))))) (q (q (q (q (q (q (w 0x136409f88f11206 0x21bc21c836d11b6 0x78c53d43498522 0x1d043578695026e) (w 0x43c0f1c91314c2 0x13641a488050c56 0x21bc1b688db0872 0x78a1a4c8870522)) (q (w 0xa4421c810f01be 0x23ec0708a2c83c7 0xab41ad874286fb 0xb2c087837d1316) (w 0x21bc0e48959194e 0xdf621c829113aa 0x329c0f68021107d 0x1bbc491868f13c2))) (q (q (w 0x262c15686e70dda 0x10e414889d50392 0x181e57f890289e3 0x7b40f5827100d9) (w 0x248c30382ca80db 0x38406c806d0d92 0x13c4069862b01be 0x275443781c906fa)) (q (w 0x10e444382910692 0x184395883e86fb 0xb840a280d309b2 0x27540e481050222) (w 0x10e41b688db0522 0x21bc0cd8903033a 0x236c14881c91a56 0x181e437843906da)))) (q (q (q (w 0x181c402862b1359 0x23ec1a4837d033a 0xd26443886f1152 0x7241b68d1911b5) (w 0x26b44fc880486fb 0x240c0ce88fb1152 0x35fc19589328c0f 0x6740cb829111f6)) (q (w 0x18ca315c8a90336 0x228422a83571cde 0x1bec4ba8a4b120a 0x364683862b0dea) (w 0x674473856f0c0e 0x240c45488fb032a 0x275443783491202 0xdb446d88870522))) (q (q (w 0xb840a046078872 0x18c1be81050c57 0xab40f6880501a6 0x1be44e8868f14f6) (w 0x21bc0e489030dea 0xdf630388870522 0x215417f82e1162d 0x7b4031862a8cef)) (q (w 0x19dc51a86ed0d1e 0x84120462b81a6 0x27ac34781ed09e2 0x262c15686e70dda) (w 0x43c41188050c56 0x240c1be82cb020a 0x21bc0e483491202 0x181c21c88870522))))) (q (q (q (q (w 0x23c466789028043 0x2c0447840218042 0x906481802105aa 0xd2608784d90989) (w 0x208c35282d51605 0x236c42a84d9152e 0x724010890306da 0xdf6120886f021e)) (q (w 0x149c0f5806d0b4d 0xb346d986db0332 0xa5c37e8b190d12 0x29843a0873d0532) (w 0x72445488fb1226 0x1cac5f186c906fa 0x21bc3b388690872 0x376214bc2410a32))) (q (q (w 0xaec0a3829d0106 0x240c16d8105028f 0x841be880501e2 0xa5c14c87808577) (w 0x10e445482bb14c2 0x21bc3b388690392 0xa5e12088e70a32 0xaee1ba811315ed)) (q (w 0x2a5c08280f1028d 0xdf440282db052e 0x146415d80211206 0x90443781c911ce) (w 0x376c0a241478872 0x2b1c30b86b70292 0xdf440282db0aea 0x4140a380211206)))) (q (q (q (w 0x27e46d689008043 0xdf4402886f0392 0x1f1439e8b191206 0x90401089131496) (w 0x18041b688db09b2 0x189c583402191f6 0xd943a841478cea 0x14d2120c51d17e6)) (q (w 0x381214bc3631c5e 0x3e40a2814b028e 0x184416340f985a6 0xaee08f851e828f) (w 0x3e445e8021119a 0xbc3b042c785a6 0x208c08e8b9b0282 0x8446683171bea))) (q (q (w 0xb1c07a80f9117a 0x322c09d40f585a6 0x2db44a840f9826a 0x368426b84d3075a) (w 0xb1e55f835e8283 0xb6e11c83e10b81 0x28a21bec4d9112d 0x366c5eb43e18daa)) (q (w 0xf1436d89b50e1e 0x17240e28544898b 0x165c5bf8b6c838b 0x248455382c889e3) (w 0x21c6cb451f9246 0x2b7a2d3c47d0706 0xee426745c98d9a 0x31469a44cf875e)))))) (q (q (q (q (q (w 0xbc50c40c588be 0x1152300c62319a2 0x194a303c4a50872 0xf2625384ff0792) (w 0x18ae1468435169d 0x3722120c55f0481 0x1c241af4675804e 0xf061e08b2686bf)) (q (w 0x39614e80e51991 0x29e233bc9e90541 0x17c1d046d58796 0x1741d4801280bf) (w 0x14742ad8c5c80bb 0xc54141833e8753 0x13942758b34862b 0x1c2625b8aba8ab7))) (q (q (w 0xc22387c3311591 0x115c53e89750bca 0x255c4b84309894a 0x2b9a141c9c50506) (w 0x47c2d043238646 0x99c403801c8b43 0x21ac47685e597ee 0x34fc171856911c6)) (q (w 0x15a64fc82e10c76 0x1d8a38cc07718a5 0x367208bc719022e 0xd0c19e8217139e) (w 0xc5c01842178c6e 0x1d8c0788c568e87 0x30fc4fc874301ca 0x15a4072c2e10062)))) (q (q (q (w 0x233401088bc8ad3 0x195c1be88828ec3 0x1edc3e281fd0ca6 0x1e0626c895b07ce) (w 0xb547448d3f042d 0x332210bc031062e 0x201e07f83171936 0x2da22a0c541077d)) (q (w 0x143c3a7883f8966 0x78c40f84d1186e 0x12bc54088e290ab 0x7242128b690596) (w 0x12fc47685151676 0x43c42a88b9199e 0x15a440082170522 0x375242ace8910d6))) (q (q (w 0x30d4287851509c6 0x21a4261883e90d3 0x20fe42a88c9186a 0x24ec42ac06b04e9) (w 0x2a045db822703da 0x9400e823f17ee 0x67447982910392 0x333c476486990d6)) (q (w 0x238c74488691107 0x1c82434c62d0886 0xd9465a8a1905fa 0xefc48983711172) (w 0x110c30b861909b2 0x2a0452588e30aea 0xa8c0e482cb0df6 0x220c087829110d6))))) (q (q (q (q (w 0x3a2440088691192 0xc73e802085fb 0xbf446b472181be 0x21a6252845685fb) (w 0x220e07e80eb0ec5 0xbf2443c0fd129d 0xbf610b8569107e 0x116a16cc0df05b1)) (q (w 0x248c4ba8a7f0b4a 0x2d943c282cb0dea 0x72469b86d70dba 0x18fc538851d1186) (w 0xc040ca8be50336 0x320453d8d6913ca 0x231425280df0af6 0x16961488d2f10be))) (q (q (w 0x182414684351805 0x1ee44ce84570faa 0x1bbc34a86ad13c2 0x129473f885f0b4a) (w 0x37c0678d2f0af6 0x205420b87d48b4b 0x29ec37786ad133a 0x20e406f809717ca)) (q (w 0x1d8443b831f0006 0x105e697857b0b4a 0x2a5c63f81c91165 0x184a2d2c4d9021e) (w 0x19541e489e513da 0x16943d686e70ea6 0x8f431f81fd0656 0xbfc18f8ac90ec2)))) (q (q (w 0x43c1488835116a 0x1f4a3c2c8ad09b2 0xca435287c911ea 0x136408781fd0b4a) (w 0x20fe0e48a728b4b 0xdc04b88b31162 0xa8c3c285a50ec2 0x22b40878291106a)) (w 0x34bc2bd841710ba 0x82f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(2,8412530502476195242009),(6,119860593524869),(7,1139543211171397791),(9,119860593524871),(11,119860593524883),(12,80273342496881),(14,463926290983329833),(16,138546787311701),(17,1966243),(18,486445391383273513),(21,990895282383405189),(24,1474612),(25,8117486230121823289488),(27,9335092931777203462169),(34,124825354434387695450136580),(35,20771479621279251839931340023090495532),(36,15348082927576656674823),(38,139103321915554),(41,1085494519158989007),(44,113260906021007),(46,9076811512392852275335),(47,1044942876897771655),(48,1860048775423967270),(50,10330320810210796642311),(54,6003873029522664707172846482276356),(61,7674534665130284777605),(75,1139543212245352610),(76,74961518311344329976963220),(83,936845489248256133),(84,6862963503626974257287),(86,72845418439608621499465887),(87,67102983763327300746215558),(92,112710613344391),(97,101166882341026),(98,616564265711256720180036141224),(100,66498963705999737104801932),(101,5071211535724672348083226269925556),(102,981886983952621719),(103,67),(114,16711360564),(122,138550613057660),(124,1012719580152844817852717539348),(132,3468379716618840866835),(134,12618036868861837647879),(138,25994340200031293565616132),(139,8855265905133464248452),(141,1139527814586032281),(147,7896021713497137275014),(149,2474733777227801225469692737691669),(156,1261025489527685125),(159,3468379744108309454855),(160,8276094665860639745236720230613024),(163,1396172514904227881),(167,9150670524837828640913),(171,968376734893375635),(172,1108009217821393103),(174,120960709206169),(175,8154397733217776050318),(193,51509734987502575367690101888523583492),(194,127008022667411),(195,8892393620598848618670),(196,12581165902558564524052),(197,762659319474357767117593583620),(199,1720497661591560295),(200,549493036447744019),(201,828731058497052773),(210,10773348923201055662084),(211,10773348927599370608644),(217,70126147137343278460076165),(221,810742502202318980),(222,1026915284316102788),(223,262472306053458114634186285122),(226,13208377720165357707305),(229,10920936384940078211079),(232,1126003273486475423),(236,95668787273862),(237,126455515512999),(238,126455515504774),(240,4612194981816908365865),(241,3468379745757778223129),(242,123709756711071),(243,84626615338611193600483348),(251,623994626140793147029099774114),(254,563001636306796566),(259,1806001728584532012),(261,37783101282031963524636692),(263,107599010140683813456879657),(264,14942245541958624911366),(266,139104932765849),(267,2039860),(268,102266259734690),(270,1387137825576951828),(274,11363685274753373192237),(276,596758434119231254397359390888),(279,851279296895164548),(282,999920074226868371),(283,8523395679379462021252),(287,1337625720956297257),(288,623994323872435739779399057576),(289,10330559509787811454981),(291,170427658133519),(293,1216014784571498502),(295,128452426897000134244352014),(297,1139531664621764770),(298,16980590817),(302,1080995317578129614),(303,122060220211335),(305,131401304367238),(310,114362363207689),(314,33853833920188962826453008),(316,8117364618637360636044),(318,8892267488468435869832),(321,8191151594932198842510),(331,8560320698774472671368),(336,16980590805),(338,107598382906348208862437427),(343,30528513261090075635253253),(349,118209849270407),(353,4612122919274463871008),(355,7708117872316525064986577489928196),(359,1116971878934913049),(363,6308091860250353609142682482032660),(364,4612122914324513988633),(365,138554371768461),(366,10939588632),(369,16711491737),(370,8781690632659352674449),(372,170428396429334),(374,139102986371234),(375,210027525054511),(376,1117010915759415428),(377,1044962121573073032),(378,549499634591449126),(379,2924853),(380,999919526551478414),(381,1261055726567235592),(382,16712073328),(386,4612122918174616682528),(388,2535603291982294453978966109339668),(389,1031423831812882568),(390,101165942694033),(391,1139513522008613011),(393,1139543209560907938),(394,104465752760465),(396,1080994216388567221),(398,1139515721770090655),(401,14094924823110016024646),(402,1139542662422634677),(409,12819210398),(413,8191129076934062063766),(418,15680241429891399680048),(420,4169428084752130580505),(421,132503500505247),(422,224307217989731),(423,887298196832829572),(424,896305396087570564),(425,950348591616016516),(426,124804368744580),(430,97926090784100854744162325),(431,1787984032748314628),(435,1540282755714834454),(437,9335083949321390563534),(438,16913277052),(439,1026937276964839556),(443,1468220762757849094),(444,1468229558850871302),(446,1720443783642538031),(451,1040455223410835663),(453,1035945575865442438),(454,72846562344937014544752821),(455,188022595969046),(458,990909030036832393),(468,1085494519158710445),(469,168797668150216573936684183442075429158916),(470,15053020595190753755202),(472,923326993851793540),(474,262463237744553761984097738756),(475,932334193106534532),(477,1860038328989302809),(478,76171182117838041390915780),(479,1540284404713701401),(480,981902930092851399),(484,114860939934234693262360653),(488,1076480171736342663),(491,8560316192426536075462),(495,9335065931073784578072),(496,262470492258846274375257702404),(499,1062184593820167800035664404501),(501,4259929636046356571905761915381018138847576130),(504,3992312526887182991684210175118659438808416288),(509,63140865403075485556377005533702864942),(517,12986944728737727643665),(523,5050916743093554942334003166224409),(527,562165247730158334401667718816080211836994),(528,59485184138905808780496886024922054700),(529,8892262985418564313228),(531,1085495067304034440),(533,563003285574238233),(534,16711983257),(545,16712122597),(562,93096623288784281955377193),(566,4605525852409051265916048618507919395421044740),(573,108207937653510898394652755),(574,122060220711062),(577,123709488226454),(582,210022760947806),(583,1891562427138105370),(585,139102651064525),(586,74357203016031898994720918),(587,12987016787982039588881),(588,1387177408666705956),(598,307041169708493863709477290050),(599,125909182669013),(600,139103322202327),(608,1139534415615606868),(610,4237311746851006945207732484035279731477020676),(615,1135030266232471759),(624,37782510954693660795731988),(632,8276163990502839726534314276036674),(637,1585320401255964704),(640,1085494518219407496),(645,132506252460252),(653,222108194734179),(655,1860034479557951510),(657,29319845686869884097708052),(658,1121518367436087494),(660,881497936505247464562423439365),(661,63140865403075485740866971965516628014),(663,139104932503720),(664,70126147105799939059515524),(665,71637304308265030409142420),(672,103367253218159251729735705),(673,950348592085876873),(675,960734561463297069618152284164),(676,15237506057473788264511),(678,74357793388417197140459718),(679,16711663797),(680,10330559509787341668357),(681,1071984270166769830),(682,123160269267102),(683,76473745654667421699965096),(684,8781690632659889864870),(685,8412728730136951906404),(686,1080994217999245484),(688,188022797295635),(689,136905708413157),(692,16711360624),(693,76171514195260164309352596),(702,115465919339359775612452942),(705,10920981420936486133777),(709,132506654990502),(710,1720442134777831503),(711,115154353777909426801123369),(712,4612194981816908029993),(713,1013428127954239647),(720,1040449725516685447),(723,8191322731717636309137),(724,61147003104704680988997221355635703874),(728,2941239),(730,1085495067303870637),(733,139102986543277),(734,1139543211641389218),(735,1135039063399170220),(736,1135037413527748780),(740,13023910245339240800273),(745,8449568166842706763911),(748,1031448573777354916),(749,125908847075475),(750,131957436235950),(751,131957436039342),(752,8892375605099149762725),(754,828718963063431209),(755,11363649242107861958661),(756,108210888628097960200814670),(759,1139538264443338957),(763,136355616866513),(764,4058720597062372016160),(765,76171219038349435975893196),(768,574473397090852727759310225545),(771,12544348973408069525572),(777,277331515939669825596911108140),(788,56630687506439),(789,132501822644359),(801,1711436585125765173),(803,139104395993301),(804,13134969048988199067689),(812,1711436585126035516),(813,136354408882380),(814,14942340134597927993410),(816,1085495067438088367),(817,76473782543651418662207672),(821,8458527442285725207711897794977828),(822,422001312409900257559334009408367641116678),(826,3689691126248151072774),(827,1139531666299584660),(828,13023815693936053395461),(830,1751936540138848260),(831,1878051627853299732),(832,1769950938648330244),(833,1787965337157812228),(834,1391626030229389320),(835,1751958533056086060),(836,1823994134176776196),(837,1842008532686258180),(838,14610298741271156064322),(839,3481897),(840,4612100396326377136148),(841,136349710696585),(842,3547445),(843,154484739457046),(847,3481873),(848,3547409),(849,101166412480671),(852,3449113),(854,3514649),(855,3547417),(856,1274554979637575684),(858,34156213174254881670201392),(859,1044961022799421573),(861,3318049),(862,3350817),(863,132506654990512),(864,3252517),(866,1139537711398584407),(867,15089819494548301324294),(870,2892073),(871,1396172512689463318),(872,3547433),(873,1769972931565568044),(874,1711436586065436741),(875,1783483730447679532),(876,14499618272979467206722),(877,1819512527466643500),(878,1842030525603495980),(879,130857387729111),(880,9076883579334148350118),(882,15089657353967874932752),(884,2213847997219260776468),(885,1531274456545517588),(888,14056905428455328612372),(889,1844890602695607746582),(891,3137847),(894,3547447),(895,14942340130748496445506),(896,1116994422614433833),(898,1616854396015837264),(899,103366576767141),(900,986405429000265876),(902,3252551),(903,105016045355167),(906,218259904036963),(907,3318087),(908,101165741318279),(909,126035128804232467466305562),(910,9187478468785342161058),(911,14610298737421724516418),(912,436896998315434009),(913,138554573168781),(914,1878068121400131634),(915,15237560097920202039335),(916,108202661339683947062591529),(918,4501501001627026997318),(919,139104999923900),(920,1126021967331893407),(921,127008492937429),(923,34155954870289456265691158),(925,3449175),(927,1540284404713824326),(929,1548340),(930,2150185501824428796423941451300870),(931,756685010740740136),(932,262472305979671137239970709570),(933,262463237744553761983627837444),(935,15101313229),(936,41875550220003123967781196619742249125),(939,13577366650332836921392),(941,3514721),(942,1720443784716337231),(944,138552828133500),(945,131951194325124),(946,37783433305411993446514748),(948,1661881595122647120),(949,3449189),(950,3481957),(951,34155733495824480477560849),(953,828761848111423633),(955,3449191),(956,1108018014988288207),(959,10330559500991047294984),(960,20771662150583564192132749380511014934),(963,2271904730338006202848682145497134),(964,1035908187637710950),(968,3023157),(969,3481969),(970,114859316620751259287593005),(971,1400681613432176678),(973,1860053722890649650),(974,1008890439170834528),(975,986405427054018700),(976,107605761626495690282967060),(977,1031448572636463213),(978,33854018585804027250196524),(979,968375085625974920),(980,9335065928322052685958),(981,136354073264332),(983,1715933587817988144),(984,4612194980714644938793),(989,1724940787072729168),(990,2535581006945671939854045827956777),(996,132503903371409),(998,1265564827444174880),(999,16712122609),(1000,76473745681695617137934504),(1007,13577366650333441073200),(1011,16980517069),(1012,16980222149),(1014,7933050298088102748294),(1015,936861434247258248),(1016,6530877072654057218190),(1023,981897982155882520),(1027,75263491439771162812629137),(1028,86871217586308),(1030,4787215711312213236697871265726632),(1031,1085480221950484616),(1032,1085468676608802952),(1038,139104060399804),(1042,1616859344019447902),(1044,15101239441),(1045,104465417224354),(1046,9335178533160573698252),(1047,1085495067438252168),(1048,12987070831177568526368),(1049,1715931938080210966),(1051,4612235513113841639501),(1053,126035128835757662777286697),(1054,1022421581635592351),(1055,31133566336097861371109398),(1056,7748727289708029658852625431715862),(1058,1139531666299584700),(1059,131957436235967),(1060,279807698323486957053413761044),(1061,136348636086288),(1062,9335178530960543686844),(1063,1116972981131706408),(1065,1108003719121903763),(1066,2271892336428547960621492194189321),(1067,30528439411059537521967124),(1069,15369674915),(1076,12544348973407935283220),(1080,4868352778273971378819967776604294),(1081,1121522215592526022),(1082,131953543258246),(1083,1139528367697362984),(1084,139104865665236),(1085,14698586308),(1086,7859245309593845407878),(1087,1085495067840979080),(1088,139104932503700),(1089,131955690741894),(1090,69217939977471082215030897),(1091,14295908485),(1093,34156213174254881670037540),(1095,1337631218984419376),(1097,34156139337704901708029969),(1098,136905372278937),(1099,210015110283311),(1101,267425577478387965482737369108),(1102,1139536614571491490),(1103,12987070831176427241489),(1104,123314344747336099095494722),(1105,76171514195260165181767876),(1107,136349240836228),(1109,1112492474403037317),(1115,981901280825409620),(1130,15385147558008749203492),(1136,117110337642646),(1141,279807395833728110513388732462),(1146,10330613552982870114321),(1148,15385147574503235821645),(1150,119996218070688392208875524),(1154,12618036870511105556559),(1155,1139548160517644476),(1156,1117016417478811854),(1157,2892057),(1158,309514329740841444447195701270),(1159,1860048775423967273),(1160,210015110283326),(1161,1540282755446382614),(1162,210013029818430),(1163,3416421),(1164,34156213174253781957345348),(1165,28412966809682178847457288),(1166,1387155418501259289),(1167,12148162713),(1168,3383639),(1169,3383607),(1170,2287634973514098982932),(1171,3136225744846726570006),(1172,3416445),(1173,132503634845858),(1174,37783433354953239219109968),(1175,37783433354953239219109920),(1176,37783433323428041827393568),(1178,1720443784716410942),(1179,2810137),(1180,12617996335915704442950),(1181,170427859460137),(1182,477416199211614252),(1183,36876406926329292692013126),(1184,138003474981012),(1185,9335174029560409399444),(1186,170428463489046),(1187,1531274456680013844),(1188,3383679),(1189,3137917),(1190,846776246419480716),(1193,1108005919286091926),(1194,37783433377478385121067088),(1195,105014904504479),(1196,11474338740140002156585),(1197,3468402264857574031380),(1198,16712007833),(1199,936832844864536709),(1200,12416393256),(1201,4169428083101185515561),(1202,4501501003276764282912),(1203,36876406926330942429200416),(1204,3210116313280856506393),(1205,10330568516987066195975),(1206,8855391997672062066729),(1207,463918595072925721),(1208,999903583431549070),(1209,16711614633),(1210,3416405),(1211,29319919527918515348176916),(1212,128103306002456),(1213,1062975421309026473),(1214,127008962699430),(1215,1878030185027371028),(1216,127008023134358),(1217,12415467544),(1218,210015110414430),(1219,16846364904),(1220,3449173),(1221,25692699239112873404039188),(1222,66498594654009828322672776),(1223,14094852763866106617878),(1224,65894242622850078675615876),(1225,120960574963917),(1226,210015110414398),(1227,122060220391559),(1228,68010121102126211715170406),(1229,16712081592),(1230,10330613552982870097937),(1231,120960574922900),(1232,9150521906048984481808),(1233,3800484189479333339156),(1234,3209972179399069605907),(1235,16175079644),(1236,1387137825039876101),(1237,4612194985664729186352),(1238,17614360279953616567925542525811761172),(1239,1121518367436087431),(1240,1139543212245614780),(1241,990895283188695173),(1242,262470492037476332793191841836),(1243,16711868600),(1244,959370087072440467),(1245,16980287669),(1246,968383332164452484),(1247,61146779985817524438604509915531132972),(1248,139103590523025),(1249,120960709206164),(1250,102266460979345),(1251,9335043397681277059217),(1252,1720437186975481918),(1253,139102516822164),(1254,74357129229057803179778183),(1256,3416373),(1257,8855504633851362640020),(1258,463918595878305799),(1259,1139540463332327612),(1260,1108003719927292039),(1261,4650222659586080175621638772194707298239266894),(1262,14295867539),(1263,4612194981816908349520),(1264,3514709),(1265,9297843613625530097688),(1266,11363757328498919055401),(1267,139102985756733),(1269,3383655),(1270,11363649245956354228265),(1271,210013231210558),(1272,10268885125),(1273,84122707058824),(1274,4612194985665198800944),(1275,34155733495824480477544465),(1277,131407076188334),(1278,76171219038349435975893189),(1279,123709018398917),(1280,846773498512949407),(1281,14094852755069543628822),(1282,12147957896),(1283,132506520756388),(1284,3121461),(1285,9335133490566693093524),(1286,1391681012522254396),(1287,14295867540),(1288,84122707067025),(1289,4612122915425703395350),(1290,1396172512890789910),(1291,101165338525829),(1292,1044961022799683748),(1293,1540284404713799750),(1294,3800484171886341963784),(1295,549490835746865190),(1296,114852565035847539765919788),(1297,139101979844796),(1298,76171182117838041390874820),(1299,115461308148790088759722078),(1301,1661854653530554404),(1303,37783433377471237355864141),(1304,1878069772278267964),(1305,123709756670111),(1306,169328817643556),(1307,32039670540121858879045636),(1308,139102919516319),(1309,8855419053362740609158),(1310,37480832969660160073408558),(1311,1139536064413335652),(1312,170428463489062),(1313,9335137994714465665188),(1314,4501442454832206561312),(1315,1724931989905834064),(1316,3121495),(1317,3514711),(1318,990895283725615249),(1319,10920927384338698674214),(1320,1711436585461653596),(1321,11437445244293854076953),(1322,70126220933327874010955926),(1323,1387199404939059250),(1324,13134568224770857803817),(1325,11811676221),(1326,32040297760945562395926534),(1327,14765695123),(1328,3468379744108309430294),(1329,3468379737511440990233),(1330,29319919473846178935898120),(1331,101166882242719),(1332,9335137996365948010660),(1333,309519165997544756919495245870),(1334,549501283858890793),(1335,1715922041267961924),(1336,4706086072895540145821421006397460),(1338,999903583431549078),(1339,262474421489161483201370275844),(1341,1387155418031357977),(1342,37783433354950489835978772),(1343,15200680126069894455316),(1344,93997782959209305279373337),(1345,1711436584052219964),(1346,15385147560759206117436),(1347,34156139337732942207516704),(1348,3800484180132679155720),(1349,15385147566807594008612),(1350,11363577184513824161817),(1351,60479716868155),(1352,7933032305682778628231),(1353,1044962120297414791),(1354,309514329408786528776199782420),(1355,1860038328989302806),(1356,1261030437799796743),(1357,3579082729299630407712),(1358,250079908047615781915729231880),(1359,139104060350652),(1360,37783101291044111051563044),(1361,117112081981461),(1362,15101239429),(1364,65894242622850079749456006),(1365,15089733912412425437188),(1366,990909028627636371),(1367,936845491127328910),(1368,8302034752147771941026),(1369,9224385468831423414431),(1370,125908847075461),(1371,963862685744357416),(1372,12349284485),(1374,462804790350093481308189430282135533568004),(1375,14020088513050473963612),(1376,1108007568553975958),(1377,14020088513050473570349),(1378,120960574963893),(1379,1121531562716209305),(1380,12685000866),(1381,4612194984565821653040),(1382,4501514520122959978537),(1383,1013430876867526815),(1384,309519165997544756919495286842),(1385,1387164214594281513),(1386,1612349146650951721),(1387,1108005919286091923),(1389,1020100375804530819952653279273),(1390,1612349146651058246),(1391,10920981420936351916049),(1392,139102516609205),(1393,4169464099250867585028),(1394,123709689569413),(1395,1720442135448969310),(1396,3137895),(1397,1607853794636169276),(1398,31133566403653505653219348),(1399,127008694296791),(1400,9297807599672186118169),(1401,27808430103891370167156756),(1402,11363433067675876753413),(1404,945889556972060246200029601814),(1405,121510330744965),(1406,59546385774528471940349992),(1410,4612194981816907989030),(1412,139103322202271),(1413,8191286718314182787207),(1414,1657386792527913008),(1415,8376944688194368188018378387767378),(1416,16980385997),(1417,123709958094993),(1418,1044948926157881479),(1419,1085470876638658719),(1420,3481959),(1421,123709488234655),(1422,15101198541),(1424,15101288663),(1425,132506252386509),(1427,981902929958592674),(1428,7010609527006506008721),(1429,123709823770783),(1430,846767449990922373),(1431,1112493574183149727),(1432,846777897163235461),(1433,990895284665180308),(1434,1026940575633997924),(1435,1139548160853319868),(1436,1080990368634101844),(1437,15101296847),(1438,9076843046387410083975),(1439,1396163716596441095),(1440,117110606307481),(1442,1022420481855627428),(1444,1013430327111630998),(1447,936845490187804807),(1448,1612349146651205670),(1449,1044962121102721159),(1450,10330559516384881221654),(1451,8781650092015765151889),(1455,16712007895),(1456,28412966877232324765974536),(1457,76473671863186975331123381),(1458,1787965337627713540),(1459,103366442483775),(1461,1612350795918647337),(1462,123314603042287727034376258),(1463,7859209291242790887558),(1464,1540278906014343187),(1465,13577312605488041173069),(1466,138003139313814),(1467,13134644792563942072388),(1468,16712122521),(1469,1612349146651205673),(1472,30528992813381748808515604),(1473,307041169708493863709275947074),(1474,114361021636741),(1475,986391683158671500),(1476,1108003719927685279),(1477,1612345298024710185),(1478,15385071001762416369684),(1479,936862535100989575),(1480,139102516822221),(1481,3137817),(1482,1612350795918647366),(1483,3023129),(1484,7932901679850289528979),(1485,118209647992979),(1486,136351925542928),(1487,9335133490566693347532),(1488,170428463259667),(1489,1117015317564457119),(1491,12987070831176964505632),(1492,117111143178387),(1493,932341889620869256),(1494,981896880765149317),(1495,792728651904958600),(1496,16980287635),(1497,208924121587772),(1498,12987016787981436035104),(1499,170428396429350),(1500,1711436585461653564),(1501,3910984495093021786156),(1502,127008492937426),(1503,1108009218089869462),(1504,208915598762076),(1505,968387732626989206),(1506,1711436584052031547),(1507,7305658338148367868039),(1508,9150521906050125414545),(1509,8560316187477793636484),(1510,1589788262325731348),(1511,120410819149972),(1513,1540282755445891091),(1514,6896281739058667973788143892611076),(1516,1603340847884836932),(1517,16980476117),(1518,25636462686),(1519,25636356155),(1520,101167217803412),(1521,107606942186589563183054925),(1522,8412679160296561352741),(1523,123709958037712),(1524,139102919499972),(1525,139104865656928),(1526,10920927381589449711621),(1527,127008023158934),(1528,990909028627521669),(1530,14508622630536774728974344),(1531,463926290513526825),(1533,1720442134375030846),(1534,210014103388219),(1535,2271899778577775274351287710793772),(1536,1603389776487833701),(1538,981902380337037398),(1539,170982246170686),(1540,127557309087877),(1541,139104865722574),(1542,8560316187478465282246),(1543,9150553446643297149060),(1546,15385134050510213890067),(1547,1139547059999383758),(1548,262463237744544753136515039236),(1549,8523395679379461947524),(1550,37783101291041914310328352),(1552,16711868597),(1553,33853944789819434383802372),(1554,8892267488468435869836),(1555,126045163959114853190877234),(1556,1396172512689307655),(1557,131957302001805),(1558,131957436063918),(1559,421967749342159459622477478531062644752388),(1560,1612345298024800335),(1561,12544240884268098854917),(1562,15101255887),(1563,15101190303),(1564,4612194984565821636688),(1565,10330613578272711319569),(1566,1035950524204638342),(1568,6198822165229935296552),(1572,29319919527919614859411478),(1573,1724947384947671100),(1574,7010550965365929853073),(1576,136905708314808),(1578,6287809440369762416709180925820934),(1579,101165338624135),(1580,16175079637),(1581,9335178527112722612397),(1583,1387141674538803220),(1585,1540282755446358041),(1586,12544200348022960726041),(1587,62870636630566821218623528),(1588,846778996876394641),(1589,4501514520123564343376),(1590,120960709206212),(1591,125908847075538),(1592,1085497268139466928),(1594,1603340847884836900),(1595,4612122917624860639254),(1596,16175079646),(1597,16712081623),(1598,1540278906820018201),(1599,15238055566997742870553),(1600,169328817643540),(1601,8744319703021068714064),(1602,18135842874288826065534996),(1603,1117009815576559748),(1604,120960574963845),(1606,8302030248547540205592),(1607,67102393535080832861200526),(1608,1878069770667573301),(1609,10330415394599735599109),(1610,120960574849177),(1611,14765695109),(1612,1878068121400131637),(1614,8301967182757513912470),(1615,1139534415212953804),(1616,1071984270166999255),(1617,123709487833223),(1618,125908847091925),(1619,170430141087763),(1620,16712081639),(1621,968375087102369939),(1622,16711999717),(1623,14647097636781151133702),(1626,125908377288852),(1627,616566985794377865346520776836),(1630,981899629007347752),(1631,136905707823257),(1632,1062975420302393508),(1633,9187325324955051303060),(1634,36875853429412795251048468),(1635,131407076245681),(1636,1121499673456427156),(1637,16711868569),(1639,2040039),(1640,70126147096801536703266948),(1641,125908847075476),(1643,1085495068646211720),(1644,125908376780947),(1645,15237519568273341603881),(1646,15385147574503101579341),(1647,1071984270166909094),(1648,125908376821907),(1650,1135039063399170237),(1653,98967322140813),(1654,122060220711091),(1655,959381083127947397),(1656,1720437186975457367),(1658,1031441426616230041),(1659,1787976885251268612),(1660,136353803935839),(1661,32039854985043497655459884),(1663,15089733919008555704326),(1664,932341890560434312),(1665,132506252460237),(1666,4612181467719021535264),(1667,15089819494550180372486),(1668,123709689569415),(1670,14020088513049064284205),(1671,127557309071495),(1672,123709354033357),(1673,136349710721158),(1675,139102986608836),(1677,139105000063189),(1678,2941237),(1679,101159298113585),(1680,1337691692459679785),(1681,132505782591621),(1684,238047623168022),(1686,1585320401323090000),(1687,16712081577),(1688,125908511531156),(1691,67077121941551),(1692,4706086072895540253909463344054357),(1693,1720497661390233703),(1694,14093875484396838723671),(1695,16711983288),(1696,1720443784515035223),(1697,12544348973408069525524),(1698,9076798001593970114583),(1699,1720513053948624943),(1700,1720506457684451415),(1701,1031445275242807444),(1702,210014103625815),(1704,8707894651364685815941),(1705,262472003526792244406432153644),(1706,1022438075987951764),(1707,1585320401457225760),(1708,596758434119235748101247860910),(1710,1319612968828518444),(1711,19948751844240868136501252),(1712,549499634591768623),(1713,10773389486384832880644),(1714,15238406781248626540566),(1716,11363649242107862130708),(1717,1387164214124421140),(1718,130306893258900),(1719,15906357421),(1720,120960574496901),(1721,990909029970133125),(1723,828749752879448211),(1724,1396163717401845785),(1725,74357461301979076927676551),(1726,101165338640531),(1727,1396172513494868009),(1729,13577312605488510509093),(1731,136905372770488),(1732,1085497267938148548),(1733,999903581552402574),(1734,136904567349432),(1735,125908511531101),(1736,25636487227),(1738,959367885968556179),(1740,1603336999258267693),(1741,1711436585126027349),(1742,1112492474403037348),(1743,76171440408285519812329668),(1745,15089828501747556081668),(1746,517249969098023311461261407400700556984364),(1747,1720443784716410974),(1749,1612356293946564646),(1751,4575269945379467411500),(1752,139104395952301),(1754,1531274456545263635),(1756,8296352310013454361379438493581316),(1758,3763487110841554223108),(1760,10330361342607443001351),(1761,10920792269752002215943),(1766,139103322169497),(1771,1819512526996881452),(1774,8376937254509023636203131195768838),(1775,1657386792527716423),(1776,13429734148748914294845),(1777,1824012829767278596),(1779,59847953106111429574983815),(1781,32040223973969267557703684),(1782,14610330271413866733609),(1783,119688268305299409180672066),(1785,1711436585126035507),(1786,846776246755074196),(1790,1130533264413204676),(1792,12027628455864977121286),(1793,269902968419197943425664540733),(1795,1085468677414076575),(1798,8264952076524132671509),(1800,1035947774888738918),(1802,1612350795918622767),(1805,981897982156013608),(1808,8191210140077751656583),(1809,13134644792563807584292),(1810,783720904035393691),(1811,76472675441733133778714769),(1813,10625833546546344632344),(1814,15237474528977861886031),(1816,13577312601638340788271),(1817,15385048483766427336781),(1819,3468402264857574285337),(1820,1085498917272559790),(1829,1116980129031184516),(1830,136354543149262),(1832,123709890871443),(1833,101165338525719),(1834,1720442132025958439),(1835,9150657044827889516646),(1839,119860459266183),(1842,8560325195776425787526),(1844,2150183032292206961375767458684948),(1845,1117016417277452494),(1846,76171182117838040384241860),(1847,1112516666678870180),(1849,1603372184301789285),(1850,2535563671855448907461402672087084),(1851,4612194978517433884692),(1852,1121531562514907305),(1856,12987016787981905371153),(1859,3579082729299831341076),(1860,2039977),(1862,1540353673946374166),(1867,1117016417612955807),(1873,4575269945379467411493),(1874,4575269946479180365861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693847 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f641468435144d 0xb41d045a589b2 0x15ec1b28cb5196e 0x23c46a489fc8f0b) (w 0x1f6c4e58463086a 0x16946b48a8101a6 0x11cc1b886090f0a 0x292c3e388f5077e)) (q (w 0x1bec37e89d10d5a 0x333c2bd82a30dea 0x13643e786190c2e 0x30922d2c10f0522) (w 0x1f243028ac905b6 0x29723c2c28d086a 0x24c463b891b0f9a 0x1f6c0be806b1876))) (q (q (w 0xa84478863f0f0a 0x210c08784d90a42 0xe465b478591d2 0x15ec1b28cb51432) (w 0xa442d286ce8073 0x333c46e86cf821e 0x1f3c30b86190072 0x2be423b48358546)) (q (w 0x105a454c7410f8e 0xbf469785690d9e 0x1e1440d46cf842e 0x169459f8d790652) (w 0x185441a86cf0522 0x15a420b8ccf0f9e 0x85c17e857b1a5e 0xcfc597892a8b4b)))) (q (q (q (w 0x1b3e4138a3505fe 0x42409b817d00dd 0x1a1c617869901aa 0x1a5436781a10346) (w 0xcac40588a90d5e 0x35e41658329065a 0x43c148886709b2 0xcb43a286ce80df)) (q (w 0x2f4c5018bdf0652 0x1bf44e88a4b0f8e 0x136403786f50df6 0x1be405810f10ce) (w 0x1bc1ba81cf14c5 0x13642d2886310ca 0x186401c8ccf019e 0x15a420b87cf0c2e))) (q (q (w 0x85c15182fd1a5e 0x99c52d801c80df 0x7245fb8a811482 0x230442f88c30522) (w 0x185c30c803900de 0xa8c20b8ccf0f9e 0x15a410b82fd1a5e 0x24ec5db885480df)) (q (w 0x740f685850442 0x945fb823f1502 0x4260e48291033a 0x17f430282611c71) (w 0x2d7c0374221866a 0x61a037c2fd0af6 0xcd44ab83310b5e 0x7de19b81f684c3))))) (q (q (q (q (w 0x99c17f8221067d 0x945fb801d0b2a 0x34bc3f58ccf0ff6 0x343220bc57b1336) (w 0x262a2d2c9e51412 0x38465b83570336 0x169436b8cf70036 0x287c69b8a610656)) (q (w 0x18fc26c8439094a 0x1fec3fa87610392 0x32b430b862d0fa2 0x1ff406782a30ac6) (w 0x1fe422782910fd6 0x15a40378d2f042e 0x186401c45af85fa 0x16bc3f985630c2e))) (q (q (w 0x34bc10b82a30ff2 0x105c17e856900de 0xbf410b856900de 0xf5c1fc8c8c80df) (w 0x10c428a84910a42 0x1ffc61b87e487af 0x110c30b82290b5a 0x15ec15183d70ff2)) (q (w 0x31e421885150922 0x186401c87f88453 0xa8c3e784170c2e 0x8a63fb8e890452) (w 0x27fc61e805519ad 0x37c4d643d78862 0x2cd40848e10882f 0x21cc4fe83ff1c36)))) (q (q (q (w 0x333c25e83d70736 0x10c428a84910af6 0x37c4ad43d798f2 0x17f661b88128b5f) (w 0x126c26885af116e 0x31e421885150922 0x130c69783d7021e 0x2c721ebc4310a2a)) (q (w 0x30dc40a45af8862 0x12441eb85af180a 0x2d7c63c84310a2a 0x105c45743d78af6) (w 0x158c30b86190072 0x7241658a81119e 0x218446982910546 0x32a44684039821e))) (q (q (w 0x33c63d88bf0072 0x1bc1148d2f07ae 0xe62b4821705fa 0x22ca037c25903b9) (w 0xa4401b810f107e 0xa8c42e88ad1162 0x1a9c308897e842f 0x8a606f8b55152a)) (q (w 0x1d2a12cc4d909c1 0xc0c180824d0096 0x312406c80e1148a 0x2a6c31f83051a0a) (w 0x129421c84d904b2 0x966148883e849b 0x1d8a17ec12d03d9 0x139455943d79946)))))) (q (q (q (q (q (w 0x2b0430d8b9889c3 0x158e09080eb02a2 0x265c2b188870ec5 0xbbc1274563888a) (w 0xcb412385d1039a 0xba41228ea2839b 0x23fa123c2cb0592 0xf34611424f8072)) (q (w 0x1944324846685d3 0x1dc3b142ef8936 0x267a1e6c9f10286 0xbc1ce44bb8976) (w 0x16be1bf839a805f 0x255c00984ed02f5 0x2dc05e8093083a 0x1cc04f80b90fe2))) (q (q (w 0x10040b946058246 0xa5460a417382ee 0xdec27384048803 0x16d614285b48c93) (w 0x124628984910a29 0x9ec4958ac91665 0x3d607a88048d33 0x1b3e40a80031025)) (q (w 0x2aba3a2c9491a81 0x82461685df0806 0x1e1606f8d428bbf 0x22fa3e8c36d11b5) (w 0x2ab400c47ff8006 0x223c56f483597e2 0x34c177483f84e2 0x67448b8a8b171a)))) (q (q (q (w 0x215656689b485df 0x221e64b8a5f0031 0x19aa447c7bb1a81 0x20ea335c19d13a2) (w 0x502335c66b0936 0x50241dc68b0eb6 0x132c4e148a98d16 0x160028030918f)) (q (w 0x3504489804b15c5 0x1d1239fc4d90e7e 0x1e1406f872b0612 0xc2631f84d90872) (w 0x29f23c2cafd08cd 0x28c439c48f38872 0x130c259800c9237 0xc6a180209267))) (q (q (w 0xa7407682bc929f 0xd9e2698366853b 0x388a4a8c2d517c1 0xbde0ce8d6905ee) (w 0x254601880ff12a1 0xe842a983d10745 0x1154013873e87a3 0x24844a489890ac2)) (q (w 0x6222ac7ad0f66 0x154e4638bb101fa 0x115239fcac31b49 0x136473b8439094a) (w 0x267e08f876288ab 0x306a3ffc7ff115d 0x46460d499f933e 0x4745e1499f933e))))) (q (q (q (q (w 0x129422a8a50935b 0x273e2238bce88ab 0xc24f4cb3d16a5 0x3c401849f99986) (w 0x27fe5728c0881e3 0x2aa2501c5971231 0x289e21284191a12 0xf424c8c00d1321)) (q (w 0x14ca02dc05100b6 0x28ea1e8c62708ba 0x3944259845d8026 0x5c22e45338986) (w 0xd645378abe88bb 0x201c3e54a298952 0x4c4c8480785aa 0x194c56886729323))) (q (q (w 0x18fc06787b70f8a 0x90c36388fc945b 0x28b247ec0cf1532 0x1cac4a489e11b22) (w 0x35c06e8abc9463 0x16ec4ab89c69477 0x133422e4a45899a 0x215c4c544b98972)) (q (w 0x1a146b448578346 0x12d4263845c8d0b 0x262e212845c898f 0x1a1606d80690d09) (w 0x296e52c83c50be9 0x2e9a531c5cb19f5 0x242c7404a6f979a 0x20fa539c99d1217)))) (q (q (q (w 0x28246404a79880e 0x89432a4a098caa 0x35f43b142258606 0x369c4a58bb89503) (w 0x377c0d184c49517 0x35846358bd90c86 0x33c2cb8b9518ea 0x1f043bb89170b8a)) (q (w 0x18fc56187c30f26 0x13166d387bf1252 0x1dde6378b911059 0x95c10485c118e1) (w 0x10c460685fb13f6 0x17062f180388413 0x297a4fdc1171035 0x6545384a95897e))) (q (q (w 0x1eb4207841e9537 0x17142cb8abf12aa 0xfaa20fc63f0a32 0x107c25384f70e0a) (w 0x18fc28c8da70b1a 0x4ac73b43eb8b2e 0x4ae31f84a50872 0xe921f5c5c507d5)) (q (w 0x1efc20389171802 0x165c31f8da718d6 0x39940038530954f 0x118c30c8543158e) (w 0x33841b28575199e 0x2aa62658c968a63 0x29e05382570bb9 0x143a12bc2d50061))))))) (q (q (q (q (q (q (w 0x30dc2e085dd8a66 0x386c2128b1c9567 0x139661b8ab309ca 0x202a559c3b3173d) (w 0x291c6d344e589ca 0x1ed45b68344948f 0x129453e86530876 0x25d421d8868868b)) (q (w 0x369c52387bf16da 0x9cc1a2859d0cba 0x1b7436d86d30dc6 0x21642e2863f1a6e) (w 0x1294667886510ce 0xb64180830301be 0x139443085c110d6 0x74618b81d084e7))) (q (q (w 0xc416a88270ee5 0x5f440587cb04e6 0x62139c4e510c2 0x31040a280e30e32) (w 0x260c2e0886b1572 0x9ce40582730fd6 0x216420f8d8d10c5 0x1294667886510ce)) (q (w 0x259455b84d909b6 0x333c43285c50c7e 0x218425285c110d6 0x2ed218bc27309ca) (w 0x13544da8a2d0eb6 0x18fc4b28d3709b6 0xc0c18084a50b8a 0x260c16a803105b2)))) (q (q (q (w 0x219c42c8273062e 0x13944308ccf10ca 0x218a139c5c110d6 0x57c19f42d58886) (w 0x134426282d482bf 0xcdc4e28283165e 0xc34052803102be 0x209c43387cb100e)) (q (w 0x17044358ccf10ca 0x217425b84c91c36 0x332c55b415f84e6 0x10540be8a470fd6) (w 0x17044358ccf10ca 0x57c16ac4e510c2 0xe44292415f8936 0x291c2688ab716be))) (q (q (w 0x21ac6678865080e 0x386a18bc49b10c2 0x132425b8aaf014a 0x57c1978957138a) (w 0xb543e5880b062e 0x21742e084e5104e 0x1e120afc49b04e6 0xb563f5898301e6)) (q (w 0x15ac48b8b7710c5 0xd5c6a087bf141e 0x193c4e1846710be 0x21ac66788650b8a) (w 0xe4c1338c66862f 0x218c55385970d6a 0x18141b28073156e 0x21742728861104e))))) (q (q (q (q (w 0x333c43285c504e6 0x202c1ab85c110d6 0x1d1c16a817d0f96 0x57c18b8a5f01fa) (w 0x21742e084e510c2 0x32f41ce432f84e6 0x10dc49f837100e6 0x21ec22f885f156e)) (q (w 0x3f43a3832f18da 0xb540be87cb062e 0x2184667886514be 0x21742e0886b09ca) (w 0x57e0af863f04e6 0x134455b8b270a49 0x126c26484b712ca 0x21942e28861104e))) (q (q (w 0x21740af863f199e 0x170443584e504e6 0x217c3a286a485ab 0xcbe0828123026a) (w 0x1f2c04f87f118cd 0x2adc4b38407082a 0x21ac6678865104e 0xcde27288610b82)) (q (w 0xcdc316844513b1 0x333c43285c5065e 0x3cc3f580d30c7e 0x218418b80fd0e8e) (w 0x13940af82d514be 0x9cc42e85c110d6 0x252c528415f9016 0x1d7c1f8427387d6)))) (q (q (q (w 0x171435286af13d6 0x1d4c162806085ab 0x171420a84970bf2 0xd6c0d18b80858b) (w 0x11f41e18b26862f 0x357c16284d10d1a 0x42c083895316ca 0xb545aa813b020a)) (q (w 0xd4a162c0df08d2 0x2d5c052844d014e 0x386c59384ef1712 0x18145228cbd104e) (w 0x5f43e5831f1472 0x37c4058317058a 0x21ac413886710b2 0xc414884e510c2))) (q (q (w 0x18b466587eb0a5e 0x14642e0815f10de 0x29e667886510c6 0x202a162c4b51565) (w 0x124c1628e1b1712 0x1704053885d088a 0x110c0af886f0c5a 0xd9455940a78c5a)) (q (w 0xd8468b42d597d2 0x170426382d51c36 0x57c43780a710ee 0x1a5412382aa85ab) (w 0xd5c3e38b810dfa 0x187c31e845f15ce 0x218c416810f0a32 0x219c31b84431306)))))) (q (q (q (q (q (w 0x333c43284d90522 0x21bc4a180d310d6 0x1864637882c865f 0x132c437832f0c2a) (w 0xc427288610b82 0x29c42f88770a5e 0xb541d7815f10de 0x57e08e8144814f)) (q (w 0x1fba16ac0f3141d 0x5440b9432f851a 0xd161bd89ac866f 0xcf21f5c56519bd) (w 0x2d92189c3410626 0x29c43643419866 0xfc667d8910814f 0x1c243cf831b0135))) (q (q (w 0xdec54843b38766 0x12d657789fe883f 0x13962cd8d830a4d 0xbea07fc0ff0061) (w 0xc217dc75f0d5e 0x2d0401842d385a6 0x7ec15a81fe8a4b 0xc8619080308c0b)) (q (w 0xc20d4c1a90061 0xadc018463d923e 0xae615c8030856f 0xc215ec2bd0061) (w 0x253401842bf857e 0x40e15181028d6b 0xc207dc0fb0061 0x3b401840e981d2)))) (q (q (q (w 0x406080803081db 0xc215ac2b50061 0x6bc01842d185a2 0xace1598030835f) (w 0xc214dc29b0061 0x6c401843118622 0x6d60da80308363 0x6ea0dcc1b90061)) (q (w 0x281401841bb8546 0x1d1659880308dc7 0xc23a3cb450061 0x2d8c01847739736) (w 0x49e09380308f0b 0xc23cfccc90061 0xa8c2ab47cb9102 0x1fae1518cd08aaf))) (q (q (w 0xc23f7ccab0061 0x2dbc01848079376 0x209e6ce80309017 0x3832416c8ab0061) (w 0xc2c01848598546 0x217657080308617 0xc235bc6b70061 0xa8c01b452f8a5e)) (q (w 0x32e15180ca806f 0xc2430cd510061 0xa8c36248639c0e 0xc9619280308d8b) (w 0x1d42432cdf50061 0xc6401847518546 0x8be151822e8633 0xc2433cc210061))))) (q (q (q (q (w 0x26e4018486b9752 0x21de1518cea90df 0x2032438c8710061 0x21d4018480d8546) (w 0x2206442803090eb 0xc22a7c54f0061 0xa8c120438d871a 0x31615180c48483)) (q (w 0xc2151c2a30c01 0xc5401840f581ea 0xa7614e8030862b 0xc21d4c3a90061) (w 0x2b1401843d187a2 0x7460e880308c03 0x22ca018c6050061 0x3702302c8bb199e))) (q (q (w 0x17142f448858216 0xd2c40a45e98a32 0x126c6258da69157 0x1094289851509a2) (w 0x247412b491f8c7e 0x12dc264845c929b 0x26e66aa853a935b 0xa44165893b0769)) (q (w 0x26ee3068544876b 0xb7c42f89a904ad 0x2cdc2d58dfc9353 0x2edc1da456f8ade) (w 0x26ee4dd8456940b 0x1bd437c89751632 0x290c46485c5140a 0x88c4d4819517ca)))) (q (q (q (w 0x22b44a680df14f6 0x2234462849b0996 0xb7c42f81c904ae 0x253618f8ccf1186) (w 0xaac1568d911d45 0xa4446286fd0f8e 0x20e444e823d0c9e 0x23042b788c90b8a)) (q (w 0x95c3348595004a 0x333c46182df10be 0x224c45f49a9863e 0x31544e38c9d0faa) (w 0x205408281070216 0x290416583290656 0xa444468839118a 0x224e18f86690b2a))) (q (q (w 0x34c06f86771159 0x232460288931352 0x23042b7889d0b6e 0x19942ca864b004a) (w 0x95c41c894d0cd2 0x230c16f885f0392 0xa822b7c31f199e 0x37c45684cb1282)) (q (w 0x261a33bc25701a6 0x227633486650a5a 0x132c4a6c45b1159 0xd5c18f889d0936) (w 0x230437a89750cee 0x95c148867715da 0x230c1ab82df10be 0x1a41da489d999e)))))))) (q (q (q (q (q (q (q (w 0x261e0f581ed04de 0x315415886ed0d1e 0x223446282ff0656 0xb2c08581071482) (w 0x155c46481c9113a 0xa4433b8aed1182 0x333c461835704ae 0x30124d4c2df10be)) (q (w 0x192c32682191126 0x288c33486650b72 0x20e42ab88c91352 0xd5c33b8aed1182) (w 0x72412b8291113a 0x333c46182df10be 0x29ec26588ac8aaf 0xd944a6489384ae))) (q (q (w 0x230444986ef13c2 0xa441ab867715da 0x230c16f885f04ae 0x155e2ab849b199e) (w 0x155c33bc32b18a9 0x290416581070216 0xa4444688c5113a 0xb7c42f81c904ae)) (q (w 0x15ba2abcccf1186 0x224e2ab86f513a2 0xe22abc5570add 0x155c376868f130e) (w 0xcac083810b18aa 0x23144498a410596 0x72412b8291111a 0x333c46182df10be)))) (q (q (q (w 0x1a41958c2e8aaf 0x7ac0f6826f04d6 0x1a3c44688c50072 0xb2c0838a410dda) (w 0x95c14886e71246 0x230c16f885f0392 0x41c0858677199e 0x1b9c4918a410596)) (q (w 0x95c148888d118a 0x230c16f885f0392 0x36c617456f999e 0x19dc19582ad1127) (w 0x7241488a411276 0x143a33bc10b020e 0x15120c7c4bf031e 0x13242e288a30a2e))) (q (q (w 0x2c642ba8365018a 0x95c14882cb0df2 0xe42f185570392 0xb7c42f8ccf1186) (w 0x29ec2528a9a818b 0x295c65a451781be 0x36c57a45459432 0x1b244918676913b)) (q (w 0x2234462812d03da 0x333c46189e50392 0x233415682df10be 0x95c148856f0aae) (w 0x96406288c08cef 0x230c53d88ad0cee 0xb7c42f8257199e 0xca419f40c58ade))))) (q (q (q (q (w 0x33942df82f5045a 0x14dc31f85c507b2 0x110c30b86311cde 0x178c062819517ca) (w 0x7242ab88cd0072 0x230c12b82df10be 0xcac1da40c5999e 0xed60cd81971482)) (q (w 0x155e41c88ab1191 0x34fc460456f818a 0x230c33bc1930c63 0x22ae2b780c5199e) (w 0x19942ba84cd0cc5 0x22ac466831f0c76 0x15bc2f18615018a 0x20e4062804c8adf))) (q (q (w 0x20e435188149157 0x13433b88cc929b 0x232c66788c31072 0x181400188c28cef) (w 0x1cc67788a6930f 0x262e20c898a9353 0xc4614d83110579 0x14521ebc77307ad)) (q (w 0x30d47268b211cd6 0xe6c1c28870940b 0x288e435851d0abe 0x202c43886231969) (w 0x21ac1cd83a500aa 0x118c3918cc09017 0x229c0dc8101007e 0x10544d0487190d6)))) (q (q (q (w 0x1fc43f049a1880e 0x28b642884151342 0x358a521c4d900c1 0x29162cb859f1aba) (w 0x295e18181a11541 0x14ea548cc97190d 0x119c31180f7045e 0x3ac1d8422f88be)) (q (w 0x178c22e43b1992e 0x138c28549999332 0x2a6c2b1881a9537 0x206a271caef09c6) (w 0x118406387891946 0x10641c3837b1ae6 0x2662063c4450906 0x111468880c709c6))) (q (q (w 0xe1e2228d10818f 0x4945df83c10901 0x4a092c15900ba 0x47c1c184831692) (w 0x39c16e845f069e 0x31c22281291ae2 0x328c41040c7870e 0x164c40441598c5a)) (q (w 0x325c0ac87630862 0x10c42c9415981d6 0x56402e81250ec6 0x11140638c9701d6) (w 0x12fc2228461070e 0x2a5c420847680bb 0x2e2a063c9491242 0xc7c04b41258c1e)))))) (q (q (q (q (q (w 0x860018020812f 0x2eba0acc25d0dbd 0x83610687e1173a 0xd3e1b185ad1b11) (w 0x47e03b811f0285 0x31606282e10fe9 0xe0e2bc81b10a79 0xe1e2b88d230749)) (q (w 0xc4e189831d162d 0x232218ec5e510bd 0xc7444a83c18cee 0x230466788c301ca) (w 0xf02072c8cb018a 0x232c07280c51b0e 0xbd458c8daa81cb 0x1294139431d8df2))) (q (q (w 0x138e17188ca8783 0x164e46580f10f95 0x35fa292c5251159 0x155a18ec1c9063a) (w 0x20522abc8cb018a 0x232c062883914ce 0x3145fb86308b5b 0x232c66788c310be)) (q (w 0x138e2d6826709c6 0xf044608c571101 0x333c461888d118a 0x155c06280e5117e) (w 0x1d0c07885251196 0x138e2718593119a 0x32d2292c65f0b7d 0x8e401f455781e6)))) (q (q (q (w 0x1ef201fc1b70a76 0x23bc3f0890304e2 0x21dc03d88f71196 0xfc06785bf0a76) (w 0x1b203dc4450c46 0x1b246538b3f0306 0x290c3cb832d0656 0x72414884d9063a)) (q (w 0x232c47788d90b8a 0x93c03d87a911ee 0x6c1b88129014e 0xdfc43e8351088a) (w 0x157c1d7839d07fa 0x33d41d285750ae2 0x216c1b28ce10a86 0x218429282bc80db))) (q (q (w 0x334c01f806d0372 0xebc1bf887d06a2 0x15c41ce86230c4e 0x338442d8543074a) (w 0x13244c8403f86ca 0x32546708447007e 0xf542df403f86ca 0x32fc4bd81ad0bee)) (q (w 0x188c30c83650bb2 0x1bca036c03f088e 0xf3408282910392 0x1ee43688ff04e2) (w 0x1ec0ca8c830a75 0x23fc3f0824111de 0x17dc481841d07e6 0x283c298849b1322))))) (q (q (q (q (w 0x188c1b280f3192a 0x111c42d803f080e 0x1b6036844519c2 0x38c203dc3f30019) (w 0xfcc4c841b784d6 0x15e44bd83a107aa 0x150c223862306ca 0x8e601f8ce110b6)) (q (w 0xe843f585ef00f5 0x8bc426407b8c46 0x187c4c884c707aa 0x8bc3334241888e) (w 0x1e32117c61f0996 0x1f8413885f519b6 0x21b446c88ff11de 0x1074117859509c6))) (q (q (w 0x15d42b8855f0482 0x11141b2806d00f6 0xfc51384070a86 0x8e4670844710b6) (w 0x2e3a01fc6270c7a 0x157c549406d883a 0xfe01f855680f7 0x21401682a31969)) (q (w 0x20bc009422f86ca 0x1fac1a9834f00f2 0x2ad452f8623088e 0x15c41b2885b08be) (w 0xd4c20d85d28473 0x216c22489910fd6 0x16ba120c57106ca 0x229a151c0130836)))) (q (q (q (w 0x10d404681f51336 0xd541d0839b1432 0x90465a80eb06a2 0x12dc151803f10b6) (w 0xd942b882390992 0x2341178386811b 0x15c41b28239096e 0xa8c35b83b6811b)) (q (w 0x32d44e786231322 0x15c442d80ff141e 0x2361b2808d10d6 0x26420facaf11009) (w 0x1ba2117c449088e 0x2be40224239821e 0x136408783bb077e 0x395a120c9491242))) (q (q (w 0x13ca151c1c10392 0x1cc03680130172 0x6543d185ec80db 0x1b43f08adf04e2) (w 0x1f1c3e186d10f26 0x23bc43685c515ce 0x188c2af85790c7e 0x1344453845f1a1e)) (q (w 0x2f9c55284bf152a 0x262c02e88ff06ca 0x240c04688d9095e 0x1b601f880317d6) (w 0x33621a8c3710f79 0x26a41ce435381d6 0x2945e4828307f2 0x2e41174355883a))))))) (q (q (q (q (q (q (w 0xd544d6845f110e 0x23fc1b2885b06a6 0x20840be87e1011a 0xd5601f880300da) (w 0x263a1c3c34911dd 0x1d8a1dbc9211292 0x23403f807306a6 0x1fac0ad845e80ff)) (q (w 0xd941fa839902ea 0x5ea0adc0fd01fe 0x29920bac405108e 0x134427588d9082a) (w 0xd941cd855f02ea 0xfc401808d11fe 0xdfc05580d306aa 0x56c07580fd114e))) (q (q (w 0x229c0ef80ab00a2 0x18c07580fd109e 0x146410807f0fc2 0x2ae20a82fb0a0d) (w 0x23fc26884eb11b2 0xd5401f8803011a 0x34c446587e100c6 0x23fc26c80aa82b7)) (q (w 0x1f840318355011a 0xfc4018d311196 0x1fc0ad8be711b2 0x39b2055c0511042) (w 0xe642338cb50996 0xd941d780510156 0x26b46694051811a 0x2862055c08d00a2)))) (q (q (q (w 0x2341b285ef0ea2 0x17d45cb899c82b7 0x2b2a0bac271082a 0x5d446c8be709a2) (w 0x20342ca85b71206 0x56c2af839911de 0x154069880306ca 0x23fc13888a700f2)) (q (w 0x3f4427807f0fc2 0x23402889ad0bb6 0x15601f80ab01fe 0xd9402a887b08b9) (w 0x31ba02ac08d00a2 0x1444d680550c46 0xf7418c4051811a 0x112443780ed1a96))) (q (q (w 0x21745124055811a 0x1544538385052e 0x14742af86b70a6a 0xe1c046805106ca) (w 0x14442d830b10da 0x23447f803f1006 0x232c07f8d3080ab 0x21c202ac05500ff)) (q (w 0xe7425e890906fe 0xd9404684af1316 0x49416540ab80a2 0x1d0439e86fd1632) (w 0x10dc28684d108f2 0x23bc0e480ab18de 0xe74511810f06e2 0x12bc02e898b1196))))) (q (q (q (q (w 0xc2c436805511b2 0x200c046836510b6 0x119a02ac051007e 0x229a076c36501fe) (w 0xa74018810100be 0x16fc672822d057a 0x2c54453403187ba 0x305c15e829d0202)) (q (w 0x1894018805f8cbe 0x15e40d883830bb2 0xc6028808d06ca 0x17c67280ff0579) (w 0xf74028808d06ca 0x6d426585be80bf 0x17e1ee808d00be 0x49631282b31431))) (q (q (w 0x1f820adc37112dd 0x101c20e85090b92 0x126c60b815b073e 0x34f2159c8ff11b2) (w 0x101c28487531292 0x23fc46c88ef0936 0x56c1cf42fb9206 0x34c446582b305f6)) (q (w 0x14740ca82b511de 0x49402f85350a7a 0xfc401808d06ca 0x2ac02a805106aa) (w 0x307202ac03110da 0xd2447f405f89b2 0x236401f8803011a 0x23bc018886d0156)))) (q (q (q (w 0x3b403f80550abe 0x3e44b58cfe8063 0x232c1bd83a080ab 0x289428e88ef00be) (w 0x1441aa88ff06ca 0x26b424d890300da 0x158a03fc4c9011a 0x17c41088cb1746)) (q (w 0x132403f855f11de 0x1b41aa808d11fe 0x1f8203fc49b1206 0x1540a040ab906a) (w 0x1d0449086af0ea6 0x352c43684371436 0x176c3b180fd0366 0x289414b8371070a))) (q (q (w 0x22941b2851d0abe 0x23fc028835511ee 0x232c0188903011a 0x200c036807f194a) (w 0x24dc6dc40ed807e 0x38b43a940f980aa 0x10dc07c8141075a 0x129c24f80fd1a96)) (q (w 0x240c1aa88f7114a 0x3294465808d11fe 0x23bc401806d00fe 0xc401f886d01da) (w 0x6dc3a540f98036 0x1e4c4b584990606 0x1d64357869511aa 0x5045b6875f0eaa)))))) (q (q (q (q (q (w 0x1a3c0e540fd934a 0x49602a868b0d56 0x235456f82ff0155 0x5043af87550da2) (w 0x1c00d80f9024a 0x23fc43688f7114a 0x269407688ef011a 0x240c01f880300da)) (q (w 0xc403f8ca51196 0x127c02f400786aa 0x232c036890306aa 0x23447f807f194a) (w 0x3f2055c0ed11de 0xa0a07cc0551926 0x176c5e4898d016a 0x140c3f0840709a2))) (q (q (w 0x1a3c3af8adf0a12 0x216c07c86ab0d5e 0x1441aa88f7114a 0x1fc65288cb1206) (w 0xc401f880300da 0x23bc04688ff10da 0x1b7205ac0ab01da 0x7c424c830304d6)) (q (w 0x1a44e8868f0562 0x1a2c35386ab01b6 0x11c2034c9a500aa 0xdcc49089eb15ba) (w 0x1d4c07cc4d70b8e 0x1040348141075a 0x2d425385db0ec6 0x23dc45280070156)))) (q (q (q (w 0x200c036890306aa 0xfc03f8ca51196 0x23447f886d0062 0x79a003c0ed11de) (w 0x167432c8a87054e 0x1a65b683ad094e 0x2f4c17586b10299 0x1904269871b0cae)) (q (w 0x3e4034843f093e 0x24a4490896b00aa 0x1d7c3aa87530d5e 0x17c47740698336) (w 0x34c4dc405f91fe 0xa4c32182ab0b2a 0x183427b84728157 0x2aa05ac1c5036e))) (q (q (w 0x17c05a86dd0602 0x24a449089eb0f26 0x1a9c35286ab13a2 0x1a40a080551b46) (w 0x1c0ca81970336 0x23dc452836510da 0x23fc481803106aa 0xfc401806d011a)) (q (w 0x329446580ed11de 0xca441e400780fe 0x43c11c892505fe 0xfc401803106aa) (w 0x34c0038ca51196 0x176403f83651aaa 0x20ea003c007032a 0x28d411c86ef01b6))))) (q (q (q (q (w 0x4e44544055934a 0x224a02fc6ad0eb6 0x251416582ad048a 0xc0c02f86fb0dde) (w 0xa444d280550602 0x34c4bf4055821e 0x10dc1658d4b0dea 0x43c02a89d5039e)) (q (w 0x23447f80070522 0x240c1aa88f7114a 0xfc401806d0062 0x329446580ed11de) (w 0x4ca003c82100fe 0x9c408285f3172e 0x1f8423e85c500d6 0x10741fa88ef10da))) (q (q (w 0xe742af8579080e 0x34c60b837b0742 0x23fc1b28d31194a 0xd5401f8803011a) (w 0x1a02ac00700a2 0x17144c7405f8996 0x1a6490894909b2 0x252449084d9131d)) (q (w 0x4d403486a480ff 0x23fc03683550157 0x232c01b88ef011a 0x200c003803100aa) (w 0x2e0a05ac105007e 0x292c6ab87c51a9a 0xedc2398c490ea6 0x10dc39b84d90b8a)))) (q (q (q (w 0x17c05a80d31a96 0x23dc452844f020a 0x23fc036864f06aa 0xc401b88ef011a) (w 0x232c01f8803000e 0x107422e405f80aa 0x2845168820816b 0x121c22e8bf10ec6)) (q (w 0x1f8420484ad1382 0x136428184970a0e 0x1d4c26585db063e 0xd5447b88a5089e) (w 0x23fc036864f00a2 0xfc4018007011a 0x14602f80551196 0x13642e2810f076d))) (q (q (w 0x23bc046806d11fe 0x200c0038031006e 0x14402a88cb007e 0xde0da82bc8063) (w 0x2c2a028cb671289 0x1ee456140558246 0x182469d847a80bf 0x24a44ed406d8b8a)) (q (w 0x3b6010843912ea 0x117207cc64d03a1 0xfc59d8647058a 0x39207ecb11097a) (w 0x2c2436740e58006 0x3f44d385151316 0x130461b86ce824b 0x39607280fd024a))))))))) (q (q (q (q (q (q (q (q (w 0x2c2461b8b1108b9 0x200c01c85e30fca 0x30d41ef40e581ca 0x3960728dcd0962) (w 0x3f65888c35193d 0x17bc5848c37116d 0x110c2ba86171026 0x3a240948003042e)) (q (w 0x22ac07280fd10f2 0x14bc07e887901ca 0xe07e88791d12 0x39600184bd1675) (w 0x145207ec4af06d5 0x316425e82c51316 0xe00180e501fa 0x2082072c3b514f5))) (q (q (w 0x2e5207ec851001e 0x30ac0b34125904a 0x132c48381530267 0x395452041398c9a) (w 0x50619689231292 0x56e29d83930a6d 0x6ce36e874d0955 0x19f20dbcaa30cad)) (q (w 0x151a0e2c1070216 0x29bc3af81c50d2a 0x73e06f80cf0a12 0x245c5c68be31479) (w 0xa4c138826912ea 0x2fd4353860f0c22 0x67406f899d153a 0x28fc0be806b000a)))) (q (q (q (w 0x18d20f3c8ad0c9e 0x138c3fa85750ade 0x19343314217818a 0x85c0f387d518d2) (w 0x138c3fa84cb099a 0x22fc18f80a70b82 0x94c0628839009a 0x1360628839063e)) (q (w 0x32120f3c7bb0ce5 0x2534026421781be 0x804053404d818a 0x9163a182be8403) (w 0xe72129c36f083d 0xae2134c3d907aa 0x6c405342938c4a 0x9ee13d83428363))) (q (q (w 0x202214bc2dd1085 0x57a153c2d30fde 0x20c03b82a701e2 0xa9e37184e305a6) (w 0x94e24a855504a5 0x29a159c6070041 0x49c31e42b59cf2 0x11a41698c57028a)) (q (w 0x27e44104127854e 0x315c6bb8762854f 0x49e1698127058b 0xb4c09387450295) (w 0x1c1c14d82a6824f 0x21940c6812710c6 0x3c6078874305a6 0x181a03ac075014d))))) (q (q (q (q (w 0x25d44948711058e 0xdd43df840f1a0e 0x10e449f8ae7148e 0x38426c863f094a) (w 0x49e07880cf1cee 0x34c0a28ab9022d 0x178c0938e771036 0x49e2b482e1199e)) (q (w 0x63617081931031 0xa5c17086a3103e 0x15dc44a8129199e 0x1a8c40d42a792ba) (w 0x333c14b82e1054e 0x1e7416242a78252 0xb841a587191572 0x205c0948ccf052e))) (q (q (w 0x34fc0c64127824e 0x17720c6c56905c2 0x34fc48f8c370ab6 0x63417081930bc6) (w 0xc74194833d05fe 0xa9c05382e10b8a 0x49e2b4812701e2 0x2ae438c81171501)) (q (w 0x15a42f181271036 0x2b5208bc2e1199e 0x49e2e28da715d2 0xaec3b181191af9) (w 0x45c27182e11572 0x138a08bc5690bc6 0x45e08b80211996 0x258c5fb8d1f0039)))) (q (q (q (w 0x15a447380f1014e 0x333c478803f12e6 0x1f4427182e109b2 0x85408ccccb0ec2) (w 0x119448786e6831b 0x2de445880a70c2a 0x3c426c8d3f1d12 0x181466584e305c2)) (q (w 0x63408c8003115e 0x29a08cc569022e 0x165c012818d9d12 0x18142b4842d1162) (w 0x45e08c811701e2 0x274449481b71901 0x2b542378da6836f 0x1bd43ba87bf0596))) (q (q (w 0x6da10ac1c90b8a 0xcf417f82150c32 0xca466584e30c6e 0x3c41708291063a) (w 0x171408c863f022e 0x27ea08cc2e3014e 0x178c17088e11572 0x15a46678119022e)) (q (w 0x46640880a6822f 0x2ff210ac0fb0579 0xaec689429785ce 0x129c61c42a7822e) (w 0x301c4a242bb8b3a 0xb1e66788c2858b 0xb4e0a880e902c9 0x240c47781e111c9)))))) (q (q (q (q (q (w 0x10241bb42dd91fe 0x229c00c803885c3 0xb8e2bf80a68033 0xc3a173c4311315) (w 0x1064324429f853e 0xbee217832e85d7 0x82185c4bf1625 0x2342b5430f91f2)) (q (w 0xc2618480208633 0x267a197c4550041 0x161430940238046 0xd562e88d608687) (w 0x2ffa1b5c5870f0d 0xd1c1f0437b8b0a 0xc5e0708316868f 0xf9a1c1c5851489))) (q (q (w 0x934010438789b2 0x60e0cd8182849b 0x296a0cdc0df1cd1 0x33c08a43938b32) (w 0xbbe177866a822b 0x29a13fc27f014d 0x6ac05342818502 0x6a60d480a68357)) (q (w 0x29a13bc277014d 0xa240534287850e 0xe662bb80a68513 0x29a1ddc581014d) (w 0x15e405343d58ae6 0xf7e2b380a687bb 0x29a1f0c56d014d 0xb4405342df85be)))) (q (q (q (w 0xa2e14580a685a3 0x29a044c089014d 0x204053408b8116 0x1f603e80a68103) (w 0x29a038c071014d 0x6bc053407980f2 0x74e0e980a6835f 0x29a0eac1d5014d)) (q (w 0x6b405341d783ae 0x21604280a6835b 0x29a0f9c1f3014d 0x7fc05341f983f2) (w 0x29e0fd80a683ff 0x7620edc1df03b5 0x77c0de41d983be 0x6ee0ef81ba837b))) (q (q (w 0x6ea0efcbdd07e1 0x7ee29c85350466 0x318a1f3c2df0c71 0xab21f8c43f09ba) (w 0xfce06d8137003e 0xfd61088db50d11 0xd8c30b8ba308fd 0xda4178853d0a6e)) (q (w 0x333c47443f98a7a 0xc7c39743fd91ee 0x47423e44058c96 0x1844306889a883f) (w 0x6260ce818908ae 0x10b666781170ff5 0xc8e3e2877b0645 0xa6c16489c516cd))))) (q (q (q (q (w 0x13c05d442f851e 0xd40dd404f817e 0xd629d83e30462 0xbba05dc0ff0489) (w 0x302400c42318b2e 0x147412e83f713d2 0xe0431786df0abe 0x35414a82ac848b)) (q (w 0xbbe57d8c96852b 0xf9a1f1c2ff02c9 0x6fc56a43e78776 0x234c44889eb121e) (w 0xfa43cb41bf8b8a 0x39d432883b50bd6 0x1e34561891d151a 0x12840df87ad0dce))) (q (q (w 0x72446988910952 0xcac31f8d370522 0x49a0dfc5c5063a 0x48c268848106e2) (w 0xfde222862d135e 0x27ac4a4806d0f35 0x6ee2f081ba80db 0x109e1b18571084d)) (q (w 0x7ba122c1850489 0xf41d041ef8d92 0x7042a583711796 0x7ea22ac1ff0402) (w 0x1840f744658c46 0x7be203887280c3 0x5440a980a90031 0x2362054c17702f6)))) (q (q (q (w 0x924527446f822e 0x317a124c26b0fbe 0xfb423944718602 0xeec31c447388ea) (w 0xd94232845e88eb 0x68429344658aea 0xc0c2d18aeb0b46 0x11ee26c810c88f3)) (q (w 0x62053c1ab014d 0x3600b8013001a 0x13ca009c1e509d6 0x12442fd801307fe) (w 0x8ea009cb230a26 0x5e0d680930502 0x6ae2dc81ad0a6d 0x79603a80810031))) (q (q (w 0x8b611682330401 0x2f404a80a108b9 0x294006404f809e 0x129c32889be8143) (w 0xb9c5674233893e 0x5e2dc801687ff 0x5400580110031 0x24a454188688017)) (q (w 0x62008c4a512ea 0x561438b85009e 0x5600a84290169 0x1f6c05ac2870671) (w 0x11bc3fb445d85fe 0x11fe17f80b488df 0xa060498281017d 0x379a240ce810fa9))))))) (q (q (q (q (q (q (w 0xe240eb80710246 0xe2625c866683af 0x124628e855f0bdd 0x12563b189bd1399) (w 0x126607d89b30579 0xda24ac00b0929 0x21d444040378642 0x10f43cd43218e86)) (q (w 0x9c174443d8532 0x24a40088a850cb2 0x4b408a4011894a 0xa444f240278086) (w 0x45607887f88087 0xe52096c3011789 0xe6c02d83d30762 0xd841c08bef0742))) (q (q (w 0x28405e405b8016 0x29a2050c28b101e 0x258419c40bd93ae 0xa5e14b8dae8517) (w 0xd0a1cacde308b1 0xab21d8c9e513da 0x344a1e9c2ab1d4a 0xd6c42b44ab8172)) (q (w 0x212c05087e086b7 0x179c5b240a18bee 0xa44357869516aa 0x168400c44af81be) (w 0x2082073c44501ce 0x9440ed44b1823a 0x946316844283b7 0x138200bc327002d)))) (q (q (q (w 0xc9e2258bbf0c2a 0x13a408e850d05ce 0x36c44ab85bc897b 0xccc6b744c18016) (w 0x14b4006855d09de 0x2f6c3f48b5f080a 0x170424d871d18da 0x1e442d444c78016)) (q (w 0x134e16f82b4899b 0x135e01289e70039 0x1f6a279c6051162 0x255c4e387d91346) (w 0x2e240ba800d0b76 0x1994334861f0b2a 0x18b406f8ccf063e 0x32450541758016))) (q (q (w 0xe40ba86691856 0xc7c332864d1566 0x5d624d84f30193 0x26da0f3c5c503cd) (w 0x9440ba84f385be 0x2c320bac5c1098e 0x33ec13781971456 0x65e2e281c9063a)) (q (w 0x16dc00683e509a6 0x1ff466787fb019e 0xc7c3348595080a 0x333c01287fa880b) (w 0x101427980258ff2 0x128c18f86690b2a 0x5d43f98801093a 0x1704263862d0936))))) (q (q (q (q (w 0x9444d188ce82eb 0x22bc42c8ccf11a2 0xb7c00582ec880b 0x126c2638175080a) (w 0x23b408488e282eb 0x239c1fb881885db 0xbda202c29115da 0x101447888dd0522)) (q (w 0xd5c6678d8f05da 0x270c44180d318da 0x32943fc42ed8936 0x1fec402880103c2) (w 0x17040ba8ccf05da 0x2c24d871d09a2 0x22e2176c62d07ce 0x22ca17bc901094a))) (q (q (w 0x65a202c8f1094a 0x12942538a6b116a 0x171418e832d0656 0x23ec06f83d2832f) (w 0x22d461744c7917a 0x131c2528043113a 0x1e5c3738a15020e 0xcac0e48291121e)) (q (w 0x14362e2831d065a 0x1bb43c989a30b51 0x22f426384a301be 0x135427b84db032e) (w 0xa4418e832d0a1a 0x333c20285c5019e 0x131e4f187f2832f 0x1d7c196869507a5)))) (q (q (q (w 0x143614885070bf2 0x7e4100807100dd 0x29ec17f8195016a 0x1152037c287123a) (w 0x224143806f1a3a 0x7d420a850c80e3 0x14641dd80710fc6 0x23ec06f84d311ce)) (q (w 0x333c20285c5117a 0x22c2038c4c705be 0x129445a82b5098a 0x333c20282f700e2) (w 0x385414b407185be 0x1e643e3821709ca 0x12bc5b287710efa 0xad44738519062e))) (q (q (w 0x22f447d84a30d1a 0xa4466784050b8a 0xc0c4da41f589f2 0xa5e640847103f3) (w 0x295c2cb8cfb03cd 0x129c45a8d8d1162 0x136c0fa863f094a 0x33c03884d509ee)) (q (w 0x1014263819705be 0x1c63168ccf05ee 0x333c4688469037d 0x6fe16f8d8c832f) (w 0x167c561821d0f5d 0x65e0cb81be83cf 0xfb41f487051729 0x282418089b5098a)))))) (q (q (q (q (q (w 0x233c28c859708f2 0x12842548d37032e 0x216446b85c50c7e 0x1fdc46888af0fa2) (w 0xbb403888d31122 0x1c666785c102ea 0x5d645e85911161 0x20820cbc331067d)) (q (w 0x1854222888713b2 0x3f607e88ff0542 0x171428641bf8936 0x8765d180a883eb) (w 0xa7c10c42a192ae 0x1c40df42b58146 0x41434b8b54837f 0xa440e0825b02f6))) (q (q (w 0x4ec5c98d9085db 0x62c111801f060e 0x1b0c06f891d14f6 0x255c054401f8e06) (w 0x4145b2821b0036 0x7346c88b550db6 0x1bbc49189490d5a 0x171400f86e70dda)) (q (w 0x7a0e6c00b0522 0x23bc36f85c3099a 0x136c32e868d039a 0x229447b84d109ee) (w 0x148447f84a3093a 0x27045d1401f9042 0x1bfc38f87e1039a 0x23dc0fa8409082a)))) (q (q (q (w 0x23fc06f864f114a 0x323a0e6c8210a42 0x6ac5d181d512ae 0x12444be825d0806) (w 0x2c1ee86df0a3a 0x7e27c801e8357 0x2eb44ab81210439 0x5c14380151382)) (q (w 0x7340be87e11096 0x28e40d588ef003e 0x1274401864f1042 0x23640df88bb0946) (w 0x351200bc00b00e2 0x19bc65089270c46 0xe0431784d10b86 0x41410f8216803f))) (q (q (w 0x1b6c4758a550be2 0x199a0d5c23d03aa 0x4ce32681530266 0x19cc5b28609055d) (w 0x37c67d8307124e 0x4cc10c41cd9b22 0x36440d581cd0436 0x23bc1c083e1003e)) (q (w 0x1df43cc87c70bd2 0x1a34381870d095e 0x13dc27c84db0cba 0x23dc24d846909a2) (w 0x128c24e864f114a 0xa4447288ff063e 0x1c7a099c00b1042 0x141c2e5875f095e))))) (q (q (q (q (w 0xad20d5c0df0a1a 0xa1c5e489a10502 0x101c20a87e11096 0x24c15041cd8016) (w 0x5440b3809503eb 0x212c00a80090242 0x7340d5817d0fc2 0x126c4108a390266)) (q (w 0x127432788a511ee 0x236447f831f0946 0x5c45d800b11ca 0x2603881bf1006) (w 0x29ec44e8b65048d 0x1a944e88923123a 0x1a3445088fd0d4e 0xa4425184f909b6))) (q (q (w 0x389c0488102802f 0xce4109829f04f2 0x4ce005831f1652 0x5b4081802d0419) (w 0x389c049816702a2 0x1f84099833112ae 0x1c04410801713ee 0x193c45288f70936)) (q (w 0x22ec18f880301be 0x6fc47f80090016 0x2082004c07111b2 0x126c00480178982) (w 0x1c3c0bb400980e2 0x2082016c151155a 0x134425288bb0ac6 0x261453189108207)))) (q (q (q (w 0x1d4c49489491586 0x22ea099c63f0eaa 0x2e8a0b3c4a50062 0x101c2b18bc913ba) (w 0x9944a4848c82db 0x2ee405181d50f5a 0x20d417f8ac90e1e 0x28e005828703ae)) (q (w 0x239405184c511dd 0x4cc24b87e102ce 0x229447b849b1042 0x129445d849f094e) (w 0x28e481810311fe 0xb600581210059 0x236400481031205 0xc343f0410380e2))) (q (q (w 0x4cc3808821092e 0x2c40188a511ee 0x240c24f84a70206 0x200c00480a311fe) (w 0x33ea051c07111b2 0x26f423e41038606 0x59e0058c97005a 0x2e8c4ee884f10fd)) (q (w 0x325c17182f102ce 0x29320d5c82102cf 0x6ac45d41bf8636 0x236448184a50936) (w 0x7563178d7a8357 0x640ea810911dd 0x23942f18445192e 0x126c25288bb0062)))))))) (q (q (q (q (q (q (w 0x7544c98ba283ab 0x22ec05181ab088a 0x200c0048903094a 0x28e038849b11b2) (w 0x18945d183db0195 0xb40b1861b0c42 0x4840a8815701a2 0x111424d80a301d6)) (q (w 0x2448184a51176 0x1c4410807111b2 0xb63d888e48013 0x26aa023c5cd008d) (w 0x1c645c8b3912da 0x1454051cb2105cd 0x344a004c0090936 0x20843d3815f00ea))) (q (q (w 0x32e004896100eb 0xa44576803f11c9 0x34c073835711de 0x11142308c8908be) (w 0xfe004849b1176 0x2dd40fd83910069 0xd8c2db86670c3a 0x126c01583450f56)) (q (w 0x28e4004811d063e 0xd641080cb1206 0x36422980271511 0x268c4ac8317142a) (w 0x67423485190522 0x9a45ba866681cf 0x6141c089810a86 0x47401580231746)))) (q (q (q (w 0x2c004831f0936 0x4f412980228057 0x18bc15380ef1a26 0x193406640238702) (w 0x274c1e68667103a 0x61418f802302ca 0x239407388ef0056 0x32c01f844f006a)) (q (w 0x5c48180090936 0x22ea00bc49b1206 0x236400b84a502ba 0x208200bc0090936) (w 0x2400b849b097a 0x1082004c009022e 0x132c07e40179c2a 0x24403e8baa8047))) (q (q (w 0xa1c052817b05e2 0x25d45ea85468057 0x136c08581c50d2a 0x148c3af87550cf2) (w 0xd606f85090a1a 0x6fc10c89571899 0x540908151053e 0xd40be87e11096)) (q (w 0x17144108a39039a 0x23fc45288f70012 0x22ec46c800b0c9e 0xfe47788030046) (w 0xac4ab80890419 0xd40be87e1014a 0x171441081cd09de 0x23fc45288f70012))))) (q (q (q (q (w 0x236401188bb0c9e 0xfc60588ef1006 0xf4c48a403f8016 0x1d4c0a086951292) (w 0x25dc27f86090ebe 0x7c01a407d8522 0xd61f080df00fa 0x1134065c1210909)) (q (w 0x5f43f0884b002a 0x18bc4528381006a 0x37c03e84d11042 0x28e40e6800911ee) (w 0x236432788ff1042 0xfc40180231176 0x25942688562802b 0x23fc2e2863f0012))) (q (q (w 0x24d44a5812c8047 0x135426d8cfb136a 0xaec61c8a470b3e 0x5f43f0828702da) (w 0x229447b80090046 0x18fc47f8d371042 0x19e40e7402391de 0x135432e8b6d176a)) (q (w 0x29fa01ac63f12ca 0x24c4a4823b0b2a 0xca44ab8935035a 0x5f43f08287067e) (w 0x239436e86db006a 0xf0417f83010606 0x8c45d80df05b2 0x11a447785c51a6e)))) (q (q (q (w 0x23fc45288f70012 0x8e00588210c7e 0xf845d184ed00b5 0xfe41080358e66) (w 0x19e44948a51039d 0x280202dcba70eaa 0x1f8442582870502 0x208402d8407082a)) (q (w 0x16e00582d905fe 0x188c0b8816f0909 0xe044258ca1016e 0x255c2ef809307c2) (w 0x5f43f08287067e 0x22ec16c82ff00b6 0x2084011862f007e 0x23fc00a89030012))) (q (q (w 0x56005880311b2 0x8e2fb8c09181d 0x16cc17186bf030d 0x65c19f87ab12ae) (w 0x1f9c18f82891472 0xfe410800b002a 0x3202dca0d1901 0x8a03ec4c9096e)) (q (w 0x59c26484b7164e 0x2b2011c00b05c6 0x389401940ad85da 0x21405340338016) (w 0xbc419b8018814f 0xcc02a81dd014e 0x22ec17184cf015a 0xd6432e40559746)))))) (q (q (q (q (w 0x2bcc486801b034a 0x2408282f10452 0x15200dc8a511ee 0x5dc0aa87ab0056) (w 0xae01182891746 0x2434281867916c9 0x1f84425828080ab 0x19e45d3889f080e)) (q (w 0xca44ab892516ca 0x15432e83c30056 0x1b6c17f88a50036 0x34dc18186d70d82) (w 0x18fc02d830111de 0x23dc481800911b2 0xae00580231176 0x55414081210675))) (q (q (w 0x212c21a8bc909da 0xac0be87e10142 0x5414488d91006 0xdba015c00b007e) (w 0x17fc1cf8d6d0076 0x14c2ea803303e6 0x133c20d86e1015a 0xce1c083df0c5e)) (q (w 0x35ec02c826307d5 0xcc006844b05f2 0xce31782890672 0x12143df84370cfd) (w 0x249400f81050ce6 0xe04317863f0586 0xa0400d80a8803f 0x10d404486c1170a)))) (q (q (q (w 0xcb401986d70db6 0x23dc5d1801f0652 0xc0c18082ff0512 0x2446c863f00b6) (w 0x2c45d83df1206 0x1b6c32e80548037 0x134400f40338dae 0xf0c019832d0586)) (q (w 0xc0445288f70036 0x236431f805b0606 0x22ec1ef89030012 0x112c27680ca8037) (w 0x1f8405084351792 0xd41c0801b02fa 0x2364401802b0c5e 0x6e01f80150512))) (q (w 0x7e18083030dad 0x6c06f80231175 0x5641080151006 0x20844778ba30e65) (w 0x35a437389eb16d6 0x34c01888e50522 0x111447f84931396 0x37)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2072801),(2,8412152194057900466201),(3,138555109974229),(4,14429167669),(5,163),(6,14631420108),(7,1139543211171397791),(8,1032479775828391192233274474540),(9,623994626140779634582628245712),(10,9150593985084169560104),(11,59485244996039046928677399369762684972),(12,9798992004),(13,76473708756667977601294377),(14,463926290983329833),(15,14610384314609596538926),(16,8322211925),(18,75264044670914798226317336),(19,3172943575015552524292),(22,74961813094416700242567209),(23,936857587298902149),(24,16644874453),(27,1031422182813761588),(28,2039920),(33,1387177408263987241),(34,124825354434387695450136580),(35,2535581008456939921866618655162412),(36,15348082927576656674823),(38,139104932773974),(39,72543592894139377095082119),(40,11437828103596749004822),(45,4612235508163488948244),(46,15101255893),(47,15938549896716266938413),(48,34155954856757214356750344),(50,10330320810210796642311),(52,15237519568273341603862),(54,1022612829320279859739887419442),(55,6247556631622966589752288020332569),(56,4868347821372853841544004621697065),(58,1117010917437153320),(60,9195020328),(61,1040457421158416519),(62,14832804046),(63,1860047125753815062),(64,84121834528808),(66,9195003944),(68,9731907624),(69,10268778536),(70,16175112405),(75,139104396026018),(76,74961518311344329976963220),(80,9150670547927571955728),(81,15101255889),(84,67102393526068135846920324),(85,279805582297411199889548951572),(87,67102983763327300746215558),(90,855787295642624040),(92,112710613344391),(93,117110337732660),(94,626470506366942364320038092964),(97,101166882341026),(98,136903560470614),(99,15238055566997541543958),(100,344407132413701402564646884520591337267225),(103,67),(114,6288309580235888089219904729038873),(116,10000425012),(118,1032478868691268590847188967502),(120,1253428),(122,138546787024920),(124,139100771573812),(125,10000310324),(127,14295408692),(128,117107988668468),(129,2535563670948496279326199938261045),(132,4132534598801453031449),(134,12618036868861837647879),(138,125351036878872),(139,2039961),(140,1085468676407230504),(141,1139527814586032281),(143,118207768854663),(146,4501514517374651056198),(147,4612194981816438407209),(149,37783101291041913840508953),(153,7160000109254926541966853192302645),(156,76473413554718501531771039),(159,3468379744108309454855),(160,227057338851375),(163,1396172514904227881),(167,9150670524837828640913),(172,1080990919531618510),(173,1062975421309132964),(185,932349587141902486),(186,623990696393478143053346021417),(193,6287809446716622969688733140688914),(194,127008022667411),(196,32644723786275775565864980),(197,762659319474357767117593583620),(198,2039848),(199,14094325899336633688167),(200,549493036447744019),(201,828731058497052773),(205,262473514684107295089815363609),(211,10773348927599370608644),(212,95118829191208),(215,90718635196456),(216,125905154768936),(217,2150173130585465956268739333046316),(218,125905692565556),(219,126038375953625141144420405),(220,125905155432500),(221,596757225119516543542083625001),(222,1026915284114505769),(229,10920936384940078211079),(230,76473708391820324906868776),(232,137451504132148),(233,96218475716648),(236,95668719894569),(237,126455716831273),(239,945823972414286739894553821228),(240,4612194981816908365865),(241,3468379745757778223129),(242,84122438541352),(243,762608847633171727719290216468),(247,1121522215592443985),(250,5030569957583701240237908603019396),(251,623994626140793147029099847842),(252,20771337592410081520240228794521526318),(253,70126147164355527891656745),(254,563001636306796566),(255,8560118009300832550952),(256,8560118009300698333224),(259,1806001728584532012),(260,623994626140788643431888617676),(261,37783101282031963524636692),(263,107599010140683813456879657),(264,14942245541958624911366),(266,846774597487468596),(268,102266259734690),(272,8892393620598848741561),(274,114859316620756203868667949),(278,8744801627218558124072),(279,117112150016204),(280,126038375570812574338818089),(281,500916415587222887709215670744273933254700),(282,999920074226868371),(283,8523395679379462021252),(284,3210003713942310035476),(287,1337625720956297257),(288,15237447501879384940548),(289,10330559509787811454981),(290,1080990919531618457),(292,911213334036886345598858813481),(293,1216014784571498502),(294,32040113279997874037760032),(295,1966192),(296,16711983319),(298,16980590817),(299,16711622708),(300,3800484171886341857302),(303,122060220211335),(304,596757225119624644230349340831),(308,130305886830728),(310,114362363207689),(313,2535581006945672002919285763260482),(314,33853833920188962826453008),(315,11879702568),(317,132503769120943),(318,8892267488468435869832),(319,11879686184),(321,8191151594932198842510),(323,11879456808),(324,16174686248),(325,855787295105818664),(329,1022420481855356980),(330,1387137824704372755),(331,51177813401390209603075898020060315668),(333,12550823988),(334,959370085729984564),(337,9150657044827888492583),(338,107598382906348208862437427),(345,1531277205459083332),(347,846777896962129972),(348,846777896961998900),(349,4612194981816639815757),(350,846774597487591476),(351,846777896022474804),(354,549490835746889750),(355,136903559790678),(359,1116971878934913049),(360,12415565864),(361,990895282786033716),(362,14295867545),(363,6308091860250353609142682482032660),(364,4612122914324513988633),(365,138554371768461),(366,76171477301772567651794985),(367,16711622696),(368,98531623699649384388550662),(369,16175145000),(370,8781690632659352674449),(371,15101280465),(372,4132561619850535206916),(373,1071980420802404494),(375,14295875717),(376,1117010915759415428),(377,1044962121573073032),(378,549499634591449126),(380,999919526551478414),(381,132504909652104),(382,89462023455653181838778389),(386,4612122918174616682528),(388,4169401057656674099225),(389,123709958037649),(390,101165942694033),(391,1878068120661958733),(392,102815344263220),(393,1139543209225240735),(394,104465215660084),(396,9298280535365206507668),(398,495452588020768809),(400,8855468580859315888180),(401,1927602769834524742),(402,1139542662422634548),(403,1013430327111311510),(407,508962289740341333),(409,12819210398),(416,983027153613915862538475741207),(417,33853944789819433645621292),(418,118211392823449),(419,32039855012066195602448388),(420,4169428084752130580505),(421,132503500505247),(422,224307217989731),(423,132506520928461),(424,4036509030292569337209723201912873),(425,15369674899),(426,67077122334767),(429,3726625137998069661701),(430,97926090784100854744162325),(431,1787984032748314628),(435,1540284404982276118),(437,277332120254960645426268094510),(438,16913277052),(443,1468220762757849094),(444,1468229558850871302),(445,277331515718263861816842534956),(446,1720443783642538031),(449,309519165997400627436425879556),(451,129661205300309603727384597),(452,9335178533161110454460),(453,1035945575865442438),(454,72846562344937014544752692),(455,188022595969046),(457,911231467481404650877782196265),(458,1002834194205556931943454638084),(460,136904835899432),(468,1085494519158644788),(469,168797668150216573936684183442075429158916),(470,15053020595190753755202),(472,419248647505930095806747381927993737068585),(473,8080633258426521223300),(474,767554863326364489163036991513),(475,1860047125552488470),(477,16712015912),(478,76171182117838041390915780),(479,1540284404713701401),(480,2535581006945672002919285360599106),(484,114860939934234693262360653),(486,1080948033275986066),(488,71637304380335269904613428),(489,762608544811195802385639653396),(490,132506789388328),(491,8855450583504914513972),(494,15638241320),(496,15638257704),(497,120956615032893),(499,16712122408),(504,188022595969049),(505,93097618525725993520513029),(506,1002834193910409017964586123268),(507,5050852369907325216230192140050473),(508,614089594669226572198767263903),(509,63140865403075485556377005533702864942),(510,876646),(511,1013430877068910751),(512,15385134050510213914643),(517,12986944728737727643665),(523,2150190463861525459951848452857881),(527,999917328065093785),(529,8892262985418564313228),(531,132506520756360),(533,563003285574238233),(534,16710942744),(535,767579650659665710537255583766),(542,1860053722890674195),(545,16712122597),(558,69520245219307597798375440),(562,75264081870705449968771113),(566,4605525852409051265916048618507919395421044740),(567,15033171992),(568,1387177408666705940),(569,1540278906820091926),(570,136905707946024),(573,12618036870511105089543),(574,122060220711062),(575,855785094001434664),(576,871574470501428349508562632729),(577,123709488226454),(583,1891562427138105370),(586,609139043068906731107169484932),(587,12987016787982039588881),(588,990895284060987444),(597,9150508385904991838353),(598,307041169708493863709477290050),(600,136353871503511),(602,8560329705424642687109),(604,139104328851662),(605,123709353992340),(610,37783101304556012197101621),(619,9335043349846681886761),(624,1126023616599310495),(625,14362550358),(626,111234309995293603084910637),(632,8276163990502839726534314276036674),(633,16711868456),(637,1585320401255964704),(640,1085494518219407496),(645,132506252460252),(651,51179983923792155208082830949207154713),(653,222108194734179),(655,1860034479557951510),(660,881497936505247464562423439365),(661,63140865403075485740866971965516628014),(665,131956496638158),(672,103367253218159251729735705),(673,950348592085876873),(674,762641190346958614216835506226),(676,15237506057473788264511),(678,74357793388417197140459718),(679,16711663668),(680,10330559509787341668357),(681,1139528917520007281),(684,8781690632659889864870),(686,1080994217999245484),(688,188022797295635),(702,115465919339359775612452942),(705,10920981420936486133777),(709,132506654990502),(710,1720442134777831503),(711,115154353777909426801123369),(712,4612194981816908029993),(722,37783433282871452972195881),(723,8191322731717636309137),(728,2941239),(730,132506722082989),(736,2040049),(755,11363649242107861958661),(763,136355616866513),(765,76171219038349435975893196),(766,123709286899796),(768,120960574963764),(770,14227914836),(788,56630687506439),(789,132501822644359),(792,1121513967308275798),(813,136354408882380),(814,14942340134597927993410),(816,1085495067438088367),(822,422001312409900257559334009408367641116678),(826,3689691126248151072774),(832,1769950938648330244),(833,1787965337157812228),(834,30527332525343722908598277),(835,1751958533056086060),(836,1823994134176776196),(837,1842008532686258180),(838,14610298741271156064322),(839,3481897),(840,4612100396326377136148),(841,136349710696585),(842,3547445),(844,8892321532763677384852),(847,3481873),(848,3547409),(852,3449113),(854,3514649),(855,3547417),(858,846764150986211380),(859,1044961022799028276),(861,3318049),(862,3350817),(863,132506654990512),(864,3252517),(866,1139537709519003701),(867,15089819494548301324294),(870,2892073),(872,3547433),(873,1769972931565568044),(874,1711436586065436741),(875,1783483730447679532),(876,14499618272979467206722),(877,1819512527466643500),(878,1842030525603495980),(879,130857387729111),(882,15089657353967874932752),(885,1531274456545517588),(888,14056905428455328612372),(891,3137847),(894,3547447),(895,14942340130748496445506),(896,1116994422614433833),(900,986405429000265876),(902,3252551),(906,218259904036963),(907,3318087),(908,101165741318279),(911,14610298737421724516418),(912,436896998315434009),(913,138554573168781),(914,1878068121400131634),(915,15237560097920202039335),(916,108202661339683947062591529),(918,4501501001627026997318),(920,1126021967331893407),(921,127008492937429),(925,3449175),(927,4237311749177297981555786200275051154778791982),(929,1548340),(931,1022420481855488052),(932,262472305979671137239970709570),(935,15101313229),(939,13577366650332836921392),(941,3514721),(942,1720443784716337231),(944,138552828133500),(946,37783433305411993446514748),(948,1661881595122647120),(949,3449189),(950,3481957),(951,34155733495824480477560849),(953,118208171499572),(955,9335178533160036770002),(956,1108018014988288207),(959,10330559500991047294984),(960,20771662150583564192132749380511014934),(962,76473671863186975331123252),(969,3481969),(970,114859316620751259287593005),(971,1400681613432176678),(973,1860053722890649650),(975,1121499673254854708),(976,107605761626495690282967060),(978,33854018585804027250196524),(981,136354073264332),(984,4612194980714644938793),(990,2535581006945671939854045827956777),(996,132503903371409),(998,1265564827444174880),(999,16712122609),(1000,16912449632),(1007,13577366650333441073200),(1014,7933050298088102748294),(1016,6530877072654057218190),(1023,1139533865390080096),(1027,16980287540),(1029,594281345004088347285681094708),(1043,1112492474402897972),(1044,15101239441),(1045,104465417224354),(1046,1112492474402644020),(1048,12987070831177568526368),(1049,1715931938080210966),(1051,4612235513113841639501),(1055,34156139261143708042731537),(1058,1139531666299584700),(1060,279807698323486957053413761044),(1061,136348636086288),(1065,1108003719121903763),(1066,1360499282686944387093446715847649129130197033),(1068,8264825944947502260245),(1070,139102516609076),(1075,16711868468),(1076,12544348973407935283220),(1079,959370087072161844),(1082,131951395651636),(1084,139104865665236),(1089,131955690741894),(1090,1261030437329993735),(1091,120960574341233),(1093,34156213174254881670037540),(1095,37783101322573159217160272),(1099,210015110283311),(1102,11363433067675876794373),(1103,12987070831176427241489),(1105,76171514195260165181767876),(1107,136349240836228),(1123,139102651064468),(1136,117110337642646),(1145,37783433354950489970221076),(1146,10330613552982870114321),(1150,123627313031444986157334553),(1154,12618036870511105556559),(1157,10367579129515149041681),(1159,1860048775423967273),(1161,1540282755446382614),(1163,3416421),(1164,34156213174253781957345348),(1165,1544803399852851260),(1166,1387155418501259289),(1168,3383639),(1169,3383607),(1172,3416445),(1173,132503634845858),(1174,37783433354953239219109968),(1175,37783433354953239219109920),(1176,37783433323428041827393568),(1177,123709890871429),(1178,1720443784716410942),(1180,12617996335915704442950),(1181,170427859460137),(1182,477416199211614252),(1183,36876406926329292692013126),(1184,138003474981012),(1185,9335174029560409399444),(1186,170428463489046),(1187,1531274456680013844),(1188,3383679),(1191,1531277205459083284),(1192,136903493189684),(1193,1108005919286091926),(1194,37783433377478385121067088),(1195,105014904504479),(1197,3468402264857574031380),(1199,936832844864536709),(1200,12416393256),(1202,4501501003276764282912),(1203,36876406926330942429200416),(1204,3210116313280856506393),(1207,463918595072925721),(1208,999903583431549070),(1210,3416405),(1211,29319919527918515348176916),(1212,128103306002456),(1216,127008023134358),(1217,12415467544),(1218,210015110414430),(1219,1139537163924963430),(1220,3449173),(1222,66498594654009828322672776),(1226,210015110414398),(1227,122060220391559),(1230,10330613552982870097937),(1233,3800484189479333339156),(1237,4612194985664729186352),(1238,131956228137166),(1240,1139543212245614780),(1242,262470492037476332793191841836),(1245,886467830881747137868582928404),(1246,968383332164452484),(1249,120960709206164),(1250,102266460979345),(1252,1720437186975481918),(1253,139102516822164),(1256,3416373),(1258,463918595878305799),(1260,1108003719927292039),(1263,4612194981816908349520),(1264,3514709),(1269,3383655),(1270,11363649245956354228265),(1271,210013231210558),(1272,10268885125),(1273,84122707058824),(1274,4612194985665198800944),(1275,34155733495824480477544465),(1278,76171219038349435975893189),(1279,1044958823239434373),(1281,37783101322569310993514564),(1282,16644841687),(1283,132506520756388),(1284,4612235516959581970452),(1287,14295867540),(1288,84122707067025),(1289,4612122915425703395350),(1290,1396172512890789910),(1291,101165338525829),(1294,3800484171886341963784),(1295,549490835746865190),(1296,114852565035847539765919788),(1300,37783433377473435775156301),(1303,37783433377471237355864141),(1304,103065538317132801738752078),(1305,123709756670111),(1306,169328817643556),(1307,32039670540121858879045636),(1308,139102919516319),(1309,462804790350093481308189430282136003452934),(1315,37783101291041914310328400),(1316,3121495),(1317,3514711),(1320,1711436585461653596),(1321,11437445244293854076953),(1323,4612194981816908029997),(1324,13134568224770857803817),(1326,32040297760945562395926534),(1328,3468379744108309430294),(1331,101166882242719),(1332,9335137996365948010660),(1333,309519165997544756919495245870),(1334,549501283858890793),(1336,4706086072895540145821421006397460),(1337,34155733486817281222803473),(1338,999903583431549078),(1339,262474421489161483201370275844),(1340,63170543525436334897569809),(1341,1387155418031357977),(1342,37783433354950489835978772),(1349,4612194981816908365884),(1350,11363577184513824161817),(1351,60479716868155),(1352,1117013668162347142),(1355,1860038328989302806),(1356,1261030437799796743),(1359,139104060350652),(1362,15101239429),(1364,16980287621),(1365,15089733912412425437188),(1366,990909028627636371),(1367,936845491127328910),(1368,8302034752147771941026),(1374,462804790350093481308189430282135533568004),(1375,14020088513050473963612),(1376,1108007568553975958),(1380,12685000866),(1381,4612194984565821653040),(1382,4501514520122959978537),(1383,1013430876867526815),(1385,1387164214594281513),(1386,1612349146650951721),(1387,1108005919286091923),(1389,1020100375804530819952653279273),(1391,10920981420936351916049),(1395,1720442135448969310),(1399,127008694296791),(1410,4612194981816907989030),(1414,1657386792527913008),(1415,8376944688194368188018378387767378),(1421,123709488234655),(1422,15101198541),(1428,7010609527006506008721),(1429,123709823770783),(1430,846767449990922373),(1447,936845490187804807),(1448,1612349146651205670),(1450,10330559516384881221654),(1456,28412966877232324765974536),(1458,1787965337627713540),(1461,1612350795918647337),(1462,123314603042287727034376258),(1464,1540278906014343187),(1465,13577312605488041173069),(1466,138003139313814),(1467,13134644792563942072388),(1469,1612349146651205673),(1473,307041169708493863709275947074),(1474,114361021636741),(1475,986391683158671500),(1476,1108003719927685279),(1478,15385071001762416369684),(1484,7932901679850289528979),(1486,136351925542928),(1488,170428463259667),(1489,1117015317564457119),(1497,208924121587772),(1500,1711436585461653564),(1501,3910984495093021786156),(1502,127008492937426),(1504,208915598762076),(1507,7305658338148367868039),(1508,9150521906050125414545),(1513,1540282755445891091),(1514,6896281739058667973788143892611076),(1519,25636356155),(1523,123709958037712),(1526,10920927381589449711621),(1527,127008023158934),(1533,1720442134375030846),(1541,139104865722574),(1543,9150553446643297149060),(1548,262463237744544753136515039236),(1549,8523395679379461947524),(1555,126045163959114853190877234),(1556,1396172512689307655),(1559,421967749342159459622477478531062644752388),(1560,1612345298024800335),(1561,12544240884268098854917),(1563,15101190303),(1564,4612194984565821636688),(1565,10330613578272711319569),(1576,136905708314808),(1578,6287809440369762416709180925820934),(1581,9335178527112722612397),(1586,12544200348022960726041),(1589,4501514520123564343376),(1592,1085497268139466928),(1594,1603340847884836900),(1595,4612122917624860639254),(1596,16175079646),(1597,16712081623),(1598,1540278906820018201),(1599,15238055566997742870553),(1600,169328817643540),(1608,1878069770667573301),(1610,120960574849177),(1611,14765695109),(1612,1878068121400131637),(1617,123709487833223),(1619,170430141087763),(1623,14647097636781151133702),(1634,36875853429412795251048468),(1635,131407076245681),(1639,2040039),(1646,15385147574503101579341),(1654,122060220711091),(1656,1720437186975457367),(1659,1787976885251268612),(1660,136353803935839),(1661,32039854985043497655459884),(1663,15089733919008555704326),(1664,932341890560434312),(1665,132506252460237),(1666,4612181467719021535264),(1671,127557309071495),(1673,136349710721158),(1677,139105000063189),(1678,2941237),(1680,1337691692459679785),(1684,238047623168022),(1686,1585320401323090000),(1688,125908511531156),(1691,67077121941551),(1692,4706086072895540253909463344054357),(1694,14093875484396838723671),(1696,1720443784515035223),(1699,1720513053948624943),(1705,262472003526792244406432153644),(1708,596758434119235748101247860910),(1714,15238406781248626540566),(1716,11363649242107862130708),(1717,1387164214124421140),(1724,1396163717401845785),(1733,999903581552402574),(1734,136904567349432),(1736,25636487227),(1738,959367885968556179),(1740,1603336999258267693),(1741,1711436585126027349),(1743,76171440408285519812329668),(1747,1720443784716410974),(1751,4575269945379467411500),(1758,3763487110841554223108),(1761,10920792269752002215943),(1771,1819512526996881452),(1774,8376937254509023636203131195768838),(1776,13429734148748914294845),(1781,32040223973969267557703684),(1782,14610330271413866733609),(1783,119688268305299409180672066),(1785,1711436585126035507),(1792,12027628455864977121286),(1793,269902968419197943425664540733),(1808,8191210140077751656583),(1813,10625833546546344632344),(1817,15385048483766427336781),(1819,3468402264857574285337),(1829,1116980129031184516),(1830,136354543149262),(1832,123709890871443),(1833,101165338525719),(1839,119860459266183),(1842,8560325195776425787526),(1849,1603372184301789285),(1850,2535563671855448907461402672087084),(1851,4612194978517433884692),(1856,12987016787981905371153),(1859,3579082729299831341076),(1862,1540353673946374166),(1867,1117016417612955807)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693847 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34c3998a0f0cb5 0x294413986f111de 0x229447b800908d2 0x240c01888e50b2e) (w 0xc4472819d0036 0x6e47f801511b2 0x27444ba86eb1ad1 0xae2cb81888047)) (q (w 0x208400587010619 0x22ec06f8a730fc2 0x6c46c88ff0012 0x14200dc803002a) (w 0x41c33640338e02 0x23dc01982910216 0xbc201ac803114a 0x18bc5f78b8905de))) (q (q (w 0x2394222810911de 0x5440188210062 0xc4a01dc01b0bc6 0xdea01fc00b0e02) (w 0x142427d83c509b6 0x1d7c22d86531062 0x1a9c35789751252 0x2e140fa40518c7e)) (q (w 0x10d414682fb017e 0x4ec08287e100c6 0x2c06f8b55133a 0x1a9c011805080a7) (w 0x178c452800900a6 0x14616c830301be 0x194c308889d05d1 0x25d4494845708b6)))) (q (q (q (w 0x7c2029c0df13a2 0x24ec0978c5504ea 0x229447b80330216 0x14c37a86cb1006) (w 0x18fc2f188030012 0x2f24060803f1206 0x14e3f08435051a 0x1bbc36b89e10681)) (q (w 0x23dc01980351276 0x37c01186f5114a 0x1f8414680531006 0xc0c17f805102fa) (w 0xfc48182d90602 0x236400d80150012 0x2084401803b1176 0x6e10588e4802b))) (q (q (w 0x1b5400f802906bd 0x50453d845b14a2 0x1a944e889751252 0x37c348863f0d4e) (w 0x120c19387aa8067 0xee0058218806b 0x299a01fc00b12ad 0x2c56440518016)) (q (w 0x15600589c480a7 0x2ca202cc00b1255 0x2c60d40a78016 0x2de00580c2815b) (w 0x3a061c00b0235 0x2c11b400f8016 0x336005898c8197 0x150a073c00b0fe1))))) (q (q (q (q (w 0x2c55840eb8016 0x3f6005826081df 0x1a62084c00b0695 0x2c141411b8016) (w 0x4b600581f68243 0x202a04bc00b012d 0x2c2d3412f8016 0x4f600589bc8277)) (q (w 0x20aa054c00b0151 0x2c21741578016 0x5650280148017 0x16a0aec3810969) (w 0x34746b4415f8c7e 0x520b3cb6b02c7 0x107c410416d8962 0x20c0dd416f89a2))) (q (q (w 0x5c62b88427140e 0x26042fb80eb0a01 0x614317811d12a6 0x61e01f833c82ef) (w 0x5240a280e303c9 0x260c03a8014828b 0x4f203ac0150252 0x5be268816f046a)) (q (w 0x1f8404380950199 0x1d4c27f8407082a 0x302c3d5816f121e 0x27c400489031472) (w 0x1d4410834502da 0xaec32e4095802a 0x171413884151356 0x28442558ba2819b)))) (q (q (q (w 0x1b6c06687e10276 0xcb404a863f0b4a 0x5b418e88210656 0x2294004829100ea) (w 0x23fc2e2801511ee 0x239204ac8ef11b2 0x4f44d18c0f02e2 0x34c07980e31176)) (q (w 0x254410811d13e2 0x38e00a88ef00ea 0x2e8c1a78a1d11c9 0x5445cc80af0c4a) (w 0x47c0a188a700c6 0xd144f880e31422 0x72404a8821023a 0x18e477801500ea))) (q (q (w 0x474274874f0069 0xd600a80631042 0x6c481831f0711 0x91407580d304d2) (w 0x26045ba83cd0f56 0x2408e834512a6 0xd41c081850c5e 0x208403a801511fe)) (q (w 0x18c0bb882080c7 0x61a00ac015006a 0x39201ac05104fe 0x18e34a86fd0392) (w 0x26ea03ac0d3118d 0x18c0e487350efa 0x22d413988b080c7 0x2be014818a812b)))))) (q (q (q (q (q (w 0x2944036c06d0f59 0xa4440c863f0a32 0x256444809481c7 0x111431689d90aa5) (w 0x3ae279801481cb 0x2dea08ecccf1035 0x59c40c411f82c6 0x4742ba813b8522)) (q (w 0x18cc12780e500ea 0xf945ea40758c5a 0x32444289e10972 0x35a41ad86a70dde) (w 0x23a445988dd0046 0x22c2011c291199e 0x47c06788df00c6 0x93c01182910b8a))) (q (q (w 0x72401381ec8047 0x22cc0ce823f04b2 0x35406f80db1162 0x18cc2ba80750046) (w 0x8e3168ccf08d2 0x2b02013c291023d 0x243c50a84d1020a 0x220c69840759246)) (q (w 0x27642e2802711ce 0x333c4788823088a 0x26b44e140c98c5a 0x11145c480c901a6) (w 0x18a064c8230c5a 0x171406488bd01be 0x333c01188f111f6 0x36ba011c0cf049e)))) (q (q (q (w 0xcb4012801d0b36 0xc7422189790656 0x1ff43fd85c50c66 0x18b466780090046) (w 0x8e075824f002a 0x8fc12c82fd004d 0x233c0e485c5033a 0x110c00187f711a2)) (q (w 0x18b466780230fa2 0x8e075824f002a 0x2e244ec89ad110d 0x1e5a012c4451036) (w 0x1b6c2ce83b50cba 0xcac5e08653055a 0x169469b87ad0dce 0x171431f8075063a))) (q (q (w 0x940e480cf0522 0x2372013c62d199e 0x333c2ba802b8056 0x1a0c21e872a80eb) (w 0xfea064c0cf07ea 0x1a543cd87b90876 0x1c54064889d0dce 0x172c2e6801f0db6)) (q (w 0xa4431f85a5019e 0x103c51b40c98602 0x3964aa8a7d0812 0xd8c00c8ad70019) (w 0x3942ca853d06d2 0x6543118b8913b2 0x18b453d889d0a2e 0x1b5432e40e58522))))) (q (q (q (q (w 0x1ee44c286db08b6 0x1a544a4814113c2 0x18fc06786e70dde 0x148406480e5023b) (w 0xa4431f85a51036 0xcc44282d90602 0xac03a8ccf11d2 0x14aa015cccf1166)) (q (w 0xed45b287971066 0x33c14882ad113a 0x171418e832b0392 0x18fc69b805b003e) (w 0x163408583768067 0x27ac4a48a1515aa 0x1c3401986e71246 0x16c69b85c5003e))) (q (q (w 0x1b45e040338c7e 0x11a431f80330b12 0x18b4013802b0522 0x2e244d64027849e) (w 0x34c44e1802501c6 0x963168ccf088a 0x9445984430129 0x11a401380d301be)) (q (w 0x543168ccf0012 0x9601180eb049e 0x135432e8b6d0575 0x141402582e0804f) (w 0x49c3cb8753142a 0x3340bf8027121e 0x1b6c36e86bb0e2e 0xc742d28d370656)))) (q (q (q (w 0x1fec0e485c50c7e 0x2423480250ffa 0xa441278015199e 0x9601180cf01d6) (w 0x205c69883f71105 0x1744688591119e 0x82c46e4027999e 0x333c45980df0886)) (q (w 0x12e22181748057 0x37c06788d300c5 0x4ec0518b1a80c7 0x37c2e2806304a2) (w 0x18b4013802b0096 0x1fe2013c64f049e 0x9c3fd859104a2 0x333c0048023004a))) (q (q (w 0x45c12780eb002a 0x2600a85c1002a 0x28243d680db0089 0xca419f82ff1772) (w 0x165c087863f03fa 0x127c2538854802b 0x2462011c63f09b2 0x2e0c25683cf0796)) (q (w 0x33c464c87be804b 0x2446586450916 0x229401240278a32 0x24465802111ee) (w 0x2412012c5190b8a 0x49419186091496 0x92015c4d906e6 0xc46c802b004e))))))) (q (q (q (q (q (q (w 0x239400488cb1206 0x2448188790062 0x232c48186c511de 0x14a434540258012) (w 0x2db435789170802 0x1f1c3df837509fa 0x2b9c092851918d6 0x18fc47b88a511de)) (q (w 0x24465849f09b2 0xa1c00a40278b2e 0x14fc09984970fc2 0x22ec01888e5004e) (w 0xc2426c849f094e 0x2446588f7114a 0x1a5402f401591fe 0x34dc0cd829719f6))) (q (q (w 0x26d2013c0df0c7e 0x1ee434a847103ce 0x128401340458e7e 0x193c00388bb0952) (w 0x23dc00488cb0a42 0x137c49f4027914a 0x10e4013804b86e6 0x2446580071176)) (q (w 0x2462013c63f0c9e 0x11202fc3cb078e 0x22943a480df06aa 0x146402f863f11ee) (w 0x492022c5c50b2e 0x18e31f837309be 0x1efc48b82a50e49 0x13742458cf11516)))) (q (q (q (w 0x165c28c8063008a 0x24465802711ca 0x40c66240278c7e 0x37c31f82910336) (w 0x229438f87150872 0x22ec290804591ee 0x24465864f000e 0x1cec087847280db)) (q (w 0x172c26f89850f82 0x22ec21c84a900da 0x193c00488cb000e 0xe142a6406d91fe) (w 0x138454886150c3a 0xb9c20c84470766 0x13445f3830b1042 0x38845484075954a))) (q (q (w 0xc2c1d9815505f2 0xca45958e970f56 0x232c08782c51042 0x256552863f0012) (w 0x1d241e1807580ea 0x126c47b88a51176 0x2652051c3e111b2 0x33ec064cd790dee)) (q (w 0x28241808303008e 0x28c25480df0c7e 0x2446588f7114a 0x28e47f88e50b2e) (w 0x1cec3ca89130365 0xcb419586951252 0xb143e387bf0f82 0xe9c2e584df130a))))) (q (q (q (q (w 0x1b4472810f0146 0x18fc00488cb11ee 0x9400a802711de 0x2a42036c80311fe) (w 0x2541b084bb1a1e 0x137425082e71176 0x23bc1f0806d090e 0x232c00a88d9004e)) (q (w 0x9424d88030012 0x105c45d401591fe 0x23dc4528521000e 0x9e32780091196) (w 0x17c445826b0e7d 0x18c0ce84890b1e 0x239416e85970a32 0x229447785c5004e))) (q (q (w 0x193c00488cb11ee 0x112013c63f11fe 0x2446585210a7e 0x1c45d84a10952) (w 0x137c0f140458c9e 0x232c00388bb008a 0x370a022c64f0012 0x252031c37900ce)) (q (w 0x23dc45286ff0786 0x134403189390936 0x1b4c36d830b0e26 0x1e3c56f82490fc2) (w 0x67411886cb0e72 0xc04181802311b2 0x2446585970f62 0x2122011c8a511ee)))) (q (q (q (w 0x37c0238e7504d6 0x23dc45280231176 0x1ec418183010b2e 0x2b6c1ae8a588047) (w 0x25243858917171a 0x2b344c286870f7e 0x8c1d385cb09be 0x165c3d883010606)) (q (w 0x9c29f804511ca 0x23dc012863f002a 0x2446588ff1006 0x33fc37383d2802b) (w 0x43c314832d00d2 0x229457389c90c16 0xc46c84d911ee 0x8e00488cb1206))) (q (q (w 0x33fc34181a30561 0x1a5439d847b17a6 0x8c26c87c70f82 0x240c00188d9114a) (w 0x3662011c0091196 0x43c67d80690ece 0x229426c89c90a32 0xc46c802b11ee)) (q (w 0x73441040259206 0x943e2875b1a5a 0xd24481800311b2 0x229438f83ad0046) (w 0xc4472802b11ee 0x240c00188d910f2 0x2dca011c0091196 0x2f22012c40f0ed2)))))) (q (q (q (q (q (w 0x4e42038aad00aa 0x1f84696831f0996 0x1f140be88210eb6 0x17143228cf112ca) (w 0xc46c84d911fe 0x239401280230062 0xc46c84d90062 0x171443c80151006)) (q (w 0x232c48186c511de 0x251a011c8ff0012 0x322012c8bb01be 0x137c6a98cfb0b9a) (w 0x252013c3030602 0x68425d84bf1aa6 0x28d406988d90656 0x16c0a08c7f1af2))) (q (q (w 0x2446588f7114a 0x193c00388e50c7e 0x1a5437e87ad1006 0x1c4728abf0f72) (w 0x1ec41f0863f0c9e 0xae327800711ca 0xc0c013875d03bd 0x1eb44a4802b008b)) (q (w 0x229400388e5157e 0x24465880311ee 0x195a015c63f0c9e 0x27844a487b7008a) (w 0x37c21c84570e56 0x23dc452802b1176 0x5400488cb1006 0x23bc011863f11fe)))) (q (q (q (w 0x236425f80748057 0x200c00488cb18fe 0xf0c02dc3e10046 0x23fc2ce86530f5a) (w 0x1ec401180150c7e 0x193c00388e511fe 0x12434140638046 0xa546f680db0c1a)) (q (w 0x6741c987a10a4e 0x2394031830100b6 0x200c47b88a5000e 0x23bc32780091196) (w 0x1ee434a89290786 0x1e4c3d9876b0f5a 0xac2ce86530f6a 0x54011863f11fe))) (q (q (w 0x22ec06f88f28093 0x232c015859d0092 0x23fc00a88030012 0xfc2015c0230c7e) (w 0x2446587ad1242 0x1ce4613801e8093 0x43c162838f065a 0x10fc26e863f0522)) (q (w 0x18e63288ba80b7 0x1c4728049157d 0x22ea024c63f0c9e 0xac26e80491c6e) (w 0x5400488cb1006 0xd1a015c8ff0046 0x2ddc63a88370052 0x23942cb851913be))))) (q (q (q (q (w 0x193c47b844f000e 0x369c26f80250c7e 0x1ecc4a489890ed6 0x9600488cb0f5a) (w 0x115c39589490089 0x1c45d80df0872 0x195c32988e50b3a 0x23dc452802514a2)) (q (w 0xac31f864f1006 0x2446580150046 0x1c031402591fe 0x25d44948a5111ca) (w 0x9421f8cf10f7e 0x2446588030056 0x23fc011864f002a 0x1b2c3c78248802b))) (q (q (w 0x9638081088047 0x8e463b893103f1 0xee41f280a102fa 0x43c00a88f7114a) (w 0xa600488cb1006 0x24c418187cd1369 0x43c11c813518ee 0xcac19684d90c7e)) (q (w 0x292c086402b8856 0x1b6c61786890df6 0x9043d686e7044a 0x18fc14880db01aa) (w 0x10ac195832d09b2 0x9f416d8d58808b 0x1f844258435017e 0x114014802b02fa)))) (q (q (q (w 0x10ac26c832d0656 0x232c47b88a50c7e 0xb8c47788030012 0x240c04688e50512) (w 0x2392007c015001e 0x22ec046800f04b2 0x200c08780150e42 0x3e47780091196)) (q (w 0x4e218808d0025 0x1b9c28589211d19 0xbfc330891d1c9a 0xa24087833f02ae) (w 0x5417180131176 0xc40180091196 0x146464886f48093 0x124194819b1af2))) (q (q (w 0xb8c00988bb0872 0x200c46588f7114a 0xc4818009002a 0x23bc00788d9004a) (w 0x2ab40a7400f802a 0xbfc0be807d0fc2 0x2294640802b0052 0x22ec04688e511ee)) (q (w 0x136431f80150e42 0x232c215832b065a 0x192009c8030012 0x9f4029402582fa) (w 0x28442584350e12 0x35434480250fc2 0x89436d801301a6 0x1eb435286e707e6)))))))) (q (q (q (q (q (q (q (w 0x10ac196832b18fe 0x23dc45282890c7e 0x22ec2b2810f0522 0x1b1448180150e42) (w 0x4e00488cb1006 0x1f8417f828d0671 0x1a9437388f513da 0x1c042158c7f0652)) (q (w 0x22ec04688e50026 0x200c08782910e42 0x1b1448180150aca 0xfa009c0091196) (w 0x175c3d581570b6a 0x1c0414486030d7e 0x23642188a330212 0x5400785650026))) (q (q (w 0x175c04c803a801f 0x54c16d85ff0baa 0x1c240b281690bee 0x2082009c08d0aca) (w 0x2f7c60c400f801e 0x24844a48a970ac2 0x52c07b8e4a802b 0x30c41040258292)) (q (w 0x244818879001e 0xd413b80528053 0x9445d404980a2 0x129448d891280a3) (w 0x208426c863f00a2 0x24465800f0116 0x146014800f12c2 0x284c45d80310059)))) (q (q (q (w 0xb600488cb11fe 0xa2029c8e11175 0xec2016c051005a 0x1b9c3a986550792) (w 0x129c2d240638f5a 0x11dc1f7836b0f4a 0x18c490807f06ce 0x18fc0fe832d0656)) (q (w 0x2467c40638522 0x4404688ba80cb 0x2744569804311ca 0x23bc2f18a150dea) (w 0x4429f80628023 0x178c00488cb114a 0x3654453401180ca 0x9438c80831c96))) (q (q (w 0x144008802c804b 0x22c72940118052 0x440078961001e 0x21e4061800e805b) (w 0x93471587648087 0x32bc35c84d90c7e 0x1c45d84a50d22 0x229447f87b111ca)) (q (w 0x44c016812911ee 0x3c00488cb0022 0x4a003c0290c9e 0x741cb88ef025a) (w 0x3cc08d88e50286 0x129445d8031192a 0x76327800f0936 0x50451a8bdf0305))))) (q (q (q (q (w 0x1eb437e86951292 0x18fc00e86570f72 0x2446588f709b2 0x4444108029000e) (w 0x4408280091196 0x238443c4007805a 0x24082800f1206 0x1462528052803b)) (q (w 0x4445ef81830551 0x1a544a488970522 0x195c3dc87ad0dfa 0x136400e863f00a2) (w 0x3c00488cb11ee 0x1c0168011020a 0xdf437b893a800f 0x7601f80a88023))) (q (q (w 0x23943ab82310f1d 0xb620a82710062 0x10e00480431205 0x32ba028c9610091) (w 0xa4421c8e77027e 0x10744af8e4a80a7 0x1f843d58a11014a 0x3cc16a802d0e12)) (q (w 0x4436b80531176 0xbfc47b88a500a2 0x19400488cb11fe 0x10c1818301001e) (w 0x287a016c821000e 0xa2c0ff83290382 0x2584144808b05c6 0x3c003802d05fe)))) (q (q (q (w 0x18fc00488cb09b2 0x2852021c2910052 0x34a2028c7290b62 0x15f42c587c70382) (w 0xa442f1805111de 0xe5c110405187ca 0x189416d84630ef2 0x3440b081730c36)) (q (w 0x50c34981510892 0x1c243d58051020a 0x3cc16a802511ca 0x179a012c00f0062) (w 0x1cd420883430d2a 0x253c4bb8a7d19ee 0x4fc0bf8caf1d0e 0x22ec21c84a5049a))) (q (q (w 0x3c09488a5004a 0x193c01685e305fe 0x1b5c148863f09b2 0x1b6c35d86dd0f16) (w 0x2446580430022 0xa418088f70606 0x285a003c821000e 0x25840a28e4b0102)) (q (w 0x39a012c821001e 0xcd453a402d813e 0xc481404380b2 0x364070846c80a3) (w 0x1bf434a8c81146a 0x1ec432b87b90f5a 0x30dc29940538c7e 0x18e00388d90a1e)))))) (q (q (q (q (q (w 0xd8c487807b11dd 0x1ec464088e50dce 0x1960078077004a 0x1ec1ce835111dd) (w 0x19e47b88a506c6 0x6c2cb80471091 0xc04181806711ca 0x34c689807700ca)) (q (w 0x2446588f7114a 0xb5445d8425004a 0x6e00388d9001e 0x14741d2808303f5) (w 0x11e00780250abe 0x7243de826d00c1 0x22941b1804711de 0x9400488cb11ee))) (q (q (w 0x11e00388d9084a 0xf8c0a8816b0799 0x6c02388e50f62 0x18c2688e970986) (w 0x23fc01280291042 0x6e007800711b2 0x1f8401288ff04e2 0x1c63c88d8804b)) (q (w 0xa458e8e968053 0xa600388d90862 0x27ca012c821004a 0x99c5c28bc91c96) (w 0x9404384330036 0x2084007800711b2 0x10b2003c8210052 0x18643bb400f821e)))) (q (q (q (w 0x1ff200dc6330c2a 0x45c4024025822e 0x11e08b87f88053 0x1fd2030c1170fe5) (w 0x152449a406389c6 0x29aa032c5c51292 0x33c46c8865509be 0x1a544a487b91b4e)) (q (w 0xa4469b82ab0dce 0x2002033c63f0b8a 0x1644318406d822e 0x333c00488c3018a) (w 0x1344664075800e 0x23c4265801a809b 0x6340034077999e 0xb7c024881280f7))) (q (q (w 0x86c00a86e68093 0x13641488d6b0d0a 0x3c46e855d01a6 0x15d454f88451286) (w 0x10b403b831f0996 0x226447488d111e2 0x1c004804d199e 0xd2426b88ce80ef)) (q (w 0x1c2658aa908ca 0x2041a487d08103 0x1c026807b00ee 0x135c4bc40818012) (w 0x20401484cb0036 0x1c03d811700ee 0x333c1a489868037 0x22f445780610053))))) (q (q (q (q (w 0x134010807b0036 0x6e1278009000e 0xef203bc41d0019 0xd941d2845f0c46) (w 0x20e64b84648103 0x6c043c00306d9 0x165c27b89188037 0xd9446082730a32)) (q (w 0x1714462888d06ae 0x9cc6cf88c08117 0x193c22f849b0992 0x23630c88c5111a) (w 0xd94460808b0989 0x3141dd8475011a 0x2445f88c51186 0x256003801b199e))) (q (q (w 0xefc1f9836714ed 0x13645e98291021e 0x5f422e8a088133 0x34c46e802b0b2e) (w 0x18fc22f846106ca 0xb7c66788e9019e 0x6da015c3e70c32 0x1d542cb8a6b00b6)) (q (w 0x136431f84ff125a 0xa1c0448d008143 0x28420a87db0113 0xac24d89ad07ca) (w 0x206c194832d0656 0x13641f382c50c32 0x333c47488d1001e 0x11fa015c0cf0c7e)))) (q (q (q (w 0xca43ee8bb305be 0x193c08789450132 0x1cec3ad83c9092e 0x1bf435786951252) (w 0x1f1c3df87c10f8a 0x171431f84d91a82 0x233c28c8a028133 0x233a050c35706ca)) (q (w 0x126c26489df1146 0x171432780a108be 0xd8472f83a28143 0xeec443845f00f2) (w 0x33fc37a8c288147 0x9c1d68067036e 0x137408782910c7e 0x2243eb402789be))) (q (q (w 0x28c4d680270826 0x234c06784d10e62 0x28420388170c2a 0x9e1f386170c32) (w 0xedc46786e70a89 0x185c30c8027098a 0x234c1f38291021e 0xeec01585c50132)) (q (w 0x9e04a80070036 0xae04280790031 0xe84732837f1359 0xd941a9802b0102) (w 0x93a040c3bb199e 0x2346284027804e 0x31466788c30aea 0x1e3c27b8232810b))))))) (q (q (q (q (q (q (w 0x8c41398a570602 0x22c04288c10f62 0x230c462888d0036 0x2260048007199e) (w 0x78446083650109 0x333c461801b0112 0x57a042c0070012 0x126c264831901a6)) (q (w 0x333c3d888dd0106 0x194444740898c9e 0x4cc67d8d2d0b96 0x18fc1818b6d145e) (w 0xd9c11887388117 0x18fc162808b00b6 0xc0c18080110dba 0x23a444c8089001e))) (q (q (w 0x1a22007c4d9199e 0x1b6c14a8df3113a 0x8c34a87b50396 0x1dc43b683010d96) (w 0x83c3d8823114ae 0x3a008c597033a 0x6c01380850692 0x367c221400f800e)) (q (w 0xd9404185750992 0x4402f87488047 0x8c46785190b2e 0x193c2e284dd09be) (w 0x23444698891089e 0x1bf45294011999e 0x333c4688da70f8e 0x2400788bf0022)))) (q (q (q (w 0x93c01380070036 0x18c26c846e801f 0x11a008c00f0012 0x3c012842d098a) (w 0x1c00d864f0102 0x7ba008c0110012 0x126c0938a4706e2 0x10b42c880470106)) (q (w 0x11bc031801109b2 0x1c00d800f0012 0x3e003800f00da 0x20a428a8a790fb5) (w 0x333c46e8597033a 0x63a008c4bf0106 0x4452986fd0f8e 0x3c03d801b00ea))) (q (q (w 0x16440234011800e 0x6c216818d0106 0x4400784bf000e 0xc24459400f849e) (w 0x1d5403784808023 0x333c39a89750d2a 0x8e0038009018a 0x7c54686c1015d)) (q (w 0x23142e28d37023a 0x240038ccf1186 0xc0414884a501be 0x18241e082d90606) (w 0x2234011886908b6 0x37c66788c3118a 0x6c00788ad094a 0x1c1dd80070012))))) (q (q (q (q (w 0x22b406f84a50066 0x2445f88c51186 0x3c00d8007199e 0x4666780108047) (w 0xca40be80b50fa5 0x19c21580ab05fe 0xb7c008810f1112 0x222445a8011008a)) (q (w 0x6c00780070612 0xd2445940118046 0x1c0088309199e 0x24fa008c023001e) (w 0x12a473a8d5306e6 0x354a013c63f0872 0x9c4ad8a7d0b3a 0x19c69b83010606))) (q (q (w 0x43c019c4390c7e 0x4a442c88d31122 0x444578ccf11a2 0x3c00d80070046) (w 0x24a45288abc8023 0x1efc207837512ea 0x3640708a47127e 0x39dc26c804b1a82)) (q (w 0x129421c863f0b8a 0x3c0308025085a 0x6c067800900c6 0x93c008846f000e) (w 0x1c00780488013 0x101c21980708023 0x333c287851509a2 0x8c2fe85328047)))) (q (q (q (w 0x3c00d80070022 0x1d400d400f8012 0x12cc173401180f6 0x78c268850f0a26) (w 0x44004807b001e 0x8e27082e68013 0x5345358989091d 0x9c0888a7d08ae)) (q (w 0x1acc21c804b0066 0x34dc0338303040e 0x171418e832b0c7e 0x37bc00f80528067) (w 0x10e44ea804b0d06 0x38431f8d370522 0x94067803301b2 0x1ec0088009085a))) (q (q (w 0x93c00d8007001e 0x2a5a003c0070b82 0x1364490807f0a82 0x3e02080188013) (w 0x137c2e783730e59 0xe6c687838a8023 0x7e00188cc8037 0xf8457782e705e5)) (q (w 0xce2148076804b 0x56420184ef02f5 0x105405940458dbe 0x11e035817d04e2) (w 0xa343158b850031 0x64039804e8093 0xcc02a804f970a 0x12621a804880a7)))))) (q (q (q (q (q (w 0x3202dc9ff0195 0x2cac4a0822f09c2 0x13a02fc4bf0976 0xe0402d40338066) (w 0x13e27483e115de 0xea02dc2d10175 0x1c403406784ee 0x346c1e8846680db)) (q (w 0x132c07f831f1396 0x132c07f8941000e 0x3fc231406f800e 0x15d409783bd0c46) (w 0x1704003803106ca 0x14da018c06f0062 0x70c6eb406f8e8e 0x16a038c2cd0592))) (q (q (w 0x11cc700405b800e 0x1a0c2208ca716e2 0x1ce08780cf0e1a 0x33c37f8cfb00e1) (w 0x1c25f860080e3 0x248c6b240758c32 0x1ee00380f080ef 0x1ba03fc0f11005)) (q (w 0x6c4100822b045a 0x1c03f406f800e 0xeac346840a80ff 0x2a6447a899d16ca) (w 0x20e00380f88103 0x1c51c87730065 0x202019c08300aa 0x128c24e817d0486)))) (q (q (q (w 0x80403780668103 0xc8415b80790536 0xb441ee81b10e86 0xc7c05e4067800e) (w 0x126c25289030b56 0xf540d880311176 0x1d1c69c406f800e 0x1d0c1688085857e)) (q (w 0x6c401888bb0c7e 0x1c47f806f07aa 0x188c1fc882080df 0x240c46585ab14d2) (w 0x6c41ea806f0042 0x1c47f80311176 0x216003808480df 0x126c25289b11205))) (q (q (w 0x195a044c0311176 0x1a9c49486531bc2 0x19741d6878311fa 0x1243f0889f0d1a) (w 0x136426d88cb0ee6 0x23fc47b850309f6 0x22e00388210c7e 0x18fc47b810f0f01)) (q (w 0x124167408d800e 0x1dcc41088ff0116 0x1484410808d1196 0x23fc3a1808900de) (w 0x1c01888bb1206 0x33740a388ee8117 0x2fec2e1837b071a 0x89c49e89ef132a))))) (q (q (q (q (w 0x194c32b88cb0b2a 0x23dc290863f011a 0x240c47f87430112 0x1d7c37e80311176) (w 0x1d4c4a487551252 0x33c03f806f0116 0x1be47f8097000e 0x189431182150929)) (q (w 0x22600387730c2e 0x1bc033c5e300cd 0x2741258d468117 0xbc400e804118b6) (w 0x23c0b480fb10ea 0x1a7c34d80b30162 0x134426d86d91292 0x127425186a50d56))) (q (q (w 0x29cc4ce89f70936 0x5f40358271082a 0x22ec41080330fc2 0xc7c2f188f70062) (w 0x1d640404095800e 0x11c34e869f0d52 0x11e24d8169011e 0x80c0e181a703d1)) (q (w 0x5a460583e5013a 0x1a0404786c30d36 0x2a6405980b10422 0x1d7c35786d10d42) (w 0x9c420a80471d02 0xcc3f0817d00d6 0x34c06e80d71042 0x240c465831f012a)))) (q (q (q (w 0x22ec06785210042 0x1bc2f188f70062 0xce003807f0116 0x64178802d067d) (w 0x1d0c0da81b9007e 0x14a016c0070ee6 0x187404481d109da 0x11e00387730e86)) (q (w 0x21d409e82f1178d 0x1540ed831101f6 0x72417a8329067e 0x29c42af88ef0b8a) (w 0x1f843b9802d008e 0x39dc53988211196 0xc445d84a500fe 0x1d0c03785e30c7e))) (q (q (w 0x206003808b0066 0x1adc1b18ba30929 0x2e72044c0070a72 0x29ac19f8c39082a) (w 0x1354194832b065a 0x72468282f509b6 0x2242af88ef0b8a 0xaf430d86250c4e)) (q (w 0xc445d84a50622 0x1dcc3a185e30c7e 0x13444b34089800e 0x114054841511de) (w 0xb401f82f10fc2 0x18fc04481b50372 0x56a022c0070bc6 0x14c5e48b870e46))))))))) (q (q (q (q (q (q (q (w 0xb40238311173a 0x1dcc022817d0fc2 0x23406988cb1042 0x193c25287430102) (w 0xc445d80cf0066 0x1fc045806f0bc6 0x242c61d402d800e 0x11601880608067)) (q (w 0x212023c0390059 0x18600381b10732 0x19d2022c0450059 0x1cec1ba82b30ac2) (w 0x1f0449f897519ba 0x34f426c8e770f7e 0x18c01084390c7e 0x1c12b85211b1a))) (q (q (w 0x11c0168045085a 0x3a043668582808b 0x1be010804c80c7 0x18146c683491159) (w 0x1c03382570062 0x18fc3a180608103 0x2046c6806f094a 0xb416f8045008e)) (q (w 0x1c3a14061800e 0x1bc12b8d8c8113 0x482045c0070102 0x99c04f81eb1a42) (w 0xce440a87d5032a 0x1d0c1908d8d010a 0x18c17a832904ae 0x171404584a50c7e)))) (q (q (q (w 0x2042f181c90692 0x1e7a031c0070aea 0x1f6c06986fb0016 0x43c0198e77070e) (w 0x363403788c3094a 0x18c1fe82570e86 0x1840038081199e 0x2e0228047005a)) (q (w 0x95a016c0070571 0x1c15e4033800e 0x11e00382be808b 0x3fa030c0070d69) (w 0x1c0804063800e 0x216003829a8103 0x1dca045c0070371 0x1c3c2408f800e))) (q (q (w 0x160038004812b 0x20b204bc007104d 0x1c5dd4099800e 0x28600386b6813b) (w 0xc92051c0071441 0x1c49e40a9800e 0x2be00388668157 0x153a058c00710dd)) (q (w 0x1c07a40b3800e 0x2ee0038950816b 0xa7205ec0070629 0x1c1d440bf800e) (w 0x31600386008187 0x3a2064c00710b9 0x1c0e840cd800e 0x356003887481a3))))) (q (q (q (q (w 0xc4206cc00701f5 0x1c1c140db800e 0x38600383d681bf 0xa4a071c00705a1) (w 0x1c0d740e5800e 0x3a600382d281cf 0x452075c0070351 0x1c01b40f1800e)) (q (w 0x1e0038498806f 0x2362079c0790745 0x6207ac00b0072 0xc3c51d40d981b2) (w 0xdd437a82d712ea 0x3de0878969059a 0x62006cc370019 0x18400e897100ae))) (q (q (w 0x2841a7809b1d2e 0x16414280d10c3a 0x15c4044833f0f92 0x208408480fd003b) (w 0x3d429f85710072 0x208401f801c81a3 0x34401c88ef0186 0x3200ec24f01ea)) (q (w 0x224016400d9466 0x19e033801c805b 0x30e005825111b1 0x3460f580df1619) (w 0x34413380890671 0x1a94364878d0aa2 0xcac196803300ee 0x171402580f70652)))) (q (q (q (w 0x236466788d10392 0x10e4087863f00ce 0x1ffc45f846f0ec2 0x148445788d30186) (w 0x7400580cf0062 0x12e083877e8017 0x189c67684e101dd 0x35404580450c42)) (q (w 0x328c274808901c2 0x30e05788ba8117 0x23ba06fc0af1005 0x22c41040e1815e) (w 0x2bc005801d0bc6 0x37bc2cf86528117 0x3be34486830db6 0x1be3b0806f10f1))) (q (q (w 0x3d62ba80330c75 0x232a07bc0311176 0x10cc5e440f9858e 0x3bc3f082670182) (w 0x1e342a8858301a2 0xcac19686a50d92 0x44419862900ee 0x18fc0e485c514da)) (q (w 0x43c21c88f700de 0x170c15140119196 0x147c166899506e2 0x28a03bc9231292) (w 0x3bc6f7859d040a 0x2e82051c683157a 0x30608780d705ae 0x28e0e381c30145)))))) (q (q (q (q (q (w 0x126c068c0e90031 0x1bd46de80ed0082 0x22405182cd12d2 0x1cac2a880c1021e) (w 0x137c03b87ad0d4a 0x33c29081fd09ba 0x208408788f70c7e 0x1bc465807b1006)) (q (w 0x22c00e806701ee 0xb046ee40778062 0x3a400740a3838e 0x1edc24d855101de) (w 0x1cd44f08a310d5e 0x12a422b400f8c7e 0x600080dd14ba 0x14cc26180a50135))) (q (q (w 0x3a40308d8b006e 0x36f4020801901aa 0xb2c147800f0002 0x19bc04480a3194e) (w 0x11cc1c78c7d09a2 0x14844918921018e 0x23dc31f85e3019e 0x200c410810f0872)) (q (w 0x3dc03788cb00f6 0x2c045801d00ce 0xcac19488ef0062 0xe52000c077065a) (w 0x1c941a6851b0d8e 0x194a007c439061e 0x11cc1c78a6b1bde 0x3c37a873900e6)))) (q (q (q (w 0x10e431f81c70582 0x3e196832b021e 0x130c04d84eb05c9 0x3a403080370a66) (w 0x3bc020801901aa 0x1f1433885c30b96 0x2984525828f0532 0x2c2f180cf1226)) (q (w 0x43c21c801d0c7e 0xde2af851d0142 0x23f422c813103d1 0x88c1d68deb04de) (w 0x19542548def1cea 0x137426f8a6b0ca6 0x1544044800f006e 0x1eb435286c90e56))) (q (q (w 0x1dc195832d0002 0x23bc28e855f0142 0x200c08788210022 0x232c47b843900f6) (w 0x1bc31f80cf0a42 0x22c03380f70062 0x607a801d0016 0x462005cb1d0019)) (q (w 0x39c023400d81c6 0x32008c019001f 0x208a006c07903a6 0xd200ec0e30192) (w 0x3a018c08901c6 0x72007c0190102 0x35400840198062 0x460588010803b))))) (q (q (q (q (w 0x3a016c0630059 0x33406c400f8162 0x160c0258aaa806b 0x1af447e818100d6) (w 0xea01bc3ad0e3e 0x440758085001a 0x18c02d8089005a 0xc4410400d81c6)) (q (w 0x200c46c80050023 0x13cc018c00100f6 0x10630d802c8077 0x312023c0390061) (w 0x9cc23a849b0c32 0x1341e088ad05be 0x231446080f9111a 0x39cc05d404b8002))) (q (q (w 0x22fc0258046809b 0x11201dc0310076 0x11f46768123006a 0x2c1413780aa808f) (w 0x2ee431f81c914da 0x12e2e285970b1e 0x1fd2018c0af0061 0x22fc01d84e3000a)) (q (w 0x240a002c0010062 0x34127403180da 0xc14701892e801b 0x18fc26c893118ee) (w 0x24352403b819e 0x4c3f088ef1876 0x43c074811b0092 0x6f2004c0630112)))) (q (q (q (w 0x108c05f8aaf0122 0x1f841468049014a 0x1f41f2803b02fa 0x193c2fb80090936) (w 0x22438484d903fa 0x23dc47280631042 0x1fc47f8001021e 0x260068031000a)) (q (w 0x2400280211175 0x22ec252808c801b 0x14004800d00fe 0x447240098072) (w 0x38c02083e6801b 0xc605488f08027 0x20c074870900a5 0xc7c2f180630996))) (q (q (w 0x43c3b787e11042 0x64004890309b2 0xee002807b1006 0x2d418f80950c6d) (w 0x10600080330bc6 0x642f183490061 0x2401d8041199e 0x6f200cc001000a)) (q (w 0x36c0a98031965a 0x224031833f00aa 0xca441087e1017a 0x43c008842b0ede) (w 0x2400c807f09b2 0x3a01dc001000a 0xdc420383bb01e6 0x2a2c0928c6b05fe))))))) (q (q (q (q (q (q (w 0x3c4216859703c2 0x3e000863f09b2 0x1054278821f0dc9 0x1a46358acb0f5a) (w 0x29a020ca8b06aa 0x1f6c044802d010a 0xd24215876f0652 0x333c26c810f0026)) (q (w 0x6401d8033001e 0xeea007c009000a 0xcc04a86330052 0x1d843f9831f1176) (w 0x178c00284690042 0x4007807b0012 0x3c419787f28027 0x22ea00cc00100f6))) (q (q (w 0x24007800d065e 0x4ac46e400d800a 0x102014c0011162 0xcbc45a88b303c2) (w 0x18fc26c810f019e 0x3466780290b2e 0x2400780130032 0x1b446d4009800a)) (q (w 0x2446c400d8012 0x11ac393400f8072 0x1941db8b51126a 0x3431f89eb1292) (w 0x333c46885c50a32 0x43c00788cf11b2 0x4002800908de 0x4c3b3804c8027)))) (q (q (q (w 0x333c468800d0b2e 0x3c00488cf11b2 0x10e4587400d8002 0x171428c80210c7e) (w 0x22bc46c8ccf11a2 0x244678005001a 0x9a009c001001e 0x1d9c3c68a5109ca)) (q (w 0x2a3c1aa80130f5a 0x18fc21c88d31122 0x23442e285190042 0x3445788d9199e) (w 0x3c00488cf000a 0x2602e80058002 0x2392006c06300bd 0x37a007c0010072))) (q (q (w 0x9ec05b401380f6 0x6614480e30112 0x2ef4056825f0fd9 0x31ec50280048043) (w 0xa601e802e804f 0x2a013c0271029 0x9e00280270862 0x9c46480af11fd)) (q (w 0x20840068004804f 0x1c7c26f8014801b 0x34200ac921071e 0xa8c7268007070a) (w 0x170c47785650b16 0x19ec14781c10392 0x1bf43e282c9059a 0x43c48987411496))))) (q (q (q (q (w 0x1400189030c7e 0x30cc53b40078112 0xb3437a89751c66 0x14644b781c90322) (w 0x17ea016c439021e 0xb447785650baa 0x1444681849b1c9a 0x9c00384d109ba)) (q (w 0x18fc03f88f70032 0x208400780031206 0x14218800d1176 0xc402240038002) (w 0x15c4b840078002 0xd45b084d10086 0x2140a9800701a6 0x1f8402c828500d6))) (q (q (w 0x22408487c9067e 0x3c1948002801f 0x22ec410810f0032 0xe03f8027001a) (w 0x1400180750f9d 0x185412a836c801f 0xc002857b0c66 0x27f46638c708033)) (q (w 0x8241d7801b07b2 0x10c42bd80190c9e 0xc667802708d2 0x93c000800f000a) (w 0x7c05780508007 0x23c00e400f800a 0x153200cc0e30112 0x8442984e701ca)))) (q (q (q (w 0xe04012815d0056 0x178c31783e1009e 0x239200dc0050006 0x5a00ec001015e) (w 0x6200bc4e51b22 0x369c2688821132e 0x6605780030bc6 0x2ee42288a8f0139)) (q (w 0x24a43c98b7709ca 0x643df87c3122e 0xd5428c85c511ee 0x30c31f8003003a) (w 0x5a004c0af0012 0x25243b587931862 0x1eb43d987b513d6 0x23dc0048a5113be))) (q (q (w 0x7428c85c5015e 0x22400d40098006 0x4a400480e101c6 0xa004c00f0026) (w 0xffc41040138096 0x5e00280af0936 0x24cc0ec825b05d5 0x32c5678ca30ab2)) (q (w 0x261441085c309d2 0x1457782e70702 0xc52887ad1292 0x32c01480468033) (w 0x22400c84d11042 0x2bbc1738381015e 0x3845778017000a 0x7405788f70026)))))) (q (q (q (q (q (w 0x260078009000a 0xc4608193001d 0x24465803301f2 0x63400840098002) (w 0x460438004801f 0x5e200bc433169d 0x24c27580a5007e 0x3a40a880611ca2)) (q (w 0x9c43f084331792 0x224002800304ce 0x1ab45f680368033 0x1c437c86fb0d1e) (w 0x7f410d85cb09ba 0x13d4194803f13ea 0x3c47b8005019e 0x1fc4108a29021e))) (q (q (w 0x2400688bb0872 0xc00888e50c7e 0x2484039401b8002 0x1e643c680150dfa) (w 0x20fc2fa8199033e 0x28a408788f7019e 0x165c31f84390032 0x1fc45d882111ca)) (q (w 0x3400180110012 0xda00ac001001e 0x1b4449485511b36 0x13d43cc878f0d5e) (w 0x3c47b8005019e 0x10e403f8a29021e 0x18fc004800d1176 0xc00888e50b2e)))) (q (q (q (w 0x297428f401d8002 0x4dc250866f0d4a 0x43c31f8a7d16c2 0x366a00fc0090872) (w 0x36f41d68c7d1492 0x7c06e80d70d8e 0x54206801d0fbe 0x28a406788f70026)) (q (w 0x165c31f84390032 0x2445d882111ca 0x1ac00680030022 0x36000807f001e) (w 0x1e64166866f0fbd 0x1b243688923152e 0x43c00681c70b06 0x1fc41088e50032))) (q (q (w 0x3c00180110012 0x3a5c09040038002 0x1404f80b9002e 0x2140a980068013) (w 0x22419f80bd173a 0xc3f08009006a 0x208400780190036 0x2640de80968007)) (q (w 0x3c05980890666 0x18dc00080030066 0x2a000c0030066 0x185430c80010046) (w 0x1400180330c6e 0x0 0x0 0x0))))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h27 h28 h32 h44 h52 h58 h59 h63 h64 h78 h80 h91 h96 h100 h108 h122 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693847 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3936,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1041,(R u101 Z1999 101),(R Z2909 u128 128)⟩,⟨⟨Z181,Z4045,Z181,Z181⟩,Z1220,(R Z2220 u108 108),Z3319⟩,⟨⟨Z505,Z4163,Z505,Z505⟩,Z1507,(R Z2457 u44 44),Z3598⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u100 Z1799 100),(R u100 Z2693 100),Z3813⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3978 u15 15) u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1080 21),Z2046,(R u121 Z2941 121)⟩,⟨⟨Z333,Z4095,Z333,Z333⟩,(R Z1282 u91 91),Z2335,Z3399⟩,⟨Z551,(R u78 Z1543 78),Z2541,Z3666⟩,⟨Z901,(R (R u100 Z1868 100) u108 108),Z2770,Z3840⟩⟩,⟨⟨⟨Z88,Z4003,Z88,Z88⟩,(R u21 Z1131 21),(R u57 Z2080 57),(R u57 Z3111 57)⟩,⟨⟨Z406,Z4125,Z406,Z406⟩,(R u27 Z1352 27),Z2369,Z3491⟩,⟨(R Z612 u80 80),(R (R u96 (R Z1657 u80 80) 96) u128 128),Z2613,Z3724⟩,⟨Z936,(R u101 (R Z1904 u69 69) 101),Z2804,Z3883⟩⟩,⟨⟨⟨Z139,Z4025,Z139,Z139⟩,(R u85 Z1170 85),(R (R Z2166 u108 108) u122 122),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z479,Z4143,Z479,Z479⟩,(R u96 Z1439 96),(R Z2404 u15 15),Z3545⟩,⟨(R (R u78 Z718 78) u80 80),(R u100 Z1749 100),Z2677,Z3769⟩,⟨Z990,(R u101 Z1941 101),(R Z2858 u127 127),(R Z3915 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3962 u15 15),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1060 85),Z2019,(R u57 Z2924 57)⟩,⟨⟨(R u100 Z186 100),Z4081,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u96 Z1226 96),(R u37 Z2278 37),Z3325⟩,⟨Z516,(R (R Z1526 u14 14) u32 32),(R (R Z2461 u44 44) u64 64),Z3620⟩,⟨(R u21 (R u1 Z847 1) 21),Z1811,(R u37 (R u21 Z2719 21) 37),Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3983,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1103 85),(R u100 Z2050 100),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z343,Z4099,Z343,Z343⟩,(R (R Z1310 u28 28) u58 58),Z2346,Z3434⟩,⟨Z565,Z1553,(R (R Z2565 u52 52) u58 58),Z3696⟩,⟨Z920,(R u37 Z1875 37),Z2778,Z3866⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4008,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1142 21),(R u121 Z2100 121),(R u57 Z3124 57)⟩,⟨⟨(R u65 Z437 65),Z4129,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u78 Z2373 78),Z3508⟩,⟨(R (R Z616 u80 80) u108 108),(R u37 (R u1 Z1672 1) 37),(R (R Z2619 u52 52) u59 59),Z3742⟩,⟨(R u27 Z945 27),(R u37 Z1908 37),Z2813,Z3899⟩⟩,⟨⟨⟨Z155,Z4029,Z155,Z155⟩,Z1188,Z2170,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u78 Z491 78),Z4148,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u21 Z1452 21),Z2415,Z3564⟩,⟨(R (R u78 Z723 78) u80 80),(R u100 Z1754 100),(R u100 Z2681 100),Z3776⟩,⟨(R Z1010 u28 28),(R u37 Z1960 37),Z2869,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3968 u15 15),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1065 85),Z2026,(R u57 Z2928 57)⟩,⟨⟨(R u78 Z284 78),Z4085,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u57 (R u27 Z1239 27) 57),(R u101 Z2304 101),Z3333⟩,⟨(R u27 Z528 27),(R u78 Z1532 78),(R (R Z2485 u80 80) u128 128),Z3641⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1850 100),(R u101 (R u85 Z2745 85) 101),Z3828⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3992,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1108 85),(R u100 Z2054 100),Z3087⟩,⟨⟨Z378,Z4116,Z378,Z378⟩,(R (R Z1314 u28 28) u58 58),Z2358,Z3445⟩,⟨Z576,(R u96 Z1587 96),Z2583,Z3712⟩,⟨Z924,(R u101 Z1890 101),Z2793,Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4012 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1156 85),Z2122,Z3178⟩,⟨⟨Z455,Z4134,Z455,Z455⟩,(R u96 Z1431 96),Z2382,Z3515⟩,⟨(R u78 Z645 78),(R u101 (R u65 Z1698 65) 101),Z2642,Z3756⟩,⟨Z959,(R u101 Z1932 101),(R u63 Z2824 63),Z3905⟩⟩,⟨⟨⟨Z173,Z4036,Z173,Z173⟩,Z1201,(R (R Z2191 u44 44) u59 59),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u78 Z497 78),Z4152,(R u78 Z497 78),(R u78 Z497 78)⟩,(R u21 Z1462 21),(R Z2432 u127 127),Z3570⟩,⟨Z770,Z1765,(R u100 Z2685 100),Z3783⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1972 37),(R Z2883 u64 64),Z3927⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3973 u15 15),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z2042 100),(R u121 Z2937 121)⟩,⟨⟨(R u78 Z293 78),Z4089,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u57 (R u27 Z1251 27) 57),Z2325,Z3351⟩,⟨Z542,(R u96 Z1539 96),(R u57 Z2490 57),Z3651⟩,⟨Z896,(R u100 Z1863 100),Z2765,Z3832⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3998,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1112 85),(R u57 Z2067 57),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨(R Z401 u80 80),Z4120,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1337 u122 122),(R u78 Z2365 78),Z3471⟩,⟨(R (R Z590 u28 28) u44 44),(R u96 (R Z1653 u80 80) 96),(R Z2591 u122 122),Z3718⟩,⟨Z929,(R u101 Z1895 101),Z2797,Z3879⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4020,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1166 85),(R (R Z2141 u44 44) u58 58),(R Z3182 u64 64)⟩,⟨⟨Z469,(R Z4138 u60 60),Z469,Z469⟩,Z1435,(R u63 Z2388 63),Z3522⟩,⟨(R Z670 u69 69),Z1729,Z2646,Z3761⟩,⟨(R Z983 u91 91),(R u101 Z1937 101),Z2842,Z3910⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4041,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u96 Z1216 96),(R Z2196 u59 59),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z501,(R Z4157 u60 60),Z501,Z501⟩,(R u85 Z1490 85),Z2439,Z3577⟩,⟨(R Z774 u80 80),(R Z1788 u36 36),(R u100 Z2689 100),Z3789⟩,⟨Z1037,(R u101 Z1995 101),Z2897,Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3937 u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1044 21),(R u101 Z2000 101),(R Z2910 u128 128)⟩,⟨⟨(R u100 Z182 100),Z4046,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u96 Z1222 96),(R Z2221 u108 108),Z3321⟩,⟨⟨Z509,(R Z4165 u60 60),Z509,Z509⟩,Z1518,(R (R Z2458 u44 44) u64 64),Z3603⟩,⟨Z830,(R u100 Z1800 100),Z2700,Z3816⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3979 u15 15),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1081 21),Z2047,(R u121 Z2942 121)⟩,⟨⟨Z334,Z4096,Z334,Z334⟩,Z1288,Z2340,Z3424⟩,⟨Z556,Z1544,Z2551,Z3668⟩,⟨Z903,(R (R u100 Z1869 100) u108 108),Z2771,Z3841⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4004,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1133 21),(R u57 Z2083 57),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z408 1),Z4126,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u27 Z1355 27),(R u78 Z2370 78),Z3495⟩,⟨(R (R Z613 u80 80) u108 108),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z2615 u52 52) u59 59),Z3735⟩,⟨(R u27 Z941 27),Z1905,Z2806,Z3884⟩⟩,⟨⟨⟨Z141,Z4026,Z141,Z141⟩,(R u85 Z1171 85),(R (R Z2167 u108 108) u122 122),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u78 Z486 78),Z4144,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1440,Z2409,Z3546⟩,⟨(R (R u78 Z719 78) u80 80),(R u100 Z1750 100),Z2678,Z3773⟩,⟨Z992,Z1957,Z2859,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3963 u15 15),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1061 85),Z2020,(R u57 Z2925 57)⟩,⟨⟨(R u100 Z187 100),Z4082,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1227,(R u37 Z2281 37),Z3327⟩,⟨(R u27 Z520 27),(R u96 Z1527 96),(R (R Z2482 u108 108) u128 128),Z3632⟩,⟨(R u21 (R u1 Z849 1) 21),Z1817,(R u37 (R u21 Z2720 21) 37),Z3825⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3984,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1104 85),Z2051,(R u121 Z3027 121)⟩,⟨⟨Z344,Z4100,Z344,Z344⟩,(R (R Z1311 u28 28) u58 58),(R Z2351 u14 14),Z3436⟩,⟨Z566,(R u63 (R u27 Z1566 27) 63),(R (R Z2567 u52 52) u58 58),Z3707⟩,⟨Z921,(R u37 Z1879 37),Z2790,Z3868⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4009,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1143 21),(R u121 Z2102 121),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z440 65),(R Z4130 u60 60),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u78 Z2374 78),Z3509⟩,⟨(R (R Z617 u80 80) u108 108),(R u37 (R u1 Z1677 1) 37),(R Z2620 u59 59),Z3746⟩,⟨Z946,(R u37 Z1910 37),(R u63 Z2814 63),Z3900⟩⟩,⟨⟨⟨Z158,Z4030,Z158,Z158⟩,Z1189,Z2181,(R u63 Z3225 63)⟩,⟨⟨(R u78 Z492 78),Z4149,(R u78 Z492 78),(R u78 Z492 78)⟩,(R u21 Z1455 21),Z2417,Z3566⟩,⟨Z763,Z1755,Z2682,Z3778⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1961 37),(R (R Z2880 u52 52) u64 64),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3970 u15 15),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1066 85),Z2027,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u78 Z287 78),Z4086,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u57 Z1242 57),(R u101 Z2311 101),Z3337⟩,⟨(R u27 Z532 27),(R u78 Z1536 78),(R (R (R Z2486 u80 80) u108 108) u128 128),Z3644⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1856 100),(R u101 (R u85 Z2746 85) 101),Z3829⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3995,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1109 85),(R u100 Z2055 100),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨Z379,Z4117,Z379,Z379⟩,Z1316,(R u78 Z2359 78),Z3446⟩,⟨(R Z586 u28 28),(R (R Z1605 u91 91) u127 127),Z2586,Z3713⟩,⟨Z925,(R u101 Z1891 101),Z2794,Z3876⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4013,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1157 85),Z2135,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z459,Z4135,Z459,Z459⟩,(R u96 Z1432 96),Z2383,Z3517⟩,⟨(R u78 Z647 78),(R u101 (R u65 Z1703 65) 101),Z2643,Z3758⟩,⟨Z968,(R u101 Z1933 101),Z2829,Z3907⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4037,(R u100 Z174 100),(R u100 Z174 100)⟩,(R Z1203 u32 32),(R (R Z2193 u44 44) u59 59),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u78 Z498 78),Z4154,(R u78 Z498 78),(R u78 Z498 78)⟩,Z1470,(R Z2434 u127 127),Z3572⟩,⟨(R Z771 u80 80),Z1782,Z2686,Z3784⟩,⟨Z1023,(R u101 Z1985 101),(R (R Z2884 u52 52) u64 64),Z3929⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3974 u15 15),Z35,Z35⟩,Z1076,(R u100 Z2043 100),(R u121 Z2938 121)⟩,⟨⟨(R Z296 u69 69),Z4090,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1268 121),Z2329,Z3384⟩,⟨Z543,(R u96 (R u78 Z1540 78) 96),Z2511,Z3661⟩,⟨Z897,(R (R u100 Z1865 100) u108 108),Z2766,Z3833⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4000,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1128,(R u57 Z2070 57),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨(R Z403 u80 80),(R Z4121 u60 60),(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1338 u122 122),Z2366,Z3473⟩,⟨(R (R Z591 u28 28) u44 44),(R (R u96 Z1654 96) u128 128),(R Z2592 u122 122),Z3719⟩,⟨Z930,(R u101 Z1896 101),Z2799,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4021,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1167 85),(R (R Z2143 u44 44) u58 58),(R Z3183 u58 58)⟩,⟨⟨Z473,Z4139,Z473,Z473⟩,Z1436,(R u63 Z2390 63),Z3524⟩,⟨(R u78 Z704 78),Z1732,Z2674,Z3762⟩,⟨(R Z984 u91 91),(R u101 Z1938 101),(R Z2853 u127 127),Z3911⟩⟩,⟨⟨⟨Z178,Z4042,Z178,Z178⟩,(R u96 Z1217 96),(R Z2217 u108 108),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u78 Z502 78),Z4158,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u85 Z1493 85),Z2444,Z3578⟩,⟨(R Z775 u80 80),(R u100 Z1796 100),(R u100 Z2690 100),Z3791⟩,⟨Z1038,(R u101 Z1996 101),(R Z2906 u128 128),Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3938,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1046 21),Z2009,(R Z2911 u128 128)⟩,⟨⟨(R u100 Z183 100),(R Z4047 u60 60),(R u100 Z183 100),(R u100 Z183 100)⟩,(R u96 Z1223 96),Z2222,Z3322⟩,⟨Z512,(R (R Z1521 u14 14) u32 32),(R Z2459 u64 64),Z3604⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1801 100),(R u37 (R u21 Z2710 21) 37),Z3817⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3981,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1083 21),(R u100 Z2048 100),(R u121 Z2943 121)⟩,⟨⟨Z335,(R Z4097 u60 60),Z335,Z335⟩,Z1293,Z2341,Z3432⟩,⟨(R Z559 u91 91),(R u78 Z1545 78),(R (R Z2562 u52 52) u58 58),Z3670⟩,⟨Z906,(R (R u100 Z1870 100) u108 108),Z2776,Z3854⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4006,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1140 21),(R u121 Z2093 121),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u1 Z411 1),Z4127,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u27 Z1358 27),(R u78 Z2371 78),Z3505⟩,⟨(R (R Z614 u80 80) u108 108),Z1659,(R (R Z2616 u52 52) u59 59),Z3737⟩,⟨Z943,(R u37 Z1906 37),(R u63 Z2811 63),Z3885⟩⟩,⟨⟨⟨Z146,Z4027,Z146,Z146⟩,Z1180,(R Z2168 u122 122),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z488,(R Z4145 u60 60),Z488,Z488⟩,(R Z1444 u91 91),Z2412,Z3551⟩,⟨(R (R u78 Z720 78) u80 80),(R u100 Z1752 100),(R u100 Z2679 100),Z3774⟩,⟨Z995,Z1958,Z2862,(R Z3919 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3964 u15 15),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1062 85),Z2021,(R u57 Z2926 57)⟩,⟨⟨Z188,Z4083,Z188,Z188⟩,(R u96 Z1228 96),(R u37 Z2287 37),Z3328⟩,⟨Z521,(R u96 (R u78 Z1529 78) 96),(R (R Z2483 u80 80) u108 108),Z3635⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1845 100),(R u101 (R u85 Z2736 85) 101),Z3826⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3990,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1106 85),Z2052,(R u121 Z3028 121)⟩,⟨⟨Z346,Z4114,Z346,Z346⟩,(R (R Z1312 u28 28) u58 58),(R Z2354 u14 14),Z3437⟩,⟨Z567,(R u63 (R u27 Z1571 27) 63),Z2579,Z3708⟩,⟨Z922,(R u37 (R Z1888 u5 5) 37),Z2791,Z3873⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4010,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1144 21),(R u121 Z2106 121),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z443 65),Z4131,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u78 Z2375 78),Z3510⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u37 (R u1 Z1678 1) 37),Z2630,Z3749⟩,⟨(R u27 Z954 27),(R u37 Z1911 37),(R u63 Z2815 63),Z3901⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4031 u60 60),(R Z163 u36 36),(R Z163 u36 36)⟩,Z1194,Z2183,(R u63 Z3227 63)⟩,⟨⟨Z495,Z4150,Z495,Z495⟩,(R u21 Z1456 21),Z2421,Z3568⟩,⟨Z764,Z1758,(R u100 Z2683 100),Z3780⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1969 37),(R (R Z2881 u52 52) u64 64),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3971 u15 15),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1068 85),Z2031,(R u121 Z2935 121)⟩,⟨⟨(R u78 Z288 78),Z4087,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u57 Z1245 57),(R u101 Z2313 101),Z3339⟩,⟨(R Z534 u15 15),(R u96 Z1537 96),(R (R (R Z2487 u80 80) u108 108) u128 128),Z3645⟩,⟨Z883,(R u100 Z1857 100),Z2753,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3996,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1110 85),(R u100 Z2056 100),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z382,Z4118,Z382,Z382⟩,Z1328,Z2361,Z3447⟩,⟨(R (R Z588 u28 28) u44 44),(R u96 Z1637 96),(R Z2588 u122 122),Z3715⟩,⟨Z927,(R u101 Z1892 101),Z2795,Z3877⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4014,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1158 85),(R (R Z2138 u44 44) u58 58),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z462,Z4136,Z462,Z462⟩,(R u96 Z1433 96),(R u63 Z2385 63),Z3519⟩,⟨(R u78 Z648 78),(R u101 (R u65 Z1704 65) 101),Z2644,Z3759⟩,⟨Z969,(R u101 Z1934 101),Z2838,Z3908⟩⟩,⟨⟨⟨Z175,Z4039,Z175,Z175⟩,(R Z1206 u32 32),(R (R Z2194 u44 44) u59 59),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z499,Z4155,Z499,Z499⟩,(R u85 Z1475 85),Z2435,Z3574⟩,⟨(R Z772 u80 80),Z1785,(R u100 Z2687 100),Z3786⟩,⟨Z1029,(R u101 Z1986 101),(R (R Z2885 u52 52) u64 64),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3975 u15 15),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1077 21),(R u100 Z2044 100),(R u121 Z2939 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4092,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u121 Z1271 121),Z2330,Z3394⟩,⟨Z545,(R u96 Z1541 96),(R u121 Z2516 121),Z3663⟩,⟨Z898,(R (R u100 Z1866 100) u108 108),Z2767,Z3835⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4001,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1129,(R u57 Z2074 57),Z3105⟩,⟨⟨(R Z404 u80 80),Z4122,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1339 u122 122),Z2367,Z3475⟩,⟨Z594,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R Z2593 u122 122),Z3721⟩,⟨Z932,(R u101 Z1898 101),Z2802,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4023,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1168 85),Z2152,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z474,Z4141,Z474,Z474⟩,(R u96 Z1437 96),(R u63 Z2394 63),Z3525⟩,⟨(R u78 Z707 78),(R Z1734 u36 36),Z2675,Z3763⟩,⟨(R Z988 u91 91),(R u101 Z1939 101),(R Z2854 u127 127),Z3912⟩⟩,⟨⟨⟨Z179,Z4043,Z179,Z179⟩,Z1218,(R Z2218 u108 108),Z3317⟩,⟨⟨(R u78 Z503 78),Z4159,(R u78 Z503 78),(R u78 Z503 78)⟩,Z1496,Z2450,Z3579⟩,⟨Z795,(R u100 Z1797 100),Z2691,Z3792⟩,⟨Z1039,(R u101 Z1997 101),(R Z2907 u128 128),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3961 u15 15),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2011,(R u57 Z2923 57)⟩,⟨⟨(R u100 Z185 100),Z4048,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u96 Z1225 96),Z2276,Z3323⟩,⟨(R u27 Z515 27),(R (R Z1524 u14 14) u32 32),(R (R Z2460 u44 44) u64 64),Z3613⟩,⟨(R u21 (R u1 Z842 1) 21),Z1808,(R u37 (R u21 Z2716 21) 37),Z3820⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3982,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1085 21),(R u100 Z2049 100),(R u121 Z2944 121)⟩,⟨⟨Z336,(R Z4098 u60 60),Z336,Z336⟩,Z1305,Z2343,Z3433⟩,⟨(R Z564 u91 91),(R u78 Z1546 78),(R (R Z2563 u52 52) u58 58),Z3689⟩,⟨Z908,(R u37 Z1873 37),Z2777,Z3861⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4007,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1141 21),(R u121 Z2096 121),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u65 Z434 65),Z4128,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2372,Z3506⟩,⟨(R Z615 u108 108),(R u37 (R u1 Z1666 1) 37),(R (R Z2618 u52 52) u59 59),Z3739⟩,⟨(R u27 Z944 27),(R u37 Z1907 37),Z2812,Z3886⟩⟩,⟨⟨⟨Z149,Z4028,Z149,Z149⟩,Z1182,(R (R Z2169 u108 108) u122 122),(R Z3209 u122 122)⟩,⟨⟨Z489,Z4146,Z489,Z489⟩,(R u21 Z1449 21),Z2413,Z3563⟩,⟨(R (R u78 Z721 78) u80 80),(R u100 Z1753 100),Z2680,Z3775⟩,⟨Z1001,(R u37 Z1959 37),Z2863,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3967 u15 15),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1064 85),Z2025,(R u57 Z2927 57)⟩,⟨⟨Z247,Z4084,Z247,Z247⟩,Z1235,Z2299,Z3331⟩,⟨(R u27 Z522 27),(R u96 Z1530 96),(R (R (R Z2484 u80 80) u108 108) u128 128),Z3639⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1848 100),(R u101 (R u85 Z2742 85) 101),Z3827⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3991,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1107 85),Z2053,(R u121 Z3039 121)⟩,⟨⟨(R Z349 u69 69),Z4115,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1313 u58 58),Z2356,Z3439⟩,⟨Z570,(R u96 Z1582 96),Z2580,Z3710⟩,⟨Z923,(R u101 Z1889 101),Z2792,Z3874⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4011 u60 60),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1154,Z2117,Z3158⟩,⟨⟨(R u65 Z449 65),Z4133,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R u27 Z1367 27) u59 59),Z2376,Z3512⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 (R u65 Z1692 65) 101),Z2641,Z3752⟩,⟨(R u27 Z956 27),(R u37 Z1913 37),(R u63 Z2823 63),Z3904⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4032,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1195,Z2188,(R u63 Z3231 63)⟩,⟨⟨(R u78 Z496 78),(R Z4151 u60 60),(R u78 Z496 78),(R u78 Z496 78)⟩,(R u21 Z1461 21),Z2426,Z3569⟩,⟨Z767,Z1763,Z2684,Z3782⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1970 37),(R Z2882 u52 52),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3972 u15 15),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1069 85),(R Z2034 u36 36),(R u121 Z2936 121)⟩,⟨⟨Z289,Z4088,Z289,Z289⟩,(R u57 (R u27 Z1248 27) 57),(R u101 Z2317 101),Z3341⟩,⟨Z539,(R u96 (R u78 Z1538 78) 96),Z2488,Z3649⟩,⟨Z894,(R u100 Z1860 100),Z2764,Z3831⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3997,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1111 85),Z2064,(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨⟨(R Z400 u80 80),Z4119,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1336 u122 122),(R u78 Z2362 78),Z3470⟩,⟨(R (R Z589 u28 28) u44 44),(R u96 Z1643 96),(R Z2589 u122 122),Z3716⟩,⟨Z928,(R u101 Z1894 101),Z2796,Z3878⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4017,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1159 85),(R (R Z2140 u44 44) u58 58),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z463,Z4137,Z463,Z463⟩,Z1434,Z2387,Z3521⟩,⟨Z656,Z1712,Z2645,Z3760⟩,⟨Z972,(R u101 Z1936 101),Z2839,Z3909⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4040,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u96 Z1213 96),(R (R Z2195 u44 44) u59 59),(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z500,(R Z4156 u60 60),Z500,Z500⟩,(R u85 Z1487 85),Z2437,Z3575⟩,⟨(R Z773 u80 80),(R Z1787 u36 36),Z2688,Z3787⟩,⟨Z1036,(R u101 Z1987 101),Z2889,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3977 u15 15),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1078 21),Z2045,(R u121 Z2940 121)⟩,⟨⟨Z331,Z4093,Z331,Z331⟩,(R u121 Z1280 121),Z2332,Z3395⟩,⟨Z547,(R u96 (R u78 Z1542 78) 96),Z2537,Z3665⟩,⟨Z899,(R u100 Z1867 100),Z2768,Z3839⟩⟩,⟨⟨⟨Z87,Z4002,Z87,Z87⟩,(R u21 Z1130 21),(R u57 Z2076 57),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z405 u80 80),Z4124,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1340 u122 122),(R u78 Z2368 78),Z3488⟩,⟨Z605,(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2594,Z3722⟩,⟨Z933,(R u101 Z1901 101),Z2803,Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4024,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1169 85),(R (R Z2164 u108 108) u122 122),Z3204⟩,⟨⟨Z475,Z4142,Z475,Z475⟩,(R u96 Z1438 96),(R u63 Z2399 63),Z3540⟩,⟨(R u78 Z717 78),(R Z1735 u36 36),(R u100 Z2676 100),Z3764⟩,⟨Z989,(R u101 Z1940 101),(R Z2856 u127 127),Z3913⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4044,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u96 Z1219 96),(R Z2219 u108 108),Z3318⟩,⟨⟨(R u78 Z504 78),(R Z4162 u60 60),(R u78 Z504 78),(R u78 Z504 78)⟩,Z1500,(R (R Z2456 u44 44) u64 64),Z3596⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u100 Z1798 100),(R u100 Z2692 100),Z3810⟩,⟨Z1040,(R u101 Z1998 101),Z2908,Z3935⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
